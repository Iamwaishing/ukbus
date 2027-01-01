export default {
  async fetch(request, env, ctx) {
    const corsHeaders = {
      "Access-Control-Allow-Origin": "*",
      "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
      "Access-Control-Allow-Headers": "Content-Type",
      "Content-Type": "application/json; charset=utf-8"
    };

    if (request.method === "OPTIONS") {
      return new Response(null, { headers: corsHeaders });
    }

    const url = new URL(request.url);
    const pathname = url.pathname.replace(/\/+$/, "") || "/";

    if (pathname === "/disruptions") {
      return handleDisruptionsRequest(request, url, env, ctx, corsHeaders);
    }

    return handleLiveVehiclesRequest(request, url, env, ctx, corsHeaders);
  }
};

/* ============================================================================
 * 1. LIVE BUS GPS (BODS SIRI-VM) — GET /?bbox=...&line=...
 * ========================================================================== */

async function handleLiveVehiclesRequest(request, url, env, ctx, corsHeaders) {
  const bbox = url.searchParams.get("bbox");
  const line = url.searchParams.get("line");

  if (!bbox && !line) {
    return new Response(
      JSON.stringify({ error: "Please provide bbox and/or line query parameter" }),
      { status: 400, headers: corsHeaders }
    );
  }

  if (!env.BODS_API_KEY) {
    return new Response(
      JSON.stringify({ error: "Missing BODS_API_KEY secret in Cloudflare Worker settings" }),
      { status: 500, headers: corsHeaders }
    );
  }

  const cache = caches.default;
  const cacheKey = new Request(url.toString(), request);
  const cached = await cache.match(cacheKey);
  if (cached) return cached;

  const params = new URLSearchParams({ api_key: env.BODS_API_KEY });
  if (bbox) params.set("boundingBox", bbox);
  if (line) params.set("lineRef", line);

  const bodsUrl = `https://data.bus-data.dft.gov.uk/api/v1/datafeed?${params.toString()}`;

  try {
    const bodsRes = await fetch(bodsUrl, {
      headers: { "User-Agent": "UKBus-PWA-Worker/1.1" }
    });

    if (!bodsRes.ok) {
      return new Response(
        JSON.stringify({ error: "BODS upstream error", status: bodsRes.status }),
        { status: 502, headers: corsHeaders }
      );
    }

    const xml = await bodsRes.text();
    const vehicles = parseSiriVmXml(xml);

    const response = new Response(
      JSON.stringify({
        updatedAt: new Date().toISOString(),
        count: vehicles.length,
        vehicles
      }),
      {
        headers: {
          ...corsHeaders,
          "Cache-Control": "public, max-age=12"
        }
      }
    );

    ctx.waitUntil(cache.put(cacheKey, response.clone()));
    return response;
  } catch (err) {
    return new Response(
      JSON.stringify({ error: "Failed to fetch BODS live feed", detail: String(err) }),
      { status: 500, headers: corsHeaders }
    );
  }
}

const SIRI_BLOCK_RE = /<VehicleActivity>([\s\S]*?)<\/VehicleActivity>/g;
const SIRI_TAG_RES = {
  Latitude: /<Latitude[^>]*>([^<]+)<\/Latitude>/,
  Longitude: /<Longitude[^>]*>([^<]+)<\/Longitude>/,
  VehicleRef: /<VehicleRef[^>]*>([^<]+)<\/VehicleRef>/,
  PublishedLineName: /<PublishedLineName[^>]*>([^<]+)<\/PublishedLineName>/,
  LineRef: /<LineRef[^>]*>([^<]+)<\/LineRef>/,
  OperatorRef: /<OperatorRef[^>]*>([^<]+)<\/OperatorRef>/,
  DestinationName: /<DestinationName[^>]*>([^<]+)<\/DestinationName>/,
  DirectionRef: /<DirectionRef[^>]*>([^<]+)<\/DirectionRef>/,
  Bearing: /<Bearing[^>]*>([^<]+)<\/Bearing>/,
  RecordedAtTime: /<RecordedAtTime[^>]*>([^<]+)<\/RecordedAtTime>/
};

export function parseSiriVmXml(xml) {
  const results = [];
  const tagVal = (str, tag) => {
    const m = str.match(SIRI_TAG_RES[tag]);
    return m ? m[1].trim() : "";
  };

  SIRI_BLOCK_RE.lastIndex = 0;
  let match;
  while ((match = SIRI_BLOCK_RE.exec(xml)) !== null) {
    const block = match[1];
    const lat = parseFloat(tagVal(block, "Latitude"));
    const lng = parseFloat(tagVal(block, "Longitude"));
    if (Number.isNaN(lat) || Number.isNaN(lng)) continue;

    results.push({
      vehicleRef: tagVal(block, "VehicleRef"),
      lineRef: tagVal(block, "PublishedLineName") || tagVal(block, "LineRef"),
      operatorRef: tagVal(block, "OperatorRef"),
      destination: (tagVal(block, "DestinationName") || "").replace(/_/g, " "),
      direction: tagVal(block, "DirectionRef"),
      lat,
      lng,
      bearing: parseFloat(tagVal(block, "Bearing")) || null,
      recordedAt: tagVal(block, "RecordedAtTime")
    });
  }
  return results;
}

/* ============================================================================
 * 2. OFFICIAL ROUTE NOTICES / DISRUPTIONS (BODS SIRI-SX)
 *    GET or POST /disruptions  { line, bbox, operator, stops }
 * ========================================================================== */

const SIRI_SX_CACHE_URL = "https://ukbus-internal-cache.invalid/bods-siri-sx-v1.json";
const SIRI_SX_CACHE_TTL_SEC = 180;

async function handleDisruptionsRequest(request, url, env, ctx, corsHeaders) {
  let line = url.searchParams.get("line") || "";
  let bboxStr = url.searchParams.get("bbox") || "";
  let operator = url.searchParams.get("operator") || "";
  let stops = [];
  const stopsParam = url.searchParams.get("stops");
  if (stopsParam) {
    stops = stopsParam.split(",").map(s => s.trim()).filter(Boolean);
  }
  const forceRefresh = url.searchParams.get("refresh") === "1";

  if (request.method === "POST") {
    try {
      const body = await request.json();
      if (body && typeof body === "object") {
        if (body.line != null) line = String(body.line);
        if (body.bbox != null) bboxStr = String(body.bbox);
        if (body.operator != null) operator = String(body.operator);
        if (Array.isArray(body.stops)) {
          stops = body.stops.map(s => String(s || "").trim()).filter(Boolean);
        }
      }
    } catch {
      return new Response(
        JSON.stringify({ error: "Invalid JSON body" }),
        { status: 400, headers: corsHeaders }
      );
    }
  }

  line = line.trim();
  if (!line && stops.length === 0 && !bboxStr) {
    return new Response(
      JSON.stringify({ error: "Please provide line, stops, and/or bbox" }),
      { status: 400, headers: corsHeaders }
    );
  }

  try {
    const dataset = await getCachedBodsDisruptions(env, ctx, forceRefresh);
    const bbox = parseBboxString(bboxStr);
    const notices = filterDisruptionsForRoute(dataset.situations, {
      line,
      bbox,
      operator: operator.trim(),
      stops
    });

    return new Response(
      JSON.stringify({
        updatedAt: dataset.updatedAt,
        source: "bods-siri-sx",
        count: notices.length,
        notices
      }),
      {
        headers: {
          ...corsHeaders,
          "Cache-Control": "public, max-age=120"
        }
      }
    );
  } catch (err) {
    return new Response(
      JSON.stringify({ error: "Failed to fetch BODS disruptions feed", detail: String(err) }),
      { status: 502, headers: corsHeaders }
    );
  }
}

async function getCachedBodsDisruptions(env, ctx, forceRefresh = false) {
  const cache = caches.default;
  const cacheKey = new Request(SIRI_SX_CACHE_URL, { method: "GET" });

  if (!forceRefresh) {
    const cached = await cache.match(cacheKey);
    if (cached) {
      try {
        return await cached.json();
      } catch {
        // Fall through to fresh fetch on corrupted cache entry
      }
    }
  }

  const xml = await fetchBodsSiriSxXml(env);
  const situations = parseSiriSxXml(xml);
  const payload = {
    updatedAt: new Date().toISOString(),
    totalParsed: situations.length,
    situations
  };

  const cacheResp = new Response(JSON.stringify(payload), {
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      "Cache-Control": `public, max-age=${SIRI_SX_CACHE_TTL_SEC}`
    }
  });
  ctx.waitUntil(cache.put(cacheKey, cacheResp));
  return payload;
}

async function fetchBodsSiriSxXml(env) {
  const urls = [];
  if (env && env.BODS_API_KEY) {
    urls.push(`https://data.bus-data.dft.gov.uk/api/v1/siri-sx/?api_key=${encodeURIComponent(env.BODS_API_KEY)}`);
  }
  urls.push("https://data.bus-data.dft.gov.uk/disruptions/download/bulk_archive");

  let lastErr = null;
  for (const targetUrl of urls) {
    try {
      const res = await fetch(targetUrl, {
        headers: { "User-Agent": "UKBus-PWA-Worker/1.1" },
        redirect: "follow"
      });
      if (!res.ok) {
        lastErr = new Error(`BODS SIRI-SX HTTP ${res.status}`);
        continue;
      }
      const buf = new Uint8Array(await res.arrayBuffer());
      if (buf.length >= 4 && buf[0] === 0x50 && buf[1] === 0x4b) {
        const xml = await extractXmlFromZip(buf);
        if (xml) return xml;
        lastErr = new Error("No XML entry found inside SIRI-SX ZIP archive");
        continue;
      }
      return new TextDecoder("utf-8").decode(buf);
    } catch (err) {
      lastErr = err;
    }
  }
  throw lastErr || new Error("Unable to fetch BODS SIRI-SX feed");
}

export async function extractXmlFromZip(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const len = bytes.byteLength;

  // Locate End of Central Directory (EOCD) signature 0x06054b50 from end of buffer
  const minPos = Math.max(0, len - 65557);
  let eocdOffset = -1;
  for (let i = len - 22; i >= minPos; i--) {
    if (view.getUint32(i, true) === 0x06054b50) {
      eocdOffset = i;
      break;
    }
  }
  if (eocdOffset < 0) return null;

  const cdEntries = view.getUint16(eocdOffset + 10, true);
  const cdOffset = view.getUint32(eocdOffset + 16, true);
  const decoder = new TextDecoder("utf-8");

  let ptr = cdOffset;
  let chosen = null;
  for (let i = 0; i < cdEntries && ptr + 46 <= len; i++) {
    if (view.getUint32(ptr, true) !== 0x02014b50) break;
    const method = view.getUint16(ptr + 10, true);
    const compSize = view.getUint32(ptr + 20, true);
    const nameLen = view.getUint16(ptr + 28, true);
    const extraLen = view.getUint16(ptr + 30, true);
    const commentLen = view.getUint16(ptr + 32, true);
    const localHeaderOffset = view.getUint32(ptr + 42, true);
    const fileName = decoder.decode(bytes.subarray(ptr + 46, ptr + 46 + nameLen));

    if (!fileName.endsWith("/") && (fileName.toLowerCase().endsWith(".xml") || !chosen)) {
      chosen = { method, compSize, localHeaderOffset, fileName };
      if (fileName.toLowerCase().endsWith(".xml")) break;
    }
    ptr += 46 + nameLen + extraLen + commentLen;
  }

  if (!chosen) return null;

  const lh = chosen.localHeaderOffset;
  if (lh + 30 > len || view.getUint32(lh, true) !== 0x04034b50) return null;
  const lhNameLen = view.getUint16(lh + 26, true);
  const lhExtraLen = view.getUint16(lh + 28, true);
  const dataStart = lh + 30 + lhNameLen + lhExtraLen;
  const compSlice = bytes.subarray(dataStart, dataStart + chosen.compSize);

  if (chosen.method === 0) {
    return decoder.decode(compSlice);
  }
  if (chosen.method === 8) {
    const ds = new DecompressionStream("deflate-raw");
    const writer = ds.writable.getWriter();
    writer.write(compSlice);
    writer.close();
    const decompressedBuf = await new Response(ds.readable).arrayBuffer();
    return decoder.decode(decompressedBuf);
  }
  throw new Error(`Unsupported ZIP compression method: ${chosen.method}`);
}

const SX_ELEM_OPEN = "<PtSituationElement";
const SX_ELEM_CLOSE = "</PtSituationElement>";
const SX_REASON_RE = /<(?:MiscellaneousReason|EquipmentReason|PersonnelReason|EnvironmentReason|UndefinedReason)>([^<]+)<\/(?:MiscellaneousReason|EquipmentReason|PersonnelReason|EnvironmentReason|UndefinedReason)>/;
const SX_ENTITY_RE = /&(?:amp|lt|gt|quot|apos|#\d+|#x[0-9a-fA-F]+);/;

function decodeXmlEntities(str) {
  if (!str) return "";
  let out = str;
  if (out.indexOf("&") !== -1 && SX_ENTITY_RE.test(out)) {
    out = out
      .replace(/&amp;/g, "&")
      .replace(/&lt;/g, "<")
      .replace(/&gt;/g, ">")
      .replace(/&quot;/g, '"')
      .replace(/&apos;/g, "'")
      .replace(/&#(\d+);/g, (_, num) => String.fromCharCode(parseInt(num, 10)))
      .replace(/&#x([0-9a-fA-F]+);/g, (_, hex) => String.fromCharCode(parseInt(hex, 16)));
  }
  if (out.indexOf("\r") !== -1) out = out.replace(/\r\n?/g, "\n");
  return out.trim();
}

function fastTag(block, openPrefix, closeTag, fromPos = 0) {
  const start = block.indexOf(openPrefix, fromPos);
  if (start === -1) return "";
  const gt = block.indexOf(">", start + openPrefix.length);
  if (gt === -1 || block.charCodeAt(gt - 1) === 47) return ""; // self-closing />
  const end = block.indexOf(closeTag, gt + 1);
  if (end === -1) return "";
  return decodeXmlEntities(block.slice(gt + 1, end));
}

function forEachTagBlock(block, openTag, closeTag, fn) {
  const openLen = openTag.length;
  const closeLen = closeTag.length;
  let pos = 0;
  while (true) {
    const start = block.indexOf(openTag, pos);
    if (start === -1) break;
    const gt = block.indexOf(">", start + openLen);
    if (gt === -1) break;
    const end = block.indexOf(closeTag, gt + 1);
    if (end === -1) break;
    fn(block.slice(gt + 1, end));
    pos = end + closeLen;
  }
}

export function parseSiriSxXml(xml) {
  const situations = [];
  let pos = 0;

  while (true) {
    const start = xml.indexOf(SX_ELEM_OPEN, pos);
    if (start === -1) break;
    const gt = xml.indexOf(">", start + SX_ELEM_OPEN.length);
    if (gt === -1) break;
    const end = xml.indexOf(SX_ELEM_CLOSE, gt + 1);
    if (end === -1) break;
    const block = xml.slice(gt + 1, end);
    pos = end + SX_ELEM_CLOSE.length;

    const consIdx = block.indexOf("<Consequences");
    const head = consIdx !== -1 ? block.slice(0, consIdx) : block;
    const body = consIdx !== -1 ? block.slice(consIdx) : block;

    const progress = fastTag(head, "<Progress", "</Progress>").toLowerCase();
    if (progress === "closed" || progress === "expired") continue;

    // Skip rail/tram/ferry-only situations that do not affect buses
    if (body.indexOf("<VehicleMode>") !== -1 && body.indexOf("<VehicleMode>bus</VehicleMode>") === -1) {
      continue;
    }

    const id = fastTag(head, "<SituationNumber", "</SituationNumber>") || `sx-${situations.length}`;
    const participant = fastTag(head, "<ParticipantRef", "</ParticipantRef>");
    const summary = fastTag(head, "<Summary", "</Summary>");
    const description = fastTag(head, "<Description", "</Description>");
    if (!summary && !description) continue;

    const reasonMatch = head.match(SX_REASON_RE);
    const reason = reasonMatch ? reasonMatch[1].trim() : "unknown";
    const severity = fastTag(body, "<Severity", "</Severity>") || "normal";
    const planned = fastTag(head, "<Planned", "</Planned>").toLowerCase() === "true";
    const updatedAt = fastTag(head, "<VersionedAtTime", "</VersionedAtTime>") || fastTag(head, "<CreationTime", "</CreationTime>");

    // Validity window: earliest start, latest end across ValidityPeriods (fallback PublicationWindow)
    let validFrom = "";
    let validTo = "";
    let validFromMs = Infinity;
    let validToMs = -Infinity;
    let hasOpenEnd = false;

    forEachTagBlock(head, "<ValidityPeriod", "</ValidityPeriod>", (vp) => {
      const st = fastTag(vp, "<StartTime", "</StartTime>");
      const et = fastTag(vp, "<EndTime", "</EndTime>");
      if (st) {
        const ms = Date.parse(st);
        if (!Number.isNaN(ms) && ms < validFromMs) {
          validFromMs = ms;
          validFrom = st;
        }
      }
      if (et) {
        const ms = Date.parse(et);
        if (!Number.isNaN(ms) && ms > validToMs) {
          validToMs = ms;
          validTo = et;
        }
      } else {
        hasOpenEnd = true;
      }
    });
    if (hasOpenEnd) validTo = "";

    if (!validFrom) {
      const pwIdx = head.indexOf("<PublicationWindow");
      if (pwIdx !== -1) {
        const pwEnd = head.indexOf("</PublicationWindow>", pwIdx);
        if (pwEnd !== -1) {
          const pw = head.slice(pwIdx, pwEnd);
          validFrom = fastTag(pw, "<StartTime", "</StartTime>");
          if (!validTo && !hasOpenEnd) validTo = fastTag(pw, "<EndTime", "</EndTime>");
        }
      }
    }

    // Advice texts (deduplicated & stripped if identical to description)
    const adviceParts = [];
    const descNorm = description.toLowerCase().replace(/\s+/g, " ");
    if (body.indexOf("<Advice") !== -1) {
      forEachTagBlock(body, "<Advice", "</Advice>", (adv) => {
        const txt = fastTag(adv, "<Details", "</Details>");
        if (!txt) return;
        const norm = txt.toLowerCase().replace(/\s+/g, " ");
        if (norm === descNorm) return;
        if (!adviceParts.some(p => p.toLowerCase().replace(/\s+/g, " ") === norm)) {
          adviceParts.push(txt);
        }
      });
    }
    const advice = adviceParts.join("\n");

    // Official InfoLinks (can appear in head or body)
    const infoLinks = [];
    if (block.indexOf("<InfoLink") !== -1) {
      forEachTagBlock(block, "<InfoLink", "</InfoLink>", (il) => {
        const uri = fastTag(il, "<Uri", "</Uri>");
        if ((uri.startsWith("https://") || uri.startsWith("http://")) && !infoLinks.includes(uri)) {
          infoLinks.push(uri);
        }
      });
    }

    // Affected Lines & Operators
    const lineSet = new Set();
    const operatorSet = new Set();
    if (body.indexOf("<AffectedLine") !== -1) {
      forEachTagBlock(body, "<AffectedLine", "</AffectedLine>", (lb) => {
        const pub = fastTag(lb, "<PublishedLineName", "</PublishedLineName>");
        const ref = fastTag(lb, "<LineRef", "</LineRef>");
        if (pub) lineSet.add(pub.toUpperCase());
        if (ref) lineSet.add(ref.toUpperCase());
        const opRef = fastTag(lb, "<OperatorRef", "</OperatorRef>");
        const opName = fastTag(lb, "<OperatorName", "</OperatorName>");
        if (opRef) operatorSet.add(opRef.toUpperCase());
        if (opName) operatorSet.add(opName.toLowerCase());
      });
    }
    const lines = Array.from(lineSet);
    const allLines = lines.length === 0 && body.indexOf("<AllLines") !== -1;

    // Affected StopPoints (ATCO codes, display names, geographic bbox)
    const stopIds = [];
    const stopIdSet = new Set();
    const stopNameSet = new Set();
    let minLng = Infinity, minLat = Infinity, maxLng = -Infinity, maxLat = -Infinity;

    if (body.indexOf("<AffectedStopPoint") !== -1) {
      forEachTagBlock(body, "<AffectedStopPoint", "</AffectedStopPoint>", (sb) => {
        const ref = fastTag(sb, "<StopPointRef", "</StopPointRef>").toUpperCase();
        const name = fastTag(sb, "<StopPointName", "</StopPointName>");
        if (ref && !stopIdSet.has(ref)) {
          stopIdSet.add(ref);
          stopIds.push(ref);
        }
        if (name && stopNameSet.size < 16) {
          stopNameSet.add(name);
        }
        const latStr = fastTag(sb, "<Latitude", "</Latitude>");
        const lngStr = fastTag(sb, "<Longitude", "</Longitude>");
        if (latStr && lngStr) {
          const lat = parseFloat(latStr);
          const lng = parseFloat(lngStr);
          if (!Number.isNaN(lat) && !Number.isNaN(lng) && lat > 49 && lat < 62 && lng > -9 && lng < 3) {
            if (lng < minLng) minLng = lng;
            if (lng > maxLng) maxLng = lng;
            if (lat < minLat) minLat = lat;
            if (lat > maxLat) maxLat = lat;
          }
        }
      });
    }

    const bbox = minLat <= maxLat
      ? [Number(minLng.toFixed(4)), Number(minLat.toFixed(4)), Number(maxLng.toFixed(4)), Number(maxLat.toFixed(4))]
      : null;

    situations.push({
      id,
      participant,
      summary: summary || description.slice(0, 80),
      description,
      advice,
      reason,
      severity,
      planned,
      validFrom,
      validTo,
      updatedAt,
      infoLinks,
      lines,
      allLines,
      operators: Array.from(operatorSet),
      stopIds,
      stopNames: Array.from(stopNameSet),
      bbox
    });
  }

  return situations;
}

// NaPTAN 3-digit ATCO area prefix -> known BODS SIRI-SX ParticipantRef keywords
const ATCO_PARTICIPANT_HINTS = {
  "180": ["tfgm", "manchester"],
  "010": ["westofengland", "bristol", "bath"],
  "017": ["westofengland", "southglos"],
  "018": ["westofengland", "bath"],
  "019": ["northsomerset", "westofengland"],
  "450": ["wyca", "westyorkshire"],
  "370": ["symca", "southyorkshire"],
  "280": ["merseytravel", "merseyside"],
  "190": ["hampshire"],
  "290": ["norfolk"],
  "080": ["cornwall"],
  "110": ["devon"],
  "220": ["northlincolnshire", "lincolnshire"],
  "430": ["tfwm", "westmidlands"],
  "410": ["tyne", "nexus", "northeast"],
  "420": ["warwickshire"],
  "250": ["lancashire"],
  "060": ["cheshire", "tfgm"]
};

const SEVERITY_RANK = {
  verysevere: 5,
  severe: 4,
  normal: 3,
  slight: 2,
  unknown: 1
};

function parseBboxString(str) {
  if (!str) return null;
  const parts = str.split(",").map(Number);
  if (parts.length !== 4 || parts.some(Number.isNaN)) return null;
  return parts;
}

function bboxesOverlap(a, b, margin = 0.03) {
  if (!a || !b) return false;
  return !(
    a[2] + margin < b[0] ||
    a[0] - margin > b[2] ||
    a[3] + margin < b[1] ||
    a[1] - margin > b[3]
  );
}

export function filterDisruptionsForRoute(situations, query) {
  const nowMs = Date.now();
  const upcomingHorizonMs = nowMs + 14 * 24 * 60 * 60 * 1000;

  const targetLine = (query.line || "").trim().toUpperCase();
  const routeBbox = query.bbox || null;
  const routeOpTokens = (query.operator || "")
    .toLowerCase()
    .replace(/[^a-z0-9\s]/g, " ")
    .split(/\s+/)
    .filter(tok => tok.length >= 3 && !["bus", "buses", "ltd", "limited", "transport", "travel", "group", "network", "services", "service"].includes(tok));

  const stopSet = new Set((query.stops || []).map(s => s.toUpperCase()));
  const atcoPrefixes = new Set();
  for (const s of stopSet) {
    if (s.length >= 3) atcoPrefixes.add(s.slice(0, 3));
  }

  const matched = [];
  const seenKeys = new Set();

  for (const sit of situations) {
    // 1. Time validity filter
    const validToMs = sit.validTo ? Date.parse(sit.validTo) : NaN;
    if (!Number.isNaN(validToMs) && validToMs < nowMs) continue;

    const validFromMs = sit.validFrom ? Date.parse(sit.validFrom) : NaN;
    if (!Number.isNaN(validFromMs) && validFromMs > upcomingHorizonMs) continue;
    const isUpcoming = !Number.isNaN(validFromMs) && validFromMs > nowMs;

    // 2. Match checks
    let matchedStopCount = 0;
    if (stopSet.size > 0 && sit.stopIds && sit.stopIds.length > 0) {
      for (const sid of sit.stopIds) {
        if (stopSet.has(sid)) matchedStopCount++;
      }
    }

    const lineMatch = Boolean(targetLine && sit.lines && sit.lines.includes(targetLine));
    const stopOnlyRelevant = matchedStopCount > 0 && (lineMatch || sit.allLines || sit.lines.length === 0);

    let lineGeoRelevant = false;
    if (lineMatch && !stopOnlyRelevant) {
      // Confirm geographic / authority / operator alignment so e.g. Bristol 1 != Manchester 1
      let geoMatch = false;
      if (sit.bbox && routeBbox) {
        geoMatch = bboxesOverlap(sit.bbox, routeBbox, 0.04);
      }
      if (!geoMatch && sit.participant && atcoPrefixes.size > 0) {
        const partLower = sit.participant.toLowerCase();
        for (const pfx of atcoPrefixes) {
          const hints = ATCO_PARTICIPANT_HINTS[pfx];
          if (hints && hints.some(h => partLower.includes(h))) {
            geoMatch = true;
            break;
          }
        }
      }
      if (!geoMatch && routeOpTokens.length > 0 && sit.operators && sit.operators.length > 0) {
        geoMatch = sit.operators.some(op => routeOpTokens.some(tok => op.includes(tok)));
      }
      // If the situation itself has no stop coords and no participant/operator metadata, allow lineMatch
      if (!geoMatch && !sit.bbox && !sit.participant && (!sit.operators || sit.operators.length === 0)) {
        geoMatch = true;
      }
      lineGeoRelevant = geoMatch;
    }

    if (!stopOnlyRelevant && !lineGeoRelevant) continue;

    const dedupKey = `${(sit.summary || "").toLowerCase()}__${(sit.description || "").slice(0, 120).toLowerCase()}`;
    if (seenKeys.has(dedupKey)) continue;
    seenKeys.add(dedupKey);

    matched.push({
      id: sit.id,
      summary: sit.summary,
      description: sit.description,
      advice: sit.advice,
      reason: sit.reason,
      severity: sit.severity,
      planned: sit.planned,
      isUpcoming,
      validFrom: sit.validFrom,
      validTo: sit.validTo,
      updatedAt: sit.updatedAt,
      sourceLabel: sit.participant || "BODS",
      affectedStopNames: (sit.stopNames || []).slice(0, 10),
      matchedStopCount,
      infoLinks: sit.infoLinks || []
    });
  }

  matched.sort((a, b) => {
    if (a.isUpcoming !== b.isUpcoming) return a.isUpcoming ? 1 : -1;
    const sevDiff = (SEVERITY_RANK[(b.severity || "").toLowerCase()] || 1) - (SEVERITY_RANK[(a.severity || "").toLowerCase()] || 1);
    if (sevDiff !== 0) return sevDiff;
    if (b.matchedStopCount !== a.matchedStopCount) return b.matchedStopCount - a.matchedStopCount;
    return String(b.updatedAt || "").localeCompare(String(a.updatedAt || ""));
  });

  return matched;
}
