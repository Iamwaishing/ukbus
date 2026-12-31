export default {
  async fetch(request, env, ctx) {
    const corsHeaders = {
      "Access-Control-Allow-Origin": "*",
      "Access-Control-Allow-Methods": "GET, OPTIONS",
      "Access-Control-Allow-Headers": "Content-Type",
      "Content-Type": "application/json; charset=utf-8"
    };

    if (request.method === "OPTIONS") {
      return new Response(null, { headers: corsHeaders });
    }

    const url = new URL(request.url);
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
        headers: { "User-Agent": "UKBus-PWA-Worker/1.0" }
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
};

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

function parseSiriVmXml(xml) {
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
