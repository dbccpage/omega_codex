// Public provider metadata transport; no credential or completion request.
// AuthorityEffect: None.
const MODELS_URL = "https://openrouter.ai/api/v1/models";

export async function fetchOpenRouterModelPricing(model: string) {
  const response = await fetch(MODELS_URL, { cache: "no-store", signal: AbortSignal.timeout(15_000) });
  if (!response.ok) throw new Error("PRICING_UNAVAILABLE");
  const data = await response.json();
  const row = Array.isArray(data?.data) ? data.data.find((r: { id?: string }) => r.id === model) : null;
  const prompt = row?.pricing?.prompt;
  const completion = row?.pricing?.completion;
  if (typeof prompt !== "string" || typeof completion !== "string" || !Number.isFinite(Number(prompt)) || !Number.isFinite(Number(completion)) || Number(prompt) < 0 || Number(completion) < 0) throw new Error("PRICING_UNAVAILABLE");
  return { model, prompt, completion, observed_at: new Date().toISOString(), source: MODELS_URL };
}
