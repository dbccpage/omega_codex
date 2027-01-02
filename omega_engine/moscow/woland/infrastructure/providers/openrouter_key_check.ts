// Server-side key validation transport. The caller owns authentication and storage.
// AuthorityEffect: None.
export async function checkOpenRouterKey(key: string): Promise<Response> {
  return fetch("https://openrouter.ai/api/v1/key", {
    headers: { Authorization: `Bearer ${key}` },
    signal: AbortSignal.timeout(10_000),
    cache: "no-store",
  });
}
