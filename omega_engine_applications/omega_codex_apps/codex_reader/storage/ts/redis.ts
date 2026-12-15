// Lazy Upstash Redis helper with sliding-window rate limiter and in-memory fallback.

export interface RateLimitDecision {
  allowed: boolean;
  remaining: number;
  limit: number;
  backend: "upstash_redis" | "in_memory_fallback";
}

export interface RedisClientLike {
  get: <T = string>(key: string) => Promise<T | null>;
  set: (key: string, value: string, opts?: { ex?: number }) => Promise<unknown>;
  incr: (key: string) => Promise<number>;
  expire: (key: string, seconds: number) => Promise<unknown>;
}

const memoryCache = new Map<string, { value: string; expiresAt: number }>();
const memoryWindows = new Map<string, number[]>();

export interface RedisOptions {
  restUrl?: string;
  restToken?: string;
  client?: RedisClientLike;
}

export async function getRedisClient(options: RedisOptions = {}): Promise<RedisClientLike | null> {
  if (options.client) {
    return options.client;
  }
  const url = (options.restUrl ?? process.env.UPSTASH_REDIS_REST_URL ?? "").trim();
  const token = (options.restToken ?? process.env.UPSTASH_REDIS_REST_TOKEN ?? "").trim();
  if (!url || !token) {
    return null;
  }
  const mod = (await import("@upstash/redis")) as {
    Redis: new (cfg: { url: string; token: string }) => RedisClientLike;
  };
  return new mod.Redis({ url, token });
}

export async function cacheGet(key: string, options: RedisOptions = {}): Promise<string | null> {
  const client = await getRedisClient(options);
  if (client) {
    return await client.get<string>(key);
  }
  const entry = memoryCache.get(key);
  if (!entry) return null;
  if (Date.now() >= entry.expiresAt) {
    memoryCache.delete(key);
    return null;
  }
  return entry.value;
}

export async function cacheSet(
  key: string,
  value: string,
  ttlSeconds = 300,
  options: RedisOptions = {}
): Promise<void> {
  const client = await getRedisClient(options);
  if (client) {
    await client.set(key, value, { ex: ttlSeconds });
    return;
  }
  memoryCache.set(key, { value, expiresAt: Date.now() + ttlSeconds * 1000 });
}

export async function checkRateLimit(
  subjectKey: string,
  limit = 60,
  windowSeconds = 60,
  options: RedisOptions = {}
): Promise<RateLimitDecision> {
  const client = await getRedisClient(options);
  if (client) {
    const bucket = Math.floor(Date.now() / (windowSeconds * 1000));
    const rkey = `rl:${subjectKey}:${bucket}`;
    const count = await client.incr(rkey);
    if (count === 1) {
      await client.expire(rkey, windowSeconds);
    }
    return {
      allowed: count <= limit,
      remaining: Math.max(0, limit - count),
      limit,
      backend: "upstash_redis",
    };
  }

  const now = Date.now();
  const cutoff = now - windowSeconds * 1000;
  const active = (memoryWindows.get(subjectKey) ?? []).filter((ts) => ts > cutoff);
  const allowed = active.length < limit;
  if (allowed) {
    active.push(now);
  }
  memoryWindows.set(subjectKey, active);
  return {
    allowed,
    remaining: Math.max(0, limit - active.length),
    limit,
    backend: "in_memory_fallback",
  };
}
