import { fetchOpenRouterModelPricing } from "../../../omega_engine_woland/infrastructure/providers/openrouter_pricing";
import { execFile } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { isAbsolute, join, relative, resolve, sep } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { createHash } from "node:crypto";

const FILES = ["preflight.json", "task.json", "wf3-result.json", "wf1-result.json", "driver-error.json", "wf3/plan.json", "wf3/task.json", "wf3/screening.json", "wf3/attachment.json", "wf3/stopped.json", "wf3/summary.json", "wf3/manifest.json", "wf3/mining/receipt.json", "wf3/mining/receipt_manifest.json", "wf3/mining/provider.json", "wf3/mining/response.raw", "wf3/mining/failure.json", "wf3/solver/receipt.json", "wf3/solver/receipt_manifest.json", "wf3/solver/provider.json", "wf3/solver/response.raw", "wf3/solver/failure.json", "wf1/task.json", "wf1/receipt.json", "wf1/receipt_manifest.json", "wf1/provider.json", "wf1/response.raw", "wf1/failure.json"];
// Preserve the other files named by each phase's receipt manifest as well.
for (const phase of ["wf3/mining", "wf3/solver", "wf1"]) {
  for (const name of ["preparation_manifest.json", "prepared.json", "response_schema.json", "system_prompt.txt", "user_prompt.txt", "task.json", ...(phase === "wf3/solver" ? ["collection.json"] : [])]) {
    const path = `${phase}/${name}`;
    if (!FILES.includes(path)) FILES.push(path);
  }
}

export function localAllowed(request: Request): boolean {
  return process.env.NODE_ENV === "development" && process.env.WORKBENCH_LOCAL_OFFLINE === "1" &&
    request.headers.get("host") === "127.0.0.1:3000" && (request.method === "GET" || request.headers.get("origin") === "http://127.0.0.1:3000") && request.headers.get("x-local-library") === "1";
}

export async function pricing() {
  return fetchOpenRouterModelPricing("deepseek/deepseek-v4.1-flash");
}

function dbOpen() {
  const dir = join(process.cwd(), "local_data");
  mkdirSync(dir, { recursive: true });
  const db = new DatabaseSync(join(dir, "workbench.sqlite"));
  db.exec("PRAGMA busy_timeout=5000; CREATE TABLE IF NOT EXISTS experiments (id TEXT PRIMARY KEY, record_json TEXT NOT NULL)");
  return db;
}

// Claim is persisted before dispatch. A repeated id never starts a second process,
// including after a crash or a browser timeout.
export function claim(id: string, seed: string, quote: unknown): boolean {
  const db = dbOpen();
  try {
    const pending = { id, seed, quote, status: "IN_PROGRESS", failure: "UNKNOWN", operators: [], cost: "Not yet reported", note: "The run was claimed. If interrupted, its provider outcome may be unknown; do not resubmit automatically." };
    return Number(db.prepare("INSERT OR IGNORE INTO experiments (id, record_json) VALUES (?, ?)").run(id, JSON.stringify(pending)).changes) === 1;
  } finally { db.close(); }
}

export function collect(id: string, seed: string, root: string) {
  const files: Record<string, string> = {};
  for (const file of FILES) {
    const p = join(root, ...file.split("/"));
    if (existsSync(p)) {
      const bytes = readFileSync(p);
      if (bytes.length <= 2_000_000) files[file] = bytes.toString("base64");
    }
  }
  // The runner files are local data; callers still check types before rendering.
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  function json(name: string): Record<string, any> | null {
    try { return files[name] ? JSON.parse(Buffer.from(files[name], "base64").toString("utf8")) : null; } catch { return null; }
  }
  const wf3 = json("wf3-result.json");
  const fallback = json("wf1-result.json");
  const screening = json("wf3/screening.json");
  const error = json("driver-error.json");
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  const operators = (Array.isArray(screening?.candidates) ? screening.candidates : []).flatMap((c: any) =>
    typeof c?.record?.operation === "string" ? [{ name: String(c.record.id ?? "candidate"), description: c.record.operation }] : []);
  const p1 = json("wf1/provider.json");
  const ps = [json("wf3/mining/provider.json"), json("wf3/solver/provider.json"), p1].filter(Boolean);
  const costs = ps.map((p) => p?.cost_usd).filter((v) => typeof v === "number" && Number.isFinite(v) && v >= 0);
  const failed = ["wf3/mining/failure.json", "wf3/solver/failure.json", "wf1/failure.json", "driver-error.json"].some((p) => !!files[p]) || !wf3 || wf3.status !== "PROVIDER_COMPLETED" || (!!fallback && fallback.status !== "PROVIDER_COMPLETED");
  const cost = costs.length ? `Reported completed-call cost: $${costs.reduce((a, b) => a + b, 0).toFixed(9)}${failed || costs.length !== ps.length ? "; other cost unknown" : ""}` : "Provider cost not reported";
  const selected = fallback ?? wf3 ?? error;
  const wf1Reply = json("wf1/response.raw");
  const wf3Reply = json("wf3/solver/response.raw");
  const wf3Receipt = json("wf3/solver/receipt.json");
  const answer = fallback?.check?.schema_valid === true ? wf1Reply?.answer?.answer : wf3Receipt?.check?.schema_valid === true ? wf3Reply?.answer?.task_result?.answer : undefined;
  return { id, seed, status: String(selected?.status ?? "OUTCOME_UNKNOWN"), failure: String(selected?.failure_class ?? (error ? "DRIVER_ERROR" : "UNKNOWN")), operators, cost,
    note: fallback ? "WF3 mined and solved; a separate WF1 fallback provided this run's result. Operator candidates and model answers remain unverified; schema checks do not establish correctness." : "WF3 mines and solves in two calls without an automatic fallback. Operator candidates and model answers remain unverified; schema checks do not establish correctness.",
    answer: typeof answer === "string" ? answer : undefined, source_path: root, files };
}

export async function start(id: string, seed: string, quote: unknown) {
  const baseFull = resolve(process.cwd(), "local_data", "runner");
  const root = join(baseFull, id);
  const rel = relative(baseFull, root);
  if (rel === ".." || rel.startsWith(`..${sep}`) || isAbsolute(rel)) {
    throw new Error("Invalid file path");
  }
  mkdirSync(root, { recursive: false });
  const driver = join(process.cwd(), "local_runner", "driver.py");
  const driverSha256 = createHash("sha256").update(readFileSync(driver)).digest("hex");
  writeFileSync(join(root, "preflight.json"), JSON.stringify({ quote, local_driver_sha256: driverSha256 }), { encoding: "utf8", flag: "wx" });
  const task = { task_id: `local-${id}`, seed_prompt: seed, input: {}, answer_schema: { type: "object", properties: { answer: { type: "string", minLength: 1 }, assumptions: { type: "array", items: { type: "string" } }, uncertainties: { type: "array", items: { type: "string" } } }, required: ["answer", "assumptions", "uncertainties"], additionalProperties: false }, checker: "schema_only" };
  writeFileSync(join(root, "task.json"), JSON.stringify(task), { encoding: "utf8", flag: "wx" });
  const pfp = join(homedir(), "source", "repos", "proposal_fidelity_protocol_pfp");
  const python = join(pfp, ".venv", "Scripts", "python.exe");
  const envFile = join(process.cwd(), "..", "..", ".env");
  const env: NodeJS.ProcessEnv = { ...process.env, PYTHONPATH: pfp, PYTHONDONTWRITEBYTECODE: "1", CORE_CREDENTIAL_DISCOVERY: "off" };
  delete env.OPENROUTER_API_KEY; delete env.ANTHROPIC_API_KEY;
  await new Promise<void>((resolve) => execFile(python, [driver, root, pfp, envFile], { cwd: process.cwd(), env, timeout: 360_000, windowsHide: true, maxBuffer: 1_000_000 }, () => resolve()));
  const record = collect(id, seed, root);
  const db = dbOpen();
  try { db.prepare("UPDATE experiments SET record_json = ? WHERE id = ?").run(JSON.stringify(record), id); } finally { db.close(); }
  return record;
}
