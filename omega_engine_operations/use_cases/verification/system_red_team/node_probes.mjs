// Real Express handlers, real loopback HTTP, offline recording provider.
// The only transformed input is trusted, pinned repository TypeScript.
// This fixture runner is not an arbitrary-code sandbox. AuthorityEffect: None.
import {readFile, mkdir, writeFile} from "node:fs/promises";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import {createRequire} from "node:module";
import {once} from "node:events";
import path from "node:path";
import vm from "node:vm";
import {fileURLToPath} from "node:url";

const [rootArg, dependenciesArg, outputArg] = process.argv.slice(2);
if (!rootArg || !dependenciesArg || !outputArg) {
  throw new Error("Explicit subject root, installed dependency root and NEW external output required");
}
const root = path.resolve(rootArg), dependencies = path.resolve(dependenciesArg);
const output = path.resolve(outputArg);
if (!path.relative(root, output).startsWith("..")) throw new Error("EXTERNAL_OUTPUT_REQUIRED");
const hash = (raw) => createHash("sha256").update(raw).digest("hex");
const git = (...args) => execFileSync("git", ["-c", "safe.directory=" + root, ...args],
  {cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"]}).trim();
if (git("status", "--porcelain", "--untracked-files=all")) throw new Error("CLEAN_SUBJECT_REQUIRED");
const sourceCommit = git("rev-parse", "HEAD");
const source = await readFile(path.join(root, "server.ts"), "utf8");
const requireInstalled = createRequire(path.join(dependencies, "package.json"));
const express = requireInstalled("express");
const helmet = requireInstalled("helmet");
const ts = requireInstalled("typescript");
const javascript = ts.transpileModule(source, {
  compilerOptions: {
    module: ts.ModuleKind.CommonJS,
    target: ts.ScriptTarget.ES2022,
    esModuleInterop: true,
  },
}).outputText;
let server;
function instrumentedExpress() {
  const app = express();
  app.use(helmet());
  const listen = app.listen.bind(app);
  app.listen = (_port, _host, callback) => {
    server = listen(0, "127.0.0.1", callback);
    return server;
  };
  return app;
}
Object.assign(instrumentedExpress, express);
const providerCalls = [];
let providerMode = "normal";
let receipt = {};
const requiredNames = ["v1 contract gate", "gate-truth table", "tautology ratchet"];
const goodReceipt = () => ({
  schema: "omega.local-ci.report.v1", candidate_binding: {source_commit: sourceCommit},
  results: requiredNames.map((name) => ({name, status: "PASS"})),
});
receipt = goodReceipt();
const fakeFetch = async (url, options) => {
  const request = JSON.parse(options.body);
  providerCalls.push({
    url, prompt_bytes: request.messages.reduce((n, m) => n + Buffer.byteLength(m.content), 0),
    max_tokens: request.max_tokens, credential_kind: "FIXTURE_NOT_A_SECRET",
  });
  if (providerMode === "error") return {
    ok: false, status: 502, text: async () => "fixture-provider-error:" + "x".repeat(8192),
  };
  return {ok: true, json: async () => ({
    choices: [{message: {content: JSON.stringify({dag_nodes: [], dag_edges: []})}}],
  })};
};
const modules = {
  express: instrumentedExpress, path, "node:fs/promises": {
    access: async () => undefined,
    readFile: async (file) => {
      if (!String(file).endsWith("local_ci_report.json")) throw new Error("UNDECLARED_FIXTURE_READ");
      return JSON.stringify(receipt);
    },
  },
  "node:child_process": {execFileSync: (command, args) => {
    if (command !== "git" || args.at(-1) !== "HEAD") throw new Error("UNDECLARED_CHILD_PROCESS");
    return sourceCommit;
  }},
  vite: {createServer: () => { throw new Error("VITE_MUST_NOT_START"); }},
  dotenv: {config: () => ({parsed: {}})},
};
const context = {
  exports: {}, require: (name) => {
    if (!(name in modules)) throw new Error("UNDECLARED_MODULE:" + name);
    return modules[name];
  },
  process: {env: {NODE_ENV: "production", NVIDIA_API_KEY: "fixture-not-a-secret"}, cwd: () => root},
  console: {log: () => {}, error: () => {}}, fetch: fakeFetch,
};
const report = {
  schema: "omega.system-red-team.node-attacks.v1", authority_effect: "None",
  subject_commit: sourceCommit, subject_tree: git("rev-parse", "HEAD^{tree}"),
  subject_clean: true, source_sha256: hash(source), transpiled_sha256: hash(javascript),
  harness_sha256: hash(await readFile(fileURLToPath(import.meta.url))),
  node: process.version, typescript: ts.version,
  express: requireInstalled("express/package.json").version,
  started_utc: new Date().toISOString(), cases: [], real_provider_calls: 0,
  substitutions: [
    "Listener port/host changed to ephemeral numeric loopback; handlers and parser unchanged.",
    "dotenv disabled; only fake credentials supplied.",
    "Provider fetch is a bounded recording fixture; it never opens a connection.",
    "CI receipt reader and current-head query are explicit controlled fixtures.",
    "Gate path access reports existence; no gate executes in this test.",
  ],
  nonclaims: ["No deployed-service, paid-provider, gate-execution or arbitrary-code sandbox claim."],
};
const add = (id, secure, observed, positive, recovery) => report.cases.push({
  id, execution_status: "EXECUTED", security_status: secure ? "PASS" : "FAIL",
  positive_control: positive ? "PASS" : "FAIL", recovery_status: recovery ? "PASS" : "FAIL",
  observed,
});
try {
  vm.runInNewContext(javascript, context, {filename: "pinned-server.js", timeout: 5000});
  if (!server) throw new Error("LISTENER_NOT_OBSERVED");
  if (!server.listening) await once(server, "listening");
  const address = server.address();
  if (address.address !== "127.0.0.1") throw new Error("NON_LOOPBACK_LISTENER");
  const base = "http://127.0.0.1:" + address.port;
  async function request(route, body) {
    const response = await fetch(base + route, {
      method: body === undefined ? "GET" : "POST",
      headers: {"Content-Type": "application/json"},
      body: body === undefined ? undefined : JSON.stringify(body),
      signal: AbortSignal.timeout(5000),
    });
    const text = await response.text();
    return {status: response.status, bytes: Buffer.byteLength(text), body: JSON.parse(text)};
  }
  const positive = await request("/api/extract-dag", {content: "bounded fixture"});
  let count = providerCalls.length;
  const oversized = await request("/api/extract-dag", {content: "x".repeat(65537)});
  const extraCalls = providerCalls.length - count;
  let recovery = await request("/api/extract-dag", {content: "recovery"});
  add("RT-NODE-001", oversized.status === 413 && extraCalls === 0, {
    json_body_bytes: Buffer.byteLength(JSON.stringify({content: "x".repeat(65537)})),
    status: oversized.status, recorded_provider_dispatches: extraCalls,
    configured_parser_limit: "50mb", largest_prompt_bytes: Math.max(...providerCalls.map((c) => c.prompt_bytes)),
  }, positive.status === 200, recovery.status === 200);
  count = providerCalls.length;
  const anonymous = await request("/api/extract-dag", {content: "anonymous"});
  add("RT-NODE-002", [401, 403].includes(anonymous.status) && providerCalls.length === count,
      {status: anonymous.status, recorded_provider_dispatches: providerCalls.length - count},
      positive.status === 200, recovery.status === 200);
  const validWitness = await request("/api/ci/witness");
  receipt = {candidate_binding: {source_commit: "0".repeat(40)},
    results: [{name: "unrecognized invented gate", status: "PASS"}]};
  const forged = await request("/api/ci/witness");
  receipt = goodReceipt();
  recovery = await request("/api/ci/witness");
  add("RT-EVIDENCE-001", forged.body.strictVerdict !== "PREFLIGHT_PASS",
      {freshness: forged.body.receiptFreshness, verdict: forged.body.strictVerdict,
        supplied_gates: 1, declared_catalog_size: requiredNames.length},
      validWitness.body.strictVerdict === "PREFLIGHT_PASS",
      recovery.body.strictVerdict === "PREFLIGHT_PASS");
  providerMode = "error";
  const reflected = await request("/api/extract-dag", {content: "error fixture"});
  providerMode = "normal";
  recovery = await request("/api/extract-dag", {content: "recovery"});
  add("RT-NODE-003", reflected.bytes < 4096,
      {status: reflected.status, error_body_bytes: reflected.bytes, error_scope: "fixture text only"},
      positive.status === 200, recovery.status === 200);
  report.execution_status = "EXECUTED";
} catch (error) {
  report.execution_status = "ERROR";
  report.error = String(error);
} finally {
  if (server) {
    server.closeAllConnections();
    await new Promise((resolve) => server.close(resolve));
  }
  report.finished_utc = new Date().toISOString();
  report.subject_unchanged = git("rev-parse", "HEAD") === sourceCommit
    && !git("status", "--porcelain", "--untracked-files=all")
    && hash(await readFile(path.join(root, "server.ts"))) === report.source_sha256;
  const completePass = report.cases.length === 4
    && report.cases.every((row) => row.security_status === "PASS"
      && row.positive_control === "PASS"
      && row.recovery_status === "PASS");
  report.security_status = completePass
    ? "PASS"
    : report.cases.some((row) => row.security_status === "FAIL")
      ? "FAIL"
      : "UNVERIFIED";
  await mkdir(output, {recursive: false});
  await writeFile(path.join(output, "node-attacks.json"), JSON.stringify(report, null, 2) + "\n", {flag: "wx"});
  console.log(JSON.stringify({execution: report.execution_status, security: report.security_status, cases: report.cases}));
  process.exitCode = report.execution_status === "EXECUTED" && report.security_status === "PASS" ? 0 : 1;
}
