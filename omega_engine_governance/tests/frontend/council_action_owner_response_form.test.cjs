"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { createHash, createHmac } = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const { bindDecisionView, decisionText } = require("../../frontend/web_ui/council_decisions.js");

function meeting(changes = {}) {
  return { session_id: "resolved/../session", topic: "A bounded source", status: "RESOLVED",
    outcome: "SUPPORTED_PROPOSAL", authority_effect: "None", storage_revision: 5,
    context_digest: "a".repeat(64), motion_text: "Exact motion λ",
    context: { council_id: "LogosTechne", motion_id: "motion-1", motion_revision: 1,
      motion_digest: "b".repeat(64), seats: [] }, ballots: [],
    decree: { text: "Exact motion λ", receipt_digest: "c".repeat(64) },
    action_proposals: { provenance: "OPERATOR_RECORDED", owner_identity_verification: "UNVERIFIED",
      entries: [{ sequence: 1, request_id: "proposal-1", expected_storage_revision: 4,
        source_receipt_digest: "c".repeat(64), command_digest: "d".repeat(64), action_id: "action-1",
        proposed_owner_label: "Unverified label", description: "<script>literalProposal()</script> λ",
        due_condition: "After review", execution_scope: "Read evidence only", status: "PROPOSED",
        acceptance: "NOT_RECORDED", execution: "NOT_REQUESTED", authority_effect: "None" }] }, ...changes };
}

function response(status, payload) {
  return { ok: status >= 200 && status < 300, status, json: async () => payload };
}

function view(fetcher) {
  const nodes = new Map();
  function element() {
    return { value: "", textContent: "", disabled: false, children: [], handlers: {},
      addEventListener(event, handler) { this.handlers[event] = handler; },
      replaceChildren(...children) { this.children = children; },
      set innerHTML(value) { assert.fail("Commands and server records must remain literal text"); } };
  }
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) {
      const node = element();
      if (id === "owner-response-command") {
        let text = "";
        Object.defineProperty(node, "value", { get() { return text; },
          set(value) { text = String(value).replace(/\r\n?/g, "\n"); } });
      }
      nodes.set(id, node);
    }
    return nodes.get(id);
  } };
  bindDecisionView(doc, fetcher);
  const get = id => doc.getElementById(id);
  get("decision-session").value = meeting().session_id;
  get("decision-token").value = "operator-token";
  return { get, open: () => get("decision-form").handlers.submit({ preventDefault() {} }),
    respond() {
      const handler = get("owner-response-form").handlers.submit;
      assert.equal(typeof handler, "function", "The host-prepared owner-response form must be bound");
      return handler({ preventDefault() {} });
    } };
}

test("owner response form binds a loaded proposal without a client signing key", async () => {
  const ui = view(async () => response(200, meeting()));
  await ui.open();
  await ui.respond();
  assert.equal(ui.get("owner-response-form").hidden, false);
  assert.equal(ui.get("owner-response-submit").disabled, false);
});

function canonical(value) {
  return JSON.stringify(Object.fromEntries(Object.entries(value).sort(([a], [b]) => a.localeCompare(b))));
}

function command(record, changes = {}) {
  const action = record.action_proposals.entries[0];
  const payload = { schema: "oegov-action-owner-response-v1", session_id: record.session_id,
    context_digest: record.context_digest, action_id: action.action_id,
    proposal_command_digest: action.command_digest, principal_id: "owner-principal", grant_id: "owner-grant",
    expected_storage_revision: record.storage_revision, request_id: "respond-once", response: "ACCEPT", ...changes };
  // Host-side fixture construction only. Neither this key nor a signer is passed to the binder.
  return { ...payload, signature: createHmac("sha256", "host-fixture-signing-key-long-enough-1234")
    .update(canonical(payload)).digest("hex") };
}

function accepted(record, signed = command(record)) {
  const retained = structuredClone(record);
  retained.storage_revision++;
  const action = retained.action_proposals.entries.find(entry => entry.action_id === signed.action_id);
  action.acceptance = signed.response === "ACCEPT" ? "ACCEPTED" : "DECLINED";
  action.owner_response = { sequence: 1, response: structuredClone(signed),
    response_digest: createHash("sha256").update(canonical(signed)).digest("hex"),
    verification: "CONFIGURED_CREDENTIAL_AT_ADMISSION", legal_identity_verification: "UNVERIFIED",
    current_grant_validity: "NOT_RECHECKED", authority_effect: "None" };
  return retained;
}

function fill(ui, signed, token = "fresh-operator-token") {
  ui.get("owner-response-token").value = token;
  ui.get("owner-response-command").value = typeof signed === "string" ? signed : JSON.stringify(signed, null, 2);
}

function deferred() {
  let resolve, reject;
  const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
  return { promise, resolve, reject };
}

function safeTransport(options, token) {
  assert.equal(options.headers.Authorization, `Bearer ${token}`);
  assert.equal(options.method, "POST");
  assert.equal(options.headers["Content-Type"], "application/json");
  assert.equal(options.mode, "same-origin");
  assert.equal(options.credentials, "omit");
  assert.equal(options.cache, "no-store");
  assert.equal(options.redirect, "error");
}

for (const choice of ["ACCEPT", "DECLINE"]) {
  test(`host-prepared ${choice} is copied without signing or field mutation and rendered as historical admission`, async () => {
    const record = meeting(), signed = command(record, { response: choice }), original = structuredClone(signed);
    const result = accepted(record, signed), waiting = deferred();
    let posts = 0;
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      posts++;
      assert.equal(url, "/api/councils/meetings/action-owner-responses?session_id=resolved%2F..%2Fsession");
      safeTransport(options, "fresh-operator-token");
      assert.deepEqual(JSON.parse(options.body), signed);
      assert.equal(ui.get("owner-response-token").value, "");
      assert.equal(ui.get("owner-response-submit").disabled, true);
      return waiting.promise;
    });
    await ui.open();
    assert.ok(ui.get("owner-response-target").textContent.includes(record.session_id));
    fill(ui, signed);
    const pending = ui.respond();
    await ui.respond();
    assert.equal(posts, 1);
    waiting.resolve(response(200, result));
    await pending;
    assert.deepEqual(signed, original);
    assert.equal(ui.get("decision-record").textContent, decisionText(result));
    assert.match(ui.get("decision-record").textContent, /CONFIGURED_CREDENTIAL_AT_ADMISSION/);
    assert.match(ui.get("decision-record").textContent, /legal identity: UNVERIFIED/);
    assert.match(ui.get("decision-record").textContent, /Current grant validity: NOT_RECHECKED/);
    assert.match(ui.get("decision-record").textContent, /execution: NOT_REQUESTED/);
  });
}

test("ineligible or unknown source views never enable owner response submission", async () => {
  const invalid = [
    ...["CONVENED", "DELIBERATING", "REJECTED", "VETOED", "CLOSED_NO_QUORUM"].map(status => ({ status })),
    { outcome: "NO_QUORUM" }, { decree: null }, { context_digest: "A".repeat(64) },
    { decree: { ...meeting().decree, receipt_digest: "bad" } },
    { decree: { ...meeting().decree, text: "foreign motion" } },
    { authority_effect: "Granted" },
    ...[0, -1, true, "5", 1.5, Number.MAX_SAFE_INTEGER + 1].map(storage_revision => ({ storage_revision })),
    { action_proposals: null }, { action_proposals: { entries: [] } },
    { action_proposals: { ...meeting().action_proposals, provenance: "VERIFIED_IDENTITY" } },
  ];
  for (const changes of invalid) {
    let posts = 0;
    const ui = view(async (url, options) => {
      if (options.method) posts++;
      return response(200, meeting(changes));
    });
    assert.equal(ui.get("owner-response-form").hidden, true);
    await ui.open();
    assert.equal(ui.get("owner-response-submit").disabled, true, JSON.stringify(changes));
    fill(ui, command(meeting()));
    await ui.respond();
    assert.equal(posts, 0);
  }
});

test("fresh commands bind the loaded proposal pins current revision and exact scalar schema", async () => {
  const record = meeting(), signed = command(record);
  const changes = [
    { schema: "foreign" }, { session_id: "foreign" }, { context_digest: "e".repeat(64) },
    { action_id: "foreign" }, { proposal_command_digest: "e".repeat(64) },
    { principal_id: " owner" }, { grant_id: "λ" }, { request_id: "bad?key" },
    { request_id: "a".repeat(257) }, { signature: "A".repeat(64) }, { signature: "e".repeat(63) },
    { response: "EXECUTE" }, { response: true }, { principal_id: {} }, { signature: null },
    ...[0, 4, 6, "5", true, 1.5, Number.MAX_SAFE_INTEGER + 1].map(expected_storage_revision => ({ expected_storage_revision })),
    { unknown: "field" }, { owner_key: "must-never-be-consumed" },
  ];
  const invalid = changes.map(change => ({ ...signed, ...change }));
  for (const key of Object.keys(signed)) {
    const missing = { ...signed };
    delete missing[key];
    invalid.push(missing);
  }
  let posts = 0;
  const ui = view(async (url, options) => { if (options.method) posts++; return response(200, record); });
  await ui.open();
  for (const candidate of invalid) {
    fill(ui, candidate);
    await ui.respond();
    assert.equal(ui.get("owner-response-token").value, "");
    assert.equal(posts, 0, JSON.stringify(candidate));
  }
});

test("strict JSON intake rejects duplicate keys escaped duplicates malformed input and oversize bytes", async () => {
  const record = meeting(), signed = command(record), raw = JSON.stringify(signed);
  let posts = 0;
  const ui = view(async (url, options) => {
    if (!options.method) return response(200, record);
    posts++;
    assert.deepEqual(JSON.parse(options.body), signed);
    return response(200, accepted(record, signed));
  });
  await ui.open();
  const invalid = ["", "null", "[]", '"text"', "{private-secret <script>bad()</script>",
    raw.replace('"request_id":', '"request_id":"ignored","request_id":'),
    raw.replace('"request_id":', '"request_id":"ignored","request_\\u0069d":'),
    '{"response":{},' + raw.slice(1), '{"response":[],' + raw.slice(1),
    raw.replace('"expected_storage_revision":5', '"expected_storage_revision":NaN'),
    raw.replace('"expected_storage_revision":5', '"expected_storage_revision":Infinity'),
    ...["5.0", "5e0", "5.0000000000000001"].map(number => raw.replace('"expected_storage_revision":5',
      `"expected_storage_revision":${number}`)),
    raw + " ".repeat(16385 - Buffer.byteLength(raw)),
  ];
  for (const candidate of invalid) {
    fill(ui, candidate);
    await ui.respond();
    assert.equal(posts, 0);
    assert.equal(ui.get("owner-response-token").value, "");
    assert.doesNotMatch(ui.get("owner-response-message").textContent, /private-secret|<script>/);
  }
  fill(ui, raw + " ".repeat(16384 - Buffer.byteLength(raw)));
  await ui.respond();
  assert.equal(posts, 1, "The exact 16KiB input boundary is accepted");
});

test("all sixty-four existing proposals still allow a response to a selected pending action", async () => {
  const record = meeting();
  record.storage_revision = 68;
  record.action_proposals.entries = Array.from({ length: 64 }, (_, index) => ({ ...record.action_proposals.entries[0],
    sequence: index + 1, action_id: `action-${index + 1}`, request_id: `proposal-${index + 1}`,
    expected_storage_revision: index + 4 }));
  const signed = command(record);
  let posts = 0;
  const ui = view(async (url, options) => { if (options.method) posts++; return response(200, options.method ? accepted(record, signed) : record); });
  await ui.open();
  fill(ui, signed);
  await ui.respond();
  assert.equal(posts, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(accepted(record, signed)));
});

test("a retained exact signed command replays at its old revision but a new response cannot replace it", async () => {
  const original = meeting(), signed = command(original), retained = accepted(original, signed);
  retained.storage_revision += 3;
  let posts = 0;
  const ui = view(async (url, options) => { if (options.method) posts++; return response(200, retained); });
  await ui.open();
  for (const changed of [{ ...signed, response: "DECLINE" }, { ...signed, signature: "0".repeat(64) },
    command(retained, { request_id: "replacement" })]) {
    fill(ui, changed);
    await ui.respond();
    assert.equal(posts, 0);
  }
  fill(ui, signed);
  await ui.respond();
  assert.equal(posts, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(retained));
});

for (const failure of ["network", "403", "503", "invalid-json", "mismatched-signature"]) {
  test(`uncertain ${failure} response retries the identical serialized signed body with a fresh credential`, async () => {
    const record = meeting(), signed = command(record), calls = [];
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      calls.push({ url, options });
      if (calls.length === 1) {
        if (failure === "network") throw new Error("private-secret");
        if (failure === "403" || failure === "503") return response(Number(failure), { secret: "private-secret" });
        if (failure === "invalid-json") return { ok: true, status: 200, json: async () => { throw new Error("private-secret"); } };
        return response(200, accepted(record, { ...signed, signature: "0".repeat(64) }));
      }
      safeTransport(options, "replacement-operator-token");
      return response(200, accepted(record, signed));
    });
    await ui.open();
    fill(ui, signed);
    await ui.respond();
    assert.equal(calls.length, 1);
    assert.equal(ui.get("owner-response-command").readOnly, true);
    assert.equal(ui.get("owner-response-token").value, "");
    assert.doesNotMatch(ui.get("owner-response-message").textContent, /private-secret/);
    fill(ui, "programmatically replaced\r\nmalformed JSON", "replacement-operator-token");
    ui.get("decision-session").value = "unloaded-other-session";
    await ui.respond();
    assert.equal(calls.length, 2);
    assert.equal(calls[1].url, calls[0].url);
    assert.equal(calls[1].options.body, calls[0].options.body);
    assert.equal(ui.get("decision-record").textContent, decisionText(accepted(record, signed)));
  });
}

test("acknowledgment requires the exact signed payload source and historical admission metadata", async () => {
  const record = meeting(), signed = command(record);
  const attacks = [
    result => { result.session_id = "foreign"; }, result => { result.context_digest = "e".repeat(64); },
    result => { result.motion_text = "foreign"; }, result => { result.context.motion_digest = "e".repeat(64); },
    result => { result.decree.receipt_digest = "e".repeat(64); }, result => { result.status = "VETOED"; },
    result => { result.outcome = "REJECTED"; }, result => { result.authority_effect = "Granted"; },
    result => { result.storage_revision = signed.expected_storage_revision; },
    result => { result.storage_revision = Number.MAX_SAFE_INTEGER + 1; },
    result => { result.action_proposals.provenance = "VERIFIED"; },
    result => { result.action_proposals.owner_identity_verification = "VERIFIED"; },
    result => { result.action_proposals.entries = []; },
    result => { result.action_proposals.entries.push(structuredClone(result.action_proposals.entries[0])); },
    ...["status", "acceptance", "execution", "authority_effect", "source_receipt_digest", "command_digest"].map(key => result => {
      result.action_proposals.entries[0][key] = "foreign";
    }),
    ...["verification", "legal_identity_verification", "current_grant_validity", "authority_effect", "response_digest"].map(key => result => {
      result.action_proposals.entries[0].owner_response[key] = "foreign";
    }),
    result => { result.action_proposals.entries[0].owner_response.sequence = true; },
    result => { result.action_proposals.entries[0].expected_storage_revision = signed.expected_storage_revision; },
    ...Object.keys(signed).map(key => result => {
      result.action_proposals.entries[0].owner_response.response[key] = key === "expected_storage_revision" ? 999 : "foreign";
    }),
    result => { result.action_proposals.entries[0].owner_response.response.extra = "unknown"; },
  ];
  for (const attack of attacks) {
    const forged = accepted(record, signed);
    attack(forged);
    const ui = view(async (url, options) => response(200, options.method ? forged : record));
    await ui.open();
    fill(ui, signed);
    await ui.respond();
    assert.equal(ui.get("decision-record").textContent, decisionText(record));
    assert.equal(ui.get("owner-response-command").readOnly, true);
  }
});

for (const delay of ["transport", "json"]) {
  test(`newer meeting retrieval suppresses the old owner-response ${delay} completion`, async () => {
    const old = meeting(), signed = command(old), newer = meeting({ session_id: "newer/source", context_digest: "e".repeat(64) });
    const waiting = deferred(), started = deferred();
    let reads = 0, jsonCalls = 0;
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, reads++ ? newer : old);
      if (delay === "transport") { started.resolve(); return waiting.promise; }
      return { ok: true, status: 200, json() { jsonCalls++; started.resolve(); return waiting.promise; } };
    });
    await ui.open();
    fill(ui, signed);
    const pending = ui.respond();
    await started.promise;
    ui.get("decision-session").value = newer.session_id;
    ui.get("decision-token").value = "new-read-token";
    await ui.open();
    assert.equal(ui.get("owner-response-command").value, "");
    const target = ui.get("owner-response-target").textContent;
    assert.ok(target.includes(newer.session_id));
    waiting.resolve(delay === "json" ? accepted(old, signed) : {
      ok: true, status: 200, json: async () => { jsonCalls++; return accepted(old, signed); } });
    await pending;
    assert.equal(ui.get("decision-record").textContent, decisionText(newer));
    assert.equal(ui.get("owner-response-target").textContent, target);
    assert.equal(jsonCalls, delay === "json" ? 1 : 0);
  });
}

test("failed reload drops the former binding and never sends its retained command", async () => {
  let reads = 0, posts = 0;
  const ui = view(async (url, options) => {
    if (options.method) { posts++; return response(500, {}); }
    return response(reads++ ? 404 : 200, meeting());
  });
  await ui.open();
  fill(ui, command(meeting()));
  await ui.open();
  assert.equal(ui.get("owner-response-form").hidden, true);
  assert.equal(ui.get("owner-response-target").textContent, "");
  assert.equal(ui.get("owner-response-command").value, "");
  await ui.respond();
  assert.equal(posts, 0);
});

test("the form never accesses browser credential storage", async () => {
  const saved = new Map();
  for (const name of ["localStorage", "sessionStorage"]) {
    saved.set(name, Object.getOwnPropertyDescriptor(globalThis, name));
    Object.defineProperty(globalThis, name, { configurable: true, get() { assert.fail(`Unexpected ${name} access`); } });
  }
  try {
    const record = meeting(), signed = command(record);
    const ui = view(async (url, options) => response(200, options.method ? accepted(record, signed) : record));
    await ui.open();
    fill(ui, signed);
    await ui.respond();
    assert.equal(ui.get("decision-record").textContent, decisionText(accepted(record, signed)));
    assert.equal(ui.get("owner-response-token").value, "");
  } finally {
    for (const [name, descriptor] of saved) {
      if (descriptor) Object.defineProperty(globalThis, name, descriptor);
      else delete globalThis[name];
    }
  }
});

test("HTML exposes only a host-prepared command and fresh operator credential with literal sinks", () => {
  const html = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/decisions.html"), "utf8");
  const css = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/style.css"), "utf8");
  const form = html.match(/<form\b[^>]*id="owner-response-form"[^>]*>[\s\S]*?<\/form>/)?.[0];
  assert.ok(form);
  assert.match(form.split(">")[0], /\bhidden\b/);
  for (const name of ["token", "command", "submit", "target", "message"]) assert.ok(form.includes(`id="owner-response-${name}"`));
  assert.match(form, /<input\b[^>]*id="owner-response-token"[^>]*type="password"|<input\b[^>]*type="password"[^>]*id="owner-response-token"/);
  assert.match(form, /command signed.*supplied by your host/i);
  assert.match(form, /do not paste the signing key/i);
  assert.match(form, /service verifies the signature and grant/i);
  assert.match(form, /acceptance does not request execution/i);
  assert.doesNotMatch(form, /id="[^"]*(?:signing-key|owner-key|secret-key)"|\son[a-z]+\s*=/i);
  assert.match(css, /#owner-response-form\[hidden\]/);
});
