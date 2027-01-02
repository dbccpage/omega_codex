"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { createHash, createHmac } = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const { bindDecisionView, decisionText } = require("../../frontend/web_ui/council_decisions.js");

const PREFIX = "action-attempt-";
const INPUT_IDS = ["action-id", "request-id", "attempt-id", "downstream-request-id", "downstream-request-digest", "incident-revision"];
const COMMAND_FIELDS = ["action_id", "attempt_id", "proposal_command_digest", "owner_response_digest",
  "downstream_request_id", "downstream_request_digest", "expected_incident_revision"];
const STAMP = "2026-10-11T12:00:00.000000Z";

function canonical(value) {
  const sort = item => Array.isArray(item) ? item.map(sort) : item && typeof item === "object"
    ? Object.fromEntries(Object.keys(item).sort().map(key => [key, sort(item[key])])) : item;
  return JSON.stringify(sort(value)).replace(/[\u007f-\uffff]/g, char => `\\u${char.charCodeAt(0).toString(16).padStart(4, "0")}`);
}

function hash(value) { return createHash("sha256").update(canonical(value)).digest("hex"); }
function prefixed(schema, value) { return "sha256:" + createHash("sha256").update(schema + "\0" + canonical(value)).digest("hex"); }

function meeting() {
  const record = { session_id: "resolved/../session", topic: "A bounded source", status: "RESOLVED",
    outcome: "SUPPORTED_PROPOSAL", authority_effect: "None", storage_revision: 6,
    context_digest: "a".repeat(64), motion_text: "Exact approved motion λ",
    context: { council_id: "LogosTechne", motion_id: "motion-1", motion_revision: 1,
      motion_digest: "b".repeat(64), seats: [] }, ballots: [],
    decree: { text: "Exact approved motion λ", receipt_digest: "c".repeat(64) },
    action_proposals: { provenance: "OPERATOR_RECORDED", owner_identity_verification: "UNVERIFIED",
      entries: [{ sequence: 1, request_id: "proposal-1", expected_storage_revision: 4,
        source_receipt_digest: "c".repeat(64), command_digest: "d".repeat(64), action_id: "action-1",
        proposed_owner_label: "Unverified label", description: "<script>literalProposal()</script> λ",
        due_condition: "After review", execution_scope: "Read evidence only", status: "PROPOSED",
        acceptance: "ACCEPTED", execution: "NOT_REQUESTED", authority_effect: "None" }] },
    action_attempts: { provenance: "CONFIGURED_DOWNSTREAM_READBACK", authority_effect: "None", entries: [] },
    action_reviews: { provenance: "RETAINED_COUNCIL_DECISION", authority_effect: "None", entries: [] } };
  const response = { schema: "oegov-action-owner-response-v1", session_id: record.session_id,
    context_digest: record.context_digest, action_id: "action-1", proposal_command_digest: "d".repeat(64),
    principal_id: "owner-1", grant_id: "grant-1", expected_storage_revision: 5,
    request_id: "owner-response-1", response: "ACCEPT", signature: "e".repeat(64) };
  record.action_proposals.entries[0].owner_response = { sequence: 1, response, response_digest: hash(response),
    verification: "CONFIGURED_CREDENTIAL_AT_ADMISSION", legal_identity_verification: "UNVERIFIED",
    current_grant_validity: "NOT_RECHECKED", authority_effect: "None" };
  return record;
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
      set innerHTML(value) { assert.fail("Operator and retained source text must remain literal"); } };
  }
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) nodes.set(id, element());
    return nodes.get(id);
  } };
  bindDecisionView(doc, fetcher);
  const get = id => doc.getElementById(id);
  get("decision-session").value = meeting().session_id;
  get("decision-token").value = "operator-token";
  return { get, open: () => get("decision-form").handlers.submit({ preventDefault() {} }),
    capture() {
      const handler = get("action-attempt-form").handlers.submit;
      assert.equal(typeof handler, "function", "The action-attempt readback form must be bound");
      return handler({ preventDefault() {} });
    } };
}

test("action attempt form binds an accepted proposal without dispatching", async () => {
  const ui = view(async () => response(200, meeting()));
  await ui.open();
  await ui.capture();
  assert.equal(ui.get("action-attempt-form").hidden, false);
  assert.equal(ui.get("action-attempt-submit").disabled, false);
});

function evidence(record, attemptId = "attempt-1", result = "OBSERVED_QUEUED_CANCELLATION") {
  const proposal = record.action_proposals.entries[0], owner = proposal.owner_response;
  const mandate = { schema: "oegov-queued-halt-mandate-v1", action: "CANCEL_QUEUED_TASK", delegation_id: "delegation-1",
    principal_id: owner.response.principal_id, task_id: "task-1", expected_version: 2,
    envelope_digest: "sha256:" + "1".repeat(64), repository: "owned/repository", repository_head_sha: "2".repeat(40),
    policy_digest: "sha256:" + "3".repeat(64), human_delegation_ref: "test-only-host-delegation",
    valid_from: "2026-10-11T11:00:00.000000Z", expires_at: "2026-10-11T14:00:00.000000Z", revocation_generation: 0 };
  const request = { schema: "oegov-queued-halt-request-v1", action: "CANCEL_QUEUED_TASK", request_id: "halt-request-1",
    incident_id: "halt-incident-1", delegation_id: mandate.delegation_id,
    delegation_digest: prefixed(mandate.schema, mandate), principal_id: mandate.principal_id,
    task_id: mandate.task_id, expected_version: 2, envelope_digest: mandate.envelope_digest,
    expires_at: "2026-10-11T13:00:00.000000Z" };
  request.evidence_digest = "sha256:" + hash({ schema: "oegov-action-attempt-binding-v1", session_id: record.session_id,
    context_digest: record.context_digest, source_receipt_digest: record.decree.receipt_digest,
    action_id: proposal.action_id, proposal_command_digest: proposal.command_digest,
    owner_response_digest: owner.response_digest, attempt_id: attemptId, queued_halt_request: { ...request } });
  // DTO fixture preparation only; no key, signer, or crypto capability is supplied to the browser binder.
  request.signature = createHmac("sha256", "test-fixture-only-queued-halt-key-long-enough").update(canonical(request)).digest("hex");
  const requestDigest = prefixed(request.schema, request);
  const before = { task_id: request.task_id, envelope_digest: request.envelope_digest, repository: mandate.repository,
    repository_head_sha: mandate.repository_head_sha, policy_digest: mandate.policy_digest, state: "QUEUED", version: 2,
    chain_tip: "sha256:" + "4".repeat(64), expected_version: 2, prefix_tip: "sha256:" + "4".repeat(64),
    cancellation_event_json: null, observed_at: STAMP };
  const event = { schema: "omega.oeos.harness-event.v1", task_id: request.task_id, sequence: 3,
    event_type: "TASK_CANCELLED", from_state: "QUEUED", to_state: "CANCELLED", occurred_at_utc: STAMP,
    previous_event_digest: before.chain_tip, authority_effect: "None",
    payload_digest: prefixed("omega.oeos.lifecycle-evidence.v1", { code: "TASK_CANCELLED", evidence: {
      cooperative: false, expected_version: 2, expected_envelope_digest: request.envelope_digest, request_digest: requestDigest } }) };
  event.event_digest = prefixed(event.schema, event);
  const after = { ...before, state: "CANCELLED", version: 3, chain_tip: event.event_digest,
    cancellation_event_json: canonical(event) };
  const incident = { request, mandate, before, status: result === "UNCONFIRMED" ? "UNKNOWN" : "OBSERVED_APPLIED",
    revision: 2, after: result === "UNCONFIRMED" ? before : after,
    residual_code: result === "UNCONFIRMED" ? "QUEUED_HALT_EFFECT_UNCONFIRMED" : "QUEUED_HALT_OBSERVED_APPLIED",
    created_at: STAMP, updated_at: STAMP, authority_effect: "None" };
  return { incident, readback: structuredClone(result === "UNCONFIRMED" ? before : after), requestDigest };
}

function body(record, changes = {}) {
  const action = record.action_proposals.entries[0];
  return { request_id: "capture-once", expected_storage_revision: record.storage_revision,
    context_digest: record.context_digest, action_id: action.action_id, attempt_id: "attempt-1",
    proposal_command_digest: action.command_digest, owner_response_digest: action.owner_response.response_digest,
    downstream_request_id: "halt-request-1", downstream_request_digest: evidence(record).requestDigest,
    expected_incident_revision: 2, ...changes };
}

function success(record, command = body(record), result = "OBSERVED_QUEUED_CANCELLATION") {
  const retained = structuredClone(record), snapshots = evidence(record, command.attempt_id, result);
  snapshots.incident.revision = command.expected_incident_revision;
  const entry = { sequence: record.action_attempts.entries.length + 1, request_id: command.request_id,
    expected_storage_revision: command.expected_storage_revision,
    command: Object.fromEntries(COMMAND_FIELDS.map(key => [key, command[key]])),
    command_digest: hash({ schema: "oegov-action-attempt-command-v1", session_id: record.session_id, ...command }),
    incident: snapshots.incident, readback: snapshots.readback, result };
  entry.record_digest = hash({ schema: "oegov-action-attempt-record-v1", session_id: record.session_id,
    context_digest: record.context_digest, ...entry });
  retained.storage_revision++;
  retained.action_attempts.entries.push(entry);
  retained.action_proposals.entries[0].execution = result;
  return retained;
}

function fill(ui, command, token = "fresh-operator-token") {
  ui.get(PREFIX + "token").value = token;
  for (const [id, key] of [["action-id", "action_id"], ["request-id", "request_id"], ["attempt-id", "attempt_id"],
    ["downstream-request-id", "downstream_request_id"], ["downstream-request-digest", "downstream_request_digest"],
    ["incident-revision", "expected_incident_revision"]]) ui.get(PREFIX + id).value = String(command[key]);
}

function deferred() {
  let resolve;
  const promise = new Promise(yes => { resolve = yes; });
  return { promise, resolve };
}

function safeTransport(options, token) {
  assert.equal(options.method, "POST");
  assert.equal(options.headers.Authorization, `Bearer ${token}`);
  assert.equal(options.headers["Content-Type"], "application/json");
  assert.equal(options.mode, "same-origin");
  assert.equal(options.credentials, "omit");
  assert.equal(options.cache, "no-store");
  assert.equal(options.redirect, "error");
}

for (const result of ["OBSERVED_QUEUED_CANCELLATION", "UNCONFIRMED"]) {
  test(`public form captures ${result} with only the ten pinned readback fields`, async () => {
    const record = meeting(), command = body(record), retained = success(record, command, result), wait = deferred();
    let posts = 0;
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      posts++;
      assert.equal(url, "/api/councils/meetings/action-attempts?session_id=resolved%2F..%2Fsession");
      safeTransport(options, "fresh-operator-token");
      assert.deepEqual(JSON.parse(options.body), command);
      assert.equal(Object.keys(JSON.parse(options.body)).length, 10);
      assert.equal(ui.get(PREFIX + "token").value, "");
      assert.equal(ui.get(PREFIX + "submit").disabled, true);
      return wait.promise;
    });
    await ui.open();
    assert.ok(ui.get(PREFIX + "target").textContent.includes(record.session_id));
    fill(ui, command);
    const pending = ui.capture();
    await ui.capture();
    assert.equal(posts, 1);
    wait.resolve(response(200, retained));
    await pending;
    assert.equal(ui.get("decision-record").textContent, decisionText(retained));
    assert.match(ui.get("decision-record").textContent, /does not establish fulfillment/i);
    assert.ok(ui.get("decision-record").textContent.includes("<script>literalProposal()</script>"));
    assert.match(ui.get("decision-record").textContent, /Review: NOT_RECORDED/);
  });
}

test("only a known accepted source and bounded readback history enable capture", async () => {
  const attacks = [
    ...["CONVENED", "DELIBERATING", "REJECTED", "VETOED", "CLOSED_NO_QUORUM"].map(status => record => { record.status = status; }),
    record => { record.outcome = "REJECTED"; }, record => { record.authority_effect = "Granted"; },
    record => { record.context_digest = "A".repeat(64); }, record => { record.decree = null; },
    record => { record.decree.receipt_digest = "short"; }, record => { record.decree.text = "foreign motion"; },
    record => { record.context.motion_digest = null; },
    ...[0, -1, true, "6", 1.5, Number.MAX_SAFE_INTEGER + 1].map(revision => record => { record.storage_revision = revision; }),
    record => { record.action_proposals = null; }, record => { record.action_proposals.entries = []; },
    record => { record.action_proposals.entries = [null]; }, record => { record.action_proposals.entries = [[]]; },
    record => { record.action_proposals.provenance = "TRUSTED_OWNER"; },
    record => { record.action_proposals.owner_identity_verification = "VERIFIED"; },
    record => { record.action_proposals.entries[0].status = "EXECUTED"; },
    record => { record.action_proposals.entries[0].acceptance = "DECLINED"; },
    record => { delete record.action_proposals.entries[0].owner_response; },
    record => { record.action_proposals.entries[0].command_digest = "short"; },
    record => { record.action_proposals.entries[0].source_receipt_digest = "e".repeat(64); },
    record => { record.action_proposals.entries[0].owner_response.response.response = "DECLINE"; },
    record => { record.action_proposals.entries[0].owner_response.response.session_id = "foreign"; },
    record => { record.action_proposals.entries[0].owner_response.verification = "UNVERIFIED"; },
    record => { record.action_proposals.entries[0].owner_response.response_digest = "short"; },
    record => { delete record.action_attempts; }, record => { record.action_attempts = null; },
    record => { record.action_attempts.entries = {}; }, record => { record.action_attempts.entries = [null]; },
    record => { record.action_attempts.provenance = "CALLER_REPORT"; },
    record => { record.action_attempts.authority_effect = "Execute"; },
  ];
  for (const attack of attacks) {
    const record = meeting(); attack(record);
    let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
    assert.equal(ui.get(PREFIX + "form").hidden, true);
    await ui.open();
    fill(ui, body(meeting()));
    await ui.capture();
    assert.equal(posts, 0, attack.toString());
    assert.equal(ui.get(PREFIX + "submit").disabled, true, attack.toString());
  }
});

test("intake refuses noncanonical revisions whitespace identifiers and downstream digest variants", async () => {
  const record = meeting(), command = body(record);
  const changes = [
    ...["", "0", "-1", "+1", "01", "1.0", "1e0", "1\n", " 1", "1 ", "1.5", "true", "NaN",
      "Infinity", "9007199254740992", "9007199254740991.1"].map(expected_incident_revision => ({ expected_incident_revision })),
    ...["", " bad", "bad ", "bad\n", "bad?query", "λ", "a".repeat(257)].map(request_id => ({ request_id })),
    ...["bad\n", "bad?query", "a".repeat(257)].map(attempt_id => ({ attempt_id })),
    ...["bad\n", "bad ", "bad/task", "_bad", "a".repeat(129)].map(downstream_request_id => ({ downstream_request_id })),
    ...["a".repeat(64), "sha256:" + "A".repeat(64), "sha256:" + "a".repeat(63), command.downstream_request_digest + "\n",
      command.downstream_request_digest + " ", " " + command.downstream_request_digest].map(downstream_request_digest => ({ downstream_request_digest })),
    { action_id: "not-a-loaded-action" },
  ];
  let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
  await ui.open();
  for (const change of changes) {
    fill(ui, { ...command, ...change });
    await ui.capture();
    assert.equal(ui.get(PREFIX + "token").value, "");
    assert.equal(posts, 0, JSON.stringify(change));
  }
});

for (const failure of ["network", "403", "503", "invalid-json", "mismatched-command"]) {
  test(`uncertain ${failure} result pins the exact serialized readback request for a fresh-token retry`, async () => {
    const record = meeting(), command = body(record), calls = [];
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      calls.push({ url, options });
      if (calls.length === 1) {
        if (failure === "network") throw new Error("private-downstream-secret");
        if (failure === "403" || failure === "503") return response(Number(failure), { detail: "private-downstream-secret" });
        if (failure === "invalid-json") return { ok: true, status: 200, json: async () => { throw new Error("private-downstream-secret"); } };
        return response(200, success(record, { ...command, attempt_id: "foreign" }));
      }
      safeTransport(options, "replacement-token");
      return response(200, success(record, command));
    });
    await ui.open(); fill(ui, command); await ui.capture();
    assert.equal(calls.length, 1);
    assert.equal(ui.get(PREFIX + "token").value, "");
    assert.doesNotMatch(ui.get(PREFIX + "message").textContent, /private-downstream-secret/);
    for (const id of INPUT_IDS) assert.ok(ui.get(PREFIX + id).readOnly || ui.get(PREFIX + id).disabled, id);
    fill(ui, { ...command, action_id: "other", request_id: "other", expected_incident_revision: "not-an-integer",
      downstream_request_digest: "changed-by-script" }, "replacement-token");
    ui.get("decision-session").value = "unloaded/other";
    await ui.capture();
    assert.equal(calls.length, 2);
    assert.equal(calls[1].url, calls[0].url);
    assert.equal(calls[1].options.body, calls[0].options.body);
    assert.equal(ui.get("decision-record").textContent, decisionText(success(record, command)));
  });
}

test("a retained request reuses its original revision and cannot change any command field", async () => {
  const original = meeting(), command = body(original), retained = success(original, command);
  retained.storage_revision += 3;
  let posts = 0;
  const ui = view(async (_, options) => {
    if (options.method) { posts++; assert.deepEqual(JSON.parse(options.body), command); }
    return response(200, retained);
  });
  await ui.open();
  for (const changes of [{ attempt_id: "changed" }, { downstream_request_id: "changed" },
    { downstream_request_digest: "sha256:" + "a".repeat(64) }, { expected_incident_revision: 3 }]) {
    fill(ui, { ...command, ...changes }); await ui.capture();
    assert.equal(posts, 0);
  }
  fill(ui, command); await ui.capture();
  assert.equal(posts, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(retained));
});

test("existing attempt identity stays fixed while a fresh capture may advance incident revision", async () => {
  const original = meeting(), first = body(original), retained = success(original, first);
  const command = body(retained, { request_id: "capture-again", expected_incident_revision: 3 });
  const result = success(retained, command);
  let posts = 0;
  const ui = view(async (_, options) => {
    if (!options.method) return response(200, retained);
    posts++; assert.deepEqual(JSON.parse(options.body), command); return response(200, result);
  });
  await ui.open();
  for (const changes of [{ downstream_request_id: "foreign" }, { downstream_request_digest: "sha256:" + "a".repeat(64) }]) {
    fill(ui, { ...command, ...changes }); await ui.capture(); assert.equal(posts, 0);
  }
  fill(ui, command); await ui.capture();
  assert.equal(posts, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(result));
});

test("capacity blocks fresh observations while an exact historical request can still replay", async () => {
  const original = meeting(), first = body(original);
  let retained = original;
  for (let index = 0; index < 128; index++) retained = success(retained,
    body(retained, { request_id: index ? `capture-${index}` : first.request_id }));
  let posts = 0;
  const ui = view(async (_, options) => {
    if (options.method) { posts++; assert.deepEqual(JSON.parse(options.body), first); }
    return response(200, retained);
  });
  await ui.open();
  fill(ui, body(retained, { request_id: "new-at-capacity" })); await ui.capture();
  assert.equal(posts, 0);
  fill(ui, first); await ui.capture();
  assert.equal(posts, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(retained));
});

test("acknowledgment requires the exact source command owner and complete bounded readback shape", async () => {
  const record = meeting(), command = body(record);
  const attacks = [
    retained => { retained.session_id = "foreign"; }, retained => { retained.context_digest = "e".repeat(64); },
    retained => { retained.motion_text = "foreign"; }, retained => { retained.context.motion_digest = "e".repeat(64); },
    retained => { retained.decree.receipt_digest = "e".repeat(64); }, retained => { retained.status = "VETOED"; },
    retained => { retained.outcome = "REJECTED"; }, retained => { retained.authority_effect = "Granted"; },
    retained => { retained.storage_revision = record.storage_revision; },
    retained => { retained.storage_revision = Number.MAX_SAFE_INTEGER + 1; },
    retained => { retained.action_proposals.provenance = "CALLER_REPORT"; },
    retained => { retained.action_proposals.entries[0].acceptance = "DECLINED"; },
    retained => { retained.action_proposals.entries[0].execution = "UNCONFIRMED"; },
    retained => { retained.action_proposals.entries[0].owner_response.response_digest = "e".repeat(64); },
    retained => { retained.action_proposals.entries[0].owner_response.response.signature = "0".repeat(64); },
    retained => { retained.action_attempts.provenance = "CALLER_REPORT"; },
    retained => { retained.action_attempts.authority_effect = "Granted"; },
    retained => { retained.action_attempts.entries = []; },
    retained => { retained.action_attempts.entries.push(structuredClone(retained.action_attempts.entries[0])); },
    ...["sequence", "expected_storage_revision"].map(key => retained => { retained.action_attempts.entries[0][key] = true; }),
    ...["record_digest", "command_digest"].map(key => retained => { retained.action_attempts.entries[0][key] = "bad"; }),
    retained => { retained.action_attempts.entries[0].request_id = "foreign"; },
    retained => { retained.action_attempts.entries[0].result = "COMPLETED"; },
    ...COMMAND_FIELDS.map(key => retained => {
      retained.action_attempts.entries[0].command[key] = key === "expected_incident_revision" ? 3 : "foreign";
    }),
    retained => { retained.action_attempts.entries[0].command.extra = "unrecognized"; },
    retained => { retained.action_attempts.entries[0].incident = null; },
    retained => { retained.action_attempts.entries[0].incident.status = "COMPLETED"; },
    retained => { retained.action_attempts.entries[0].incident.authority_effect = "Granted"; },
    retained => { retained.action_attempts.entries[0].incident.request.principal_id = "foreign"; },
    retained => { retained.action_attempts.entries[0].incident.request.schema = "foreign"; },
    retained => { retained.action_attempts.entries[0].incident.request.action = "EXECUTE_ANYTHING"; },
    retained => { retained.action_attempts.entries[0].incident.mandate.policy_digest = "sha256:" + "e".repeat(64); },
    retained => { retained.action_attempts.entries[0].incident.before = null; },
    retained => { retained.action_attempts.entries[0].incident.after = null; },
    retained => { retained.action_attempts.entries[0].readback = null; },
    retained => { retained.action_attempts.entries[0].readback.state = "QUEUED"; },
    retained => { retained.action_attempts.entries[0].readback.task_id = "foreign"; },
    retained => { retained.action_attempts.entries[0].readback.repository = "foreign/repository"; },
    retained => { retained.action_attempts.entries[0].readback.prefix_tip = "sha256:" + "e".repeat(64); },
    retained => { retained.action_attempts.entries[0].readback.observed_at = "not-a-time"; },
    retained => { retained.action_attempts.entries[0].readback.cancellation_event_json = null; },
  ];
  for (const attack of attacks) {
    const forged = success(record, command); attack(forged);
    const ui = view(async (_, options) => response(200, options.method ? forged : record));
    await ui.open(); fill(ui, command); await ui.capture();
    assert.ok(ui.get("decision-record").textContent === decisionText(record), attack.toString());
    assert.equal(ui.get(PREFIX + "request-id").readOnly, true);
  }
});

test("historical success cannot regress below the loaded storage revision", async () => {
  const original = meeting(), command = body(original), captured = success(original, command);
  const loaded = structuredClone(captured); loaded.storage_revision += 4;
  const ui = view(async (_, options) => response(200, options.method ? captured : loaded));
  await ui.open(); fill(ui, command); await ui.capture();
  assert.equal(ui.get("decision-record").textContent, decisionText(loaded));
  assert.equal(ui.get(PREFIX + "request-id").readOnly, true);
});

test("the last safely representable successor is acknowledged without enabling another fresh capture", async () => {
  const record = meeting(); record.storage_revision = Number.MAX_SAFE_INTEGER - 1;
  const command = body(record), retained = success(record, command);
  let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, options.method ? retained : record); });
  await ui.open(); fill(ui, command); await ui.capture();
  assert.equal(posts, 1);
  assert.ok(ui.get("decision-record").textContent === decisionText(retained), "A safe committed successor must be acknowledged");
  fill(ui, body(retained, { request_id: "fresh-at-limit" })); await ui.capture();
  assert.equal(posts, 1);
});

test("maximum safe revision permits only exact retained requests after reload", async () => {
  const original = meeting(); original.storage_revision = Number.MAX_SAFE_INTEGER - 1;
  const command = body(original), retained = success(original, command);
  let posts = 0;
  const ui = view(async (_, options) => {
    if (options.method) { posts++; assert.deepEqual(JSON.parse(options.body), command); }
    return response(200, retained);
  });
  await ui.open();
  fill(ui, body(retained, { request_id: "fresh-at-limit" })); await ui.capture();
  assert.equal(posts, 0);
  fill(ui, command); await ui.capture();
  assert.equal(posts, 1);
  assert.ok(ui.get("decision-record").textContent === decisionText(retained));
});

test("a closed action refuses fresh captures while preserving exact retained replay", async () => {
  const original = meeting(), command = body(original), retained = success(original, command);
  Object.assign(retained.action_proposals.entries[0], { review: "CLOSED", review_record_digest: "9".repeat(64) });
  retained.storage_revision++;
  let posts = 0;
  const ui = view(async (_, options) => {
    if (options.method) { posts++; assert.deepEqual(JSON.parse(options.body), command); }
    return response(200, retained);
  });
  await ui.open();
  fill(ui, body(retained, { request_id: "fresh-after-close" })); await ui.capture();
  assert.equal(posts, 0);
  fill(ui, command); await ui.capture();
  assert.equal(posts, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(retained));
});

for (const kind of ["capture", "owner"]) {
  test(`historical ${kind} replay accepts a later council review without changing its source`, async () => {
    const original = meeting(), command = body(original), selected = success(original, command);
    Object.assign(selected.action_proposals.entries[0], { review: "DEFERRED", review_record_digest: "8".repeat(64) });
    selected.storage_revision++;
    const retained = structuredClone(selected); retained.storage_revision++;
    Object.assign(retained.action_proposals.entries[0], { review: "CLOSED", review_record_digest: "9".repeat(64) });
    const ui = view(async (_, options) => response(200, options.method ? retained : selected));
    await ui.open();
    if (kind === "capture") { fill(ui, command); await ui.capture(); }
    else {
      ui.get("owner-response-token").value = "fresh";
      ui.get("owner-response-command").value = JSON.stringify(selected.action_proposals.entries[0].owner_response.response);
      await ui.get("owner-response-form").handlers.submit({ preventDefault() {} });
    }
    assert.equal(ui.get("decision-record").textContent, decisionText(retained));
  });
}

for (const location of ["readback", "incident-after"]) {
  test(`${location} cannot claim cancellation without an advanced matching cancellation event`, async () => {
    const record = meeting(), command = body(record);
    const attacks = [
      observation => { observation.version = 2; observation.chain_tip = observation.prefix_tip; observation.cancellation_event_json = null; },
      observation => { observation.cancellation_event_json = "{}"; },
      ...[{ event_type: "TASK_STARTED" }, { from_state: "RUNNING" }, { to_state: "RUNNING" },
        { task_id: "another-task" }, { sequence: 9 }, { previous_event_digest: "sha256:" + "e".repeat(64) }].map(changes => observation => {
        observation.cancellation_event_json = canonical({ ...JSON.parse(observation.cancellation_event_json), ...changes });
      }),
    ];
    for (const attack of attacks) {
      const forged = success(record, command), entry = forged.action_attempts.entries[0];
      attack(location === "readback" ? entry.readback : entry.incident.after);
      const ui = view(async (_, options) => response(200, options.method ? forged : record));
      await ui.open(); fill(ui, command); await ui.capture();
      assert.ok(ui.get("decision-record").textContent === decisionText(record), attack.toString());
      assert.equal(ui.get(PREFIX + "request-id").readOnly, true);
    }
  });
}

for (const delay of ["transport", "json"]) {
  test(`a newer meeting load suppresses stale ${delay} completion and clears the former target`, async () => {
    const original = meeting(), command = body(original), newer = meeting();
    newer.session_id = "newer/source";
    newer.action_proposals.entries[0].owner_response.response.session_id = newer.session_id;
    const waiting = deferred(), started = deferred();
    let reads = 0, jsonCalls = 0;
    const ui = view(async (_, options) => {
      if (!options.method) return response(200, reads++ ? newer : original);
      if (delay === "transport") { started.resolve(); return waiting.promise; }
      return { ok: true, status: 200, json() { jsonCalls++; started.resolve(); return waiting.promise; } };
    });
    await ui.open(); fill(ui, command);
    const pending = ui.capture(); await started.promise;
    ui.get("decision-session").value = newer.session_id;
    ui.get("decision-token").value = "newer-read-token";
    await ui.open();
    const target = ui.get(PREFIX + "target").textContent;
    assert.ok(target.includes(newer.session_id));
    assert.equal(ui.get(PREFIX + "request-id").value, "");
    waiting.resolve(delay === "json" ? success(original, command) : {
      ok: true, status: 200, json: async () => { jsonCalls++; return success(original, command); } });
    await pending;
    assert.equal(ui.get("decision-record").textContent, decisionText(newer));
    assert.equal(ui.get(PREFIX + "target").textContent, target);
    assert.equal(jsonCalls, delay === "json" ? 1 : 0);
  });
}

test("a failed newer read drops the old binding and cannot send its former command", async () => {
  let reads = 0, posts = 0;
  const ui = view(async (_, options) => {
    if (options.method) { posts++; return response(503, {}); }
    return response(reads++ ? 404 : 200, meeting());
  });
  await ui.open(); fill(ui, body(meeting())); await ui.open();
  assert.equal(ui.get(PREFIX + "form").hidden, true);
  assert.equal(ui.get(PREFIX + "target").textContent, "");
  assert.equal(ui.get(PREFIX + "request-id").value, "");
  await ui.capture();
  assert.equal(posts, 0);
});

test("capture never accesses browser credential storage", async () => {
  const saved = new Map();
  for (const name of ["localStorage", "sessionStorage"]) {
    saved.set(name, Object.getOwnPropertyDescriptor(globalThis, name));
    Object.defineProperty(globalThis, name, { configurable: true, get() { assert.fail(`Unexpected ${name} access`); } });
  }
  try {
    const record = meeting(), command = body(record);
    const ui = view(async (_, options) => response(200, options.method ? success(record, command) : record));
    await ui.open(); fill(ui, command); await ui.capture();
    assert.equal(ui.get("decision-record").textContent, decisionText(success(record, command)));
    assert.equal(ui.get(PREFIX + "token").value, "");
  } finally {
    for (const [name, descriptor] of saved) {
      if (descriptor) Object.defineProperty(globalThis, name, descriptor);
      else delete globalThis[name];
    }
  }
});

test("HTML provides readback controls with a fresh password field and effective hidden styling", () => {
  const html = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/decisions.html"), "utf8");
  const css = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/style.css"), "utf8");
  const form = html.match(/<form\b[^>]*id="action-attempt-form"[^>]*>[\s\S]*?<\/form>/)?.[0];
  assert.ok(form);
  assert.match(form.split(">")[0], /\bhidden\b/);
  for (const id of ["token", "submit", "target", "message", ...INPUT_IDS]) assert.ok(form.includes(`id="${PREFIX}${id}"`), id);
  assert.match(form, /<select\b[^>]*id="action-attempt-action-id"/);
  assert.match(form, /<input\b[^>]*id="action-attempt-token"[^>]*type="password"|<input\b[^>]*type="password"[^>]*id="action-attempt-token"/);
  assert.match(form, /readback/i);
  assert.match(form, /does not[^<]*(?:dispatch|execute)|no[^<]*(?:dispatch|execute)/i);
  assert.doesNotMatch(form, /id="[^"]*(?:signing-key|owner-key|secret-key)"|\son[a-z]+\s*=/i);
  assert.match(css, /#action-attempt-form\[hidden\]/);
});
