"use strict";
const test = require("node:test");
const assert = require("node:assert/strict");
const { bindDecisionView, decisionText } = require("../../frontend/web_ui/council_decisions.js");

function fixture(result = "OBSERVED_QUEUED_CANCELLATION") {
  const signed = { schema: "oegov-action-owner-response-v1", session_id: "meeting", context_digest: "a".repeat(64),
    action_id: "action", proposal_command_digest: "b".repeat(64), principal_id: "owner", grant_id: "grant",
    expected_storage_revision: 4, request_id: "accept", response: "ACCEPT", signature: "c".repeat(64) };
  const proposal = { sequence: 1, request_id: "propose", expected_storage_revision: 3, source_receipt_digest: "d".repeat(64),
    action_id: "action", proposed_owner_label: "label", description: "Inspect cancellation", due_condition: "After review",
    execution_scope: "Observe only", command_digest: "b".repeat(64), status: "PROPOSED", acceptance: "ACCEPTED",
    execution: result, authority_effect: "None", owner_response: { sequence: 1, response: signed, response_digest: "e".repeat(64),
      verification: "CONFIGURED_CREDENTIAL_AT_ADMISSION", legal_identity_verification: "UNVERIFIED",
      current_grant_validity: "NOT_RECHECKED", authority_effect: "None" } };
  const attempt = { sequence: 1, request_id: "observe", expected_storage_revision: 5,
    command: { action_id: "action", attempt_id: "attempt", proposal_command_digest: "b".repeat(64),
      owner_response_digest: "e".repeat(64), downstream_request_id: "halt", downstream_request_digest: "sha256:" + "f".repeat(64),
      expected_incident_revision: 2 }, command_digest: "1".repeat(64), record_digest: "2".repeat(64), result,
    incident: { request: { request_id: "halt", incident_id: "incident", principal_id: "owner", task_id: "task",
      evidence_digest: "sha256:" + "3".repeat(64) }, status: "UNKNOWN", revision: 2,
      residual_code: "QUEUED_HALT_EFFECT_UNCONFIRMED", authority_effect: "None" },
    readback: { task_id: "task", state: result === "UNCONFIRMED" ? "QUEUED" : "CANCELLED", version: 3,
      observed_at: "2026-10-11T12:00:00.000000Z", cancellation_event_json: '<script>literal evidence</script>' } };
  const view = { session_id: "meeting", context_digest: "a".repeat(64), topic: "Follow-up", motion_text: "Exact motion",
    context: { council_id: "LogosTechne", motion_id: "motion", motion_revision: 1, motion_digest: "4".repeat(64), seats: [] },
    ballots: [], status: "RESOLVED", outcome: "SUPPORTED_PROPOSAL", authority_effect: "None", storage_revision: 6,
    decree: { text: "Exact motion", receipt_digest: "d".repeat(64) },
    action_proposals: { provenance: "OPERATOR_RECORDED", owner_identity_verification: "UNVERIFIED", entries: [proposal] },
    action_attempts: { provenance: "CONFIGURED_DOWNSTREAM_READBACK", authority_effect: "None", entries: [attempt] },
    action_reviews: { provenance: "RETAINED_COUNCIL_DECISION", authority_effect: "None", entries: [] } };
  return { view, signed };
}

function ui(fetcher) {
  const nodes = new Map();
  const make = () => ({ value: "", textContent: "", handlers: {}, disabled: false,
    addEventListener(name, fn) { this.handlers[name] = fn; }, replaceChildren() {},
    set innerHTML(_) { assert.fail("Evidence must remain literal text"); } });
  const doc = { createElement: make, getElementById(id) { if (!nodes.has(id)) nodes.set(id, make()); return nodes.get(id); } };
  bindDecisionView(doc, fetcher);
  return { get: id => doc.getElementById(id),
    submit: id => doc.getElementById(id).handlers.submit({ preventDefault() {} }) };
}

for (const result of ["OBSERVED_QUEUED_CANCELLATION", "UNCONFIRMED"]) {
  test(`attempt view separates ${result} from retained incident status and action fulfillment`, () => {
    const text = decisionText(fixture(result).view);
    assert.match(text, /Retained downstream incident: UNKNOWN/);
    assert.ok(text.includes(`Fresh readback result: ${result}`));
    assert.ok(text.includes("2026-10-11T12:00:00.000000Z"));
    assert.ok(text.includes("<script>literal evidence</script>"));
    assert.match(text, /does not establish fulfillment/i);
    assert.match(text, /Review: NOT_RECORDED/);
  });
}

test("owner replay remains available after a downstream observation is retained", async () => {
  const { view, signed } = fixture();
  let posts = 0;
  const app = ui(async (_, options) => {
    if (options.method) { posts++; assert.deepEqual(JSON.parse(options.body), signed); }
    return { ok: true, status: 200, json: async () => structuredClone(view) };
  });
  app.get("decision-session").value = "meeting";
  app.get("decision-token").value = "operator";
  await app.submit("decision-form");
  assert.equal(app.get("owner-response-form").hidden, false);
  app.get("owner-response-token").value = "fresh";
  app.get("owner-response-command").value = JSON.stringify(signed);
  await app.submit("owner-response-form");
  assert.equal(posts, 1);
  assert.match(app.get("decision-message").textContent, /Owner response retained/);
  assert.doesNotMatch(app.get("decision-message").textContent, /execution has not been requested/);
});

test("an execution label cannot enable retries without its bound readback record", async () => {
  const attacks = [view => { delete view.action_attempts; }, view => { view.action_attempts.entries = []; },
    view => { view.action_attempts.provenance = "CALLER_CLAIM"; },
    view => { view.action_attempts.entries[0].command.owner_response_digest = "0".repeat(64); },
    view => { view.action_attempts.entries[0].command.proposal_command_digest = "0".repeat(64); },
    view => { view.action_attempts.entries[0].result = "UNCONFIRMED"; },
    view => { view.action_attempts.entries[0].readback.state = "QUEUED"; }];
  for (const attack of attacks) {
    const { view } = fixture(); attack(view);
    const app = ui(async () => ({ ok: true, status: 200, json: async () => view }));
    await app.submit("decision-form");
    assert.equal(app.get("owner-response-form").hidden, true);
  }
});
