"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { bindDecisionView, decisionText } = require("../../frontend/web_ui/council_decisions.js");

const FIELDS = { request_id: "proposal-1", action_id: "work-1", proposed_owner_label: "Supplied label",
  description: "Read a note", due_condition: "After review", execution_scope: "Read only" };

function meeting() {
  return { session_id: "meeting/one", topic: "Follow-up", status: "RESOLVED", outcome: "SUPPORTED_PROPOSAL",
    storage_revision: 4, authority_effect: "None", context_digest: "a".repeat(64), motion_text: "A bounded proposal.",
    context: { council_id: "LogosTechne", motion_id: "motion-1", motion_revision: 1,
      motion_digest: "b".repeat(64), seats: [] }, ballots: [],
    decree: { text: "A bounded proposal.", receipt_digest: "c".repeat(64) },
    action_proposals: { provenance: "OPERATOR_RECORDED", owner_identity_verification: "UNVERIFIED", entries: [] } };
}

function retained(choice) {
  const source = meeting();
  const entry = { ...FIELDS, sequence: 1, expected_storage_revision: 4,
    source_receipt_digest: source.decree.receipt_digest, command_digest: "d".repeat(64),
    status: "PROPOSED", acceptance: choice === "ACCEPT" ? "ACCEPTED" : "DECLINED", execution: "NOT_REQUESTED",
    authority_effect: "None", owner_response: {
      sequence: 1, response_digest: "e".repeat(64), verification: "CONFIGURED_CREDENTIAL_AT_ADMISSION",
      legal_identity_verification: "UNVERIFIED", current_grant_validity: "NOT_RECHECKED", authority_effect: "None",
      response: { schema: "oegov-action-owner-response-v1", session_id: source.session_id,
        context_digest: source.context_digest, action_id: FIELDS.action_id, proposal_command_digest: "d".repeat(64),
        principal_id: "configured-principal", grant_id: "owner-grant", expected_storage_revision: 5,
        request_id: "owner-response-1", response: choice, signature: "f".repeat(64) },
    } };
  return { ...source, storage_revision: 6, action_proposals: { ...source.action_proposals, entries: [entry] } };
}

function view(result) {
  const nodes = new Map();
  function element() {
    return { value: "", textContent: "", disabled: false, children: [], handlers: {},
      addEventListener(name, fn) { this.handlers[name] = fn; }, replaceChildren(...items) { this.children = items; },
      set innerHTML(value) { assert.fail("Owner provenance must remain text"); } };
  }
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) nodes.set(id, element());
    return nodes.get(id);
  } };
  const get = id => doc.getElementById(id);
  bindDecisionView(doc, async (_url, options) => ({ ok: true, status: 200,
    json: async () => options.method ? result : meeting() }));
  return { get, async submit() {
    get("decision-session").value = meeting().session_id;
    get("decision-token").value = "operator-token";
    await get("decision-form").handlers.submit({ preventDefault() {} });
    for (const [id, value] of Object.entries({ "request-id": FIELDS.request_id, "action-id": FIELDS.action_id,
      owner: FIELDS.proposed_owner_label, description: FIELDS.description, due: FIELDS.due_condition,
      scope: FIELDS.execution_scope, token: "fresh-token" })) get("action-proposal-" + id).value = value;
    await get("action-proposal-form").handlers.submit({ preventDefault() {} });
  } };
}

for (const choice of ["ACCEPT", "DECLINE"]) {
  test(`proposal replay can acknowledge a later ${choice} response without changing creation identity`, async () => {
    const result = retained(choice), ui = view(result);
    await ui.submit();
    assert.equal(ui.get("decision-record").textContent, decisionText(result));
    assert.doesNotMatch(ui.get("decision-message").textContent, /acceptance is unrecorded/i);
    for (const text of ["configured-principal", "owner-grant", "CONFIGURED_CREDENTIAL_AT_ADMISSION",
      "UNVERIFIED", "NOT_RECHECKED", "e".repeat(64)]) assert.ok(decisionText(result).includes(text), text);
  });
}

test("owner provenance and response linkage cannot be replaced by an acceptance string", async () => {
  const attacks = [
    entry => { delete entry.owner_response; },
    entry => { entry.acceptance = "NOT_RECORDED"; },
    entry => { entry.owner_response.verification = "SELF_REPORTED"; },
    entry => { entry.owner_response.legal_identity_verification = "VERIFIED"; },
    entry => { entry.owner_response.current_grant_validity = "VALID_NOW"; },
    entry => { entry.owner_response.authority_effect = "EXECUTE"; },
    entry => { entry.owner_response.response_digest = "invalid"; },
    entry => { entry.owner_response.sequence = true; },
    entry => { entry.owner_response.response.session_id = "foreign"; },
    entry => { entry.owner_response.response.context_digest = "0".repeat(64); },
    entry => { entry.owner_response.response.action_id = "foreign"; },
    entry => { entry.owner_response.response.proposal_command_digest = "0".repeat(64); },
    entry => { entry.owner_response.response.response = "DECLINE"; },
    entry => { entry.owner_response.response.signature = "invalid"; },
    entry => { entry.owner_response.response.principal_id = ""; },
    entry => { entry.owner_response.response.expected_storage_revision = 4; },
    entry => { entry.owner_response.response.expected_storage_revision = 6; },
    entry => { entry.owner_response.response.expected_storage_revision = true; },
  ];
  for (const attack of attacks) {
    const result = retained("ACCEPT");
    attack(result.action_proposals.entries[0]);
    const ui = view(result);
    await ui.submit();
    assert.equal(ui.get("decision-record").textContent, decisionText(meeting()));
    assert.equal(ui.get("action-proposal-request-id").readOnly, true);
  }
});
