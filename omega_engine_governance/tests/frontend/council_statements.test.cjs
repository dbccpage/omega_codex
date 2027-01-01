"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { bindDecisionView, decisionText } = require("../../frontend/web_ui/council_decisions.js");

function meeting() {
  const statement = { schema: "oegov-council-statement-v1", session_id: "stated-session", context_digest: "a".repeat(64),
    principal_id: "configured-principal", seat_id: "observer", grant_id: "statement-grant",
    expected_storage_revision: 1, request_id: "opposition-1", kind: "OPPOSITION",
    text: "<script>literalDissent()</script> λ\r\nPreserve this objection.", evidence_digest: "b".repeat(64),
    reply_to_request_id: null, signature: "c".repeat(64) };
  return { session_id: statement.session_id, topic: "An active meeting", status: "CONVENED", outcome: "NO_QUORUM",
    storage_revision: 3, context_digest: statement.context_digest, motion_text: "A frozen motion", authority_effect: "None",
    context: { council_id: "Council", motion_id: "motion", motion_revision: 1, motion_digest: "d".repeat(64), seats: [] },
    ballots: [], decree: null, statements: { provenance: "CONFIGURED_CREDENTIAL_AT_ADMISSION",
      legal_identity_verification: "UNVERIFIED", current_grant_validity: "NOT_RECHECKED", authority_effect: "None",
      entries: [{ sequence: 1, statement, statement_digest: "e".repeat(64) },
        { sequence: 2, statement: { ...statement, request_id: "reply-1", expected_storage_revision: 2, kind: "REPLY",
          text: "A reply with a distinct position.", evidence_digest: null, reply_to_request_id: statement.request_id },
          statement_digest: "f".repeat(64) }] } };
}

test("renders exact attributed dissent and reply provenance without promoting them to votes", () => {
  const source = meeting(), text = decisionText(source);
  for (const value of [source.statements.entries[0].statement.text, "configured-principal", "observer", "statement-grant",
    "opposition-1", "reply-1", "Reply to: opposition-1", "a".repeat(64), "b".repeat(64), "e".repeat(64), "f".repeat(64)])
    assert.ok(text.includes(value), value);
  assert.match(text, /authenticated at admission/i);
  assert.match(text, /outside the decision receipt/i);
  assert.match(text, /does not cast a vote|do not cast votes/i);
  assert.match(text, /UNVERIFIED/);
  assert.match(text, /not verified/i);
  assert.match(text, /NO_QUORUM/);
  assert.ok(text.indexOf("1. OPPOSITION") < text.indexOf("2. REPLY"));
});

test("missing statement history stays unknown and an empty admitted ledger stays empty", () => {
  const source = meeting(); delete source.statements;
  assert.match(decisionText(source), /Council statements: unknown/);
  assert.doesNotMatch(decisionText(source), /No authenticated statements recorded/);
  source.statements = { ...meeting().statements, entries: [] };
  assert.match(decisionText(source), /No authenticated statements recorded/);
});

test("unsafe browser revisions do not present rounded JSON as an exact signed statement", () => {
  const source = meeting();
  source.statements.entries[0].statement.expected_storage_revision = Number.MAX_SAFE_INTEGER + 1;
  const text = decisionText(source);
  assert.match(text, /source revision: unavailable outside the exact browser integer range/);
  assert.match(text, /Signed statement JSON unavailable at this browser revision/);
  assert.ok(text.includes(source.statements.entries[0].statement.text));
  assert.doesNotMatch(text, /"expected_storage_revision": 9007199254740992/);
});

test("actual decision view inserts signed statement text through a literal text sink", async () => {
  const nodes = new Map(), source = meeting();
  const element = () => ({ value: "", textContent: "", handlers: {}, addEventListener(name, handler) { this.handlers[name] = handler; },
    replaceChildren() {}, set innerHTML(_) { assert.fail("Statement text cannot enter an HTML sink"); } });
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) nodes.set(id, element());
    return nodes.get(id);
  } };
  let reads = 0;
  bindDecisionView(doc, async (_, options) => {
    assert.equal(options.method, undefined); reads++;
    return { ok: true, status: 200, json: async () => source };
  });
  doc.getElementById("decision-session").value = source.session_id;
  doc.getElementById("decision-token").value = "read-token";
  await doc.getElementById("decision-form").handlers.submit({ preventDefault() {} });
  assert.equal(reads, 1);
  assert.ok(doc.getElementById("decision-record").textContent.includes(source.statements.entries[0].statement.text));
  assert.equal(doc.getElementById("decision-token").value, "");
});
