"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const { decisionText } = require("../../frontend/web_ui/council_decisions.js");

function record(actionProposals) {
  return {
    session_id: "meeting-1", topic: "Follow-up", status: "RESOLVED", outcome: "SUPPORTED_PROPOSAL",
    authority_effect: "None", context_digest: "context", ballots: [], motion_text: "Bounded work.",
    context: { council_id: "LogosTechne", motion_id: "motion-1", motion_revision: 1,
      motion_digest: "motion-digest", seats: [] },
    decree: { text: "Bounded work.", receipt_digest: "source-receipt" },
    action_proposals: actionProposals,
  };
}

test("proposed follow-ups retain literal owner, conditions and source without claiming execution", () => {
  const output = decisionText(record({ provenance: "OPERATOR_RECORDED", owner_identity_verification: "UNVERIFIED",
    entries: [{ sequence: 1, action_id: "follow-up-1", proposed_owner_label: "<img src=x onerror=bad()> Ω",
      description: " Review\nraw dissent ", due_condition: "After evidence arrives", execution_scope: "Read the linked note only",
      source_receipt_digest: "source-receipt", command_digest: "proposal-digest", status: "PROPOSED",
      acceptance: "NOT_RECORDED", execution: "NOT_REQUESTED", authority_effect: "None" }] }));
  for (const literal of ["Proposed follow-up actions", "OPERATOR_RECORDED", "UNVERIFIED", "follow-up-1",
    "<img src=x onerror=bad()> Ω", " Review\nraw dissent ", "After evidence arrives", "Read the linked note only",
    "source-receipt", "proposal-digest", "PROPOSED", "NOT_RECORDED", "NOT_REQUESTED"])
    assert.ok(output.includes(literal), literal);
  assert.ok(output.includes("Proposing work does not record owner consent or request execution."));
});

test("missing proposal data remains unknown rather than an empty ledger", () => {
  assert.ok(decisionText(record(undefined)).includes("Action proposal history: unknown in this response."));
});

test("an empty proposal ledger says no proposals are recorded", () => {
  assert.ok(decisionText(record({ provenance: "OPERATOR_RECORDED", owner_identity_verification: "UNVERIFIED",
    entries: [] })).includes("No follow-up actions proposed."));
});
