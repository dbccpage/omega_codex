"use strict";
const test = require("node:test");
const assert = require("node:assert/strict");
const { decisionText } = require("../../frontend/web_ui/council_decisions.js");

function reviewed(disposition) {
  return { session_id: "source", topic: "Retained work", status: "RESOLVED", outcome: "SUPPORTED_PROPOSAL",
    authority_effect: "None", storage_revision: 8, context_digest: "a".repeat(64), motion_text: "Original motion",
    context: { council_id: "LogosTechne", motion_id: "motion", motion_revision: 1, motion_digest: "b".repeat(64), seats: [] },
    ballots: [], decree: { text: "Original motion", receipt_digest: "c".repeat(64) },
    action_proposals: { provenance: "OPERATOR_RECORDED", owner_identity_verification: "UNVERIFIED", entries: [] },
    action_attempts: { provenance: "CONFIGURED_DOWNSTREAM_READBACK", authority_effect: "None", entries: [] },
    action_reviews: { provenance: "RETAINED_COUNCIL_DECISION", authority_effect: "None", entries: [{
      sequence: 1, request_id: "record-review", expected_storage_revision: 7,
      command: { action_id: "action", disposition, reason: "<script>literal review reason</script>",
        attempt_record_digest: "d".repeat(64), previous_review_digest: null },
      review_snapshot: { session_id: "review-session", storage_revision: 3,
        receipt_digest: "e".repeat(64), motion_text: "Exact structured review motion",
        decision: { context: {}, ballots: [{ seat_id: "minority", choice: "NAY" }] } },
      command_digest: "f".repeat(64), record_digest: "0".repeat(64),
    }] } };
}

for (const disposition of ["CLOSE", "DEFER"]) {
  test(`renders retained ${disposition} council review separately from execution`, () => {
    const text = decisionText(reviewed(disposition));
    assert.ok(text.includes("RETAINED_COUNCIL_DECISION"));
    assert.ok(text.includes(`Disposition: ${disposition}`));
    assert.ok(text.includes("review-session"));
    assert.ok(text.includes("e".repeat(64)));
    assert.ok(text.includes("<script>literal review reason</script>"));
    assert.ok(text.includes('"choice": "NAY"'));
    assert.doesNotMatch(text, /Review: NOT_RECORDED/);
    assert.match(text, /does not establish fulfillment/);
    assert.match(text, /not reauthenticated/i);
  });
}

test("absent review data remains unknown and an empty retained history remains not recorded", () => {
  const record = reviewed("CLOSE");
  delete record.action_reviews;
  assert.match(decisionText(record), /Council review history: unknown/);
  assert.doesNotMatch(decisionText(record), /Review: NOT_RECORDED/);
  record.action_reviews = { provenance: "RETAINED_COUNCIL_DECISION", authority_effect: "None", entries: [] };
  assert.match(decisionText(record), /No council reviews recorded/);
  assert.match(decisionText(record), /Review: NOT_RECORDED/);
});
