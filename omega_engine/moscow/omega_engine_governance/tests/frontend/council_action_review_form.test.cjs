"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { createHash, createHmac } = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const { bindDecisionView, decisionText } = require("../../frontend/web_ui/council_decisions.js");

const PREFIX = "action-review-";
const INPUT_IDS = ["action-id", "request-id", "disposition", "reason", "review-session-id",
  "review-context-digest", "review-receipt-digest", "review-revision"];
const COMMAND_FIELDS = ["action_id", "attempt_record_digest", "disposition", "reason", "previous_review_digest",
  "review_session_id", "review_context_digest", "review_receipt_digest", "expected_review_revision"];
const FOLLOW_UP_FIELDS = { "child-session-id": "child_session_id", "child-profile-id": "profile_id",
  "child-profile-digest": "profile_digest", "child-topic": "topic", "child-motion-id": "motion_id",
  "child-motion-text": "motion_text", "child-evidence-digest": "evidence_digest" };
const STAMP = "2026-10-11T12:00:00.000000Z";

function canonical(value) {
  const sort = item => Array.isArray(item) ? item.map(sort) : item && typeof item === "object"
    ? Object.fromEntries(Object.keys(item).sort().map(key => [key, sort(item[key])])) : item;
  return JSON.stringify(sort(value)).replace(/[\u007f-\uffff]/g, char => `\\u${char.charCodeAt(0).toString(16).padStart(4, "0")}`);
}
function hash(value) { return createHash("sha256").update(canonical(value)).digest("hex"); }
function response(status, payload) { return { ok: status >= 200 && status < 300, status, json: async () => payload }; }
function deferred() { let resolve; const promise = new Promise(yes => { resolve = yes; }); return { promise, resolve }; }

function view(fetcher) {
  const nodes = new Map();
  function element() {
    return { value: "", textContent: "", disabled: false, children: [], handlers: {},
      addEventListener(event, handler) { this.handlers[event] = handler; },
      replaceChildren(...children) { this.children = children; },
      set innerHTML(value) { assert.fail("Review inputs and retained evidence must remain literal text"); } };
  }
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) nodes.set(id, element());
    return nodes.get(id);
  } };
  bindDecisionView(doc, fetcher);
  const get = id => doc.getElementById(id);
  get("decision-session").value = "resolved/../session";
  get("decision-token").value = "operator-token";
  return { get, open: () => get("decision-form").handlers.submit({ preventDefault() {} }),
    submit() {
      const handler = get(PREFIX + "form").handlers.submit;
      assert.equal(typeof handler, "function", "The council action-review form must be bound");
      return handler({ preventDefault() {} });
    } };
}

test("action review form is bound through the public decision view", async () => {
  const ui = view(async () => response(200, meeting()));
  await ui.open();
  await ui.submit();
  assert.equal(ui.get(PREFIX + "form").hidden, false);
});

const ATTEMPT_FIELDS = ['action_id', 'attempt_id', 'proposal_command_digest', 'owner_response_digest', 'downstream_request_id', 'downstream_request_digest', 'expected_incident_revision'];
function prefixed(schema, value) { return "sha256:" + createHash("sha256").update(schema + "\0" + canonical(value)).digest("hex"); }

function sourceMeeting() {
  const record = { session_id: "resolved/../session", topic: "A bounded source", status: "RESOLVED",
    outcome: "SUPPORTED_PROPOSAL", authority_effect: "None", storage_revision: 6,
    context_digest: "a".repeat(64), motion_text: "Exact approved motion λ",
    context: { council_id: "LogosTechne", motion_id: "motion-1", motion_revision: 1,
      motion_digest: "b".repeat(64), evidence_digest: "f".repeat(64), contract_digest: "1".repeat(64),
      policy_id: "standard-proposal-v1", roster_revision: "source-roster",
      seats: [{ seat_id: "source-seat", role: "VOTER", recused: false, weight: [1, 1] }] }, ballots: [],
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


function evidence(record, attemptId = "attempt-1", result = "OBSERVED_QUEUED_CANCELLATION", actionId = "action-1") {
  const proposal = record.action_proposals.entries.find(entry => entry.action_id === actionId), owner = proposal.owner_response;
  const suffix = actionId === "action-1" ? "1" : "2";
  const mandate = { schema: "oegov-queued-halt-mandate-v1", action: "CANCEL_QUEUED_TASK", delegation_id: `delegation-${suffix}`,
    principal_id: owner.response.principal_id, task_id: `task-${suffix}`, expected_version: 2,
    envelope_digest: "sha256:" + "1".repeat(64), repository: "owned/repository", repository_head_sha: "2".repeat(40),
    policy_digest: "sha256:" + "3".repeat(64), human_delegation_ref: "test-only-host-delegation",
    valid_from: "2026-10-11T11:00:00.000000Z", expires_at: "2026-10-11T14:00:00.000000Z", revocation_generation: 0 };
  const request = { schema: "oegov-queued-halt-request-v1", action: "CANCEL_QUEUED_TASK", request_id: `halt-request-${suffix}`,
    incident_id: `halt-incident-${suffix}`, delegation_id: mandate.delegation_id,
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

function attemptBody(record, changes = {}) {
  const action = record.action_proposals.entries.find(entry => entry.action_id === (changes.action_id || "action-1"));
  const snapshot = evidence(record, changes.attempt_id || "attempt-1", "OBSERVED_QUEUED_CANCELLATION", action.action_id);
  return { request_id: "capture-once", expected_storage_revision: record.storage_revision,
    context_digest: record.context_digest, action_id: action.action_id, attempt_id: "attempt-1",
    proposal_command_digest: action.command_digest, owner_response_digest: action.owner_response.response_digest,
    downstream_request_id: snapshot.incident.request.request_id, downstream_request_digest: snapshot.requestDigest,
    expected_incident_revision: 2, ...changes };
}

function capture(record, command = attemptBody(record), result = "OBSERVED_QUEUED_CANCELLATION") {
  const retained = structuredClone(record), snapshots = evidence(record, command.attempt_id, result, command.action_id);
  snapshots.incident.revision = command.expected_incident_revision;
  const entry = { sequence: record.action_attempts.entries.length + 1, request_id: command.request_id,
    expected_storage_revision: command.expected_storage_revision,
    command: Object.fromEntries(ATTEMPT_FIELDS.map(key => [key, command[key]])),
    command_digest: hash({ schema: "oegov-action-attempt-command-v1", session_id: record.session_id, ...command }),
    incident: snapshots.incident, readback: snapshots.readback, result };
  entry.record_digest = hash({ schema: "oegov-action-attempt-record-v1", session_id: record.session_id,
    context_digest: record.context_digest, ...entry });
  retained.storage_revision++;
  retained.action_attempts.entries.push(entry);
  retained.action_proposals.entries.find(entry => entry.action_id === command.action_id).execution = result;
  return retained;
}

function meeting(result = "OBSERVED_QUEUED_CANCELLATION") { return capture(sourceMeeting(), undefined, result); }

function motion(record, command) {
  const proposal = record.action_proposals.entries.find(entry => entry.action_id === command.action_id);
  return { schema: command.follow_up ? "oegov-action-review-motion-v2" : "oegov-action-review-motion-v1", source_session_id: record.session_id,
    source_context_digest: record.context_digest, source_receipt_digest: record.decree.receipt_digest,
    action_id: command.action_id, proposal_command_digest: proposal.command_digest,
    owner_response_digest: proposal.owner_response.response_digest, attempt_record_digest: command.attempt_record_digest,
    previous_review_digest: command.previous_review_digest, disposition: command.disposition, reason: command.reason,
    ...(command.follow_up ? { follow_up: command.follow_up } : {}) };
}

function preparedReview(record, changes = {}, reviewSeats = [{ seat_id: "review-seat", weight: [1, 1], role: "VOTER", recused: false }],
  voteChoices = reviewSeats.map(() => "AYE"), outcome = "SUPPORTED_PROPOSAL") {
  const proposal = record.action_proposals.entries.find(entry => entry.action_id === (changes.action_id || "action-1"));
  const prior = record.action_reviews.entries.filter(entry => entry.command.action_id === proposal.action_id).at(-1);
  const command = { request_id: "review-once", expected_storage_revision: record.storage_revision,
    context_digest: record.context_digest, action_id: proposal.action_id,
    attempt_record_digest: record.action_attempts.entries.filter(entry => entry.command.action_id === proposal.action_id).at(-1).record_digest,
    disposition: "CLOSE", reason: "Bounded evidence λ 😀\n<script>literalReason()</script>",
    previous_review_digest: prior?.record_digest || null,
    review_session_id: "independent-review", expected_review_revision: 3, ...changes };
  const motionText = canonical(motion(record, command));
  const context = { council_id: record.context.council_id, roster_revision: "review-roster",
    seats: reviewSeats,
    motion_id: "review-motion", motion_revision: 1,
    motion_digest: createHash("sha256").update(motionText).digest("hex"), evidence_digest: command.attempt_record_digest,
    contract_digest: record.context.contract_digest, policy_id: record.context.policy_id,
    ...(record.context.jurisdiction ? { jurisdiction: structuredClone(record.context.jurisdiction) } : {}) };
  const contextDigest = hash({ context, policy: { id: "standard-proposal-v1",
    quorum: "2 * participating_weight > seated_voting_weight", approval: "2 * aye_weight > participating_weight",
    abstentions: "participate without affirmative weight", recusals: "cannot vote; retain seated voting weight", authority_effect: "None" } });
  const ballots = reviewSeats.flatMap((seat, index) => {
    if (voteChoices[index] === null) return [];
    const ballot = { scheme: "oegov-ballot-hmac-sha256-v1", session_id: command.review_session_id,
      context_digest: contextDigest, principal_id: "independent-reviewer", seat_id: seat.seat_id,
      grant_id: reviewSeats.length === 1 ? "review-grant" : `review-grant-${index}`, choice: voteChoices[index] };
    ballot.signature = createHmac("sha256", "review-fixture-key-never-given-to-browser").update(canonical(ballot)).digest("hex");
    return ballot;
  });
  const receiptDigest = hash({ schema: context.jurisdiction ? "oegov-standard-decision-v2" : "oegov-standard-decision-v1", session_id: command.review_session_id,
    context_digest: contextDigest, ballots, outcome, authority_effect: "None" });
  command.review_context_digest = contextDigest;
  command.review_receipt_digest = receiptDigest;
  const snapshot = { session_id: command.review_session_id, storage_revision: command.expected_review_revision,
    decision: { context, context_digest: contextDigest, ballots }, motion_text: motionText,
    finalization_request: { request_id: "finalize-review", command_digest: hash({ schema: "oegov-finalization-command-v1",
      request_id: "finalize-review", session_id: command.review_session_id, context_digest: contextDigest,
      motion_digest: context.motion_digest }) }, receipt_digest: receiptDigest, authority_effect: "None" };
  return { command, snapshot };
}

function reviewed(record, prepared = preparedReview(record)) {
  const retained = structuredClone(record), { command, snapshot } = prepared;
  const entry = { sequence: record.action_reviews.entries.length + 1, request_id: command.request_id,
    expected_storage_revision: command.expected_storage_revision,
    command: Object.fromEntries([...COMMAND_FIELDS, ...(command.follow_up ? ["follow_up"] : [])].map(key => [key, command[key]])),
    command_digest: hash({ schema: command.follow_up ? "oegov-action-review-command-v2" : "oegov-action-review-command-v1", session_id: record.session_id, ...command }),
    review_snapshot: structuredClone(snapshot), ...(prepared.child_context ? { child_context: prepared.child_context } : {}) };
  entry.record_digest = hash({ schema: command.follow_up ? "oegov-action-review-record-v2" : "oegov-action-review-record-v1", session_id: record.session_id,
    context_digest: record.context_digest, ...entry });
  retained.action_reviews.entries.push(entry);
  retained.storage_revision++;
  const proposal = retained.action_proposals.entries.find(item => item.action_id === command.action_id);
  proposal.review = { CLOSE: "CLOSED", DEFER: "DEFERRED", FOLLOW_UP: "FOLLOW_UP_RAISED" }[command.disposition];
  proposal.review_record_digest = entry.record_digest;
  return retained;
}

function fill(ui, command, token = "fresh-operator-token") {
  ui.get(PREFIX + "token").value = token;
  const fields = { "action-id": "action_id", "request-id": "request_id", disposition: "disposition", reason: "reason",
    "review-session-id": "review_session_id", "review-context-digest": "review_context_digest",
    "review-receipt-digest": "review_receipt_digest", "review-revision": "expected_review_revision" };
  for (const [id, key] of Object.entries(fields)) ui.get(PREFIX + id).value = String(command[key]);
  for (const id of Object.keys(fields)) {
    const node = ui.get(PREFIX + id);
    node.handlers.input?.({ target: node }); node.handlers.change?.({ target: node });
  }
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

function followUpReview(record, specChanges = {}, commandChanges = {}) {
  const profile = { profile_id: "follow-up-profile", council_id: record.context.council_id,
    roster_revision: "fresh-child-roster", seats: record.context.seats,
    contract_digest: record.context.contract_digest, policy_id: record.context.policy_id,
    ...(record.context.jurisdiction ? { jurisdiction: structuredClone(record.context.jurisdiction) } : {}) };
  const spec = { child_session_id: "fresh-follow-up-child", profile_id: profile.profile_id,
    profile_digest: hash({ schema: profile.jurisdiction ? "oegov-council-profile-v2" : "oegov-council-profile-v1", ...profile }), topic: "Further inquiry",
    motion_id: "new-motion", motion_revision: 1, motion_text: "Consider new evidence λ.", evidence_digest: "e".repeat(64), ...specChanges };
  const prepared = preparedReview(record, { disposition: "FOLLOW_UP", request_id: "follow-up-once",
    review_session_id: "follow-up-review", ...commandChanges, follow_up: spec });
  prepared.child_context = { council_id: profile.council_id, roster_revision: profile.roster_revision,
    seats: profile.seats, motion_id: spec.motion_id, motion_revision: spec.motion_revision,
    motion_digest: createHash("sha256").update(spec.motion_text).digest("hex"), evidence_digest: spec.evidence_digest,
    contract_digest: profile.contract_digest, policy_id: profile.policy_id,
    ...(profile.jurisdiction ? { jurisdiction: structuredClone(profile.jurisdiction) } : {}) };
  return prepared;
}

function fillFollowUp(ui, command, token) {
  fill(ui, command, token);
  for (const [id, key] of Object.entries(FOLLOW_UP_FIELDS)) {
    const node = ui.get(PREFIX + id);
    node.value = command.follow_up[key];
    node.handlers.input?.({ target: node }); node.handlers.change?.({ target: node });
  }
}

test("FOLLOW_UP public form posts the exact voted child specification and source binding", async () => {
  const record = meeting(), prepared = followUpReview(record), retained = reviewed(record, prepared);
  const sent = [];
  const ui = view(async (url, options) => {
    if (!options.method) return response(200, record);
    sent.push(JSON.parse(options.body));
    assert.equal(url, "/api/councils/meetings/action-reviews?session_id=resolved%2F..%2Fsession");
    safeTransport(options, "fresh-operator-token");
    assert.equal(ui.get(PREFIX + "token").value, "");
    return response(200, retained);
  });
  await ui.open(); fillFollowUp(ui, prepared.command); await ui.submit();
  assert.deepEqual(sent, [prepared.command]);
  assert.equal(Object.keys(sent[0]).length, 13);
  assert.equal(Object.keys(sent[0].follow_up).length, 8);
  assert.equal(sent[0].follow_up.motion_revision, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(retained));
});

test("FOLLOW_UP preview binds literal child text before reviewing pins exist without reading a child", async () => {
  const record = meeting("UNCONFIRMED"), prepared = followUpReview(record, {
    topic: "Literal <script>topic()</script> λ 😀\u007f", motion_text: "New <script>motion()</script> 😀 λ",
  });
  let reads = 0, posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; else reads++; return response(200, record); });
  await ui.open();
  fillFollowUp(ui, { ...prepared.command, request_id: "", review_session_id: "", review_context_digest: "",
    review_receipt_digest: "", expected_review_revision: "" });
  assert.equal(ui.get(PREFIX + "motion").textContent, canonical(motion(record, prepared.command)));
  assert.equal(ui.get(PREFIX + "evidence").textContent, prepared.command.attempt_record_digest);
  assert.match(ui.get(PREFIX + "motion").textContent, /oegov-action-review-motion-v2/);
  assert.match(ui.get(PREFIX + "motion").textContent, /\\ud83d\\ude00/);
  assert.match(ui.get(PREFIX + "motion").textContent, /\\u007f/);
  assert.deepEqual({ reads, posts }, { reads: 1, posts: 0 });
});

test("FOLLOW_UP child controls are hidden disabled and unnecessary for legacy dispositions", async () => {
  const record = meeting(), followUp = followUpReview(record);
  for (const disposition of ["FOLLOW_UP", "CLOSE", "DEFER"]) {
    let sent;
    const ui = view(async (_, options) => {
      if (!options.method) return response(200, record);
      sent = JSON.parse(options.body);
      return response(200, reviewed(record, preparedReview(record, { disposition: sent.disposition })));
    });
    await ui.open(); fillFollowUp(ui, followUp.command);
    const prepared = disposition === "FOLLOW_UP" ? followUp : preparedReview(record, { disposition });
    fillFollowUp(ui, { ...prepared.command, follow_up: followUp.command.follow_up });
    assert.equal(ui.get(PREFIX + "follow-up-fields").hidden, disposition !== "FOLLOW_UP");
    for (const id of Object.keys(FOLLOW_UP_FIELDS)) {
      const node = ui.get(PREFIX + id);
      assert.equal(node.disabled, disposition !== "FOLLOW_UP", id);
      assert.equal(node.required, disposition === "FOLLOW_UP", id);
      if (disposition !== "FOLLOW_UP") node.value = "invalid hidden value \ud800";
    }
    if (disposition !== "FOLLOW_UP") {
      await ui.submit();
      assert.deepEqual(sent, prepared.command);
      assert.equal(Object.hasOwn(sent, "follow_up"), false);
    }
  }
});

test("FOLLOW_UP intake refuses malformed child fields collisions and expanded motion overflow before dispatch", async () => {
  const record = meeting(), prepared = followUpReview(record); let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
  await ui.open();
  const changes = [
    { child_session_id: record.session_id }, { child_session_id: prepared.command.review_session_id },
    { child_session_id: "child\n" }, { child_session_id: "bad?query" }, { profile_id: "foreign " },
    { profile_digest: "A".repeat(64) }, { profile_digest: "a".repeat(64) + "\n" },
    { motion_id: "" }, { motion_id: "motion\n" }, { evidence_digest: "0".repeat(63) },
    ...["", " \n", "\ud800", "😀".repeat(1025)].map(topic => ({ topic })),
    ...["", " \n", "\ud800", "a".repeat(65537), "λ".repeat(12000)].map(motion_text => ({ motion_text })),
  ];
  for (const change of changes) {
    fillFollowUp(ui, { ...prepared.command, follow_up: { ...prepared.command.follow_up, ...change } });
    await ui.submit(); assert.equal(posts, 0, JSON.stringify(change).slice(0, 100));
    assert.equal(ui.get(PREFIX + "token").value, "");
  }
});

test("FOLLOW_UP respects Unicode code point topic bounds and the complete canonical motion boundary", async () => {
  const record = meeting(), topic = "😀".repeat(1024);
  const short = followUpReview(record, { topic, motion_text: "a" });
  const remaining = 65536 - canonical(motion(record, short.command)).length;
  assert.ok(remaining > 0);
  const prepared = followUpReview(record, { topic, motion_text: "a".repeat(remaining + 1) });
  assert.equal(topic.length, 2048); assert.equal(Array.from(topic).length, 1024);
  assert.equal(canonical(motion(record, prepared.command)).length, 65536);
  let posts = 0;
  const ui = view(async (_, options) => {
    if (!options.method) return response(200, record);
    posts++; assert.deepEqual(JSON.parse(options.body), prepared.command);
    return response(200, reviewed(record, prepared));
  });
  await ui.open();
  fillFollowUp(ui, { ...prepared.command, follow_up: { ...prepared.command.follow_up, motion_text: prepared.command.follow_up.motion_text + "a" } });
  await ui.submit(); assert.equal(posts, 0);
  fillFollowUp(ui, prepared.command);
  assert.equal(ui.get(PREFIX + "motion").textContent.length, 65536);
  await ui.submit(); assert.equal(posts, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(reviewed(record, prepared)));
});

for (const [field, altered] of Object.entries({ child_session_id: "foreign-child", profile_id: "foreign-profile",
  profile_digest: "7".repeat(64), topic: "Foreign topic", motion_id: "foreign-motion", motion_revision: 2,
  motion_text: "Foreign motion", evidence_digest: "8".repeat(64) })) {
  test(`FOLLOW_UP acknowledgement must retain the exact nested ${field}`, async () => {
    const record = meeting(), prepared = followUpReview(record);
    const changed = followUpReview(record, { [field]: altered });
    // An untrusted server can repeat admitted pins. Preserve those structural pins while changing the
    // full motion, child context, and locally recomputed record hashes to isolate nested command equality.
    changed.command.review_context_digest = prepared.command.review_context_digest;
    changed.command.review_receipt_digest = prepared.command.review_receipt_digest;
    changed.snapshot.decision.context_digest = prepared.command.review_context_digest;
    changed.snapshot.receipt_digest = prepared.command.review_receipt_digest;
    for (const ballot of changed.snapshot.decision.ballots) ballot.context_digest = prepared.command.review_context_digest;
    const foreign = reviewed(record, changed); let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, options.method ? foreign : record); });
    await ui.open(); fillFollowUp(ui, prepared.command); await ui.submit();
    assert.equal(posts, 1);
    assert.equal(ui.get("decision-record").textContent, decisionText(record));
    assert.match(ui.get(PREFIX + "message").textContent, /confirm|retry/i);
  });
}

for (const failure of ["network", "json", "refusal", "foreign-ack"]) {
  test(`FOLLOW_UP uncertain ${failure} keeps the exact serialized child specification on fresh-credential retry`, async () => {
    const record = meeting(), prepared = followUpReview(record), retained = reviewed(record, prepared), sent = [];
    const ui = view(async (_, options) => {
      if (!options.method) return response(200, record);
      sent.push(options.body);
      if (sent.length > 1) { safeTransport(options, "retry-credential"); return response(200, retained); }
      if (failure === "network") throw new Error("secret-fixture-transport");
      if (failure === "json") return { ok: true, status: 200, json: async () => { throw new Error("secret-fixture-json"); } };
      if (failure === "refusal") return response(409, { detail: { code: "secret-fixture-refusal" } });
      return response(200, { ...retained, session_id: "foreign-session" });
    });
    await ui.open(); fillFollowUp(ui, prepared.command); await ui.submit();
    assert.equal(sent.length, 1); assert.doesNotMatch(ui.get(PREFIX + "message").textContent, /secret-fixture/);
    for (const id of [...INPUT_IDS, ...Object.keys(FOLLOW_UP_FIELDS)]) {
      const node = ui.get(PREFIX + id);
      assert.ok(node.readOnly || node.disabled, id); node.value = "script-edited\r\nvalue";
    }
    await ui.submit(); assert.equal(sent.length, 1);
    ui.get(PREFIX + "token").value = "retry-credential"; await ui.submit();
    assert.equal(sent.length, 2); assert.equal(sent[1], sent[0]);
    assert.deepEqual(JSON.parse(sent[1]), prepared.command);
    assert.equal(ui.get("decision-record").textContent, decisionText(retained));
  });
}

for (const delayed of ["fetch", "json"]) {
  test(`FOLLOW_UP duplicate busy submit is suppressed and newer selection invalidates delayed ${delayed}`, async () => {
    const record = meeting(), prepared = followUpReview(record), retained = reviewed(record, prepared), wait = deferred();
    const newer = { session_id: "newer-meeting", topic: "New selection", status: "CONVENED" };
    let reads = 0, posts = 0;
    const ui = view(async (_, options) => {
      if (!options.method) return response(200, reads++ ? newer : record);
      posts++; return delayed === "fetch" ? wait.promise : { ok: true, status: 200, json: () => wait.promise };
    });
    await ui.open(); fillFollowUp(ui, prepared.command);
    const pending = ui.submit(); await Promise.resolve(); await ui.submit(); assert.equal(posts, 1);
    ui.get("decision-session").value = newer.session_id; ui.get("decision-token").value = "new-read-token";
    await ui.open(); const displayed = ui.get("decision-record").textContent;
    wait.resolve(delayed === "fetch" ? response(200, retained) : retained); await pending;
    assert.equal(ui.get("decision-record").textContent, displayed);
    assert.equal(ui.get(PREFIX + "form").hidden, true);
    for (const id of ["token", ...Object.keys(FOLLOW_UP_FIELDS)]) assert.equal(ui.get(PREFIX + id).value, "", id);
  });
}

function normalizeTextarea(node) {
  let value = "";
  Object.defineProperty(node, "value", { get: () => value,
    set: input => { value = String(input).replace(/\r\n?/g, "\n"); } });
}

test("FOLLOW_UP historical replay preserves raw text after later captures CLOSE capacity and maximum revision", async () => {
  const first = meeting(), original = followUpReview(first, { topic: "Retained\r\ntopic\rtail",
    motion_text: "New\r\nmotion\rtail" }, { reason: "Review\r\nreason\rtail" });
  let retained = reviewed(first, original);
  retained = capture(retained, attemptBody(retained, { request_id: "later-capture" }));
  for (let index = 1; index < 128; index++) {
    retained = reviewed(retained, preparedReview(retained, { disposition: index === 127 ? "CLOSE" : "DEFER",
      request_id: `later-review-${index}`, review_session_id: `later-review-session-${index}` }));
  }
  retained.storage_revision = Number.MAX_SAFE_INTEGER;
  const sent = []; let reads = 0;
  const ui = view(async (_, options) => {
    if (options.method) sent.push(options.body); else reads++;
    return response(200, retained);
  });
  for (const id of ["reason", "child-topic", "child-motion-text"]) normalizeTextarea(ui.get(PREFIX + id));
  await ui.open(); fillFollowUp(ui, original.command);
  assert.equal(ui.get(PREFIX + "child-topic").value, "Retained\ntopic\ntail");
  assert.equal(ui.get(PREFIX + "child-motion-text").value, "New\nmotion\ntail");
  assert.equal(ui.get(PREFIX + "motion").textContent, canonical(motion(first, original.command)));
  await ui.submit(); assert.deepEqual(sent.map(JSON.parse), [original.command]);
  assert.equal(reads, 1, "Historical replay does not fetch or claim the child's current state");
  assert.equal(ui.get("decision-record").textContent, decisionText(retained));
  fillFollowUp(ui, { ...original.command, request_id: "fresh-at-capacity" }); await ui.submit(); assert.equal(sent.length, 1);
  fillFollowUp(ui, { ...original.command, follow_up: { ...original.command.follow_up, topic: "Changed topic" } });
  await ui.submit(); assert.equal(sent.length, 1);
});

test("FOLLOW_UP fresh commands refuse a child already known in retained history while exact old commands replay", async () => {
  const first = meeting(), original = followUpReview(first), retained = reviewed(first, original);
  const next = followUpReview(retained, {}, { request_id: "fresh-reuse", review_session_id: "another-review" });
  const sent = [];
  const ui = view(async (_, options) => { if (options.method) sent.push(JSON.parse(options.body)); return response(200, retained); });
  await ui.open(); fillFollowUp(ui, next.command); await ui.submit(); assert.equal(sent.length, 0);
  fillFollowUp(ui, original.command); await ui.submit(); assert.deepEqual(sent, [original.command]);
});

test("FOLLOW_UP markup supplies bounded child controls without inline code or browser storage", async () => {
  const html = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/decisions.html"), "utf8");
  const css = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/style.css"), "utf8");
  const form = html.match(/<form\b[^>]*id="action-review-form"[^>]*>[\s\S]*?<\/form>/)?.[0];
  assert.ok(form); assert.match(form, /<option\b[^>]*value="FOLLOW_UP"/);
  for (const id of [...Object.keys(FOLLOW_UP_FIELDS), "follow-up-fields"]) assert.ok(form.includes(`id="${PREFIX}${id}"`), id);
  for (const id of ["child-topic", "child-motion-text"]) {
    const tag = form.match(new RegExp(`<textarea\\b[^>]*id="${PREFIX}${id}"[^>]*>`))?.[0];
    assert.ok(tag); assert.doesNotMatch(tag, /\bmaxlength\s*=/i, "HTML UTF16 limits must not narrow code point limits");
  }
  assert.doesNotMatch(form, /\bon(?:click|submit|change|input)\s*=/i);
  assert.match(css, /#action-review-follow-up-fields\[hidden\]/);
  const descriptors = new Map();
  for (const name of ["localStorage", "sessionStorage"]) {
    descriptors.set(name, Object.getOwnPropertyDescriptor(globalThis, name));
    Object.defineProperty(globalThis, name, { configurable: true, get() { assert.fail("No credential storage"); } });
  }
  try {
    const record = meeting(), prepared = followUpReview(record), retained = reviewed(record, prepared);
    const ui = view(async (_, options) => response(200, options.method ? retained : record));
    await ui.open(); fillFollowUp(ui, prepared.command); await ui.submit();
    assert.equal(ui.get("decision-record").textContent, decisionText(retained));
  } finally {
    for (const [name, descriptor] of descriptors) {
      if (descriptor) Object.defineProperty(globalThis, name, descriptor); else delete globalThis[name];
    }
  }
});

test("mixed follow-up history preserves historical DEFER retry and permits a later CLOSE", async () => {
  const source = meeting(), prior = preparedReview(source, { disposition: "DEFER" });
  const deferredRecord = reviewed(source, prior), linked = reviewed(deferredRecord, followUpReview(deferredRecord));
  const next = preparedReview(linked, { request_id: "after-follow-up", review_session_id: "after-follow-up-review" });
  const sent = [];
  const ui = view(async (_, options) => {
    if (!options.method) return response(200, linked);
    const body = JSON.parse(options.body); sent.push(body);
    return response(200, body.request_id === prior.command.request_id ? linked : reviewed(linked, next));
  });
  await ui.open(); fill(ui, prior.command); await ui.submit();
  assert.deepEqual(sent, [prior.command]);
  fill(ui, next.command); await ui.submit();
  assert.deepEqual(sent, [prior.command, next.command]);
  assert.equal(ui.get("decision-record").textContent, decisionText(reviewed(linked, next)));
});

test("duplicate follow-up children cannot enable legacy review controls", async () => {
  const source = meeting(), first = followUpReview(source), linked = reviewed(source, first);
  const second = preparedReview(linked, { disposition: "FOLLOW_UP", request_id: "second-follow-up",
    review_session_id: "second-follow-up-review", follow_up: first.command.follow_up });
  second.child_context = first.child_context;
  const duplicate = reviewed(linked, second);
  const ui = view(async () => response(200, duplicate));
  await ui.open();
  assert.equal(ui.get(PREFIX + "form").hidden, true);
});

test("follow-up display identifies the voted child without claiming its current status", () => {
  const source = meeting(), prepared = followUpReview(source), linked = reviewed(source, prepared);
  const text = decisionText(linked);
  assert.match(text, /Follow-up proceeding: fresh-follow-up-child/);
  assert.match(text, /current child status is not reported/i);
  assert.ok(text.includes("Consider new evidence λ."));
});

test("malformed retained follow-up child context cannot enable legacy review controls", async () => {
  const source = meeting(), prepared = followUpReview(source), linked = reviewed(source, prepared);
  for (const corrupt of [record => { record.action_reviews.entries[0].child_context.motion_id = "foreign-motion"; },
    record => { record.action_reviews.entries[0].command.follow_up.child_session_id = source.session_id; },
    record => { record.action_reviews.entries[0].command.follow_up.motion_revision = 2; }]) {
    const changed = structuredClone(linked); corrupt(changed); let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, changed); });
    await ui.open(); fill(ui, preparedReview(linked, { request_id: "new-review" }).command); await ui.submit();
    assert.equal(posts, 0); assert.equal(ui.get(PREFIX + "form").hidden, true);
  }
});

for (const disposition of ["CLOSE", "DEFER"]) {
  test(`public form submits exact ${disposition} review association and retains literal evidence`, async () => {
    const record = meeting(disposition === "DEFER" ? "UNCONFIRMED" : undefined);
    const prepared = preparedReview(record, { disposition }), retained = reviewed(record, prepared), wait = deferred();
    let posts = 0;
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      posts++;
      assert.equal(url, "/api/councils/meetings/action-reviews?session_id=resolved%2F..%2Fsession");
      safeTransport(options, "fresh-operator-token");
      assert.deepEqual(JSON.parse(options.body), prepared.command);
      assert.equal(Object.keys(JSON.parse(options.body)).length, 12);
      assert.equal(ui.get(PREFIX + "token").value, "");
      return wait.promise;
    });
    await ui.open(); fill(ui, prepared.command);
    const pending = ui.submit(); await ui.submit();
    assert.equal(posts, 1);
    wait.resolve(response(200, retained)); await pending;
    assert.equal(ui.get("decision-record").textContent, decisionText(retained));
    assert.ok(ui.get("decision-record").textContent.includes("<script>literalReason()</script>"));
    assert.match(ui.get("decision-record").textContent, /does not establish fulfillment/i);
  });
}

test("motion preview is exact canonical ASCII JSON with the latest attempt and evidence pin", async () => {
  const record = meeting(), prepared = preparedReview(record, { reason: "Exact λ 😀\u007f reason" });
  const ui = view(async () => response(200, record));
  await ui.open(); fill(ui, prepared.command);
  assert.equal(ui.get(PREFIX + "motion").textContent, canonical(motion(record, prepared.command)));
  assert.equal(ui.get(PREFIX + "evidence").textContent, prepared.command.attempt_record_digest);
  assert.match(ui.get(PREFIX + "motion").textContent, /\\u03bb/);
  assert.match(ui.get(PREFIX + "motion").textContent, /\\ud83d\\ude00/);
  assert.match(ui.get(PREFIX + "motion").textContent, /\\u007f/);
});

test("fresh motion can be prepared before a separate review session or its pins exist", async () => {
  const record = meeting(), prepared = preparedReview(record); let calls = 0;
  const ui = view(async () => { calls++; return response(200, record); });
  await ui.open();
  fill(ui, { ...prepared.command, request_id: "", review_session_id: "", review_context_digest: "",
    review_receipt_digest: "", expected_review_revision: "" });
  assert.equal(ui.get(PREFIX + "motion").textContent, canonical(motion(record, prepared.command)));
  assert.equal(ui.get(PREFIX + "evidence").textContent, prepared.command.attempt_record_digest);
  assert.equal(calls, 1, "Preparing a motion does not create or vote in a review meeting");
});

test("selected action uses its own latest attempt and predecessor instead of the global last entries", async () => {
  let record = meeting();
  record = reviewed(record, preparedReview(record, { disposition: "DEFER" }));
  const second = structuredClone(record.action_proposals.entries[0]);
  Object.assign(second, { sequence: 2, request_id: "proposal-2", action_id: "action-2",
    expected_storage_revision: record.storage_revision, command_digest: "2".repeat(64), execution: "NOT_REQUESTED" });
  delete second.review; delete second.review_record_digest;
  second.owner_response.sequence = 2;
  Object.assign(second.owner_response.response, { action_id: second.action_id, proposal_command_digest: second.command_digest,
    request_id: "owner-response-2", expected_storage_revision: record.storage_revision + 1 });
  second.owner_response.response_digest = hash(second.owner_response.response);
  record.action_proposals.entries.push(second); record.storage_revision += 2;
  record = capture(record, attemptBody(record, { action_id: "action-2", attempt_id: "attempt-2", request_id: "capture-2" }));
  const secondAttempt = record.action_attempts.entries.at(-1);
  assert.equal(secondAttempt.command.proposal_command_digest, second.command_digest);
  assert.equal(secondAttempt.command.owner_response_digest, second.owner_response.response_digest);
  assert.equal(secondAttempt.command.downstream_request_id, "halt-request-2");
  assert.equal(secondAttempt.incident.request.evidence_digest, evidence(record, "attempt-2", "OBSERVED_QUEUED_CANCELLATION", "action-2").incident.request.evidence_digest);
  record = reviewed(record, preparedReview(record, { action_id: "action-2", request_id: "review-2", review_session_id: "review-session-2", disposition: "DEFER" }));
  const prepared = preparedReview(record, { request_id: "review-action-1-again", review_session_id: "review-again" });
  let sent;
  const ui = view(async (_, options) => {
    if (options.method) { sent = JSON.parse(options.body); return response(200, reviewed(record, prepared)); }
    return response(200, record);
  });
  await ui.open(); fill(ui, prepared.command);
  assert.equal(ui.get(PREFIX + "motion").textContent, canonical(motion(record, prepared.command)));
  await ui.submit(); assert.deepEqual(sent, prepared.command);
  assert.equal(sent.attempt_record_digest, record.action_attempts.entries[0].record_digest);
  assert.equal(sent.previous_review_digest, record.action_reviews.entries[0].record_digest);
});

test("invalid source or retained history cannot enable a review submission", async () => {
  const attacks = [
    record => { record.status = "DELIBERATING"; }, record => { record.outcome = "REJECTED"; },
    record => { record.authority_effect = "Granted"; }, record => { record.decree.text = "other motion"; },
    record => { record.context_digest += "\n"; }, record => { record.storage_revision = Number.MAX_SAFE_INTEGER + 1; },
    record => { record.action_proposals.entries[0].acceptance = "DECLINED"; },
    record => { delete record.action_attempts; }, record => { record.action_attempts.entries = []; },
    record => { record.action_attempts.entries[0].command.owner_response_digest = "0".repeat(64); },
    record => { record.action_attempts.entries[0].readback.prefix_tip = "sha256:" + "0".repeat(64); },
    record => { delete record.action_reviews; }, record => { record.action_reviews.entries = [null]; },
    record => { record.action_reviews.provenance = "CALLER_REPORTED"; },
    record => { record.action_reviews.authority_effect = "Execute"; },
  ];
  for (const attack of attacks) {
    const record = meeting(); attack(record); let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
    await ui.open(); fill(ui, preparedReview(meeting()).command); await ui.submit();
    assert.equal(posts, 0, attack.toString());
    assert.equal(ui.get(PREFIX + "submit").disabled, true, attack.toString());
  }
});

test("intake refuses noncanonical revisions identifiers pins and reasons before sending", async () => {
  const record = meeting(), prepared = preparedReview(record);
  let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
  await ui.open();
  const changes = [
    ...["", "0", "01", "1.0", "1e0", "1\n", " 1", "1 ", "9007199254740992", "9007199254740991.1"]
      .map(expected_review_revision => ({ expected_review_revision })),
    ...["", "bad\n", " bad", "bad?query", "λ", "x".repeat(257)].map(request_id => ({ request_id })),
    { review_session_id: record.session_id }, { review_session_id: "review\n" },
    { review_context_digest: "A".repeat(64) }, { review_receipt_digest: "a".repeat(64) + "\n" },
    { disposition: "EXECUTE" }, { action_id: "unknown" },
    ...["", " \n", "\ud800", "é".repeat(2049)].map(reason => ({ reason })),
  ];
  for (const change of changes) {
    fill(ui, { ...prepared.command, ...change }); await ui.submit();
    assert.equal(posts, 0, JSON.stringify(change));
    assert.equal(ui.get(PREFIX + "token").value, "");
  }
});

test("exact UTF8 reason boundary is preserved in the posted command", async () => {
  const record = meeting(), prepared = preparedReview(record, { reason: "é".repeat(2048) });
  let posts = 0;
  const ui = view(async (_, options) => {
    if (!options.method) return response(200, record);
    posts++; assert.equal(JSON.parse(options.body).reason, prepared.command.reason);
    return response(200, reviewed(record, prepared));
  });
  await ui.open(); fill(ui, prepared.command); await ui.submit(); assert.equal(posts, 1);
});

test("an unconfirmed capture permits DEFER but does not permit CLOSE", async () => {
  const record = meeting("UNCONFIRMED"), prepared = preparedReview(record);
  let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
  await ui.open(); fill(ui, prepared.command); await ui.submit(); assert.equal(posts, 0);
});

for (const failure of ["network", "json", "refusal", "foreign-ack"]) {
  test(`uncertain ${failure} response pins the original serialized body and requires a fresh token`, async () => {
    const record = meeting(), prepared = preparedReview(record), retained = reviewed(record, prepared), sent = [];
    const ui = view(async (_, options) => {
      if (!options.method) return response(200, record);
      sent.push(options.body);
      if (sent.length > 1) { safeTransport(options, "retry-token"); return response(200, retained); }
      if (failure === "network") throw new Error("private-secret-provider-error");
      if (failure === "json") return { ok: true, status: 200, json: async () => { throw new Error("private-secret-json"); } };
      if (failure === "refusal") return response(409, { detail: { code: "private-secret-error" } });
      return response(200, { ...retained, session_id: "foreign-session" });
    });
    await ui.open(); fill(ui, prepared.command); await ui.submit();
    assert.equal(ui.get("decision-record").textContent, decisionText(record));
    assert.doesNotMatch(ui.get(PREFIX + "message").textContent, /private-secret/);
    for (const id of INPUT_IDS) {
      const node = ui.get(PREFIX + id);
      assert.ok(node.readOnly || node.disabled, id);
      node.value = "script-edited\r\nvalue";
    }
    await ui.submit(); assert.equal(sent.length, 1);
    ui.get(PREFIX + "token").value = "retry-token"; await ui.submit();
    assert.equal(sent.length, 2); assert.equal(sent[1], sent[0]);
    assert.deepEqual(JSON.parse(sent[1]), prepared.command);
    assert.equal(ui.get("decision-record").textContent, decisionText(retained));
  });
}

for (const delayed of ["fetch", "json"]) {
  test(`new session read invalidates delayed review ${delayed} and clears old controls`, async () => {
    const record = meeting(), prepared = preparedReview(record), retained = reviewed(record, prepared), wait = deferred();
    const newer = { session_id: "newer-session", topic: "New selection", status: "CONVENED" };
    let reads = 0;
    const ui = view(async (_, options) => {
      if (!options.method) return response(200, reads++ ? newer : record);
      return delayed === "fetch" ? wait.promise : { ok: true, status: 200, json: () => wait.promise };
    });
    await ui.open(); fill(ui, prepared.command); const pending = ui.submit(); await Promise.resolve();
    ui.get("decision-session").value = newer.session_id; ui.get("decision-token").value = "new-read-token";
    await ui.open();
    const displayed = ui.get("decision-record").textContent;
    wait.resolve(delayed === "fetch" ? response(200, retained) : retained); await pending;
    assert.equal(ui.get("decision-record").textContent, displayed);
    assert.equal(ui.get(PREFIX + "form").hidden, true);
    assert.equal(ui.get(PREFIX + "token").value, "");
    assert.equal(ui.get(PREFIX + "request-id").value, "");
  });
}

test("foreign or malformed acknowledgement never replaces the selected record", async () => {
  const record = meeting(), prepared = preparedReview(record), retained = reviewed(record, prepared);
  const attacks = [
    value => { value.session_id = "foreign"; }, value => { value.context_digest = "f".repeat(64); },
    value => { value.decree.receipt_digest = "f".repeat(64); }, value => { value.status = "VETOED"; },
    value => { value.storage_revision = record.storage_revision; },
    value => { value.action_reviews.entries = []; },
    value => { value.action_reviews.entries.push(structuredClone(value.action_reviews.entries[0])); },
    value => { value.action_reviews.entries[0].command.reason = "foreign reason"; },
    value => { value.action_reviews.entries[0].command.previous_review_digest = "f".repeat(64); },
    value => { value.action_reviews.entries[0].review_snapshot.session_id = "foreign-review"; },
    value => { value.action_reviews.entries[0].review_snapshot.motion_text += " "; },
    value => { value.action_reviews.entries[0].review_snapshot.decision.context.evidence_digest = "f".repeat(64); },
    value => { value.action_reviews.entries[0].review_snapshot.decision.ballots[0].principal_id = "owner-1"; },
    value => { value.action_reviews.entries[0].review_snapshot.decision.ballots[0].choice = "NAY"; },
    value => { value.action_reviews.entries[0].review_snapshot.finalization_request = null; },
    value => { value.action_proposals.entries[0].review = "DEFERRED"; },
    value => { value.action_proposals.entries[0].owner_response.response.signature = "0".repeat(64); },
  ];
  for (const attack of attacks) {
    const changed = structuredClone(retained); attack(changed);
    const ui = view(async (_, options) => response(200, options.method ? changed : record));
    await ui.open(); fill(ui, prepared.command); await ui.submit();
    assert.equal(ui.get("decision-record").textContent, decisionText(record), attack.toString());
    assert.match(ui.get(PREFIX + "message").textContent, /confirm|retry/i);
  }
});

test("loaded historical requests replay their old attempt predecessor and source revision after later captures and reviews", async () => {
  const first = meeting(), original = preparedReview(first, { disposition: "DEFER" });
  const deferredRecord = reviewed(first, original);
  const captured = capture(deferredRecord, attemptBody(deferredRecord, { request_id: "later-capture" }));
  const final = reviewed(captured, preparedReview(captured, { request_id: "later-review", review_session_id: "later-review-session" }));
  let sent;
  const ui = view(async (_, options) => { if (options.method) sent = options.body; return response(200, final); });
  await ui.open(); fill(ui, original.command);
  assert.equal(ui.get(PREFIX + "motion").textContent, canonical(motion(first, original.command)));
  await ui.submit();
  assert.deepEqual(JSON.parse(sent), original.command);
  assert.equal(ui.get("decision-record").textContent, decisionText(final));
});

test("distinct eligible seats may share a non-owner principal while duplicate seats are refused", async () => {
  const record = meeting(), prepared = preparedReview(record, {}, [
    { seat_id: "review-seat-a", weight: [1, 1], role: "VOTER", recused: false },
    { seat_id: "review-seat-b", weight: [1, 1], role: "VOTER", recused: false },
  ]), retained = reviewed(record, prepared);
  assert.equal(new Set(prepared.snapshot.decision.ballots.map(ballot => ballot.principal_id)).size, 1);
  assert.equal(new Set(prepared.snapshot.decision.ballots.map(ballot => ballot.grant_id)).size, 2);
  for (const duplicate of [false, true]) {
    const returned = structuredClone(retained);
    if (duplicate) returned.action_reviews.entries[0].review_snapshot.decision.ballots[1].seat_id = "review-seat-a";
    const ui = view(async (_, options) => response(200, options.method ? returned : record));
    await ui.open(); fill(ui, prepared.command); await ui.submit();
    assert.equal(ui.get("decision-record").textContent, decisionText(duplicate ? record : retained));
  }
});

for (const table of [
  { name: "an exact AYE NAY tie", weights: [[1, 1], [1, 1]], votes: ["AYE", "NAY"], outcome: "REJECTED" },
  { name: "exact-half participation with an unvoted seat", weights: [[1, 1], [1, 1]], votes: ["AYE", null], outcome: "NO_QUORUM" },
  { name: "exact-half participation retaining a recused denominator", weights: [[1, 1], [1, 1]], votes: ["AYE", null], recused: [1], outcome: "NO_QUORUM" },
  { name: "a strict fractional AYE majority including ABSTAIN", weights: [[2, 3], [1, 3]], votes: ["AYE", "ABSTAIN"], outcome: "SUPPORTED_PROPOSAL" },
  { name: "fractional participation over quorum with recusal and abstention", weights: [[2, 3], [1, 3], [1, 2]], votes: ["AYE", "ABSTAIN", null], recused: [2], outcome: "SUPPORTED_PROPOSAL" },
]) {
  test(`review acknowledgement applies frozen strict thresholds for ${table.name}`, async () => {
    const record = meeting(), seats = table.weights.map((weight, index) => ({ seat_id: `review-seat-${index}`,
      role: "VOTER", recused: (table.recused || []).includes(index), weight }));
    const prepared = preparedReview(record, {}, seats, table.votes, table.outcome), retained = reviewed(record, prepared);
    const ui = view(async (_, options) => response(200, options.method ? retained : record));
    await ui.open(); fill(ui, prepared.command); await ui.submit();
    assert.equal(ui.get("decision-record").textContent,
      decisionText(table.outcome === "SUPPORTED_PROPOSAL" ? retained : record));
  });
}

test("changed historical request conflicts while closed actions refuse new review requests", async () => {
  const record = meeting(), prepared = preparedReview(record), retained = reviewed(record, prepared);
  let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, retained); });
  await ui.open();
  for (const changes of [{ reason: "changed" }, { review_receipt_digest: "f".repeat(64) }, { request_id: "new-review" }]) {
    fill(ui, { ...prepared.command, ...changes }); await ui.submit(); assert.equal(posts, 0);
  }
});

test("historical CRLF and CR reasons survive normalized textarea display without changing the replay body", async () => {
  const record = meeting(), prepared = preparedReview(record, { reason: "Exact retained\r\nreason\rtail" });
  const retained = reviewed(record, prepared); let sent;
  const ui = view(async (_, options) => { if (options.method) sent = options.body; return response(200, retained); });
  const reasonNode = ui.get(PREFIX + "reason"); let textareaValue = "";
  Object.defineProperty(reasonNode, "value", { get: () => textareaValue,
    set: value => { textareaValue = String(value).replace(/\r\n?/g, "\n"); } });
  await ui.open(); fill(ui, prepared.command);
  assert.equal(reasonNode.value, "Exact retained\nreason\ntail");
  assert.equal(ui.get(PREFIX + "motion").textContent, canonical(motion(record, prepared.command)));
  await ui.submit(); assert.deepEqual(JSON.parse(sent), prepared.command);
  assert.equal(JSON.parse(sent).reason, "Exact retained\r\nreason\rtail");
});

test("capacity and maximum safe revision refuse fresh writes but preserve an exact historical retry", async () => {
  let record = meeting(), first;
  for (let index = 0; index < 128; index++) {
    const prepared = preparedReview(record, { disposition: "DEFER", request_id: `review-${index}`, review_session_id: `review-session-${index}` });
    if (!first) first = prepared;
    record = reviewed(record, prepared);
  }
  record.storage_revision = Number.MAX_SAFE_INTEGER;
  const sent = [];
  const ui = view(async (_, options) => { if (options.method) sent.push(JSON.parse(options.body)); return response(200, record); });
  await ui.open();
  fill(ui, preparedReview(record, { request_id: "fresh-request", review_session_id: "fresh-review" }).command);
  await ui.submit(); assert.equal(sent.length, 0);
  fill(ui, first.command); await ui.submit(); assert.deepEqual(sent, [first.command]);
  assert.equal(ui.get("decision-record").textContent, decisionText(record));
});

test("last safe successor is acknowledged and fresh capture at the maximum is refused", async () => {
  const record = meeting(); record.storage_revision = Number.MAX_SAFE_INTEGER - 1;
  const prepared = preparedReview(record), retained = reviewed(record, prepared);
  let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, options.method ? retained : record); });
  await ui.open(); fill(ui, prepared.command); await ui.submit();
  assert.equal(posts, 1); assert.equal(ui.get("decision-record").textContent, decisionText(retained));
  const limit = meeting(); limit.storage_revision = Number.MAX_SAFE_INTEGER;
  const atLimit = view(async (_, options) => { if (options.method) posts++; return response(200, limit); });
  await atLimit.open(); fill(atLimit, preparedReview(limit).command); await atLimit.submit();
  assert.equal(posts, 1, "An open action below capacity still cannot write an unsafe successor");
});

test("review form does not access browser credential storage", async () => {
  const descriptors = new Map();
  for (const name of ["localStorage", "sessionStorage"]) {
    descriptors.set(name, Object.getOwnPropertyDescriptor(globalThis, name));
    Object.defineProperty(globalThis, name, { configurable: true, get() { assert.fail("Credentials must not enter browser storage"); } });
  }
  try {
    const record = meeting(), prepared = preparedReview(record);
    const ui = view(async (_, options) => response(200, options.method ? reviewed(record, prepared) : record));
    await ui.open(); fill(ui, prepared.command); await ui.submit();
  } finally {
    for (const [name, descriptor] of descriptors) {
      if (descriptor) Object.defineProperty(globalThis, name, descriptor); else delete globalThis[name];
    }
  }
});

test("actual review HTML contains all controls and keeps the hidden form hidden", () => {
  const html = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/decisions.html"), "utf8");
  const css = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/style.css"), "utf8");
  const form = html.match(/<form\b[^>]*id="action-review-form"[^>]*>[\s\S]*?<\/form>/)?.[0];
  assert.ok(form); assert.match(form.split(">")[0], /\bhidden\b/);
  for (const id of [...INPUT_IDS, "token", "submit", "message", "target", "motion", "evidence"]) assert.ok(form.includes(`id="${PREFIX}${id}"`), id);
  assert.match(css, /#action-review-form\[hidden\]/);
  assert.doesNotMatch(form, /\bon(?:click|submit|change|input)\s*=/i);
  assert.match(form, /separate|separately/i);
  assert.match(form, /create|vot/i);
});

function scopedReviewSource() {
  const source = meeting();
  source.context.jurisdiction = { schema: "oegov-council-jurisdiction-v1", topology_revision: "topology-1",
    motion_scope: "research", councils: [{ council_id: "LogosTechne", parents: [],
      can_decide: ["research"], cannot_decide: ["deployment"] }], routes: [], authority_effect: "None" };
  return source;
}

for (const followUp of [false, true]) {
  test(`jurisdiction remains bound through ${followUp ? "follow-up" : "ordinary"} review acknowledgement`, async () => {
    const source = scopedReviewSource(), prepared = followUp ? followUpReview(source) : preparedReview(source);
    const saved = reviewed(source, prepared); let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, options.method ? saved : source); });
    await ui.open(); (followUp ? fillFollowUp : fill)(ui, prepared.command);
    await ui.submit();
    assert.equal(posts, 1);
    assert.equal(ui.get("decision-record").textContent, decisionText(saved));
    assert.ok(ui.get("decision-record").textContent.includes(JSON.stringify(source.context.jurisdiction, null, 2)));
  });
}

for (const target of ["review", "child", "source"]) {
  test(`jurisdiction substitution in ${target} cannot acknowledge a retained review`, async () => {
    const source = scopedReviewSource(), prepared = followUpReview(source), saved = reviewed(source, prepared);
    const entry = saved.action_reviews.entries[0];
    const context = target === "review" ? entry.review_snapshot.decision.context : target === "child" ? entry.child_context : saved.context;
    context.jurisdiction.topology_revision = "changed";
    const ui = view(async (_, options) => response(200, options.method ? saved : source));
    await ui.open(); fillFollowUp(ui, prepared.command); await ui.submit();
    assert.equal(ui.get("decision-record").textContent, decisionText(source));
    assert.match(ui.get(PREFIX + "message").textContent, /not confirmed/);
  });
}


