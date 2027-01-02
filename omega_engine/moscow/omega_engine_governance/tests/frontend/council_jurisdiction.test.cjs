"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { bindDecisionView, bindConfiguredMeetings, decisionText } = require("../../frontend/web_ui/council_decisions.js");

function jurisdiction() {
  return { schema: "oegov-council-jurisdiction-v1", topology_revision: "topology-1", motion_scope: "research",
    councils: [
      { council_id: "Council", parents: ["Root"], can_decide: ["research"], cannot_decide: ["deployment"] },
      { council_id: "Peer", parents: ["Root"], can_decide: ["research"], cannot_decide: [] },
      { council_id: "Root", parents: [], can_decide: ["research"], cannot_decide: [] }],
    routes: [{ source_council_id: "Council", target_council_id: "Peer", kind: "PEER_REVIEW" },
      { source_council_id: "Council", target_council_id: "Root", kind: "ESCALATION" },
      { source_council_id: "Peer", target_council_id: "Council", kind: "PEER_REVIEW" },
      { source_council_id: "Root", target_council_id: "Council", kind: "DELEGATION" }], authority_effect: "None" };
}

function meeting(value = jurisdiction()) {
  return { session_id: "meeting", topic: "Declared scope only", status: "CONVENED", storage_revision: 1,
    context: { council_id: "Council", roster_revision: "roster-1", seats: [
      { seat_id: "seat", weight: [1, 1], role: "VOTER", recused: false }], motion_id: "motion-1", motion_revision: 1,
      motion_digest: "a".repeat(64), evidence_digest: "b".repeat(64), contract_digest: "c".repeat(64),
      policy_id: "standard-proposal-v1", ...(value === undefined ? {} : { jurisdiction: value }) },
    context_digest: "d".repeat(64), motion_text: "Exact supplied motion", ballots: [], outcome: "NO_QUORUM",
    decree: null, rejection: null, no_quorum_close: null, authority_effect: "None",
    statements: { provenance: "CONFIGURED_CREDENTIAL_AT_ADMISSION", legal_identity_verification: "UNVERIFIED",
      current_grant_validity: "NOT_RECHECKED", authority_effect: "None", entries: [] } };
}

function response(payload, status = 200) { return { ok: status < 400, status, json: async () => payload }; }

function appeal() {
  const source = meeting(); source.context.appeal_binding = "e".repeat(64);
  source.appeal_link = { schema: "oegov-council-appeal-v1", authority_effect: "None",
    child_context_digest: source.context_digest, source_snapshot_digest: "f".repeat(64),
    command: { child_session_id: source.session_id, route_kind: "ESCALATION",
      reason: "Read the original dissent", new_evidence_text: "Exact new evidence λ\r\n<img src=x onerror=bad()>\r" },
    evidence_text: '{"schema":"oegov-appeal-evidence-v1"}',
    source: { session_id: "prior-meeting", status: "REJECTED", receipt_digest: "a".repeat(64),
      statements: { entries: [{ statement: { text: "Original dissent λ\r\n" } }] },
      original_evidence: { content_status: "REFERENCE_ONLY", digest: "b".repeat(64) } } };
  return source;
}

test("appeal readback retains exact new evidence and complete source custody as literal text", async () => {
  const source = appeal(); const ui = view(async () => response(source));
  await ui.open();
  const text = ui.get("decision-record").textContent;
  assert.ok(text.includes(source.appeal_link.command.new_evidence_text));
  assert.ok(text.includes(JSON.stringify(source.appeal_link, null, 2)));
  assert.match(text, /source decision remains unchanged/i);
  assert.match(text, /human identity is not established/i);
  assert.equal(ui.get("statement-form").hidden, false, "A bound context remains discussable");
});

test("appeal readback warns when immutable context has lost its link", async () => {
  const source = appeal(); source.appeal_link = null;
  const ui = view(async () => response(source)); await ui.open();
  assert.match(ui.get("decision-record").textContent, /appeal provenance is incomplete/i);
  assert.equal(ui.get("statement-form").hidden, true);
});

test("appeal source signed integers outside browser range never appear as exact retained JSON", async () => {
  const source = appeal();
  source.appeal_link.source.statements.entries[0].statement.expected_storage_revision = JSON.parse("9007199254740993");
  const ui = view(async () => response(source)); await ui.open();
  const text = ui.get("decision-record").textContent;
  assert.match(text, /exact structured appeal unavailable/i);
  assert.match(text, /Exact integer unavailable in this browser/);
  assert.doesNotMatch(text, /Full retained appeal|900719925474099[23]/);
  assert.ok(text.includes(source.appeal_link.command.new_evidence_text));
  assert.ok(text.includes("Original dissent"));
});

test("no-quorum appeal does not offer the provenance-dropping resumption form", async () => {
  const source = appeal(); source.status = "CLOSED_NO_QUORUM";
  source.no_quorum_close = { receipt_digest: "b".repeat(64) };
  const ui = view(async () => response(source), true); await ui.open();
  assert.equal(ui.get("resume-form").hidden, true);
});

test("an explicit null appeal binding is not an ordinary context", async () => {
  const source = appeal(); source.context.appeal_binding = null;
  const ui = view(async () => response(source)); await ui.open();
  assert.equal(ui.get("statement-form").hidden, true);
});
function view(fetcher, configured = false) {
  const nodes = new Map();
  const element = () => ({ value: "", textContent: "", children: [], disabled: false, handlers: {},
    addEventListener(name, handler) { this.handlers[name] = handler; },
    replaceChildren(...children) { this.children = children; },
    appendChild(child) { this.children.push(child); },
    set innerHTML(_) { assert.fail("Jurisdiction must use literal DOM text"); } });
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) nodes.set(id, element()); return nodes.get(id);
  } };
  bindDecisionView(doc, fetcher);
  if (configured) bindConfiguredMeetings(doc, fetcher);
  const get = id => doc.getElementById(id);
  get("decision-session").value = "meeting"; get("decision-token").value = "read-credential";
  return { get, open: () => get("decision-form").handlers.submit({ preventDefault() {} }) };
}

test("scoped meeting retains full jurisdiction and permits authenticated statement submission", async () => {
  const source = meeting(); const sent = [];
  const statement = { schema: "oegov-council-statement-v1", session_id: source.session_id,
    context_digest: source.context_digest, principal_id: "speaker", seat_id: "seat", grant_id: "purpose-grant",
    expected_storage_revision: 1, request_id: "statement-1", kind: "QUESTION", text: "What evidence supports it?",
    evidence_digest: null, reply_to_request_id: null, signature: "e".repeat(64) };
  const saved = structuredClone(source); saved.storage_revision++;
  saved.statements.entries.push({ sequence: 1, statement, statement_digest: "f".repeat(64) });
  const ui = view(async (_, options) => {
    if (options.method) sent.push(JSON.parse(options.body));
    return response(options.method ? saved : source);
  });
  await ui.open();
  assert.equal(ui.get("statement-form").hidden, false);
  const text = ui.get("decision-record").textContent;
  assert.ok(text.includes(JSON.stringify(source.context.jurisdiction, null, 2)));
  assert.match(text, /declared scope/i); assert.match(text, /does not.*classify|not.*classification/i);
  ui.get("statement-command").value = JSON.stringify(statement); ui.get("statement-token").value = "fresh-credential";
  await ui.get("statement-form").handlers.submit({ preventDefault() {} });
  assert.deepEqual(sent, [statement]);
  assert.equal(ui.get("decision-record").textContent, decisionText(saved));
});

const malformed = [
  ["explicit null", source => { source.context.jurisdiction = null; }],
  ["unknown field", source => { source.context.jurisdiction.authorized = true; }],
  ["unknown schema", source => { source.context.jurisdiction.schema += "-future"; }],
  ["authority claim", source => { source.context.jurisdiction.authority_effect = "Execute"; }],
  ["unsafe scope ID", source => { source.context.jurisdiction.motion_scope = "research\n"; }],
  ["selected council absent", source => { source.context.council_id = "Absent"; }],
  ["duplicate council", source => { source.context.jurisdiction.councils.push(source.context.jurisdiction.councils[2]); }],
  ["unsorted councils", source => { source.context.jurisdiction.councils.reverse(); }],
  ["dangling parent", source => { source.context.jurisdiction.councils[0].parents = ["Absent"]; }],
  ["self parent", source => { source.context.jurisdiction.councils[0].parents = ["Council"]; }],
  ["parent cycle", source => { source.context.jurisdiction.councils[2].parents = ["Council"]; }],
  ["unclosed peer parent", source => { source.context.jurisdiction.councils[1].parents = ["Absent"]; }],
  ["duplicate scopes", source => { source.context.jurisdiction.councils[0].can_decide = ["research", "research"]; }],
  ["ambiguous scope", source => { source.context.jurisdiction.councils[0].cannot_decide = ["research"]; }],
  ["unsorted scopes", source => { source.context.jurisdiction.councils[0].can_decide = ["z", "a"]; }],
  ["scope capacity", source => { source.context.jurisdiction.councils[0].can_decide = Array.from({ length: 129 }, (_, i) => `s${String(i).padStart(3, "0")}`); }],
  ["node capacity", source => { source.context.jurisdiction.councils = Array.from({ length: 129 }, (_, i) => ({ council_id: `N${String(i).padStart(3, "0")}`, parents: [], can_decide: [], cannot_decide: [] })); }],
  ["route capacity", source => { source.context.jurisdiction.routes = Array(1025).fill(source.context.jurisdiction.routes[0]); }],
  ["unknown route", source => { source.context.jurisdiction.routes[0].kind = "APPEAL"; }],
  ["self route", source => { source.context.jurisdiction.routes[0].target_council_id = "Council"; }],
  ["dangling route", source => { source.context.jurisdiction.routes[0].target_council_id = "Absent"; }],
  ["duplicate route", source => { source.context.jurisdiction.routes.splice(0, 0, source.context.jurisdiction.routes[0]); }],
  ["unsorted routes", source => { source.context.jurisdiction.routes.reverse(); }],
  ["escalation to peer", source => { source.context.jurisdiction.routes = [{ source_council_id: "Council", target_council_id: "Peer", kind: "ESCALATION" }]; }],
  ["skipped parent", source => { source.context.jurisdiction.councils[0].parents = ["Peer"]; }],
  ["backward delegation", source => { source.context.jurisdiction.routes = [{ source_council_id: "Council", target_council_id: "Root", kind: "DELEGATION" }]; }],
  ["peer is ancestor", source => { source.context.jurisdiction.routes = [{ source_council_id: "Council", target_council_id: "Root", kind: "PEER_REVIEW" }]; }],
  ["peer is descendant", source => { source.context.jurisdiction.routes = [{ source_council_id: "Root", target_council_id: "Council", kind: "PEER_REVIEW" }]; }],
];
for (const [name, mutate] of malformed) {
  test(`malformed jurisdiction disables submissions: ${name}`, async () => {
    const source = meeting(); mutate(source); let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(source); });
    await ui.open();
    assert.equal(ui.get("statement-form").hidden, true);
    assert.equal(ui.get("no-quorum-form").hidden, true);
    assert.match(ui.get("decision-record").textContent, /Jurisdiction is malformed/);
    await ui.get("statement-form").handlers.submit({ preventDefault() {} });
    assert.equal(posts, 0);
  });
}

test("legacy omission stays usable and is displayed as unspecified", async () => {
  const source = meeting(); delete source.context.jurisdiction;
  const ui = view(async () => response(source)); await ui.open();
  assert.equal(ui.get("statement-form").hidden, false);
  assert.match(ui.get("decision-record").textContent, /Jurisdiction: unspecified/);
});

test("denied scope still permits discussion and no-quorum closure", async () => {
  const source = meeting(); source.context.jurisdiction.motion_scope = "deployment";
  const ui = view(async () => response(source)); await ui.open();
  assert.equal(ui.get("statement-form").hidden, false);
  assert.equal(ui.get("no-quorum-form").hidden, false);
});

test("typed peer and reverse routes can cycle while parent hierarchy remains acyclic", async () => {
  const source = meeting();
  source.context.jurisdiction.routes.push({ source_council_id: "Root", target_council_id: "Peer", kind: "ORTHOGONAL" });
  const ui = view(async () => response(source)); await ui.open();
  assert.equal(ui.get("statement-form").hidden, false);
});

function profile(source) {
  const { motion_id, motion_revision, motion_digest, evidence_digest, ...configuration } = source.context;
  return { profile_id: "profile-1", profile_digest: "1".repeat(64), ...structuredClone(configuration) };
}
async function choose(ui, selected) {
  ui.get("configured-token").value = "catalog-credential";
  await ui.get("configured-load").handlers.click();
  ui.get("configured-profile").value = selected.profile_id;
  ui.get("configured-profile").handlers.change();
}

test("configured catalog shows full jurisdiction and cannot select malformed topology", async () => {
  const valid = profile(meeting()), invalid = structuredClone(valid); invalid.profile_id = "invalid";
  invalid.jurisdiction.councils[0].parents = ["Absent"];
  const ui = view(async () => response({ profiles: [valid, invalid] }), true);
  await choose(ui, valid);
  assert.equal(ui.get("configured-create").disabled, false);
  assert.ok(ui.get("configured-profile-summary").textContent.includes(JSON.stringify(valid.jurisdiction, null, 2)));
  ui.get("configured-profile").value = invalid.profile_id; ui.get("configured-profile").handlers.change();
  assert.equal(ui.get("configured-create").disabled, true);
  assert.match(ui.get("configured-profile-summary").textContent, /Jurisdiction is malformed/);
});

for (const mode of ["same", "different", "removed"]) {
  test(`resumption selection requires identical jurisdiction: ${mode}`, async () => {
    const source = meeting(); source.status = "CLOSED_NO_QUORUM"; source.no_quorum_close = { receipt_digest: "2".repeat(64) };
    const selected = profile(source);
    if (mode === "different") selected.jurisdiction.topology_revision = "changed";
    if (mode === "removed") delete selected.jurisdiction;
    const ui = view(async url => response(url.endsWith("/profiles") ? { profiles: [selected] } : source), true);
    await choose(ui, selected); await ui.open();
    assert.equal(ui.get("resume-create").disabled, mode !== "same");
  });
}

test("a resumption response cannot replace the frozen jurisdiction while retaining all link pins", async () => {
  const source = meeting(); source.status = "CLOSED_NO_QUORUM"; source.no_quorum_close = { receipt_digest: "2".repeat(64) };
  const selected = profile(source); const child = meeting(); child.session_id = "child";
  child.context.jurisdiction.topology_revision = "changed";
  const ui = view(async (url, options) => {
    if (url.endsWith("/profiles")) return response({ profiles: [selected] });
    if (!options.method) return response(source);
    const body = JSON.parse(options.body);
    child.resumption_link = { ...body, source_session_id: source.session_id, child_context_digest: child.context_digest };
    return response(child, 201);
  }, true);
  await choose(ui, selected); await ui.open();
  ui.get("resume-session").value = child.session_id; ui.get("resume-request-id").value = "resume-1";
  ui.get("resume-token").value = "fresh";
  await ui.get("resume-form").handlers.submit({ preventDefault() {} });
  assert.equal(ui.get("decision-record").textContent, decisionText(source));
  assert.match(ui.get("resume-message").textContent, /could not be confirmed/);
});

for (const substituted of [false, true]) {
  test(`configured creation retains the selected frozen jurisdiction: substitution=${substituted}`, async () => {
    const created = meeting(), selected = profile(created);
    if (substituted) created.context.jurisdiction.topology_revision = "changed";
    const ui = view(async (_, options) => options.method ? response(created, 201) : response({ profiles: [selected] }), true);
    await choose(ui, selected);
    for (const [id, value] of Object.entries({ session: "meeting", topic: "Declared scope only", "motion-id": "motion-1",
      "motion-revision": "1", "motion-text": "Exact supplied motion", evidence: "b".repeat(64), token: "fresh" }))
      ui.get(`configured-${id}`).value = value;
    await ui.get("configured-form").handlers.submit({ preventDefault() {} });
    assert.equal(ui.get("decision-record").textContent, substituted ? "" : decisionText(created));
    assert.match(ui.get("configured-message").textContent, substituted ? /could not be confirmed/ : /Meeting created/);
  });
}

test("a scoped resolved claim outside its declared permission does not enable signed history submission", async () => {
  const source = meeting(); source.context.jurisdiction.motion_scope = "deployment";
  source.status = "RESOLVED"; source.outcome = "SUPPORTED_PROPOSAL";
  source.ballots = [{ seat_id: "seat", principal_id: "speaker", choice: "AYE" }];
  source.decree = { text: source.motion_text, receipt_digest: "e".repeat(64) };
  const ui = view(async () => response(source)); await ui.open();
  assert.equal(ui.get("statement-form").hidden, true);
});
