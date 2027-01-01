"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { createHash, createHmac } = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const { bindDecisionView, decisionText } = require("../../frontend/web_ui/council_decisions.js");

function canonical(value) {
  const sort = item => Array.isArray(item) ? item.map(sort) : item && typeof item === "object"
    ? Object.fromEntries(Object.keys(item).sort().map(key => [key, sort(item[key])])) : item;
  return JSON.stringify(sort(value)).replace(/[\u007f-\uffff]/g, char => `\\u${char.charCodeAt(0).toString(16).padStart(4, "0")}`);
}
function hash(value) { return createHash("sha256").update(canonical(value)).digest("hex"); }
function response(status, payload) { return { ok: status >= 200 && status < 300, status, json: async () => payload }; }
function deferred() { let resolve; const promise = new Promise(yes => { resolve = yes; }); return { promise, resolve }; }

function meeting(changes = {}) {
  const context = { council_id: "LogosTechne", roster_revision: "statement-roster",
    seats: [{ seat_id: "A", weight: [1, 1], role: "VOTER", recused: false },
      { seat_id: "B", weight: [1, 1], role: "VOTER", recused: false },
      { seat_id: "observer", weight: [0, 1], role: "OBSERVER", recused: false },
      { seat_id: "recused", weight: [1, 1], role: "VOTER", recused: true }],
    motion_id: "motion-1", motion_revision: 1, motion_digest: createHash("sha256").update("Exact motion λ").digest("hex"),
    evidence_digest: "e".repeat(64), contract_digest: "c".repeat(64), policy_id: "standard-proposal-v1" };
  const contextDigest = hash({ context, policy: { id: "standard-proposal-v1",
    quorum: "2 * participating_weight > seated_voting_weight", approval: "2 * aye_weight > participating_weight",
    abstentions: "participate without affirmative weight", recusals: "cannot vote; retain seated voting weight", authority_effect: "None" } });
  return { session_id: "statement/../session", topic: "A frozen discussion", status: "CONVENED", storage_revision: 1,
    context, context_digest: contextDigest, motion_text: "Exact motion λ", ballots: [], outcome: "NO_QUORUM",
    decree: null, rejection: null, no_quorum_close: null, authority_effect: "None",
    statements: { provenance: "CONFIGURED_CREDENTIAL_AT_ADMISSION", legal_identity_verification: "UNVERIFIED",
      current_grant_validity: "NOT_RECHECKED", authority_effect: "None", entries: [] }, ...changes };
}

function statement(record, changes = {}) {
  const payload = { schema: "oegov-council-statement-v1", session_id: record.session_id, context_digest: record.context_digest,
    principal_id: "speaker-A", seat_id: "A", grant_id: "statement-grant-A", expected_storage_revision: record.storage_revision,
    request_id: "statement-once", kind: "EVIDENCE", text: "Exact λ 😀 evidence\r\n<script>literal()</script>\rtail",
    evidence_digest: "f".repeat(64), reply_to_request_id: null, ...changes };
  // Host-only fixture preparation. The key and signing function never enter the browser binder.
  return { ...payload, signature: createHmac("sha256", "host-only-statement-fixture-key-1234567890")
    .update(canonical(payload)).digest("hex") };
}

function retained(record, signed = statement(record)) {
  const next = structuredClone(record);
  next.storage_revision++;
  next.statements.entries.push({ sequence: next.statements.entries.length + 1, statement: structuredClone(signed), statement_digest: hash(signed) });
  return next;
}

function view(fetcher) {
  const nodes = new Map();
  function element() {
    return { value: "", textContent: "", disabled: false, children: [], handlers: {},
      addEventListener(event, handler) { this.handlers[event] = handler; },
      replaceChildren(...children) { this.children = children; },
      set innerHTML(value) { assert.fail("Statement text and signed commands must use literal sinks"); } };
  }
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) {
      const node = element();
      if (id === "statement-command") {
        let text = "";
        Object.defineProperty(node, "value", { get: () => text,
          set: value => { text = String(value).replace(/\r\n?/g, "\n"); } });
      }
      nodes.set(id, node);
    }
    return nodes.get(id);
  } };
  bindDecisionView(doc, fetcher);
  const get = id => doc.getElementById(id);
  get("decision-session").value = meeting().session_id; get("decision-token").value = "operator-token";
  return { get, open: () => get("decision-form").handlers.submit({ preventDefault() {} }),
    submit() {
      const handler = get("statement-form").handlers.submit;
      assert.equal(typeof handler, "function", "The attributed statement form must be bound");
      return handler({ preventDefault() {} });
    } };
}

function fill(ui, signed, token = "fresh-operator-token") {
  ui.get("statement-token").value = token;
  ui.get("statement-command").value = typeof signed === "string" ? signed : JSON.stringify(signed, null, 2);
}

test("statement public binder submits a host-prepared signed command without a client signer", async () => {
  const record = meeting(), signed = statement(record), saved = retained(record, signed), sent = [];
  const ui = view(async (_, options) => {
    if (options.method) sent.push(JSON.parse(options.body));
    return response(200, options.method ? saved : record);
  });
  await ui.open(); fill(ui, signed); await ui.submit();
  assert.deepEqual(sent, [signed]);
  assert.equal(ui.get("decision-record").textContent, decisionText(saved));
});

function transport(options, token) {
  assert.equal(options.method, "POST");
  assert.equal(options.headers.Authorization, `Bearer ${token}`);
  assert.equal(options.headers["Content-Type"], "application/json");
  assert.equal(options.mode, "same-origin"); assert.equal(options.credentials, "omit");
  assert.equal(options.cache, "no-store"); assert.equal(options.redirect, "error");
}

test("all four statement kinds use exact encoded query transport and preserve literal signed values", async () => {
  let record = meeting(); const sent = []; let reads = 0;
  const ui = view(async (url, options) => {
    if (!options.method) { reads++; return response(200, record); }
    transport(options, "fresh-operator-token");
    assert.equal(url, "/api/councils/meetings/statements?session_id=statement%2F..%2Fsession");
    assert.equal(ui.get("statement-token").value, "");
    const body = JSON.parse(options.body); assert.equal(Object.keys(body).length, 13); sent.push(body);
    record = retained(record, body); return response(200, record);
  });
  await ui.open();
  for (const kind of ["EVIDENCE", "QUESTION", "OPPOSITION", "REPLY"]) {
    const signed = statement(record, { request_id: `statement-${kind}`, kind,
      evidence_digest: kind === "EVIDENCE" ? "e".repeat(64) : null,
      reply_to_request_id: kind === "REPLY" ? "statement-QUESTION" : null });
    fill(ui, signed); await ui.submit();
    assert.deepEqual(sent.at(-1), signed);
  }
  assert.equal(sent.length, 4); assert.equal(reads, 1);
  assert.equal(ui.get("decision-record").textContent, decisionText(record));
  assert.ok(ui.get("decision-record").textContent.includes("<script>literal()</script>"));
  assert.match(ui.get("decision-record").textContent, /UNVERIFIED|unverified/);
});

test("observer and recused seats may submit statements without acquiring vote weight", async () => {
  for (const seat of ["observer", "recused"]) {
    const record = meeting(), signed = statement(record, { seat_id: seat, principal_id: `speaker-${seat}`,
      grant_id: `statement-${seat}`, kind: "OPPOSITION", evidence_digest: null }), saved = retained(record, signed);
    let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, options.method ? saved : record); });
    await ui.open(); fill(ui, signed); await ui.submit();
    assert.equal(posts, 1); assert.equal(ui.get("decision-record").textContent, decisionText(saved));
    assert.deepEqual(saved.ballots, []); assert.equal(saved.outcome, "NO_QUORUM");
  }
});

test("strict flat JSON refuses duplicate escaped names containers coercion and altered integer lexemes", async () => {
  const record = meeting(), signed = statement(record), raw = JSON.stringify(signed); let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
  await ui.open();
  const missing = { ...signed }; delete missing.reply_to_request_id;
  const invalid = ["not-json", "null", "[]", JSON.stringify([signed]), JSON.stringify(missing),
    JSON.stringify({ ...signed, authority_effect: "Execute" }), JSON.stringify({ ...signed, signature: {} }),
    JSON.stringify({ ...signed, expected_storage_revision: true }), JSON.stringify({ ...signed, expected_storage_revision: "1" }),
    ...["1.0", "1e0", "1.0000000000000001", "0", "-1", "9007199254740992", "NaN", "Infinity"]
      .map(value => raw.replace('"expected_storage_revision":1', `"expected_storage_revision":${value}`)),
    ...['"kind":"QUESTION",', '"kind":{},', '"kind":[],', '"k\\u0069nd":"QUESTION",']
      .map(prefix => "{" + prefix + raw.slice(1)),
  ];
  for (const bad of invalid) {
    fill(ui, bad); await ui.submit(); assert.equal(posts, 0, bad.slice(0, 120));
    assert.equal(ui.get("statement-token").value, "");
  }
});

test("JSON-looking statement text and escaped CRLF survive intake without false duplicate-key rejection", async () => {
  const record = meeting(), signed = statement(record, {
    text: 'Literal "kind":{}, "signature": "not-a-field"; {"expected_storage_revision":1.0}\r\n' +
      'Backslash \\ quote " array [] and {"k\\u0069nd":"QUESTION"}\rtail λ 😀',
  });
  let sent;
  const ui = view(async (_, options) => {
    if (options.method) sent = options.body;
    return response(200, options.method ? retained(record, signed) : record);
  });
  await ui.open(); fill(ui, JSON.stringify(signed, null, 2).replace(/\n/g, "\r\n")); await ui.submit();
  assert.deepEqual(JSON.parse(sent), signed);
  assert.equal(JSON.parse(sent).text, signed.text);
  assert.equal(ui.get("decision-record").textContent, decisionText(retained(record, signed)));
});

test("intake enforces selected scope exact revision seat nullable fields and text byte limit", async () => {
  const record = meeting(), signed = statement(record); let posts = 0;
  const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
  await ui.open();
  const changes = [{ schema: "other" }, { session_id: "another-session" }, { context_digest: "a".repeat(64) },
    { context_digest: record.context_digest + "\n" }, { expected_storage_revision: 2 }, { seat_id: "absent-seat" },
    { principal_id: "principal\n" }, { request_id: "invalid?query" }, { grant_id: "grant " },
    { signature: "A".repeat(64) }, { kind: "VOTE" }, { evidence_digest: null },
    { kind: "REPLY", reply_to_request_id: null }, { kind: "REPLY", reply_to_request_id: "statement-once" },
    { kind: "QUESTION", reply_to_request_id: "other" },
    ...["", " \n", "\ud800", "é".repeat(4097)].map(text => ({ text }))];
  for (const change of changes) {
    fill(ui, { ...signed, ...change }); await ui.submit(); assert.equal(posts, 0, JSON.stringify(change).slice(0, 90));
  }
});

test("exact 8192-byte text and 65536-byte signed input are accepted but one extra input byte is refused", async () => {
  const record = meeting(), signed = statement(record, { text: "é".repeat(4096) });
  const raw = JSON.stringify(signed), padding = " ".repeat(65536 - Buffer.byteLength(raw, "utf8"));
  assert.equal(Buffer.byteLength(signed.text, "utf8"), 8192);
  assert.equal(Buffer.byteLength(padding + raw, "utf8"), 65536);
  let sent;
  const ui = view(async (_, options) => {
    if (options.method) sent = options.body;
    return response(200, options.method ? retained(record, signed) : record);
  });
  await ui.open(); fill(ui, padding + " " + raw); await ui.submit(); assert.equal(sent, undefined);
  fill(ui, padding + raw); await ui.submit(); assert.deepEqual(JSON.parse(sent), signed);
  assert.equal(ui.get("decision-record").textContent, decisionText(retained(record, signed)));
});

test("missing malformed or foreign statement history disables the loaded form", async () => {
  const original = retained(meeting());
  const attacks = [
    record => { delete record.statements; }, record => { record.statements.entries = null; },
    record => { record.statements.provenance = "OPERATOR_REPORTED"; },
    record => { record.statements.legal_identity_verification = "VERIFIED"; },
    record => { record.statements.current_grant_validity = "VALID"; },
    record => { record.statements.authority_effect = "Execute"; },
    record => { record.statements.entries = [null]; },
    record => { record.statements.entries[0].sequence = true; },
    record => { record.statements.entries[0].sequence = 2; },
    record => { record.statements.entries[0].statement_digest = "A".repeat(64); },
    record => { record.statements.entries[0].statement.context_digest = "b".repeat(64); },
    record => { record.statements.entries[0].statement.session_id = "foreign"; },
    record => { record.statements.entries[0].statement.seat_id = "unknown"; },
    record => { record.statements.entries[0].statement.expected_storage_revision = record.storage_revision; },
    record => { record.statements.entries[0].statement.reply_to_request_id = "future"; record.statements.entries[0].statement.kind = "REPLY"; },
    record => { record.statements.entries[0].statement.extra = "unadmitted"; },
    record => { record.context.seats[0].weight = [true, 1]; },
    record => { record.storage_revision = Number.MAX_SAFE_INTEGER + 1; },
    record => { record.status = "UNKNOWN_STATE"; }, record => { record.authority_effect = "Execute"; },
  ];
  for (const attack of attacks) {
    const bad = structuredClone(original); attack(bad); let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, bad); });
    await ui.open(); fill(ui, statement(original, { request_id: "new-request" })); await ui.submit();
    assert.equal(posts, 0, attack.toString()); assert.equal(ui.get("statement-submit").disabled, true, attack.toString());
  }
});

test("reply intake uses backward retained request identity and history rejects duplicate or forward references", async () => {
  const first = statement(meeting(), { kind: "QUESTION", evidence_digest: null });
  const record = retained(meeting(), first), signed = statement(record, { request_id: "reply-once", kind: "REPLY",
    evidence_digest: null, reply_to_request_id: first.request_id }), saved = retained(record, signed);
  let sent;
  const ui = view(async (_, options) => { if (options.method) sent = options.body; return response(200, options.method ? saved : record); });
  await ui.open(); fill(ui, { ...signed, reply_to_request_id: "absent" }); await ui.submit(); assert.equal(sent, undefined);
  fill(ui, signed); await ui.submit(); assert.deepEqual(JSON.parse(sent), signed);
  for (const bad of [
    value => { value.statements.entries[0].statement.kind = "REPLY"; value.statements.entries[0].statement.reply_to_request_id = signed.request_id; },
    value => { value.statements.entries[1].statement.request_id = first.request_id; },
    value => { value.statements.entries[1].statement.expected_storage_revision = first.expected_storage_revision; },
  ]) {
    const malformed = structuredClone(saved); bad(malformed);
    const loaded = view(async () => response(200, malformed)); await loaded.open();
    assert.equal(loaded.get("statement-submit").disabled, true);
  }
});

for (const failure of ["network", "json", "refusal", "foreign-ack"]) {
  test(`uncertain ${failure} pins the original statement bytes with a fresh cleared credential`, async () => {
    const record = meeting(), signed = statement(record), saved = retained(record, signed), sent = [];
    const ui = view(async (_, options) => {
      if (!options.method) return response(200, record);
      sent.push(options.body);
      if (sent.length > 1) { transport(options, "retry-token"); return response(200, saved); }
      if (failure === "network") throw new Error("secret-network-detail");
      if (failure === "json") return { ok: true, status: 200, json: async () => { throw new Error("secret-json-detail"); } };
      if (failure === "refusal") return response(403, { detail: { code: "secret-auth-detail" } });
      return response(200, { ...saved, session_id: "foreign" });
    });
    await ui.open(); fill(ui, signed); await ui.submit();
    assert.equal(sent.length, 1); assert.equal(ui.get("statement-token").value, "");
    assert.ok(ui.get("statement-command").readOnly || ui.get("statement-command").disabled);
    assert.equal(ui.get("decision-record").textContent, decisionText(record));
    assert.doesNotMatch(ui.get("statement-message").textContent, /secret-/);
    fill(ui, statement(record, { text: "script-edited", request_id: "another-key" }), "");
    await ui.submit(); assert.equal(sent.length, 1);
    ui.get("statement-token").value = "retry-token"; await ui.submit();
    assert.equal(sent.length, 2); assert.equal(sent[1], sent[0]); assert.deepEqual(JSON.parse(sent[1]), signed);
    assert.equal(ui.get("statement-token").value, "");
    assert.equal(ui.get("decision-record").textContent, decisionText(saved));
  });
}

for (const delayed of ["fetch", "json"]) {
  test(`busy duplicate submission is suppressed and a new read defeats delayed statement ${delayed}`, async () => {
    const record = meeting(), signed = statement(record), saved = retained(record, signed), wait = deferred();
    const newer = meeting({ session_id: "newer-session" }); let reads = 0, posts = 0;
    const ui = view(async (_, options) => {
      if (!options.method) return response(200, reads++ ? newer : record);
      posts++; return delayed === "fetch" ? wait.promise : { ok: true, status: 200, json: () => wait.promise };
    });
    await ui.open(); fill(ui, signed); const pending = ui.submit(); await Promise.resolve(); await ui.submit();
    assert.equal(posts, 1);
    ui.get("decision-session").value = newer.session_id; ui.get("decision-token").value = "new-read-token"; await ui.open();
    const display = ui.get("decision-record").textContent;
    wait.resolve(delayed === "fetch" ? response(200, saved) : saved); await pending;
    assert.equal(ui.get("decision-record").textContent, display);
    assert.equal(ui.get("statement-token").value, ""); assert.equal(ui.get("statement-command").value, "");
    assert.ok(ui.get("statement-target").textContent.includes(newer.session_id));
  });
}

test("acknowledgement requires exact full signed payload a unique retained record and unchanged frozen source", async () => {
  const record = meeting(), signed = statement(record), saved = retained(record, signed);
  const fieldValues = { schema: "different", session_id: "foreign", context_digest: "a".repeat(64), principal_id: "another-speaker",
    seat_id: "B", grant_id: "another-grant", expected_storage_revision: 2, request_id: "other-request", kind: "OPPOSITION",
    text: "Altered text", evidence_digest: "0".repeat(64), reply_to_request_id: "other-request", signature: "0".repeat(64) };
  const attacks = [
    ...Object.entries(fieldValues).map(([field, value]) => next => {
      next.statements.entries[0].statement[field] = value;
      next.statements.entries[0].statement_digest = hash(next.statements.entries[0].statement);
    }),
    next => { next.session_id = "another"; }, next => { next.context_digest = "b".repeat(64); },
    next => { next.context.motion_id = "foreign-motion"; }, next => { next.motion_text = "foreign text"; },
    next => { next.storage_revision = record.storage_revision; }, next => { next.statements.entries = []; },
    next => { next.statements.entries.push(structuredClone(next.statements.entries[0])); },
    next => { next.statements.provenance = "VERIFIED_IDENTITY"; },
  ];
  for (const attack of attacks) {
    const foreign = structuredClone(saved); attack(foreign); let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, options.method ? foreign : record); });
    await ui.open(); fill(ui, signed); await ui.submit(); assert.equal(posts, 1);
    assert.equal(ui.get("decision-record").textContent, decisionText(record), attack.toString());
    assert.match(ui.get("statement-message").textContent, /confirm|retry/i);
  }
});

test("acknowledgement preserves the old history prefix even when a replacement prefix is structurally valid", async () => {
  const first = statement(meeting()), record = retained(meeting(), first);
  const signed = statement(record, { request_id: "second" }), saved = retained(record, signed);
  const replaced = structuredClone(saved);
  replaced.statements.entries[0].statement.text = "Changed prior statement";
  replaced.statements.entries[0].statement_digest = hash(replaced.statements.entries[0].statement);
  const ui = view(async (_, options) => response(200, options.method ? replaced : record));
  await ui.open(); fill(ui, signed); await ui.submit();
  assert.equal(ui.get("decision-record").textContent, decisionText(record));
});

function closeWithVotes(record) {
  return { ...structuredClone(record), storage_revision: record.storage_revision + 2, status: "RESOLVED",
    ballots: [{ seat_id: "A", principal_id: "voter-A", choice: "AYE" }, { seat_id: "B", principal_id: "voter-B", choice: "AYE" }],
    outcome: "SUPPORTED_PROPOSAL", decree: { text: record.motion_text, receipt_digest: "d".repeat(64) } };
}

test("a successful statement acknowledgement may include later statements voting and closure without demanding an obsolete view", async () => {
  const record = meeting(), signed = statement(record), saved = retained(record, signed);
  const later = statement(saved, { request_id: "later-reply", kind: "REPLY", evidence_digest: null,
    reply_to_request_id: signed.request_id });
  const closed = closeWithVotes(retained(saved, later));
  const ui = view(async (_, options) => response(200, options.method ? closed : record));
  await ui.open(); fill(ui, signed); await ui.submit();
  assert.equal(ui.get("decision-record").textContent, decisionText(closed));
});

for (const impossible of ["RESOLVED without ballots", "CLOSED_NO_QUORUM despite quorum", "REJECTED without quorum"]) {
  test(`advanced statement acknowledgement rejects ${impossible}`, async () => {
    const record = meeting(), signed = statement(record), saved = retained(record, signed);
    const returned = { ...saved, storage_revision: saved.storage_revision + 2 };
    if (impossible === "RESOLVED without ballots") {
      Object.assign(returned, { status: "RESOLVED", outcome: "SUPPORTED_PROPOSAL",
        decree: { text: record.motion_text, receipt_digest: "d".repeat(64) } });
    } else if (impossible === "CLOSED_NO_QUORUM despite quorum") {
      Object.assign(returned, { status: "CLOSED_NO_QUORUM", outcome: "NO_QUORUM",
        ballots: [{ seat_id: "A", principal_id: "voter-A", choice: "AYE" }, { seat_id: "B", principal_id: "voter-B", choice: "AYE" }],
        no_quorum_close: { receipt_digest: "f".repeat(64) } });
    } else {
      Object.assign(returned, { status: "REJECTED", outcome: "REJECTED", rejection: { receipt_digest: "e".repeat(64) } });
    }
    let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, options.method ? returned : record); });
    await ui.open(); fill(ui, signed); await ui.submit(); assert.equal(posts, 1);
    assert.equal(ui.get("decision-record").textContent, decisionText(record));
    assert.match(ui.get("statement-message").textContent, /confirm|retry/i);
  });
}

test("advanced statement acknowledgement accepts exact fractional support with abstention and retained recused weight", async () => {
  const record = meeting();
  record.context.seats.find(seat => seat.seat_id === "A").weight = [2, 3];
  record.context.seats.find(seat => seat.seat_id === "B").weight = [1, 3];
  record.context.seats.find(seat => seat.seat_id === "recused").weight = [1, 2];
  record.context_digest = hash({ context: record.context, policy: { id: "standard-proposal-v1",
    quorum: "2 * participating_weight > seated_voting_weight", approval: "2 * aye_weight > participating_weight",
    abstentions: "participate without affirmative weight", recusals: "cannot vote; retain seated voting weight", authority_effect: "None" } });
  const signed = statement(record), saved = closeWithVotes(retained(record, signed));
  saved.ballots.find(ballot => ballot.seat_id === "B").choice = "ABSTAIN";
  // Participation=1 > (3/2)/2, and AYE=2/3 > 1/2; the recused half-seat remains in the electorate.
  const ui = view(async (_, options) => response(200, options.method ? saved : record));
  await ui.open(); fill(ui, signed); await ui.submit();
  assert.equal(ui.get("decision-record").textContent, decisionText(saved));
});

test("acknowledgement preserves existing ballot identities while allowing newly admitted seats and reordered summaries", async () => {
  const record = meeting({ status: "DELIBERATING", storage_revision: 2,
    ballots: [{ seat_id: "A", principal_id: "voter-A", choice: "AYE" }] });
  const signed = statement(record), saved = closeWithVotes(retained(record, signed));
  saved.ballots.reverse();
  for (const attack of [null, value => { value.ballots.find(ballot => ballot.seat_id === "A").principal_id = "replacement"; },
    value => { value.ballots.find(ballot => ballot.seat_id === "A").choice = "NAY"; },
    value => { value.ballots = value.ballots.filter(ballot => ballot.seat_id !== "A"); }]) {
    const returned = structuredClone(saved); attack?.(returned);
    const ui = view(async (_, options) => response(200, options.method ? returned : record));
    await ui.open(); fill(ui, signed); await ui.submit();
    assert.equal(ui.get("decision-record").textContent, decisionText(attack ? record : saved));
    if (attack) assert.match(ui.get("statement-message").textContent, /confirm|retry/i);
  }
});

for (const status of ["RESOLVED", "REJECTED", "CLOSED_NO_QUORUM", "VETOED"]) {
  test(`historical ${status} replay cannot replace terminal outcome receipts or ballots`, async () => {
    const initial = meeting(), signed = statement(initial);
    const record = closeWithVotes(retained(initial, signed)); record.status = status;
    if (status !== "RESOLVED") record.decree = null;
    if (status === "REJECTED") {
      record.outcome = "REJECTED"; record.rejection = { receipt_digest: "e".repeat(64) };
      record.ballots = record.ballots.map(ballot => ({ ...ballot, choice: "NAY" }));
    } else if (status === "CLOSED_NO_QUORUM") {
      record.outcome = "NO_QUORUM"; record.ballots = [];
      record.no_quorum_close = { receipt_digest: "f".repeat(64) };
    }
    const changes = [value => { value.status = "CONVENED"; },
      value => { value.outcome = value.outcome === "NO_QUORUM" ? "REJECTED" : "NO_QUORUM"; },
      value => { value.decree = value.decree ? { ...value.decree, receipt_digest: "0".repeat(64) }
        : { text: value.motion_text, receipt_digest: "0".repeat(64) }; },
      value => { value.rejection = value.rejection ? { receipt_digest: "0".repeat(64) } : { receipt_digest: "e".repeat(64) }; },
      value => { value.no_quorum_close = value.no_quorum_close ? { receipt_digest: "0".repeat(64) } : { receipt_digest: "f".repeat(64) }; },
      value => { value.ballots = value.ballots.length ? [] : [{ seat_id: "A", principal_id: "voter-A", choice: "AYE" }]; }];
    for (const change of [null, ...changes]) {
      const returned = structuredClone(record); change?.(returned);
      let posts = 0;
      const ui = view(async (_, options) => { if (options.method) posts++; return response(200, options.method ? returned : record); });
      await ui.open(); fill(ui, signed); await ui.submit(); assert.equal(posts, 1);
      assert.equal(ui.get("decision-record").textContent, decisionText(record));
      if (change) assert.match(ui.get("statement-message").textContent, /confirm|retry/i);
      else assert.doesNotMatch(ui.get("statement-message").textContent, /not confirmed|retry/i);
    }
  });
}

test("exact historical signed commands replay at closure capacity and maximum safe revision", async () => {
  let record = meeting(); const first = statement(record);
  for (let index = 0; index < 256; index++) record = retained(record,
    index ? statement(record, { request_id: `statement-${index}`, kind: "QUESTION", evidence_digest: null }) : first);
  record = closeWithVotes(record); record.storage_revision = Number.MAX_SAFE_INTEGER;
  const sent = []; let reads = 0;
  const ui = view(async (_, options) => {
    if (options.method) sent.push(options.body); else reads++;
    return response(200, record);
  });
  await ui.open(); assert.equal(ui.get("statement-submit").disabled, false);
  fill(ui, first); await ui.submit(); assert.deepEqual(sent.map(JSON.parse), [first]);
  assert.equal(JSON.parse(sent[0]).text, first.text); assert.equal(reads, 1);
  for (const changed of [{ ...first, signature: "0".repeat(64) }, { ...first, text: "changed" },
    statement(record, { request_id: "fresh-request" })]) {
    fill(ui, changed); await ui.submit(); assert.equal(sent.length, 1);
  }
});

test("open fresh statements refuse capacity and unsafe successors independently of terminal status", async () => {
  for (const limitation of ["revision", "capacity"]) {
    let record = meeting();
    if (limitation === "revision") record.storage_revision = Number.MAX_SAFE_INTEGER;
    else for (let index = 0; index < 256; index++) record = retained(record, statement(record, { request_id: `key-${index}` }));
    let posts = 0;
    const ui = view(async (_, options) => { if (options.method) posts++; return response(200, record); });
    await ui.open(); fill(ui, statement(record, { request_id: "fresh-request" })); await ui.submit(); assert.equal(posts, 0);
  }
  const record = meeting({ storage_revision: Number.MAX_SAFE_INTEGER - 1 }), signed = statement(record), saved = retained(record, signed);
  const ui = view(async (_, options) => response(200, options.method ? saved : record));
  await ui.open(); fill(ui, signed); await ui.submit(); assert.equal(ui.get("decision-record").textContent, decisionText(saved));
});

test("statement form markup and binder keep host credentials out of persistent storage and literal text out of HTML sinks", async () => {
  const html = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/decisions.html"), "utf8");
  const css = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/style.css"), "utf8");
  const form = html.match(/<form\b[^>]*id="statement-form"[^>]*>[\s\S]*?<\/form>/)?.[0];
  assert.ok(form); assert.match(form.split(">")[0], /\bhidden\b/);
  for (const id of ["token", "command", "target", "submit", "message"]) assert.ok(form.includes(`id="statement-${id}"`), id);
  assert.match(form, /host.prepared|signed.*host|host.*signed/i);
  assert.match(form, /no.*sign|does not.*sign|signing key/i);
  assert.doesNotMatch(form, /\bon(?:click|submit|change|input)\s*=/i);
  assert.match(css, /#statement-form\[hidden\]/);
  const descriptors = new Map();
  for (const name of ["localStorage", "sessionStorage"]) {
    descriptors.set(name, Object.getOwnPropertyDescriptor(globalThis, name));
    Object.defineProperty(globalThis, name, { configurable: true, get() { assert.fail("No persistent credential storage"); } });
  }
  try {
    const record = meeting(), signed = statement(record);
    const ui = view(async (_, options) => response(200, options.method ? retained(record, signed) : record));
    await ui.open(); fill(ui, signed); await ui.submit();
    assert.equal(ui.get("statement-token").value, "");
    assert.equal(ui.get("decision-record").textContent, decisionText(retained(record, signed)));
  } finally {
    for (const [name, descriptor] of descriptors) {
      if (descriptor) Object.defineProperty(globalThis, name, descriptor); else delete globalThis[name];
    }
  }
});
