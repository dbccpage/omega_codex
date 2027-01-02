"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { bindDecisionView, bindSessionDirectory } = require("../../frontend/web_ui/council_decisions.js");

function view(fetcher) {
  const nodes = new Map();
  function element(tagName = "input") {
    const handlers = new Map();
    return {
      tagName: tagName.toUpperCase(), value: "", textContent: "", disabled: false, children: [],
      addEventListener(event, handler) { handlers.set(event, handler); },
      replaceChildren(...children) { this.children = children; },
      appendChild(child) { this.children.push(child); return child; },
      dispatch(event) {
        const handler = handlers.get(event);
        assert.equal(typeof handler, "function", `${this.tagName} must bind ${event}`);
        return handler({ preventDefault() {} });
      },
      set innerHTML(value) { assert.fail("Directory metadata must not become HTML"); },
    };
  }
  const doc = { createElement: element,
    getElementById(id) {
      if (!nodes.has(id)) nodes.set(id, element());
      return nodes.get(id);
    } };
  bindDecisionView(doc, fetcher);
  return { get: id => doc.getElementById(id),
    load: () => doc.getElementById("directory-form").dispatch("submit"),
    next: () => doc.getElementById("directory-next").dispatch("click"),
    open: () => doc.getElementById("decision-form").dispatch("submit"),
    fixture: () => doc.getElementById("fixture-form").dispatch("submit"),
    close: () => doc.getElementById("no-quorum-form").dispatch("submit") };
}

function response(payload, status = 200) {
  return { ok: status >= 200 && status < 300, status, json: async () => payload };
}

test("decision view binds and exports the authenticated session directory", async () => {
  assert.equal(typeof bindSessionDirectory, "function", "The session directory binder must be exported");
  const ui = view(async () => response({ items: [], next_cursor: null, authority_effect: "None" }));
  ui.get("directory-token").value = "directory-token";
  await ui.load();
  assert.equal(ui.get("directory-next").disabled, true);
});

const ITEM = { session_id: "meeting/a:1", council_name: "<script>council()</script>",
  topic: "  <img src=x onerror=topic()> λ / café / cafe\u0301  ", storage_revision: 4 };

function page(items = [ITEM], next_cursor = null) {
  return { items, next_cursor, authority_effect: "None" };
}

function deferred() {
  let resolve;
  const promise = new Promise(accept => { resolve = accept; });
  return { promise, resolve };
}

function descendants(node) {
  return [node, ...node.children.flatMap(descendants)];
}

function text(node) {
  return descendants(node).map(item => item.textContent).join("\n");
}

function rows(ui) {
  return ui.get("directory-list").children;
}

function rowButton(row) {
  const buttons = descendants(row).filter(node => node.tagName === "BUTTON");
  assert.equal(buttons.length, 1, "Each metadata row needs exactly one explicit selection button");
  return buttons[0];
}

function credential(ui, token = "fresh-directory-token") {
  ui.get("directory-token").value = token;
}

function activeMeeting() {
  return { session_id: "old/meeting", council_name: "Original Council", topic: "Original topic",
    status: "CONVENED", outcome: "NO_QUORUM", authority_effect: "None", motion_text: "Exact unfinished motion",
    storage_revision: 3, context_digest: "a".repeat(64), fixture_observations: [],
    context: { council_id: "Original Council", motion_id: "motion", motion_revision: 1,
      motion_digest: "b".repeat(64), evidence_digest: "c".repeat(64), seats: [] },
    ballots: [], observations: { woland_interjections: [], yeshua_proclamations: [],
      divine_revelations: [], anomalon_postcards: [] }, decree: null, no_quorum_close: null };
}

function transport(options, token) {
  assert.equal(options.method || "GET", "GET");
  assert.deepEqual(options.headers, { Authorization: `Bearer ${token}` });
  assert.equal(options.body, undefined);
  assert.equal(options.cache, "no-store");
  assert.equal(options.credentials, "omit");
  assert.equal(options.redirect, "error");
  assert.equal(options.mode, "same-origin");
}

test("directory loads only on explicit authenticated submit and renders metadata literally", async () => {
  let calls = 0;
  const ui = view(async (url, options) => {
    calls++;
    assert.equal(url, "/api/councils/meetings?limit=20");
    transport(options, "fresh-directory-token");
    assert.equal(ui.get("directory-token").value, "");
    assert.equal(ui.get("directory-load").disabled, true);
    assert.equal(ui.get("directory-next").disabled, true);
    return response(page());
  });
  assert.equal(calls, 0, "Binding must not enumerate sessions");
  await ui.load();
  assert.equal(calls, 0, "An empty credential must not dispatch");
  credential(ui);
  await ui.load();
  assert.equal(calls, 1, "Listing must not open individual decisions");
  assert.equal(rows(ui).length, 1);
  assert.equal(rows(ui)[0].tagName, "LI");
  for (const literal of [ITEM.session_id, ITEM.council_name, ITEM.topic]) {
    assert.ok(text(rows(ui)[0]).includes(literal));
  }
  assert.equal(ui.get("directory-load").disabled, false);
  assert.equal(ui.get("directory-next").disabled, true);
});

test("next page uses only returned cursor with a fresh credential and replaces rows", async () => {
  const nextItem = { ...ITEM, session_id: "meeting/z:2", topic: "Next page only" };
  const calls = [];
  const ui = view(async (url, options) => {
    calls.push(url);
    transport(options, calls.length === 1 ? "first-token" : calls.length === 2 ? "next-token" : "refresh-token");
    assert.equal(ui.get("directory-token").value, "");
    assert.equal(rows(ui).length, 0, "Loading must remove the preceding page");
    return response(calls.length === 1 ? page([ITEM], ITEM.session_id) : page([nextItem]));
  });
  credential(ui, "first-token");
  await ui.load();
  assert.equal(ui.get("directory-next").disabled, false);
  await ui.next();
  assert.equal(calls.length, 1, "Never reuse the first-page token");
  credential(ui, "next-token");
  await ui.next();
  assert.equal(calls[1], "/api/councils/meetings?limit=20&cursor=meeting%2Fa%3A1");
  assert.equal(rows(ui).length, 1);
  assert.match(text(rows(ui)[0]), /Next page only/);
  assert.doesNotMatch(text(rows(ui)[0]), /onerror=topic/);
  assert.equal(ui.get("directory-next").disabled, true);
  credential(ui, "unused-end-token");
  await ui.next();
  assert.equal(calls.length, 2, "A terminal page cannot invent a next cursor");
  credential(ui, "refresh-token");
  await ui.load();
  assert.equal(calls[2], "/api/councils/meetings?limit=20");
});

test("in-flight page replaces old navigation and ignores duplicate list dispatch", async () => {
  const gate = deferred();
  let calls = 0;
  const ui = view(async () => ++calls === 1 ? response(page([ITEM], ITEM.session_id)) : gate.promise);
  credential(ui);
  await ui.load();
  credential(ui, "next-token");
  const pending = ui.next();
  assert.equal(rows(ui).length, 0);
  assert.equal(ui.get("directory-next").disabled, true);
  assert.equal(ui.get("directory-load").disabled, true);
  credential(ui, "not-dispatched");
  await ui.load();
  await ui.next();
  assert.equal(calls, 2);
  gate.resolve(response(page([])));
  await pending;
  assert.equal(rows(ui).length, 0);
  assert.equal(ui.get("directory-next").disabled, true);
  assert.equal(ui.get("directory-load").disabled, false);
});

for (const status of [401, 403, 422, 500, 503]) {
  test(`directory refusal ${status} clears old rows without exposing server details`, async () => {
    let calls = 0;
    const ui = view(async () => ++calls === 1 ? response(page([ITEM], ITEM.session_id))
      : { ok: false, status, json: () => assert.fail("Raw server refusal must not be read") });
    credential(ui);
    await ui.load();
    credential(ui);
    await ui.load();
    assert.equal(rows(ui).length, 0);
    assert.equal(ui.get("directory-next").disabled, true);
    assert.ok(ui.get("directory-message").textContent.length > 0);
    assert.doesNotMatch(ui.get("directory-message").textContent, /No (stored )?(meetings|sessions)/i);
  });
}

test("empty directory differs from transport and decoding failures", async () => {
  const states = [];
  for (const failure of [null, "network", "json"]) {
    const ui = view(async () => {
      if (failure === "network") throw new Error("private storage path");
      if (failure === "json") return { ok: true, status: 200, json: async () => { throw new Error("private parser path"); } };
      return response(page([]));
    });
    credential(ui);
    await ui.load();
    assert.equal(rows(ui).length, 0);
    assert.equal(ui.get("directory-next").disabled, true);
    const message = ui.get("directory-message").textContent;
    assert.ok(message.length > 0);
    assert.doesNotMatch(message, /private storage|private parser/);
    states.push(message);
  }
  assert.notEqual(states[0], states[1]);
  assert.notEqual(states[0], states[2]);
});

const malformedPages = {
  "null payload": null,
  "missing items": { next_cursor: null, authority_effect: "None" },
  "nonarray items": page({}),
  "foreign authority": { ...page(), authority_effect: "Authorized" },
  "missing authority": { items: [ITEM], next_cursor: null },
  "invalid ID": page([{ ...ITEM, session_id: "meeting?foreign=1" }]),
  "duplicate IDs": page([ITEM, { ...ITEM }]),
  "oversized page": page(Array.from({ length: 21 }, (_, i) => ({ ...ITEM, session_id: `meeting/${i}` }))),
  "nonstring council": page([{ ...ITEM, council_name: { toString: "unsafe" } }]),
  "nonstring topic": page([{ ...ITEM, topic: null }]),
  "invalid later row": page([ITEM, { ...ITEM, session_id: "meeting/second", topic: null }]),
  "foreign cursor": page([ITEM], "foreign/session"),
  "empty cursor": page([ITEM], ""),
  "nonstring cursor": page([ITEM], 4),
  "empty page cursor": page([], ITEM.session_id),
};

for (const [label, payload] of Object.entries(malformedPages)) {
  test(`malformed directory ${label} exposes no selectable partial page`, async () => {
    const ui = view(async () => response(payload));
    credential(ui);
    await ui.load();
    assert.equal(rows(ui).length, 0);
    assert.equal(ui.get("directory-next").disabled, true);
    assert.ok(ui.get("directory-message").textContent.length > 0);
  });
}

test("listing leaves an opened meeting and its action targets intact until explicit row selection", async () => {
  let calls = 0;
  const ui = view(async url => {
    calls++;
    return response(url.includes("/decision?") ? activeMeeting() : page());
  });
  ui.get("decision-session").value = "old/meeting";
  ui.get("decision-token").value = "open-token";
  await ui.open();
  const record = ui.get("decision-record").textContent;
  assert.match(record, /Original topic/);
  const fixtureTarget = ui.get("fixture-target").textContent;
  const closeTarget = ui.get("no-quorum-target").textContent;
  ui.get("decision-token").value = "unspent-read-token";
  credential(ui);
  await ui.load();
  assert.equal(ui.get("decision-record").textContent, record);
  assert.equal(ui.get("fixture-target").textContent, fixtureTarget);
  assert.equal(ui.get("no-quorum-target").textContent, closeTarget);
  assert.equal(ui.get("decision-token").value, "unspent-read-token");
  await rowButton(rows(ui)[0]).dispatch("click");
  assert.equal(calls, 2, "Selecting metadata must not auto-open or cast a command");
  assert.equal(ui.get("decision-session").value, ITEM.session_id);
  assert.equal(ui.get("decision-token").value, "");
  assert.equal(ui.get("decision-record").textContent, "");
  for (const prefix of ["fixture", "no-quorum", "resume"]) {
    assert.equal(ui.get(`${prefix}-form`).hidden, true);
    assert.equal(ui.get(`${prefix}-target`).textContent, "");
    assert.equal(ui.get(`${prefix}-token`).value, "");
  }
  assert.match(ui.get("decision-message").textContent, /credential/i);
});

test("directory loading neither clears nor invalidates an independent full decision read", async () => {
  const fullRead = deferred();
  const listRead = deferred();
  const ui = view(async url => url.includes("/decision?") ? fullRead.promise : listRead.promise);
  ui.get("decision-session").value = "old/meeting";
  ui.get("decision-token").value = "read-token";
  const opening = ui.open();
  credential(ui);
  const listing = ui.load();
  fullRead.resolve(response(activeMeeting()));
  await opening;
  assert.match(ui.get("decision-record").textContent, /Original topic/);
  const record = ui.get("decision-record").textContent;
  listRead.resolve(response(page()));
  await listing;
  assert.equal(ui.get("decision-record").textContent, record);
  assert.equal(ui.get("fixture-form").hidden, false);
  assert.equal(ui.get("no-quorum-form").hidden, false);
});

test("selected directory row can open while older decision read is pending without losing button custody", async () => {
  const oldRead = deferred();
  const newRead = deferred();
  const reads = [];
  const ui = view(async (url, options) => {
    if (url === "/api/councils/meetings?limit=20") return response(page());
    reads.push({ url, token: options.headers.Authorization });
    return reads.length === 1 ? oldRead.promise : newRead.promise;
  });
  credential(ui);
  await ui.load();
  ui.get("decision-session").value = "old/meeting";
  ui.get("decision-token").value = "old-read-token";
  const first = ui.open();
  assert.equal(ui.get("decision-open").disabled, true);
  await rowButton(rows(ui)[0]).dispatch("click");
  assert.equal(ui.get("decision-open").disabled, false, "Row selection must make its explicit open available immediately");
  ui.get("decision-token").value = "selected-read-token";
  const second = ui.open();
  assert.deepEqual(reads, [
    { url: "/api/councils/meetings/decision?session_id=old%2Fmeeting", token: "Bearer old-read-token" },
    { url: "/api/councils/meetings/decision?session_id=meeting%2Fa%3A1", token: "Bearer selected-read-token" },
  ]);
  oldRead.resolve(response(activeMeeting()));
  await first;
  assert.equal(ui.get("decision-open").disabled, true, "An old completion cannot release a newer read's button");
  assert.equal(ui.get("decision-record").textContent, "");
  newRead.resolve(response({ ...activeMeeting(), session_id: ITEM.session_id, topic: "Selected full record" }));
  await second;
  assert.equal(ui.get("decision-open").disabled, false);
  assert.match(ui.get("decision-record").textContent, /Selected full record/);
});

for (const action of ["decision", "fixture", "closure"]) {
  for (const delayed of ["response", "json"]) {
    test(`directory selection fences late ${action} ${delayed}`, async () => {
      const entered = deferred();
      const release = deferred();
      let reads = 0;
      let requests = 0;
      const ui = view(async (url, options) => {
        requests++;
        if (url === "/api/councils/meetings?limit=20") return response(page());
        if (url.includes("/decision?") && ++reads === 1) return response(activeMeeting());
        const returned = activeMeeting();
        if (action === "closure") {
          returned.status = "CLOSED_NO_QUORUM";
          returned.no_quorum_close = { receipt_digest: "d".repeat(64) };
        }
        if (action === "fixture") {
          returned.fixture_observations = [{ sequence: 1, command: JSON.parse(options.body),
            input_digest: "e".repeat(64), record_digest: "f".repeat(64),
            result: { receipt_id: "native-receipt", disposition: "HOLD", status: "BOUNDED_RESIDUAL",
              routing_terminal: "Repair", native_binary_sha256: "1".repeat(64), artifacts: [], raw_result_json: "{}" } }];
        }
        if (delayed === "response") {
          entered.resolve();
          await release.promise;
          return response(returned);
        }
        return { ok: true, status: 200, json: async () => {
          entered.resolve();
          await release.promise;
          return returned;
        } };
      });
      credential(ui);
      await ui.load();
      ui.get("decision-session").value = "old/meeting";
      ui.get("decision-token").value = "initial-read";
      await ui.open();
      assert.match(ui.get("decision-record").textContent, /Original topic/);
      let pending;
      if (action === "decision") {
        ui.get("decision-token").value = "delayed-read";
        pending = ui.open();
      } else if (action === "fixture") {
        ui.get("fixture-token").value = "fixture-token";
        ui.get("fixture-request-id").value = "fixture-request";
        ui.get("fixture-evidence").value = "evidence";
        pending = ui.fixture();
      } else {
        ui.get("no-quorum-token").value = "close-token";
        ui.get("no-quorum-request-id").value = "close-request";
        pending = ui.close();
      }
      await entered.promise;
      await rowButton(rows(ui)[0]).dispatch("click");
      const message = ui.get("decision-message").textContent;
      const requestCount = requests;
      release.resolve();
      await pending;
      assert.equal(requests, requestCount);
      assert.equal(ui.get("decision-session").value, ITEM.session_id);
      assert.equal(ui.get("decision-record").textContent, "");
      assert.equal(ui.get("decision-message").textContent, message);
      for (const prefix of ["fixture", "no-quorum", "resume"]) {
        assert.equal(ui.get(`${prefix}-form`).hidden, true);
        assert.equal(ui.get(`${prefix}-target`).textContent, "");
      }
    });
  }
}
