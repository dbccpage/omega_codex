"use strict";

const decisionDisplayGenerations = new WeakMap();
const noQuorumViews = new WeakMap();
const resumptionViews = new WeakMap();
const appealViews = new WeakMap();
const fixtureViews = new WeakMap();
const actionProposalViews = new WeakMap();
const ownerResponseViews = new WeakMap();
const actionAttemptViews = new WeakMap();
const actionReviewViews = new WeakMap();
const statementViews = new WeakMap();
const configuredSelections = new WeakMap();

function beginDecisionDisplay(doc) {
  const generation = (decisionDisplayGenerations.get(doc) || 0) + 1;
  decisionDisplayGenerations.set(doc, generation);
  doc.getElementById("decision-open").disabled = false;
  noQuorumViews.get(doc)?.show(null);
  resumptionViews.get(doc)?.show(null);
  appealViews.get(doc)?.show(null);
  fixtureViews.get(doc)?.show(null);
  actionProposalViews.get(doc)?.show(null);
  ownerResponseViews.get(doc)?.show(null);
  actionAttemptViews.get(doc)?.show(null);
  actionReviewViews.get(doc)?.show(null);
  statementViews.get(doc)?.show(null);
  return () => decisionDisplayGenerations.get(doc) === generation;
}

function groupedObservationLines(observations) {
  return [
    "Woland interjections:",
    ...observations.woland_interjections.map(o => `${o.proposition}\nNotes: ${o.satire_notes}`),
    "Yeshua proclamations:", ...observations.yeshua_proclamations,
    "Divine revelations:", ...observations.divine_revelations,
    "Anomalon postcards:",
    ...observations.anomalon_postcards.map(o => `${o.text}\nCoordinates: ${o.coordinates}`),
  ];
}

function observationLines(record) {
  const history = record.observation_history;
  if (!history && !record.observations) return [];
  const lines = ["", "Recorded attributions — participation and origin unverified.",
    "These attributions are outside the decision receipt."];
  if (!history) {
    return [...lines, "Earlier attributions: order unknown.", ...groupedObservationLines(record.observations)];
  }
  if (Object.values(history.unordered).some(rows => rows.length)) {
    lines.push("Earlier attributions: order unknown.", ...groupedObservationLines(history.unordered));
  }
  lines.push("", "Recorded order:");
  if (!history.entries.length) lines.push("No ordered attributions recorded.");
  const labels = {
    woland_interjection: "Woland interjection", yeshua_proclamation: "Yeshua proclamation",
    divine_revelation: "Divine revelation", anomalon_postcard: "Anomalon postcard",
  };
  for (const entry of history.entries) {
    lines.push(`${entry.sequence}. ${labels[entry.kind]}`, entry.text);
    if (entry.kind === "woland_interjection") lines.push(`Notes: ${entry.detail}`);
    if (entry.kind === "anomalon_postcard") lines.push(`Coordinates: ${entry.detail}`);
  }
  return lines;
}

function statementLines(history) {
  if (!history) return ["", "Council statements: unknown; no statement history in this response."];
  const lines = ["", "Attributed council statements",
    `Provenance: ${history.provenance}; legal identity: ${history.legal_identity_verification}`,
    `Current grant validity: ${history.current_grant_validity}; AuthorityEffect: ${history.authority_effect}`,
    "Configured credentials were authenticated at admission; current grants are not rechecked.",
    "Statements are outside the decision receipt. Speech does not cast a vote or establish attendance or quorum.",
    "Evidence digests are supplied citations; their content is not verified here.",
    "Sequence orders this statement ledger only; storage revisions identify admission order."];
  if (!history.entries.length) lines.push("No authenticated statements recorded.");
  for (const entry of history.entries) {
    const statement = entry.statement;
    const exactRevision = Number.isSafeInteger(statement.expected_storage_revision) && statement.expected_storage_revision > 0;
    lines.push("", `${entry.sequence}. ${statement.kind}; statement: ${statement.request_id}`,
      `Principal: ${statement.principal_id}; seat: ${statement.seat_id}; grant: ${statement.grant_id}`,
      `Context: ${statement.context_digest}; expected source revision: ${exactRevision ? statement.expected_storage_revision : "unavailable outside the exact browser integer range"}`,
      statement.text);
    if (statement.evidence_digest !== null) lines.push(`Cited evidence digest: ${statement.evidence_digest}`);
    if (statement.reply_to_request_id !== null) lines.push(`Reply to: ${statement.reply_to_request_id}`);
    lines.push(`Statement digest: ${entry.statement_digest}`, exactRevision
      ? `Retained signed statement:\n${JSON.stringify(statement, null, 2)}`
      : "Signed statement JSON unavailable at this browser revision. Retrieve the exact record through the service.");
  }
  return lines;
}

function jurisdictionLines(subject) {
  if (!Object.hasOwn(subject || {}, "jurisdiction")) return ["", "Jurisdiction: unspecified in this retained configuration."];
  const value = subject.jurisdiction;
  return ["", "Frozen council jurisdiction",
    jurisdictionValid(subject) ? `Declared scope: ${value.motion_scope}; topology revision: ${value.topology_revision}`
      : "Jurisdiction is malformed in this response; related operations are unavailable.",
    "The host assigns a declared scope; this does not classify the meaning of the motion text.",
    "Routes do not themselves authorize an appeal, delegation, or execution. AuthorityEffect: None.",
    "Full retained jurisdiction:", JSON.stringify(value, null, 2)];
}

function jurisdictionIds(values, limit) {
  return Array.isArray(values) && values.length <= limit
    && values.every((value, index) => actionIdValid(value) && (!index || values[index - 1] < value));
}

function jurisdictionAncestors(nodes) {
  const result = new Map();
  const visiting = new Set();
  function visit(id) {
    if (visiting.has(id)) throw new Error("Cyclic council parents");
    if (result.has(id)) return result.get(id);
    visiting.add(id);
    const ancestors = new Set();
    for (const parent of nodes.get(id).parents) {
      if (!nodes.has(parent)) throw new Error("Missing council parent");
      ancestors.add(parent);
      for (const ancestor of visit(parent)) ancestors.add(ancestor);
    }
    visiting.delete(id); result.set(id, ancestors); return ancestors;
  }
  for (const id of nodes.keys()) visit(id);
  return result;
}

function jurisdictionValid(subject) {
  if (!Object.hasOwn(subject || {}, "jurisdiction")) return true;
  try {
    const value = subject.jurisdiction;
    if (!reviewKeys(value, ["schema", "topology_revision", "motion_scope", "councils", "routes", "authority_effect"])
        || value.schema !== "oegov-council-jurisdiction-v1" || value.authority_effect !== "None"
        || !actionIdValid(value.topology_revision) || !actionIdValid(value.motion_scope)
        || !Array.isArray(value.councils) || !value.councils.length || value.councils.length > 128
        || !Array.isArray(value.routes) || value.routes.length > 1024) return false;
    const nodes = new Map();
    for (const node of value.councils) {
      if (!reviewKeys(node, ["council_id", "parents", "can_decide", "cannot_decide"])
          || !actionIdValid(node.council_id) || (nodes.size && [...nodes.keys()].at(-1) >= node.council_id)
          || !jurisdictionIds(node.parents, 128) || !jurisdictionIds(node.can_decide, 128)
          || !jurisdictionIds(node.cannot_decide, 128)
          || node.can_decide.some(scope => node.cannot_decide.includes(scope))) return false;
      nodes.set(node.council_id, node);
    }
    if (!nodes.has(subject.council_id)) return false;
    const ancestors = jurisdictionAncestors(nodes);
    let previous = null;
    for (const route of value.routes) {
      if (!reviewKeys(route, ["source_council_id", "target_council_id", "kind"])
          || !nodes.has(route.source_council_id) || !nodes.has(route.target_council_id)
          || route.source_council_id === route.target_council_id
          || !["DELEGATION", "ESCALATION", "PEER_REVIEW", "ADVERSARIAL", "ORTHOGONAL"].includes(route.kind)) return false;
      const key = [route.source_council_id, route.target_council_id, route.kind].join("\0");
      if (previous !== null && previous >= key) return false;
      previous = key;
      if (route.kind === "ESCALATION" && !nodes.get(route.source_council_id).parents.includes(route.target_council_id)
          || route.kind === "DELEGATION" && !nodes.get(route.target_council_id).parents.includes(route.source_council_id)
          || route.kind === "PEER_REVIEW" && (ancestors.get(route.source_council_id).has(route.target_council_id)
            || ancestors.get(route.target_council_id).has(route.source_council_id))) return false;
    }
    return true;
  } catch { return false; }
}

function sameJurisdiction(left, right) {
  return jurisdictionValid(left) && jurisdictionValid(right)
    && Object.hasOwn(left || {}, "jurisdiction") === Object.hasOwn(right || {}, "jurisdiction")
    && reviewCanonical(left?.jurisdiction || null) === reviewCanonical(right?.jurisdiction || null);
}

function jurisdictionAllowsDecision(subject) {
  if (!jurisdictionValid(subject)) return false;
  if (!Object.hasOwn(subject || {}, "jurisdiction")) return true;
  const value = subject.jurisdiction, node = value.councils.find(node => node.council_id === subject.council_id);
  return node.can_decide.includes(value.motion_scope) && !node.cannot_decide.includes(value.motion_scope);
}

function attendanceSubject(report) {
  const labels = { SEAT: "Seat", INVITED_GUEST: "Invited guest subject" };
  return `${labels[report.target_type] || report.target_type} ${report.target_id}`;
}

function attendanceLines(attendance) {
  if (!attendance) return ["", "Attendance: unknown; no attendance report data in this response."];
  const lines = ["", "Reported attendance — identity unverified",
    `Provenance: ${attendance.provenance}; identity verification: ${attendance.identity_verification}`,
    "Attendance reports are outside the decision receipt and do not change votes or quorum.",
    "Attendance report order is separate from observation order.", "", "Latest attendance reports:"];
  for (const report of attendance.current) {
    const source = report.report_sequence === null ? "unreported" : `operator reported; report ${report.report_sequence}`;
    lines.push(`${attendanceSubject(report)}: ${report.presence} (${source})`);
    if (report.note !== null) lines.push(`Note: ${report.note}`);
  }
  lines.push("", "Attendance report history:");
  if (!attendance.entries.length) lines.push("No attendance reports recorded.");
  for (const entry of attendance.entries) {
    lines.push(`${entry.sequence}. ${attendanceSubject(entry)}: ${entry.presence}`);
    if (entry.previous_report_sequence !== null) lines.push(`Corrects report ${entry.previous_report_sequence}`);
    lines.push(`Note: ${entry.note}`);
  }
  return lines;
}

function fixtureArtifactText(artifacts, name) {
  try {
    const encoded = artifacts.find(artifact => artifact.name === name).content_b64;
    const binary = atob(encoded);
    if (btoa(binary) !== encoded) throw new Error("Noncanonical artifact encoding");
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(
      Uint8Array.from(binary, character => character.charCodeAt(0)));
  } catch {
    return "Raw artifact text unavailable in this response.";
  }
}

function fixtureInputLines(record) {
  if (typeof record.input_json !== "string") return ["Captured input: unavailable in this response."];
  let coverage = "Captured appeal coverage: unknown; input version is unavailable or unrecognized.";
  try {
    const captured = JSON.parse(record.input_json);
    if (captured.schema === "oegov-fixture-input-v3" && captured.appeal_link) {
      coverage = "This fixture input declares appeal provenance. Exact retained bytes follow.";
    } else if (["oegov-fixture-input-v1", "oegov-fixture-input-v2"].includes(captured.schema)) {
      coverage = "This input version did not capture appeal provenance. Current appeal records do not fill that historical gap.";
    }
  } catch { /* Retain the exact supplied string without inventing a parsed input. */ }
  return [coverage, "Exact retained input JSON:", record.input_json];
}

function fixtureLines(records) {
  if (!Array.isArray(records)) return ["", "Fixture history: unknown in this response."];
  const lines = ["", "Retained scripted fixture observations",
    "Fixture dialogue and obligations are scripted; conclusions are not derived from the supplied evidence.",
    "Fixture output casts no votes and authorizes no actions. AuthorityEffect: None.",
    "Fixture history is separate from the decision receipt and other event ordering."];
  if (!records.length) lines.push("No fixture observations recorded.");
  for (const record of records) {
    const result = record.result;
    lines.push("", `Fixture ${record.sequence}: ${record.command.request_id}`,
      `Captured storage revision: ${record.command.expected_storage_revision}`,
      `Receipt: ${result.receipt_id}`, `Disposition: ${result.disposition}; status: ${result.status}`,
      `Routing terminal: ${result.routing_terminal}`, `Input digest: ${record.input_digest}`,
      `Record digest: ${record.record_digest}`, `Native binary SHA-256: ${result.native_binary_sha256}`,
      ...fixtureInputLines(record),
      "Retained artifact SHA-256 values:", ...result.artifacts.map(artifact => `${artifact.name}: ${artifact.sha256}`),
      "", "Raw retained novella:", fixtureArtifactText(result.artifacts, "novella.md"),
      "", "Retained return metadata (serialized DTO):", result.raw_result_json);
  }
  return lines;
}

function actionProposalLines(proposals) {
  if (!proposals) return ["", "Action proposal history: unknown in this response."];
  const lines = ["", "Proposed follow-up actions",
    `Provenance: ${proposals.provenance}; owner identity: ${proposals.owner_identity_verification}`,
    "Proposing work does not record owner consent or request execution.",
    "These annotations link to the decision receipt and are outside its digest."];
  if (!proposals.entries.length) lines.push("No follow-up actions proposed.");
  for (const entry of proposals.entries) {
    lines.push("", `${entry.sequence}. ${entry.action_id}: ${entry.status}`,
      `Proposed owner: ${entry.proposed_owner_label}`, entry.description,
      `Due condition: ${entry.due_condition}`, `Declared execution scope: ${entry.execution_scope}`,
      `Acceptance: ${entry.acceptance}; execution: ${entry.execution}; AuthorityEffect: ${entry.authority_effect}`,
      `Source decision receipt: ${entry.source_receipt_digest}`, `Proposal digest: ${entry.command_digest}`);
    if (entry.review) lines.push(`Council review: ${entry.review}; record: ${entry.review_record_digest}`);
    if (entry.owner_response) {
      const record = entry.owner_response, response = record.response;
      lines.push(`Owner response: ${response.response}; principal: ${response.principal_id}; grant: ${response.grant_id}`,
        `Verification: ${record.verification}; legal identity: ${record.legal_identity_verification}`,
        `Current grant validity: ${record.current_grant_validity}`, `Owner response digest: ${record.response_digest}`,
        "Credential authentication at admission does not authorize execution.");
    }
  }
  return lines;
}

function actionAttemptLines(history, reviews) {
  if (!history) return ["", "Action attempt history: unknown in this response."];
  const lines = ["", "Action attempt observations", `Provenance: ${history.provenance}; AuthorityEffect: ${history.authority_effect}`,
    "A queued cancellation does not establish fulfillment of arbitrary proposed work. "
      + (!reviews ? "Council review history is unknown in this response."
        : reviews.entries?.length ? "Council review is recorded separately below." : "Review: NOT_RECORDED."),
    "This historical association does not prove acceptance preceded the effect or authorize another effect."];
  if (!history.entries.length) lines.push("No action attempt observations recorded.");
  for (const record of history.entries) {
    lines.push("", `${record.sequence}. Action: ${record.command.action_id}; attempt: ${record.command.attempt_id}`,
      `Retained downstream incident: ${record.incident.status}; revision: ${record.incident.revision}`,
      `Fresh readback result: ${record.result}; observed at: ${record.readback.observed_at}`,
      `Task: ${record.readback.task_id}; observed state: ${record.readback.state}`,
      `Record digest: ${record.record_digest}`, "Retained evidence:", JSON.stringify(record, null, 2));
  }
  return lines;
}

function actionReviewLines(history) {
  if (!history) return ["", "Council review history: unknown in this response."];
  const lines = ["", "Retained council reviews of action evidence",
    `Provenance: ${history.provenance}; AuthorityEffect: ${history.authority_effect}`,
    "Votes were authenticated at original admission; historical grants are not reauthenticated here.",
    "Institutional closure does not establish fulfillment beyond the retained result evidence."];
  if (!history.entries.length) lines.push("No council reviews recorded.");
  for (const record of history.entries) {
    const command = record.command, snapshot = record.review_snapshot;
    lines.push("", `${record.sequence}. Action: ${command.action_id}; Disposition: ${command.disposition}`,
      `Reason: ${command.reason}`, `Reviewed attempt record: ${command.attempt_record_digest}`,
      `Previous review: ${command.previous_review_digest || "none"}`,
      `Reviewing session: ${snapshot.session_id}; captured revision: ${snapshot.storage_revision}`,
      `Review decision receipt: ${snapshot.receipt_digest}`, `Review record digest: ${record.record_digest}`,
      "Retained review evidence:", JSON.stringify(record, null, 2));
    if (command.disposition === "FOLLOW_UP") lines.push(
      `Follow-up proceeding: ${command.follow_up.child_session_id}`,
      "The retained creation link is historical; current child status is not reported here.",
      `Follow-up motion: ${command.follow_up.motion_text}`);
  }
  return lines;
}

function appealDisplayComplete(record) {
  if (!record.appeal_link && !Object.hasOwn(record.context || {}, "appeal_binding")) return true;
  const link = record.appeal_link;
  return link?.schema === "oegov-council-appeal-v1" && link.authority_effect === "None"
    && actionIdValid(link.source?.session_id) && ["RESOLVED", "REJECTED"].includes(link.source.status)
    && actionDigestValid(link.source.receipt_digest) && actionDigestValid(record.context?.appeal_binding)
    && link.command?.child_session_id === record.session_id && link.child_context_digest === record.context_digest
    && ["ESCALATION", "PEER_REVIEW"].includes(link.command.route_kind)
    && actionTextValid(link.command.reason, 8192) && actionTextValid(link.command.new_evidence_text, 65536)
    && typeof link.evidence_text === "string";
}

function appealPayloadLines(link) {
  let exact = true;
  const serialized = JSON.stringify(link, (_, value) => {
    if (typeof value !== "number" || Number.isSafeInteger(value)) return value;
    exact = false;
    return "[Exact integer unavailable in this browser]";
  }, 2);
  return [exact ? "Full retained appeal, including source dissent and original evidence custody:"
    : "Browser projection only: exact structured appeal unavailable outside the safe integer range. Retrieve the exact record through the service.", serialized];
}

function appealLines(record) {
  if (!record.appeal_link && !Object.hasOwn(record.context || {}, "appeal_binding")) return [];
  const link = record.appeal_link;
  if (!appealDisplayComplete(record)) {
    return ["", "Appeal provenance is incomplete or inconsistent. Reopen the stored session before proceeding."];
  }
  return ["", `Appeal of session: ${link.source.session_id} (${link.command.route_kind})`,
    `Source decision: ${link.source.status}; source receipt: ${link.source.receipt_digest}`,
    `Context-bound appeal digest: ${record.context.appeal_binding}`,
    "The source decision remains unchanged. This separate council requires fresh ballots.",
    "All source and ancestor ballot principals are excluded from this appeal's ballots.",
    "Principal separation uses configured credentials; human identity is not established.",
    "Reason:", link.command.reason, "Exact new evidence text:", link.command.new_evidence_text,
    "Use this exact composite packet as fixture evidence:", link.evidence_text,
    ...appealPayloadLines(link)];
}

function decisionText(record) {
  const context = record.context;
  const lines = [
    `Session: ${record.session_id}`,
    `Council: ${context.council_id}`,
    `Topic: ${record.topic}`,
    `Motion: ${context.motion_id}, revision ${context.motion_revision}`,
    `Status: ${record.status}`,
    `Current vote outcome: ${record.outcome}`,
    `AuthorityEffect: ${record.authority_effect}`,
    "",
    "Recorded ballots:",
    ...record.ballots.map(b => `${b.seat_id}: ${b.choice} (${b.principal_id})`),
    record.ballots.length ? "" : "No ballots recorded.",
    "Frozen seats (exact weights):",
    ...context.seats.map(s => `${s.seat_id}: ${s.weight[0]}/${s.weight[1]} (${s.role}${s.recused ? ", recused" : ""})`),
    "",
    `Context digest: ${record.context_digest}`,
    `Motion digest: ${context.motion_digest}`,
    "",
    typeof record.motion_text === "string" ? "Exact recorded motion:" : "Exact motion text: unknown in this stored record.",
  ];
  if (typeof record.motion_text === "string") lines.push(record.motion_text);
  lines.push(...jurisdictionLines(context));
  lines.push(...appealLines(record));
  if (record.decree) {
    lines.push("", "Finalized proposal:", record.decree.text,
      `Decision receipt: ${record.decree.receipt_digest}`);
  } else if (record.status === "REJECTED" && record.rejection) {
    lines.push("", "Proposal rejected and closed.",
      `Decision receipt: ${record.rejection.receipt_digest}`);
  } else if (record.status === "CLOSED_NO_QUORUM" && record.no_quorum_close) {
    lines.push("", "Closed without a decision: ballot quorum was not reached.",
      "The motion remains unfinished. Attendance reports do not determine ballot quorum.",
      `Closure receipt: ${record.no_quorum_close.receipt_digest}`);
  } else {
    lines.push("", "No finalized proposal. Vote support alone does not finalize a decision.");
  }
  if (record.resumption_link) {
    const link = record.resumption_link;
    lines.push("", `Resumed from session: ${link.source_session_id}`,
      `Source context: ${link.source_context_digest}`, `Source closure receipt: ${link.source_receipt_digest}`,
      "The resumption link is outside this decision receipt.",
      "This separate meeting requires fresh voting grants.");
  }
  if (record.action_follow_up_link) {
    const link = record.action_follow_up_link;
    lines.push("", `Follow-up of action ${link.action_id} in session ${link.source_session_id}`,
      `Source review record: ${link.review_record_digest}`, `Creating council decision: ${link.review_receipt_digest}`,
      "This proceeding has its own votes and decision; the creation link grants no execution authority.",
      "Retained creation provenance:", JSON.stringify(link, null, 2));
  }
  lines.push(...observationLines(record));
  lines.push(...statementLines(record.statements));
  lines.push(...attendanceLines(record.attendance));
  lines.push(...fixtureLines(record.fixture_observations));
  lines.push(...actionProposalLines(record.action_proposals));
  lines.push(...actionAttemptLines(record.action_attempts, record.action_reviews));
  lines.push(...actionReviewLines(record.action_reviews));
  return lines.join("\n");
}

function showDecision(doc, record) {
  doc.getElementById("decision-record").textContent = decisionText(record);
  if (!appealDisplayComplete(record)) record = null;
  noQuorumViews.get(doc)?.show(record);
  resumptionViews.get(doc)?.show(record);
  appealViews.get(doc)?.show(record);
  fixtureViews.get(doc)?.show(record);
  actionProposalViews.get(doc)?.show(record);
  ownerResponseViews.get(doc)?.show(record);
  actionAttemptViews.get(doc)?.show(record);
  actionReviewViews.get(doc)?.show(record);
  statementViews.get(doc)?.show(record);
}

function actionIdValid(value) {
  return typeof value === "string" && value === value.trim() && /^[a-zA-Z0-9_\-.:/]{1,256}$/.test(value);
}

function actionDigestValid(value) {
  return typeof value === "string" && value.length === 64 && /^[0-9a-f]{64}$/.test(value);
}

function actionRecordEligible(record, allowMaxRevision = false) {
  return record?.status === "RESOLVED" && record.outcome === "SUPPORTED_PROPOSAL"
    && actionIdValid(record.session_id)
    && actionDigestValid(record.context_digest) && actionDigestValid(record.decree?.receipt_digest)
    && actionDigestValid(record.context?.motion_digest)
    && jurisdictionAllowsDecision(record.context)
    && typeof record.motion_text === "string" && record.decree.text === record.motion_text
    && Number.isSafeInteger(record.storage_revision) && record.storage_revision >= 1
    && (allowMaxRevision || record.storage_revision < Number.MAX_SAFE_INTEGER)
    && record.authority_effect === "None"
    && record.action_proposals?.provenance === "OPERATOR_RECORDED"
    && record.action_proposals.owner_identity_verification === "UNVERIFIED"
    && Array.isArray(record.action_proposals.entries) && record.action_proposals.entries.length <= 64;
}

function actionProposalEligible(record) {
  return actionRecordEligible(record) && record.action_proposals.entries.length < 64;
}

function actionTextValid(text, limit) {
  if (typeof text !== "string" || !text.trim()) return false;
  const bytes = new TextEncoder().encode(text);
  return bytes.length <= limit && new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes) === text;
}

function actionAcceptanceValid(entry, retained) {
  if (entry.acceptance === "NOT_RECORDED") return entry.owner_response === undefined;
  const expected = { ACCEPTED: "ACCEPT", DECLINED: "DECLINE" }[entry.acceptance];
  const record = entry.owner_response, response = record?.response;
  return !!expected && record?.verification === "CONFIGURED_CREDENTIAL_AT_ADMISSION"
    && record.legal_identity_verification === "UNVERIFIED" && record.current_grant_validity === "NOT_RECHECKED"
    && record.authority_effect === "None" && Number.isSafeInteger(record.sequence) && record.sequence >= 1 && record.sequence <= 64
    && actionDigestValid(record.response_digest) && response?.schema === "oegov-action-owner-response-v1"
    && response.session_id === retained.session_id && response.context_digest === retained.context_digest
    && response.action_id === entry.action_id && response.proposal_command_digest === entry.command_digest
    && response.response === expected && actionIdValid(response.principal_id) && actionIdValid(response.grant_id)
    && actionIdValid(response.request_id) && actionDigestValid(response.signature)
    && Number.isSafeInteger(response.expected_storage_revision) && Number.isSafeInteger(entry.expected_storage_revision)
    && response.expected_storage_revision > entry.expected_storage_revision
    && response.expected_storage_revision < retained.storage_revision;
}

function actionExecutionValid(entry, retained) {
  const history = retained.action_attempts;
  if (!history) return entry.execution === "NOT_REQUESTED";
  if (history.provenance !== "CONFIGURED_DOWNSTREAM_READBACK" || history.authority_effect !== "None"
      || !Array.isArray(history.entries) || history.entries.length > 128) return false;
  const records = history.entries.filter(record => record?.command?.action_id === entry.action_id);
  if (!records.length) return entry.execution === "NOT_REQUESTED";
  const latest = records[records.length - 1], command = latest.command, request = latest.incident?.request;
  return ["OBSERVED_QUEUED_CANCELLATION", "UNCONFIRMED"].includes(latest.result) && entry.execution === latest.result
    && entry.acceptance === "ACCEPTED" && actionAcceptanceValid(entry, retained)
    && command.proposal_command_digest === entry.command_digest && command.owner_response_digest === entry.owner_response.response_digest
    && command.downstream_request_id === request?.request_id && command.expected_incident_revision === latest.incident.revision
    && request.principal_id === entry.owner_response.response.principal_id && latest.readback?.task_id === request.task_id
    && (latest.result !== "OBSERVED_QUEUED_CANCELLATION" || latest.readback.state === "CANCELLED")
    && actionDigestValid(latest.record_digest) && actionDigestValid(latest.command_digest)
    && Number.isSafeInteger(latest.expected_storage_revision) && latest.expected_storage_revision > entry.owner_response.response.expected_storage_revision
    && latest.expected_storage_revision < retained.storage_revision;
}

function actionProposalAcknowledged(retained, selected, body) {
  const entries = retained.action_proposals?.entries;
  if (retained.session_id !== selected.session_id || retained.context_digest !== body.context_digest
      || !sameJurisdiction(retained.context, selected.context)
      || ["council_id", "motion_id", "motion_revision", "motion_digest"].some(name => retained.context?.[name] !== selected.context[name])
      || retained.motion_text !== selected.motion_text || retained.status !== "RESOLVED"
      || retained.outcome !== "SUPPORTED_PROPOSAL" || retained.authority_effect !== "None"
      || retained.decree?.receipt_digest !== body.source_receipt_digest
      || retained.decree.text !== selected.motion_text
      || !Number.isSafeInteger(retained.storage_revision) || retained.storage_revision <= body.expected_storage_revision
      || retained.action_proposals?.provenance !== "OPERATOR_RECORDED"
      || retained.action_proposals.owner_identity_verification !== "UNVERIFIED"
      || !Array.isArray(entries) || entries.length > 64) return false;
  const matches = entries.filter(entry => entry.request_id === body.request_id);
  return matches.length === 1 && Object.keys(body).every(name => name === "context_digest" || matches[0][name] === body[name])
    && entries.every(entry => entry.status === "PROPOSED" && actionAcceptanceValid(entry, retained)
      && actionExecutionValid(entry, retained) && entry.authority_effect === "None"
      && entry.source_receipt_digest === body.source_receipt_digest && actionDigestValid(entry.command_digest));
}

function bindActionProposals(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("action-proposal-form"), credential = get("action-proposal-token");
  const button = get("action-proposal-submit"), message = get("action-proposal-message");
  const fields = { request_id: get("action-proposal-request-id"), action_id: get("action-proposal-action-id"),
    proposed_owner_label: get("action-proposal-owner"), description: get("action-proposal-description"),
    due_condition: get("action-proposal-due"), execution_scope: get("action-proposal-scope") };
  let loaded = null, boundBody = null, busy = false;
  function refresh() {
    form.hidden = !loaded;
    button.disabled = busy || !loaded;
    for (const field of Object.values(fields)) field.readOnly = !!boundBody;
  }
  function show(record, retryBody = null) {
    loaded = actionProposalEligible(record) ? record : null;
    boundBody = loaded ? retryBody : null;
    credential.value = "";
    for (const [name, field] of Object.entries(fields)) field.value = boundBody?.[name] || "";
    get("action-proposal-target").textContent = loaded ? [
      `Session: ${loaded.session_id}`, `Source decision receipt: ${loaded.decree.receipt_digest}`,
      `Loaded storage revision: ${loaded.storage_revision}`, `Exact motion:\n${loaded.motion_text}`,
      boundBody ? "Retrying the original request. The fields and source revision remain fixed." : "",
    ].join("\n") : "";
    message.textContent = "";
    refresh();
  }
  actionProposalViews.set(doc, { show });
  show(null);
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded) return;
    const token = credential.value;
    credential.value = "";
    const body = boundBody || { context_digest: loaded.context_digest,
      source_receipt_digest: loaded.decree.receipt_digest, expected_storage_revision: loaded.storage_revision,
      ...Object.fromEntries(Object.entries(fields).map(([name, field]) => [name, field.value])) };
    if (!token || !actionIdValid(body.request_id) || !actionIdValid(body.action_id)
        || !actionTextValid(body.proposed_owner_label, 256) || !actionTextValid(body.description, 8192)
        || !actionTextValid(body.due_condition, 4096) || !actionTextValid(body.execution_scope, 8192)) {
      message.textContent = "Enter a fresh operator credential, valid request/action IDs and nonblank text within the UTF-8 byte limits.";
      return;
    }
    const selected = loaded;
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(selected, body);
    message.textContent = "Recording proposed follow-up…";
    const uncertain = "Retention was not confirmed. Retry with the original request and a fresh credential, or reopen the meeting to inspect its current history.";
    try {
      const response = await fetcher(`/api/councils/meetings/action-proposals?session_id=${encodeURIComponent(selected.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: JSON.stringify(body), cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok || response.status !== 200) { message.textContent = uncertain; return; }
      const retained = await response.json();
      if (!isCurrentDisplay()) return;
      if (!actionProposalAcknowledged(retained, selected, body)) throw new Error("Unexpected action proposal response");
      showDecision(doc, retained);
      get("decision-message").textContent = "Proposed follow-up retained. Current owner responses and downstream observations are shown in the record; this submission requests no execution.";
    } catch {
      if (isCurrentDisplay()) message.textContent = uncertain;
    } finally {
      busy = false;
      refresh();
    }
  });
}

const statementFields = ["schema", "session_id", "context_digest", "principal_id", "seat_id", "grant_id",
  "expected_storage_revision", "request_id", "kind", "text", "evidence_digest", "reply_to_request_id", "signature"];
const statementActiveStatuses = ["CONVENED", "DELIBERATING"];

function statementCommandValid(body) {
  return reviewKeys(body, statementFields) && body.schema === "oegov-council-statement-v1"
    && ["session_id", "principal_id", "seat_id", "grant_id", "request_id"].every(key => actionIdValid(body[key]))
    && ["context_digest", "signature"].every(key => actionDigestValid(body[key]))
    && attemptRevision(body.expected_storage_revision) && ["EVIDENCE", "QUESTION", "OPPOSITION", "REPLY"].includes(body.kind)
    && actionTextValid(body.text, 8192)
    && (body.evidence_digest === null ? body.kind !== "EVIDENCE" : actionDigestValid(body.evidence_digest))
    && (body.kind === "REPLY" ? actionIdValid(body.reply_to_request_id) : body.reply_to_request_id === null);
}

function parseStatement(text) {
  if (!actionTextValid(text, 65536)) throw new Error("Invalid signed statement text");
  const body = JSON.parse(text);
  if (!statementCommandValid(body)) throw new Error("Invalid signed statement fields");
  // Consume complete primitive values so apparent member names inside signed text stay literal.
  const pair = /\s*("(?:\\.|[^"\\])*")\s*:\s*("(?:\\.|[^"\\])*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null)\s*(,|})/y;
  pair.lastIndex = text.indexOf("{") + 1;
  const keys = new Set();
  let closed = false;
  while (!closed) {
    const match = pair.exec(text);
    if (!match) throw new Error("Invalid flat statement object");
    const key = JSON.parse(match[1]);
    if (!statementFields.includes(key) || keys.has(key)) throw new Error("Duplicate statement fields");
    keys.add(key);
    if (key === "expected_storage_revision" && match[2] !== String(body.expected_storage_revision))
      throw new Error("Noninteger revision token");
    closed = match[3] === "}";
  }
  if (keys.size !== statementFields.length || text.slice(pair.lastIndex).trim()) throw new Error("Incomplete statement object");
  return body;
}

function statementPublicDecisionValid(record) {
  const ballots = record.ballots;
  if (!Array.isArray(ballots) || !ballots.every(ballot => reviewKeys(ballot, ["seat_id", "principal_id", "choice"])
      && actionIdValid(ballot.principal_id) && ["AYE", "NAY", "ABSTAIN"].includes(ballot.choice)
      && record.context.seats.some(seat => seat.seat_id === ballot.seat_id && seat.role === "VOTER" && !seat.recused))
      || new Set(ballots.map(ballot => ballot.seat_id)).size !== ballots.length
      || record.outcome !== reviewOutcome(record)) return false;
  const receipt = value => reviewKeys(value, ["receipt_digest"]) && actionDigestValid(value.receipt_digest);
  if (record.status === "RESOLVED") return record.outcome === "SUPPORTED_PROPOSAL"
    && jurisdictionAllowsDecision(record.context)
    && reviewKeys(record.decree, ["text", "receipt_digest"]) && actionTextValid(record.decree.text, 262144)
    && (record.motion_text === null || record.decree.text === record.motion_text) && actionDigestValid(record.decree.receipt_digest)
    && record.rejection === null && record.no_quorum_close === null;
  if (record.status === "REJECTED") return record.outcome === "REJECTED" && receipt(record.rejection)
    && record.decree === null && record.no_quorum_close === null;
  if (record.status === "CLOSED_NO_QUORUM") return record.outcome === "NO_QUORUM" && receipt(record.no_quorum_close)
    && record.decree === null && record.rejection === null;
  return record.decree === null && record.rejection === null && record.no_quorum_close === null;
}

function statementRecordValid(record) {
  try {
    if (!record || !actionIdValid(record.session_id) || !actionDigestValid(record.context_digest)
        || !attemptRevision(record.storage_revision) || record.authority_effect !== "None" || !reviewContextValid(record.context)
        || ![...statementActiveStatuses, "RESOLVED", "REJECTED", "CLOSED_NO_QUORUM", "VETOED"].includes(record.status)
        || !(record.motion_text === null || actionTextValid(record.motion_text, 262144)) || !statementPublicDecisionValid(record)) return false;
    const history = record.statements;
    if (!reviewKeys(history, ["provenance", "legal_identity_verification", "current_grant_validity", "authority_effect", "entries"])
        || history.provenance !== "CONFIGURED_CREDENTIAL_AT_ADMISSION" || history.legal_identity_verification !== "UNVERIFIED"
        || history.current_grant_validity !== "NOT_RECHECKED" || history.authority_effect !== "None"
        || !Array.isArray(history.entries) || history.entries.length > 256) return false;
    const requests = new Set();
    let previousRevision = 0;
    return history.entries.every((entry, index) => {
      if (!reviewKeys(entry, ["sequence", "statement", "statement_digest"]) || entry.sequence !== index + 1
          || !actionDigestValid(entry.statement_digest) || !statementCommandValid(entry.statement)) return false;
      const body = entry.statement;
      if (body.session_id !== record.session_id || body.context_digest !== record.context_digest
          || !record.context.seats.some(seat => seat.seat_id === body.seat_id) || requests.has(body.request_id)
          || body.expected_storage_revision <= previousRevision || body.expected_storage_revision >= record.storage_revision
          || body.kind === "REPLY" && !requests.has(body.reply_to_request_id)) return false;
      requests.add(body.request_id);
      previousRevision = body.expected_storage_revision;
      return true;
    });
  } catch { return false; }
}

function sameStatement(left, right) {
  return statementCommandValid(left) && statementCommandValid(right) && statementFields.every(key => left[key] === right[key]);
}

function statementBound(body, record) {
  if (!statementCommandValid(body) || body.session_id !== record.session_id || body.context_digest !== record.context_digest) return false;
  const entries = record.statements.entries;
  const original = entries.find(entry => entry.statement.request_id === body.request_id);
  if (original) return sameStatement(body, original.statement);
  return statementActiveStatuses.includes(record.status) && entries.length < 256 && record.storage_revision < Number.MAX_SAFE_INTEGER
    && body.expected_storage_revision === record.storage_revision && record.context.seats.some(seat => seat.seat_id === body.seat_id)
    && (body.kind !== "REPLY" || entries.some(entry => entry.statement.request_id === body.reply_to_request_id));
}

function statementAcknowledged(retained, selected, body) {
  if (!statementRecordValid(retained) || retained.session_id !== selected.session_id || retained.context_digest !== selected.context_digest
      || retained.motion_text !== selected.motion_text || retained.topic !== selected.topic
      || reviewCanonical(retained.context) !== reviewCanonical(selected.context)
      || retained.storage_revision < selected.storage_revision || retained.storage_revision <= body.expected_storage_revision
      || selected.status === "DELIBERATING" && retained.status === "CONVENED") return false;
  if (!statementActiveStatuses.includes(selected.status)
      && ["status", "outcome", "decree", "rejection", "no_quorum_close", "ballots"].some(key =>
        reviewCanonical(retained[key]) !== reviewCanonical(selected[key]))) return false;
  return selected.ballots.every(ballot => retained.ballots.some(next => reviewCanonical(next) === reviewCanonical(ballot)))
    && selected.statements.entries.every((entry, index) => reviewCanonical(entry) === reviewCanonical(retained.statements.entries[index]))
    && retained.statements.entries.some(entry => sameStatement(entry.statement, body));
}

function bindCouncilStatements(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("statement-form"), credential = get("statement-token"), command = get("statement-command");
  const button = get("statement-submit"), message = get("statement-message");
  let loaded = null, boundJson = null, busy = false;
  function refresh() { form.hidden = !loaded; button.disabled = busy || !loaded; }
  function show(record, json = null) {
    loaded = statementRecordValid(record) ? record : null;
    boundJson = json;
    credential.value = "";
    command.value = json || "";
    command.readOnly = json !== null;
    message.textContent = "";
    get("statement-target").textContent = loaded
      ? `Meeting: ${loaded.session_id}; revision: ${loaded.storage_revision}\nContext: ${loaded.context_digest}\nStatus: ${loaded.status}` : "";
    refresh();
  }
  statementViews.set(doc, { show });
  show(null);
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded) return;
    const token = credential.value;
    credential.value = "";
    let body, json;
    try {
      body = boundJson === null ? parseStatement(command.value) : JSON.parse(boundJson);
      if (!token || !statementBound(body, loaded)) throw new Error("Unbound statement");
      json = boundJson === null ? JSON.stringify(body) : boundJson;
    } catch {
      message.textContent = "Enter a fresh operator credential and the complete host-signed statement for this meeting and revision. Use the exact retained command for a historical retry.";
      return;
    }
    const selected = loaded;
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(selected, json);
    message.textContent = "Recording signed statement…";
    const uncertain = "Retention was not confirmed. Retry the original signed statement with a fresh credential, or reopen the meeting to inspect its current history.";
    try {
      const response = await fetcher(`/api/councils/meetings/statements?session_id=${encodeURIComponent(selected.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: json, cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok || response.status !== 200) { message.textContent = uncertain; return; }
      const retained = await response.json();
      if (!isCurrentDisplay()) return;
      if (!statementAcknowledged(retained, selected, body)) throw new Error("Unexpected statement response");
      showDecision(doc, retained);
      get("decision-message").textContent = "Statement retained. This submission casts no vote, records no attendance and requests no execution.";
    } catch {
      if (isCurrentDisplay()) message.textContent = uncertain;
    } finally {
      busy = false;
      refresh();
    }
  });
}

const ownerResponseFields = ["schema", "session_id", "context_digest", "action_id", "proposal_command_digest",
  "principal_id", "grant_id", "expected_storage_revision", "request_id", "response", "signature"];

function ownerResponseCommandValid(body) {
  return body !== null && typeof body === "object" && !Array.isArray(body)
    && Object.keys(body).length === ownerResponseFields.length && ownerResponseFields.every(key => Object.hasOwn(body, key))
    && body.schema === "oegov-action-owner-response-v1" && ["ACCEPT", "DECLINE"].includes(body.response)
    && ["session_id", "action_id", "principal_id", "grant_id", "request_id"].every(key => actionIdValid(body[key]))
    && ["context_digest", "proposal_command_digest", "signature"].every(key => actionDigestValid(body[key]))
    && Number.isSafeInteger(body.expected_storage_revision) && body.expected_storage_revision >= 1;
}

function parseOwnerResponse(text) {
  if (!actionTextValid(text, 16384)) throw new Error("Invalid signed response text");
  const body = JSON.parse(text);
  if (!ownerResponseCommandValid(body)) throw new Error("Invalid signed response fields");
  // The validated command is flat; values are numbers or restricted ASCII strings.
  const keys = [...text.matchAll(/("(?:\\.|[^"\\])*")\s*:/g)].map(match => JSON.parse(match[1]));
  if (keys.length !== ownerResponseFields.length || new Set(keys).size !== keys.length)
    throw new Error("Duplicate signed response fields");
  const pairs = [...text.matchAll(/("(?:\\.|[^"\\])*")\s*:\s*("(?:\\.|[^"\\])*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null)/g)];
  const revision = pairs.find(match => JSON.parse(match[1]) === "expected_storage_revision")[2];
  if (revision !== String(body.expected_storage_revision)) throw new Error("Noninteger revision token");
  return body;
}

function ownerResponseEligible(record, allowMaxRevision = false) {
  if (!actionRecordEligible(record, allowMaxRevision) || !record.action_proposals.entries.length) return false;
  const entries = record.action_proposals.entries;
  return entries.every(entry => entry !== null && typeof entry === "object" && !Array.isArray(entry))
    && new Set(entries.map(entry => entry.action_id)).size === entries.length
    && entries.every(entry => actionIdValid(entry.action_id) && actionDigestValid(entry.command_digest)
      && entry.source_receipt_digest === record.decree.receipt_digest && entry.status === "PROPOSED"
      && actionExecutionValid(entry, record) && entry.authority_effect === "None"
      && Number.isSafeInteger(entry.expected_storage_revision) && entry.expected_storage_revision >= 1
      && entry.expected_storage_revision < record.storage_revision && actionAcceptanceValid(entry, record));
}

function sameOwnerResponse(left, right) {
  return ownerResponseCommandValid(left) && ownerResponseCommandValid(right)
    && ownerResponseFields.every(key => left[key] === right[key]);
}

function ownerResponseBound(body, record) {
  if (!ownerResponseCommandValid(body) || body.session_id !== record.session_id
      || body.context_digest !== record.context_digest) return false;
  const entry = record.action_proposals.entries.find(item => item.action_id === body.action_id);
  if (!entry || entry.command_digest !== body.proposal_command_digest) return false;
  return entry.acceptance === "NOT_RECORDED"
    ? body.expected_storage_revision === record.storage_revision
    : sameOwnerResponse(body, entry.owner_response.response);
}

function ownerResponseAcknowledged(retained, selected, body) {
  if (!ownerResponseEligible(retained) || retained.session_id !== selected.session_id
      || !sameJurisdiction(retained.context, selected.context)
      || retained.context_digest !== selected.context_digest || retained.motion_text !== selected.motion_text
      || retained.decree.receipt_digest !== selected.decree.receipt_digest
      || ["council_id", "motion_id", "motion_revision", "motion_digest"].some(key => retained.context[key] !== selected.context[key])
      || retained.storage_revision <= body.expected_storage_revision || retained.storage_revision < selected.storage_revision) return false;
  const entry = retained.action_proposals.entries.find(item => item.action_id === body.action_id);
  const original = selected.action_proposals.entries.find(item => item.action_id === body.action_id);
  return !!entry && sameOwnerResponse(entry.owner_response?.response, body)
    && Object.keys(original).filter(key => !["owner_response", "acceptance", "execution", "review", "review_record_digest"].includes(key))
      .every(key => entry[key] === original[key]);
}

function bindActionOwnerResponses(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("owner-response-form"), credential = get("owner-response-token"), command = get("owner-response-command");
  const button = get("owner-response-submit"), message = get("owner-response-message");
  let loaded = null, boundBody = null, busy = false;
  function refresh() { form.hidden = !loaded; button.disabled = busy || !loaded; }
  function show(record, body = null) {
    loaded = ownerResponseEligible(record) ? record : null;
    boundBody = body;
    credential.value = "";
    command.value = body ? JSON.stringify(body, null, 2) : "";
    command.readOnly = !!body;
    message.textContent = "";
    get("owner-response-target").textContent = loaded ? [
      `Meeting: ${loaded.session_id}; revision: ${loaded.storage_revision}`, `Context: ${loaded.context_digest}`,
      ...loaded.action_proposals.entries.map(entry => `Action: ${entry.action_id}; proposal: ${entry.command_digest}; acceptance: ${entry.acceptance}`),
    ].join("\n") : "";
    refresh();
  }
  ownerResponseViews.set(doc, { show });
  show(null);
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded) return;
    const token = credential.value;
    credential.value = "";
    let body;
    try {
      body = boundBody || parseOwnerResponse(command.value);
      if (!token || !ownerResponseBound(body, loaded)) throw new Error("Unbound response");
    } catch {
      message.textContent = "Enter a fresh operator credential and the complete signed response for this proposal and revision. Use the exact retained command for a historical retry.";
      return;
    }
    const selected = loaded;
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(selected, body);
    message.textContent = "Recording signed owner response…";
    const uncertain = "Retention was not confirmed. Retry the original signed response with a fresh credential, or reopen the meeting to inspect its current history.";
    try {
      const response = await fetcher(`/api/councils/meetings/action-owner-responses?session_id=${encodeURIComponent(selected.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: JSON.stringify(body), cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok || response.status !== 200) { message.textContent = uncertain; return; }
      const retained = await response.json();
      if (!isCurrentDisplay()) return;
      if (!ownerResponseAcknowledged(retained, selected, body)) throw new Error("Unexpected owner response");
      showDecision(doc, retained);
      get("decision-message").textContent = "Owner response retained. Downstream observations are shown separately; this submission requests no execution.";
    } catch {
      if (isCurrentDisplay()) message.textContent = uncertain;
    } finally {
      busy = false;
      refresh();
    }
  });
}

const attemptCommandFields = ["action_id", "attempt_id", "proposal_command_digest", "owner_response_digest",
  "downstream_request_id", "downstream_request_digest", "expected_incident_revision"];
const attemptStates = ["SUBMITTED", "QUEUED", "PREFLIGHT", "RUNNING", "VERIFYING", "NEEDS_INPUT",
  "STATUS_UNKNOWN", "CANCELLED", "COMPLETED", "REFUSED", "FAILED"];

function attemptNativeId(value) {
  return typeof value === "string" && /^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$/.test(value) && value === value.trim();
}

function attemptDigest(value) {
  return typeof value === "string" && value.length === 71 && /^sha256:[0-9a-f]{64}$/.test(value);
}

function attemptRevision(value) { return Number.isSafeInteger(value) && value >= 1; }

function attemptTime(value) {
  return typeof value === "string" && value.length === 27 && /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{6}Z$/.test(value);
}

function attemptCommandValid(command) {
  return command && Object.keys(command).length === attemptCommandFields.length
    && attemptCommandFields.every(key => Object.hasOwn(command, key))
    && actionIdValid(command.action_id) && actionIdValid(command.attempt_id)
    && actionDigestValid(command.proposal_command_digest) && actionDigestValid(command.owner_response_digest)
    && attemptNativeId(command.downstream_request_id) && attemptDigest(command.downstream_request_digest)
    && attemptRevision(command.expected_incident_revision);
}

function attemptObservationShape(observation) {
  return observation && attemptNativeId(observation.task_id) && attemptDigest(observation.envelope_digest)
    && typeof observation.repository === "string" && observation.repository === observation.repository.trim()
    && /^[A-Za-z0-9][A-Za-z0-9._:/-]{0,254}$/.test(observation.repository)
    && typeof observation.repository_head_sha === "string" && observation.repository_head_sha.length === 40
    && /^[0-9a-f]{40}$/.test(observation.repository_head_sha) && attemptDigest(observation.policy_digest)
    && attemptStates.includes(observation.state) && attemptRevision(observation.version)
    && observation.version <= 1e9 && attemptRevision(observation.expected_version) && observation.expected_version < 1e9
    && attemptDigest(observation.chain_tip) && attemptTime(observation.observed_at)
    && (observation.version < observation.expected_version ? observation.prefix_tip === null : attemptDigest(observation.prefix_tip))
    && (observation.version <= observation.expected_version ? observation.cancellation_event_json === null
      : typeof observation.cancellation_event_json === "string" && observation.cancellation_event_json.length > 0
        && observation.cancellation_event_json.length <= 4096);
}

function attemptObservationValid(observation, request, mandate) {
  return attemptObservationShape(observation) && observation.task_id === request.task_id
    && observation.envelope_digest === request.envelope_digest && observation.expected_version === request.expected_version
    && observation.repository === mandate.repository && observation.repository_head_sha === mandate.repository_head_sha
    && observation.policy_digest === mandate.policy_digest && observation.version >= request.expected_version;
}

function attemptCancellationShape(observation, request, prefix) {
  if (observation.state !== "CANCELLED" || observation.version <= request.expected_version) return false;
  try {
    const event = JSON.parse(observation.cancellation_event_json);
    return event?.schema === "omega.oeos.harness-event.v1" && event.authority_effect === "None"
      && event.task_id === request.task_id && event.sequence === request.expected_version + 1
      && event.event_type === "TASK_CANCELLED" && event.from_state === "QUEUED" && event.to_state === "CANCELLED"
      && event.previous_event_digest === prefix && attemptDigest(event.payload_digest) && attemptDigest(event.event_digest)
      && attemptTime(event.occurred_at_utc)
      && (observation.version !== event.sequence || observation.chain_tip === event.event_digest);
  } catch { return false; }
}

function attemptIncidentValid(incident, command, owner) {
  const request = incident?.request, mandate = incident?.mandate;
  return incident?.authority_effect === "None" && ["REQUESTED", "UNKNOWN", "REFUSED", "OBSERVED_APPLIED"].includes(incident.status)
    && incident.revision === command.expected_incident_revision && typeof incident.residual_code === "string"
    && incident.residual_code.length >= 1 && incident.residual_code.length <= 128
    && attemptTime(incident.created_at) && attemptTime(incident.updated_at)
    && request?.schema === "oegov-queued-halt-request-v1" && request.action === "CANCEL_QUEUED_TASK"
    && request.request_id === command.downstream_request_id && request.principal_id === owner.principal_id
    && attemptNativeId(request.incident_id) && attemptNativeId(request.delegation_id) && attemptNativeId(request.task_id)
    && attemptDigest(request.delegation_digest) && attemptDigest(request.envelope_digest) && attemptDigest(request.evidence_digest)
    && actionDigestValid(request.signature) && attemptTime(request.expires_at)
    && attemptRevision(request.expected_version) && request.expected_version <= 999999999
    && mandate?.schema === "oegov-queued-halt-mandate-v1" && mandate.action === request.action
    && ["delegation_id", "principal_id", "task_id", "expected_version", "envelope_digest"].every(key => mandate[key] === request[key])
    && typeof mandate.repository === "string" && mandate.repository === mandate.repository.trim()
    && /^[A-Za-z0-9][A-Za-z0-9._:/-]{0,254}$/.test(mandate.repository)
    && typeof mandate.repository_head_sha === "string" && mandate.repository_head_sha.length === 40 && /^[0-9a-f]{40}$/.test(mandate.repository_head_sha)
    && attemptDigest(mandate.policy_digest) && attemptTime(mandate.valid_from) && attemptTime(mandate.expires_at)
    && typeof mandate.human_delegation_ref === "string" && mandate.human_delegation_ref.length > 0
    && Number.isSafeInteger(mandate.revocation_generation) && mandate.revocation_generation >= 0 && mandate.revocation_generation <= 1e9
    && attemptObservationValid(incident.before, request, mandate) && incident.before.state === "QUEUED"
    && incident.before.version === request.expected_version && incident.before.chain_tip === incident.before.prefix_tip
    && (incident.after === null ? incident.status !== "OBSERVED_APPLIED"
      : ["UNKNOWN", "OBSERVED_APPLIED"].includes(incident.status) && attemptObservationShape(incident.after)
        && (incident.status !== "OBSERVED_APPLIED" || attemptObservationValid(incident.after, request, mandate)
          && incident.after.prefix_tip === incident.before.chain_tip
          && attemptCancellationShape(incident.after, request, incident.before.chain_tip)));
}

function attemptRecordValid(record, retained, sequence) {
  if (!record || !attemptCommandValid(record.command)) return false;
  const entry = retained.action_proposals.entries.find(item => item.action_id === record.command.action_id);
  const owner = entry?.owner_response;
  return entry?.acceptance === "ACCEPTED" && actionAcceptanceValid(entry, retained)
    && record.sequence === sequence && actionIdValid(record.request_id)
    && actionDigestValid(record.command_digest) && actionDigestValid(record.record_digest)
    && record.command.proposal_command_digest === entry.command_digest
    && record.command.owner_response_digest === owner.response_digest
    && attemptRevision(record.expected_storage_revision) && record.expected_storage_revision > owner.response.expected_storage_revision
    && record.expected_storage_revision < retained.storage_revision
    && ["OBSERVED_QUEUED_CANCELLATION", "UNCONFIRMED"].includes(record.result)
    && attemptIncidentValid(record.incident, record.command, owner.response)
    && attemptObservationValid(record.readback, record.incident.request, record.incident.mandate)
    && record.readback.prefix_tip === record.incident.before.chain_tip
    && (record.result !== "OBSERVED_QUEUED_CANCELLATION"
      || attemptCancellationShape(record.readback, record.incident.request, record.incident.before.chain_tip));
}

function attemptHistoryValid(retained) {
  const history = retained.action_attempts;
  if (history?.provenance !== "CONFIGURED_DOWNSTREAM_READBACK" || history.authority_effect !== "None"
      || !Array.isArray(history.entries) || history.entries.length > 128) return false;
  const ids = new Set(), attempts = new Map();
  let revision = 0;
  return history.entries.every((record, index) => {
    if (!attemptRecordValid(record, retained, index + 1) || ids.has(record.request_id)
        || record.expected_storage_revision <= revision) return false;
    const previous = attempts.get(record.command.attempt_id);
    if (previous && attemptCommandFields.some(key => key !== "expected_incident_revision" && previous[key] !== record.command[key])) return false;
    ids.add(record.request_id); attempts.set(record.command.attempt_id, record.command);
    revision = record.expected_storage_revision;
    return true;
  });
}

function actionAttemptEligible(record) {
  try {
    return ownerResponseEligible(record, true) && actionIdValid(record.context.council_id) && actionIdValid(record.context.motion_id)
      && attemptRevision(record.context.motion_revision) && attemptHistoryValid(record)
      && record.action_proposals.entries.every((entry, index) => entry.sequence === index + 1 && actionIdValid(entry.request_id)
        && actionTextValid(entry.proposed_owner_label, 256) && actionTextValid(entry.description, 8192)
        && actionTextValid(entry.due_condition, 4096) && actionTextValid(entry.execution_scope, 8192))
      && record.action_proposals.entries.some(entry => entry.acceptance === "ACCEPTED");
  } catch { return false; }
}

function attemptBody(loaded, fields, actionId) {
  const entry = loaded.action_proposals.entries.find(item => item.action_id === actionId && item.acceptance === "ACCEPTED");
  const rawRevision = fields.expected_incident_revision.value;
  if (!entry || !/^[1-9][0-9]*$/.test(rawRevision)) throw new Error("Invalid attempt source or revision");
  const command = { action_id: entry.action_id, attempt_id: fields.attempt_id.value,
    proposal_command_digest: entry.command_digest, owner_response_digest: entry.owner_response.response_digest,
    downstream_request_id: fields.downstream_request_id.value, downstream_request_digest: fields.downstream_request_digest.value,
    expected_incident_revision: Number(rawRevision) };
  if (String(command.expected_incident_revision) !== rawRevision || !attemptCommandValid(command)
      || !actionIdValid(fields.request_id.value)) throw new Error("Invalid attempt fields");
  const history = loaded.action_attempts.entries;
  const existing = history.find(record => record.request_id === fields.request_id.value);
  if (existing && attemptCommandFields.some(key => existing.command[key] !== command[key])) throw new Error("Request conflict");
  if (!existing && entry.review === "CLOSED") throw new Error("Action closed by council review");
  const previous = history.find(record => record.command.attempt_id === command.attempt_id);
  if (previous && attemptCommandFields.some(key => key !== "expected_incident_revision" && previous.command[key] !== command[key])) {
    throw new Error("Attempt identity conflict");
  }
  if (!existing && history.length === 128) throw new Error("Attempt capacity reached");
  if (!existing && loaded.storage_revision === Number.MAX_SAFE_INTEGER) throw new Error("No safely representable successor");
  return { request_id: fields.request_id.value, expected_storage_revision: existing?.expected_storage_revision || loaded.storage_revision,
    context_digest: loaded.context_digest, ...command };
}

function attemptAcknowledged(retained, selected, body) {
  if (!actionAttemptEligible(retained) || retained.session_id !== selected.session_id || retained.context_digest !== body.context_digest
      || !sameJurisdiction(retained.context, selected.context)
      || retained.motion_text !== selected.motion_text || retained.decree.receipt_digest !== selected.decree.receipt_digest
      || ["council_id", "motion_id", "motion_revision", "motion_digest"].some(key => retained.context[key] !== selected.context[key])
      || retained.storage_revision < selected.storage_revision || retained.storage_revision <= body.expected_storage_revision) return false;
  const original = selected.action_proposals.entries.find(entry => entry.action_id === body.action_id);
  const proposal = retained.action_proposals.entries.find(entry => entry.action_id === body.action_id);
  const matches = retained.action_attempts.entries.filter(record => record.request_id === body.request_id);
  return proposal && matches.length === 1 && matches[0].expected_storage_revision === body.expected_storage_revision
    && attemptCommandFields.every(key => matches[0].command[key] === body[key])
    && Object.keys(original).filter(key => !["owner_response", "execution", "review", "review_record_digest"].includes(key))
      .every(key => proposal[key] === original[key])
    && proposal.owner_response.response_digest === original.owner_response.response_digest
    && proposal.owner_response.sequence === original.owner_response.sequence
    && sameOwnerResponse(proposal.owner_response.response, original.owner_response.response);
}

const reviewCommandFields = ["action_id", "attempt_record_digest", "disposition", "reason", "previous_review_digest",
  "review_session_id", "review_context_digest", "review_receipt_digest", "expected_review_revision"];

function reviewKeys(value, keys) {
  return value !== null && typeof value === "object" && !Array.isArray(value)
    && Object.keys(value).length === keys.length && keys.every(key => Object.hasOwn(value, key));
}

function reviewCanonical(value) {
  const sorted = item => Array.isArray(item) ? item.map(sorted) : item && typeof item === "object"
    ? Object.fromEntries(Object.keys(item).sort().map(key => [key, sorted(item[key])])) : item;
  return JSON.stringify(sorted(value)).replace(/[\u007f-\uffff]/g,
    character => `\\u${character.charCodeAt(0).toString(16).padStart(4, "0")}`);
}

function reviewCommandValid(command) {
  const followUp = command?.disposition === "FOLLOW_UP";
  return reviewKeys(command, [...reviewCommandFields, ...(followUp ? ["follow_up"] : [])]) && actionIdValid(command.action_id)
    && actionDigestValid(command.attempt_record_digest) && ["CLOSE", "DEFER", "FOLLOW_UP"].includes(command.disposition)
    && actionTextValid(command.reason, 4096)
    && (command.previous_review_digest === null || actionDigestValid(command.previous_review_digest))
    && actionIdValid(command.review_session_id) && actionDigestValid(command.review_context_digest)
    && actionDigestValid(command.review_receipt_digest) && attemptRevision(command.expected_review_revision)
    && (!followUp || reviewFollowUpSpecValid(command.follow_up)
      && command.follow_up.child_session_id !== command.review_session_id);
}

function reviewFollowUpSpecValid(spec) {
  return reviewKeys(spec, ["child_session_id", "profile_id", "profile_digest", "topic", "motion_id",
    "motion_revision", "motion_text", "evidence_digest"])
    && ["child_session_id", "profile_id", "motion_id"].every(key => actionIdValid(spec[key]))
    && actionDigestValid(spec.profile_digest) && actionDigestValid(spec.evidence_digest) && spec.motion_revision === 1
    && actionTextValid(spec.topic, 4096) && Array.from(spec.topic).length <= 1024
    && actionTextValid(spec.motion_text, 262144) && Array.from(spec.motion_text).length <= 65536;
}

function reviewMotion(source, command) {
  const proposal = source.action_proposals.entries.find(entry => entry.action_id === command.action_id);
  const motion = reviewCanonical({ schema: command.disposition === "FOLLOW_UP" ? "oegov-action-review-motion-v2" : "oegov-action-review-motion-v1", source_session_id: source.session_id,
    source_context_digest: source.context_digest, source_receipt_digest: source.decree.receipt_digest,
    action_id: command.action_id, proposal_command_digest: proposal.command_digest,
    owner_response_digest: proposal.owner_response.response_digest, attempt_record_digest: command.attempt_record_digest,
    previous_review_digest: command.previous_review_digest, disposition: command.disposition, reason: command.reason,
    ...(command.disposition === "FOLLOW_UP" ? { follow_up: command.follow_up } : {}) });
  if (motion.length > 65536) throw new Error("Review motion is too large");
  return motion;
}

function reviewContextValid(context) {
  return reviewKeys(context, ["council_id", "roster_revision", "seats", "motion_id", "motion_revision",
    "motion_digest", "evidence_digest", "contract_digest", "policy_id",
    ...(Object.hasOwn(context || {}, "jurisdiction") ? ["jurisdiction"] : []),
    ...(Object.hasOwn(context || {}, "appeal_binding") ? ["appeal_binding"] : [])]) && jurisdictionValid(context)
    && (!Object.hasOwn(context, "appeal_binding")
      || Object.hasOwn(context, "jurisdiction") && actionDigestValid(context.appeal_binding))
    && ["council_id", "roster_revision", "motion_id"].every(key => actionIdValid(context[key]))
    && attemptRevision(context.motion_revision) && context.policy_id === "standard-proposal-v1"
    && ["motion_digest", "evidence_digest", "contract_digest"].every(key => actionDigestValid(context[key]))
    && Array.isArray(context.seats) && context.seats.length > 0
    && context.seats.some(seat => seat.role === "VOTER")
    && new Set(context.seats.map(seat => seat.seat_id)).size === context.seats.length
    && context.seats.every(seat => reviewKeys(seat, ["seat_id", "weight", "role", "recused"])
      && actionIdValid(seat.seat_id) && typeof seat.recused === "boolean" && ["VOTER", "OBSERVER", "BLACKROD"].includes(seat.role)
      && Array.isArray(seat.weight) && seat.weight.length === 2 && Number.isSafeInteger(seat.weight[0])
      && attemptRevision(seat.weight[1]) && (seat.role === "VOTER" ? seat.weight[0] > 0 : seat.weight[0] === 0));
}

function reviewBallotsValid(snapshot, owner) {
  const decision = snapshot.decision, ballots = decision.ballots;
  return Array.isArray(ballots) && ballots.length > 0 && ballots.some(ballot => ballot.choice === "AYE")
    && new Set(ballots.map(ballot => ballot.seat_id)).size === ballots.length
    && ballots.every(ballot => {
      const seat = decision.context.seats.find(item => item.seat_id === ballot.seat_id);
      return reviewKeys(ballot, ["scheme", "session_id", "context_digest", "principal_id", "seat_id", "grant_id", "choice", "signature"])
        && ballot.scheme === "oegov-ballot-hmac-sha256-v1" && ballot.session_id === snapshot.session_id
        && ballot.context_digest === decision.context_digest && ballot.principal_id !== owner.response.principal_id
        && ["principal_id", "seat_id", "grant_id"].every(key => actionIdValid(ballot[key]))
        && ["AYE", "NAY", "ABSTAIN"].includes(ballot.choice) && actionDigestValid(ballot.signature)
        && seat?.role === "VOTER" && seat.recused === false;
    }) && reviewSupported(decision);
}

function reviewOutcome(decision) {
  const add = (left, weight) => {
    const numerator = left[0] * BigInt(weight[1]) + BigInt(weight[0]) * left[1];
    const denominator = left[1] * BigInt(weight[1]);
    let a = numerator, b = denominator;
    while (b !== 0n) { const remainder = a % b; a = b; b = remainder; }
    return [numerator / a, denominator / a];
  };
  let electorate = [0n, 1n], participating = [0n, 1n], aye = [0n, 1n];
  const choices = new Map(decision.ballots.map(ballot => [ballot.seat_id, ballot.choice]));
  for (const seat of decision.context.seats) {
    if (seat.role !== "VOTER") continue;
    electorate = add(electorate, seat.weight);
    if (choices.has(seat.seat_id)) participating = add(participating, seat.weight);
    if (choices.get(seat.seat_id) === "AYE") aye = add(aye, seat.weight);
  }
  if (2n * participating[0] * electorate[1] <= electorate[0] * participating[1]) return "NO_QUORUM";
  return 2n * aye[0] * participating[1] > participating[0] * aye[1] ? "SUPPORTED_PROPOSAL" : "REJECTED";
}

function reviewSupported(decision) {
  return reviewOutcome(decision) === "SUPPORTED_PROPOSAL";
}

function reviewSnapshotValid(snapshot, command, source) {
  const proposal = source.action_proposals.entries.find(entry => entry.action_id === command.action_id);
  return proposal?.acceptance === "ACCEPTED"
    && reviewKeys(snapshot, ["session_id", "storage_revision", "decision", "motion_text", "finalization_request", "receipt_digest", "authority_effect"])
    && snapshot.session_id === command.review_session_id && snapshot.session_id !== source.session_id
    && snapshot.storage_revision === command.expected_review_revision && snapshot.receipt_digest === command.review_receipt_digest
    && snapshot.authority_effect === "None" && reviewKeys(snapshot.decision, ["context", "context_digest", "ballots"])
    && snapshot.decision.context_digest === command.review_context_digest && reviewContextValid(snapshot.decision.context)
    && !Object.hasOwn(snapshot.decision.context, "appeal_binding")
    && sameJurisdiction(snapshot.decision.context, source.context) && jurisdictionAllowsDecision(snapshot.decision.context)
    && ["council_id", "contract_digest", "policy_id"].every(key => snapshot.decision.context[key] === source.context[key])
    && snapshot.decision.context.evidence_digest === command.attempt_record_digest
    && snapshot.motion_text === reviewMotion(source, command) && snapshot.motion_text.length <= 65536
    && reviewKeys(snapshot.finalization_request, ["request_id", "command_digest"])
    && actionIdValid(snapshot.finalization_request.request_id) && actionDigestValid(snapshot.finalization_request.command_digest)
    && reviewBallotsValid(snapshot, proposal.owner_response);
}

function reviewHistoryValid(source) {
  const history = source.action_reviews;
  if (history?.provenance !== "RETAINED_COUNCIL_DECISION" || history.authority_effect !== "None"
      || !Array.isArray(history.entries) || history.entries.length > 128) return false;
  const requests = new Set(), sessions = new Set(), children = new Set(), latest = new Map();
  let revision = 0;
  for (const record of history.entries) {
    if (!reviewKeys(record, ["sequence", "request_id", "expected_storage_revision", "command", "command_digest", "review_snapshot", "record_digest",
        ...(record?.command?.disposition === "FOLLOW_UP" ? ["child_context"] : [])])
        || !reviewCommandValid(record.command) || record.sequence !== requests.size + 1
        || !actionIdValid(record.request_id) || requests.has(record.request_id) || sessions.has(record.command.review_session_id)
        || !actionDigestValid(record.command_digest) || !actionDigestValid(record.record_digest)
        || !attemptRevision(record.expected_storage_revision) || record.expected_storage_revision <= revision
        || record.expected_storage_revision >= source.storage_revision) return false;
    const command = record.command, previous = latest.get(command.action_id);
    const attempts = source.action_attempts.entries.filter(attempt => attempt.command.action_id === command.action_id);
    const selected = attempts.filter(attempt => attempt.expected_storage_revision < record.expected_storage_revision).at(-1);
    if (previous?.command.disposition === "CLOSE" || command.previous_review_digest !== (previous?.record_digest || null)
        || !selected || selected.record_digest !== command.attempt_record_digest
        || command.disposition === "CLOSE" && (selected.result !== "OBSERVED_QUEUED_CANCELLATION"
          || attempts.some(attempt => attempt.expected_storage_revision >= record.expected_storage_revision))
        || !reviewSnapshotValid(record.review_snapshot, command, source)
        || command.disposition === "FOLLOW_UP" && (!reviewChildContextValid(record, source)
          || children.has(command.follow_up.child_session_id))) return false;
    if (command.disposition === "FOLLOW_UP") children.add(command.follow_up.child_session_id);
    requests.add(record.request_id); sessions.add(command.review_session_id); latest.set(command.action_id, record);
    revision = record.expected_storage_revision;
  }
  return source.action_proposals.entries.every(proposal => {
    const record = latest.get(proposal.action_id);
    return record ? proposal.review === ({ CLOSE: "CLOSED", DEFER: "DEFERRED", FOLLOW_UP: "FOLLOW_UP_RAISED" }[record.command.disposition])
      && proposal.review_record_digest === record.record_digest : proposal.review === undefined && proposal.review_record_digest === undefined;
  });
}

function reviewChildContextValid(record, source) {
  const spec = record.command.follow_up, context = record.child_context;
  return reviewContextValid(context) && spec.child_session_id !== source.session_id
    && !Object.hasOwn(context, "appeal_binding")
    && sameJurisdiction(context, source.context)
    && spec.child_session_id !== record.command.review_session_id
    && ["council_id", "contract_digest", "policy_id"].every(key => context[key] === source.context[key])
    && ["motion_id", "motion_revision", "evidence_digest"].every(key => context[key] === spec[key]);
}

function actionReviewEligible(source) {
  try {
    return actionAttemptEligible(source) && reviewContextValid(source.context) && reviewHistoryValid(source)
      && source.action_proposals.entries.some(proposal => proposal.acceptance === "ACCEPTED"
        && source.action_attempts.entries.some(attempt => attempt.command.action_id === proposal.action_id));
  } catch { return false; }
}

function reviewChildDraft(source, fields, existing) {
  const spec = { ...Object.fromEntries(Object.entries(fields).map(([key, field]) => [key, field.value])), motion_revision: 1 };
  if (!reviewFollowUpSpecValid(spec) || spec.child_session_id === source.session_id)
    throw new Error("Invalid follow-up specification");
  if (existing) {
    const original = existing.command.follow_up;
    if (!original || Object.keys(spec).some(key => ["topic", "motion_text"].includes(key)
      ? spec[key].replace(/\r\n?/g, "\n") !== original[key].replace(/\r\n?/g, "\n") : spec[key] !== original[key]))
      throw new Error("Historical follow-up conflict");
    return original;
  }
  if (source.action_reviews.entries.some(record => record.command.follow_up?.child_session_id === spec.child_session_id))
    throw new Error("Follow-up child already retained");
  return spec;
}

function reviewDraft(source, fields, actionId, childFields) {
  const proposal = source.action_proposals.entries.find(entry => entry.action_id === actionId && entry.acceptance === "ACCEPTED");
  if (!proposal || !["CLOSE", "DEFER", "FOLLOW_UP"].includes(fields.disposition.value) || !actionTextValid(fields.reason.value, 4096))
    throw new Error("Invalid review source or reason");
  const history = source.action_reviews.entries;
  const existing = history.find(record => record.request_id === fields.request_id.value);
  const followUp = fields.disposition.value === "FOLLOW_UP" ? reviewChildDraft(source, childFields, existing) : null;
  if (followUp && followUp.child_session_id === fields.review_session_id.value) throw new Error("Follow-up session conflict");
  if (existing) {
    const command = existing.command;
    if (command.action_id !== actionId || command.disposition !== fields.disposition.value
        || command.reason.replace(/\r\n?/g, "\n") !== fields.reason.value.replace(/\r\n?/g, "\n"))
      throw new Error("Historical request conflict");
    return { existing, command: { ...command } };
  }
  const previous = history.filter(record => record.command.action_id === actionId).at(-1);
  const attempt = source.action_attempts.entries.filter(record => record.command.action_id === actionId).at(-1);
  if (!attempt || previous?.command.disposition === "CLOSE" || history.length === 128
      || source.storage_revision === Number.MAX_SAFE_INTEGER
      || fields.disposition.value === "CLOSE" && attempt.result !== "OBSERVED_QUEUED_CANCELLATION")
    throw new Error("Fresh review unavailable");
  return { existing: null, command: { action_id: actionId, attempt_record_digest: attempt.record_digest,
    disposition: fields.disposition.value, reason: fields.reason.value, previous_review_digest: previous?.record_digest || null,
    ...(followUp ? { follow_up: followUp } : {}) } };
}

function reviewBody(source, fields, actionId, childFields) {
  const { existing, command } = reviewDraft(source, fields, actionId, childFields);
  reviewMotion(source, command);
  const rawRevision = fields.expected_review_revision.value;
  const pins = { review_session_id: fields.review_session_id.value, review_context_digest: fields.review_context_digest.value,
    review_receipt_digest: fields.review_receipt_digest.value, expected_review_revision: Number(rawRevision) };
  if (typeof rawRevision !== "string" || !/^[1-9][0-9]*$/.test(rawRevision) || String(pins.expected_review_revision) !== rawRevision
      || !actionIdValid(fields.request_id.value) || !reviewCommandValid({ ...command, ...pins })
      || pins.review_session_id === source.session_id) throw new Error("Invalid review pins");
  if (existing ? Object.keys(pins).some(key => command[key] !== pins[key])
    : source.action_reviews.entries.some(record => record.command.review_session_id === pins.review_session_id))
    throw new Error("Review request or session conflict");
  return { request_id: fields.request_id.value, expected_storage_revision: existing?.expected_storage_revision || source.storage_revision,
    context_digest: source.context_digest, ...command, ...pins };
}

function reviewAcknowledged(retained, selected, body) {
  if (!actionReviewEligible(retained) || retained.session_id !== selected.session_id || retained.context_digest !== body.context_digest
      || retained.motion_text !== selected.motion_text || retained.decree.receipt_digest !== selected.decree.receipt_digest
      || reviewCanonical(retained.context) !== reviewCanonical(selected.context)
      || retained.storage_revision < selected.storage_revision || retained.storage_revision <= body.expected_storage_revision) return false;
  const records = retained.action_reviews.entries.filter(record => record.request_id === body.request_id);
  if (records.length !== 1 || records[0].expected_storage_revision !== body.expected_storage_revision
      || reviewCommandFields.some(key => records[0].command[key] !== body[key])
      || body.disposition === "FOLLOW_UP" && reviewCanonical(records[0].command.follow_up) !== reviewCanonical(body.follow_up)) return false;
  const original = selected.action_proposals.entries.find(entry => entry.action_id === body.action_id);
  const proposal = retained.action_proposals.entries.find(entry => entry.action_id === body.action_id);
  return Object.keys(original).filter(key => !["execution", "review", "review_record_digest"].includes(key))
    .every(key => reviewCanonical(proposal[key]) === reviewCanonical(original[key]))
    && ["action_attempts", "action_reviews"].every(key => selected[key].entries.every((record, index) =>
      reviewCanonical(retained[key].entries[index]) === reviewCanonical(record)));
}

function bindActionReviews(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("action-review-form"), credential = get("action-review-token"), action = get("action-review-action-id");
  const button = get("action-review-submit"), message = get("action-review-message");
  const fields = { request_id: get("action-review-request-id"), disposition: get("action-review-disposition"),
    reason: get("action-review-reason"), review_session_id: get("action-review-review-session-id"),
    review_context_digest: get("action-review-review-context-digest"), review_receipt_digest: get("action-review-review-receipt-digest"),
    expected_review_revision: get("action-review-review-revision") };
  const childFields = { child_session_id: get("action-review-child-session-id"), profile_id: get("action-review-child-profile-id"),
    profile_digest: get("action-review-child-profile-digest"), topic: get("action-review-child-topic"),
    motion_id: get("action-review-child-motion-id"), motion_text: get("action-review-child-motion-text"),
    evidence_digest: get("action-review-child-evidence-digest") };
  let loaded = null, boundJson = null, busy = false;
  function refresh() {
    form.hidden = !loaded; button.disabled = busy || !loaded; action.disabled = !!boundJson || busy || !loaded;
    for (const field of Object.values(fields)) field.readOnly = !!boundJson;
    fields.disposition.disabled = !!boundJson || busy || !loaded;
    const followUp = fields.disposition.value === "FOLLOW_UP";
    get("action-review-follow-up-fields").hidden = !followUp;
    for (const field of Object.values(childFields)) {
      field.disabled = !followUp || busy || !loaded;
      field.required = followUp && !!loaded;
      field.readOnly = !!boundJson;
    }
  }
  function preview() {
    get("action-review-motion").textContent = ""; get("action-review-evidence").textContent = "";
    if (!loaded) return;
    try {
      const command = boundJson ? JSON.parse(boundJson) : reviewDraft(loaded, fields, action.value, childFields).command;
      get("action-review-motion").textContent = reviewMotion(loaded, command);
      get("action-review-evidence").textContent = command.attempt_record_digest;
    } catch { /* An incomplete or conflicting command has no usable motion preview. */ }
  }
  function show(record, retryJson = null) {
    loaded = actionReviewEligible(record) ? record : null;
    boundJson = loaded ? retryJson : null;
    const body = boundJson ? JSON.parse(boundJson) : null;
    credential.value = "";
    const entries = loaded ? loaded.action_proposals.entries.filter(entry => entry.acceptance === "ACCEPTED"
      && loaded.action_attempts.entries.some(attempt => attempt.command.action_id === entry.action_id)) : [];
    action.replaceChildren(...entries.map(entry => {
      const option = doc.createElement("option"); option.value = entry.action_id;
      option.textContent = `${entry.action_id}: ${entry.description}`; return option;
    }));
    action.value = body?.action_id || entries[0]?.action_id || "";
    for (const [key, field] of Object.entries(fields)) field.value = body ? String(body[key]) : key === "disposition" ? "CLOSE" : "";
    for (const [key, field] of Object.entries(childFields)) field.value = body?.follow_up ? String(body.follow_up[key]) : "";
    get("action-review-target").textContent = loaded ? [
      `Meeting: ${loaded.session_id}; revision: ${loaded.storage_revision}`, `Context: ${loaded.context_digest}`,
      `Source decision receipt: ${loaded.decree.receipt_digest}`,
      ...entries.map(entry => `Action: ${entry.action_id}; review: ${entry.review || "NOT_RECORDED"}`),
      body ? "Retrying the exact original request; its source revision, reason and evidence remain fixed." : "",
      loaded.action_reviews.entries.length === 128 ? "Review history is full. Only an exact retained request can be retried." : "",
      loaded.storage_revision === Number.MAX_SAFE_INTEGER ? "The browser revision limit is reached. Only an exact retained request can be retried." : "",
      "A closed action permits only an exact historical retry. A fresh CLOSE needs observed queued cancellation evidence.",
    ].join("\n") : "";
    message.textContent = ""; refresh(); preview();
  }
  actionReviewViews.set(doc, { show });
  show(null);
  for (const field of [action, ...Object.values(fields), ...Object.values(childFields)]) {
    const changed = () => { refresh(); preview(); };
    field.addEventListener("input", changed); field.addEventListener("change", changed);
  }
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded) return;
    const token = credential.value; credential.value = "";
    let body, serialized;
    try {
      if (!token) throw new Error("Credential required");
      body = boundJson ? JSON.parse(boundJson) : reviewBody(loaded, fields, action.value, childFields);
      serialized = boundJson || JSON.stringify(body);
    } catch {
      message.textContent = "Enter a fresh operator credential, exact review fields and lowercase digests, and a positive decimal reviewing revision. FOLLOW_UP also needs a fresh child specification whose complete review motion fits 65,536 characters. Reuse a local request ID only for its unchanged retained command. Fresh reviews need an open action and available capacity.";
      return;
    }
    const selected = loaded;
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(selected, serialized);
    message.textContent = "Retaining finalized council review…";
    const uncertain = "Retention was not confirmed. Retry the original request with a fresh credential, or reopen the meeting to inspect its review history.";
    try {
      const response = await fetcher(`/api/councils/meetings/action-reviews?session_id=${encodeURIComponent(selected.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: serialized, cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok || response.status !== 200) { message.textContent = uncertain; return; }
      const retained = await response.json();
      if (!isCurrentDisplay()) return;
      if (!reviewAcknowledged(retained, selected, body)) throw new Error("Unexpected council review");
      showDecision(doc, retained);
      get("decision-message").textContent = body.disposition === "FOLLOW_UP"
        ? "Council review and follow-up proceeding retained. The child has independent votes; its current status is not reported here. This submission requested no execution."
        : "Finalized council review retained. This submission cast no votes and requested no execution.";
    } catch {
      if (isCurrentDisplay()) message.textContent = uncertain;
    } finally { busy = false; refresh(); }
  });
}

function bindActionAttempts(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("action-attempt-form"), credential = get("action-attempt-token"), action = get("action-attempt-action-id");
  const button = get("action-attempt-submit"), message = get("action-attempt-message");
  const fields = { request_id: get("action-attempt-request-id"), attempt_id: get("action-attempt-attempt-id"),
    downstream_request_id: get("action-attempt-downstream-request-id"), downstream_request_digest: get("action-attempt-downstream-request-digest"),
    expected_incident_revision: get("action-attempt-incident-revision") };
  let loaded = null, boundJson = null, busy = false;
  function refresh() {
    form.hidden = !loaded; button.disabled = busy || !loaded; action.disabled = !!boundJson || busy || !loaded;
    for (const field of Object.values(fields)) field.readOnly = !!boundJson;
  }
  function show(record, retryJson = null) {
    loaded = actionAttemptEligible(record) ? record : null;
    boundJson = loaded ? retryJson : null;
    const body = boundJson ? JSON.parse(boundJson) : null;
    credential.value = "";
    const entries = loaded ? loaded.action_proposals.entries.filter(entry => entry.acceptance === "ACCEPTED") : [];
    action.replaceChildren(...entries.map(entry => {
      const option = doc.createElement("option"); option.value = entry.action_id;
      option.textContent = `${entry.action_id}: ${entry.description}`; return option;
    }));
    action.value = body?.action_id || entries[0]?.action_id || "";
    for (const [key, field] of Object.entries(fields)) field.value = body ? String(body[key]) : "";
    get("action-attempt-target").textContent = loaded ? [
      `Meeting: ${loaded.session_id}; revision: ${loaded.storage_revision}`, `Context: ${loaded.context_digest}`,
      `Source decision receipt: ${loaded.decree.receipt_digest}`,
      ...entries.map(entry => `Action: ${entry.action_id}; proposal: ${entry.command_digest}; owner response: ${entry.owner_response.response_digest}; review: ${entry.review || "NOT_RECORDED"}`),
      body ? "Retrying the exact original request. Its fields and source revision remain fixed." : "",
      loaded.action_attempts.entries.length === 128 ? "History is full. Only an exact retained request can be retried." : "",
      loaded.storage_revision === Number.MAX_SAFE_INTEGER ? "The browser revision limit is reached. Only an exact retained request can be retried." : "",
    ].join("\n") : "";
    message.textContent = ""; refresh();
  }
  actionAttemptViews.set(doc, { show });
  show(null);
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded) return;
    const token = credential.value; credential.value = "";
    let body, serialized;
    try {
      if (!token) throw new Error("Credential required");
      body = boundJson ? JSON.parse(boundJson) : attemptBody(loaded, fields, action.value);
      serialized = boundJson || JSON.stringify(body);
    } catch {
      message.textContent = "Enter a fresh operator credential, valid IDs and a sha256: digest, and an exact positive decimal incident revision. Reuse a request ID only for its unchanged retained command.";
      return;
    }
    const selected = loaded;
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(selected, serialized);
    message.textContent = "Capturing downstream readback…";
    const uncertain = "Retention was not confirmed. Retry the original request with a fresh credential, or reopen the meeting to inspect its history.";
    try {
      const response = await fetcher(`/api/councils/meetings/action-attempts?session_id=${encodeURIComponent(selected.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: serialized, cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok || response.status !== 200) { message.textContent = uncertain; return; }
      const retained = await response.json();
      if (!isCurrentDisplay()) return;
      if (!attemptAcknowledged(retained, selected, body)) throw new Error("Unexpected attempt response");
      showDecision(doc, retained);
      get("decision-message").textContent = "Historical action attempt evidence retained. This capture does not dispatch, reconcile, review or establish fulfillment of the action.";
    } catch {
      if (isCurrentDisplay()) message.textContent = uncertain;
    } finally { busy = false; refresh(); }
  });
}

function fixtureEligible(record) {
  return record && ["CONVENED", "DELIBERATING"].includes(record.status)
    && jurisdictionValid(record.context)
    && typeof record.motion_text === "string" && record.motion_text.length > 0
    && Number.isSafeInteger(record.storage_revision) && record.storage_revision > 0
    && typeof record.context_digest === "string" && /^[0-9a-f]{64}$/.test(record.context_digest)
    && Array.isArray(record.fixture_observations) && record.fixture_observations.length < 8;
}

function fixtureEvidenceValid(text) {
  const bytes = new TextEncoder().encode(text);
  return bytes.length <= 65536
    && new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes) === text;
}

function bindFixtureObservation(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("fixture-form");
  const credential = get("fixture-token");
  const key = get("fixture-request-id");
  const evidence = get("fixture-evidence");
  const fileInput = get("fixture-evidence-file");
  const fileMessage = get("fixture-file-message");
  const button = get("fixture-run");
  const message = get("fixture-message");
  let loaded = null;
  let boundBody = null;
  let busy = false;
  let fileEvidence = null;
  let filePending = false;
  let fileInvalid = false;
  let fileGeneration = 0;

  function refresh() {
    form.hidden = !loaded;
    button.disabled = busy || !loaded || filePending || fileInvalid;
    key.readOnly = !!boundBody;
    evidence.readOnly = !!boundBody || filePending || fileEvidence !== null;
    fileInput.disabled = busy || !!boundBody;
  }

  function show(record, retryBody = null) {
    fileGeneration++;
    fileEvidence = null;
    filePending = fileInvalid = false;
    fileInput.value = "";
    fileMessage.textContent = "";
    loaded = fixtureEligible(record) ? record : null;
    boundBody = loaded ? retryBody : null;
    credential.value = "";
    key.value = boundBody?.request_id || "";
    evidence.value = boundBody?.evidence_text || "";
    message.textContent = "";
    get("fixture-target").textContent = loaded ? [
      `Session: ${loaded.session_id}`, `Captured storage revision: ${loaded.storage_revision}`,
      `Exact motion:\n${loaded.motion_text}`, `Evidence digest: ${loaded.context.evidence_digest}`,
      boundBody ? "Retries keep the original request ID, evidence and revision. Reopen the session to review its current state." : "",
    ].join("\n") : "";
    refresh();
  }

  fixtureViews.set(doc, { show });
  show(null);
  fileInput.addEventListener("change", async () => {
    if (busy || boundBody || !loaded) return;
    const generation = ++fileGeneration;
    const file = fileInput.files?.[0];
    fileEvidence = null;
    fileInvalid = false;
    filePending = !!file;
    fileMessage.textContent = file ? "Reading exact UTF-8 evidence bytes…" : "Using the entered evidence text.";
    refresh();
    if (!file) return;
    try {
      if (fileInput.files.length !== 1 || !Number.isSafeInteger(file.size) || file.size > 65536 || file.size < 0) {
        throw new Error("Invalid evidence file size");
      }
      const bytes = await file.arrayBuffer();
      if (generation !== fileGeneration) return;
      if (bytes.byteLength !== file.size) throw new Error("Evidence file size changed");
      fileEvidence = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
      fileMessage.textContent = `Using ${file.size} exact UTF-8 bytes from the selected file.`;
    } catch {
      if (generation !== fileGeneration) return;
      fileInvalid = true;
      fileMessage.textContent = "The evidence file must be valid UTF-8 and at most 65,536 bytes. Select another file or clear the selection.";
    } finally {
      if (generation === fileGeneration) { filePending = false; refresh(); }
    }
  });
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded || filePending || fileInvalid) return;
    const token = credential.value;
    credential.value = "";
    const body = boundBody || { context_digest: loaded.context_digest,
      expected_storage_revision: loaded.storage_revision, request_id: key.value,
      evidence_text: fileEvidence === null ? evidence.value : fileEvidence };
    if (!token || !body.request_id || body.request_id !== body.request_id.trim() || body.request_id.length > 256
        || !fixtureEvidenceValid(body.evidence_text)) {
      message.textContent = "Enter a fresh operator credential, a request ID without surrounding spaces, and valid UTF-8 evidence of at most 65,536 bytes.";
      return;
    }
    const selected = loaded;
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(selected, body);
    message.textContent = "Running scripted fixture…";
    try {
      const response = await fetcher(`/api/councils/meetings/fixture-observations?session_id=${encodeURIComponent(selected.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: JSON.stringify(body), cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok || response.status !== 200) {
        message.textContent = "Fixture retention was not confirmed. Retry with the original request and a fresh credential, or reopen this session to inspect its current state. The host must have a configured fixture runner.";
        return;
      }
      const retained = await response.json();
      if (!isCurrentDisplay()) return;
      const matches = retained.fixture_observations?.filter(record => record.command.request_id === body.request_id);
      if (retained.session_id !== selected.session_id || retained.context_digest !== selected.context_digest
          || !sameJurisdiction(retained.context, selected.context)
          || retained.motion_text !== selected.motion_text || !matches || matches.length !== 1
          || Object.keys(body).some(name => matches[0].command[name] !== body[name])) {
        throw new Error("Unexpected fixture response");
      }
      showDecision(doc, retained);
      get("decision-message").textContent = "Scripted fixture observation retained. No votes were cast by the fixture.";
    } catch {
      if (isCurrentDisplay()) {
        message.textContent = "Fixture retention could not be confirmed. Retry with the original request and a fresh credential, or reopen this session to inspect its current state.";
      }
    } finally {
      busy = false;
      refresh();
    }
  });
}

function appealExactNumbers(value) {
  const pending = [value];
  while (pending.length) {
    const current = pending.pop();
    if (typeof current === "number" && !Number.isSafeInteger(current)) return false;
    if (current && typeof current === "object") pending.push(...Object.values(current));
  }
  return true;
}

function appealSourceEligible(record) {
  return statementRecordValid(record) && appealDisplayComplete(record) && appealExactNumbers(record)
    && ["RESOLVED", "REJECTED"].includes(record.status)
    && Object.hasOwn(record.context, "jurisdiction") && actionTextValid(record.motion_text, 262144);
}

function appealProfileEligible(source, profile, route) {
  if (!source || !profile || !["ESCALATION", "PEER_REVIEW"].includes(route)
      || !actionIdValid(profile.profile_id) || !actionDigestValid(profile.profile_digest)
      || profile.council_id === source.context.council_id || !sameJurisdiction(profile, source.context)
      || profile.policy_id !== source.context.policy_id || profile.contract_digest !== source.context.contract_digest
      || !jurisdictionAllowsDecision(profile)) return false;
  const context = { ...source.context, ...Object.fromEntries(
    ["council_id", "roster_revision", "seats", "policy_id", "contract_digest"].map(key => [key, profile[key]])) };
  return reviewContextValid(context) && source.context.jurisdiction.routes.some(edge =>
    edge.source_council_id === source.context.council_id && edge.target_council_id === profile.council_id && edge.kind === route);
}

function appealAcknowledged(child, source, body, profile) {
  const link = child?.appeal_link, retained = link?.source;
  if (!statementRecordValid(child) || !appealDisplayComplete(child) || !link || !retained
      || child.session_id !== body.child_session_id || child.topic !== body.topic
      || child.context.motion_id !== body.motion_id || child.context.motion_revision !== 1
      || !reviewKeys(link.command, Object.keys(body)) || Object.keys(body).some(key => link.command[key] !== body[key])
      || !appealExactNumbers(link) || !["source_snapshot_digest", "command_digest", "link_digest"].every(key => actionDigestValid(link[key]))
      || retained.schema !== "oegov-appeal-source-v1" || retained.authority_effect !== "None"
      || retained.session_id !== source.session_id || retained.storage_revision !== body.expected_source_revision
      || retained.receipt_digest !== body.source_receipt_digest || retained.decision?.context_digest !== body.source_context_digest
      || retained.status !== source.status || retained.topic !== source.topic || retained.motion_text !== source.motion_text
      || reviewCanonical(retained.decision.context) !== reviewCanonical(source.context)
      || reviewCanonical(retained.statements) !== reviewCanonical(source.statements)
      || reviewCanonical(retained.prior_appeal) !== reviewCanonical(source.appeal_link || null)
      || !sameJurisdiction(child.context, source.context)
      || ["council_id", "roster_revision", "seats", "policy_id", "contract_digest"].some(key =>
        reviewCanonical(child.context[key]) !== reviewCanonical(profile[key]))) return false;
  const ballots = retained.decision.ballots;
  return Array.isArray(ballots) && reviewCanonical(ballots.map(({ seat_id, principal_id, choice }) =>
    ({ seat_id, principal_id, choice }))) === reviewCanonical(source.ballots)
    && appealEvidenceAcknowledged(link, source) && appealMotionAcknowledged(child, body)
    && appealPrincipalsIndependent(child);
}

function appealEvidenceAcknowledged(link, source) {
  const retained = link.source, observations = retained.observations;
  if (reviewCanonical(retained.fixture_observations) !== reviewCanonical(source.fixture_observations)
      || retained.attendance?.provenance !== "OPERATOR_REPORTED" || retained.attendance.identity_verification !== "UNVERIFIED"
      || reviewCanonical(retained.attendance.entries) !== reviewCanonical(source.attendance?.entries)
      || observations?.schema !== "oegov-observations-v3" || observations.session_id !== source.session_id
      || observations.context_digest !== source.context_digest
      || reviewCanonical(observations.records) !== reviewCanonical(source.observations)
      || reviewCanonical(observations.entries) !== reviewCanonical(source.observation_history?.entries)
      || retained.original_evidence?.digest !== source.context.evidence_digest
      || retained.original_evidence.content_status !== (source.fixture_observations.length ? "RETAINED_FIXTURE_INPUT_BYTES" : "REFERENCE_ONLY")) return false;
  const groups = Object.keys(source.observations);
  return groups.every(key => Number.isSafeInteger(observations.legacy_counts?.[key])
    && observations.legacy_counts[key] >= 0 && observations.legacy_counts[key] <= observations.records[key].length
    && reviewCanonical(observations.records[key].slice(0, observations.legacy_counts[key]))
      === reviewCanonical(source.observation_history.unordered[key]));
}

function appealMotionAcknowledged(child, body) {
  const link = child.appeal_link, evidence = JSON.parse(link.evidence_text);
  if (!reviewKeys(evidence, ["schema", "source_snapshot_digest", "new_evidence_digest"])
      || evidence.schema !== "oegov-appeal-evidence-v1" || evidence.source_snapshot_digest !== link.source_snapshot_digest
      || !actionDigestValid(evidence.new_evidence_digest) || link.evidence_text !== reviewCanonical(evidence)) return false;
  return child.motion_text === reviewCanonical({ schema: "oegov-appeal-motion-v1", source_session_id: link.source.session_id,
    source_context_digest: body.source_context_digest, source_receipt_digest: body.source_receipt_digest,
    source_snapshot_digest: link.source_snapshot_digest, profile_id: body.profile_id, profile_digest: body.profile_digest,
    route_kind: body.route_kind, reason: body.reason, new_evidence_digest: evidence.new_evidence_digest, authority_effect: "None" });
}

function appealPrincipalsIndependent(child) {
  const principals = new Set();
  let source = child.appeal_link.source;
  for (let depth = 0; source && depth < 8; depth++) {
    if (!Array.isArray(source.decision?.ballots)) return false;
    for (const ballot of source.decision.ballots) {
      if (!actionIdValid(ballot.principal_id)) return false;
      principals.add(ballot.principal_id);
    }
    source = source.prior_appeal?.source;
  }
  return !source && child.ballots.every(ballot => !principals.has(ballot.principal_id));
}

function bindAppeal(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("appeal-form"), credential = get("appeal-token");
  const button = get("appeal-create"), message = get("appeal-message"), route = get("appeal-route");
  const fields = { child_session_id: get("appeal-session"), request_id: get("appeal-request-id"),
    motion_id: get("appeal-motion-id"), topic: get("appeal-topic"), reason: get("appeal-reason"),
    new_evidence_text: get("appeal-evidence") };
  let loaded = null, binding = null, busy = false;
  function profile() {
    const selected = configuredSelections.get(doc)?.();
    return appealProfileEligible(loaded, selected, route.value) ? selected : null;
  }
  function refresh() {
    form.hidden = !loaded;
    button.disabled = busy || !loaded || (!binding && !profile());
    for (const field of Object.values(fields)) field.readOnly = !!binding;
    route.disabled = !!binding;
    const selected = binding?.profile || profile();
    get("appeal-target").textContent = !loaded ? "" : [
      `Source session: ${loaded.session_id}; revision: ${loaded.storage_revision}`,
      `Source decision receipt: ${(loaded.decree || loaded.rejection).receipt_digest}`,
      selected ? `Reviewing council: ${selected.council_id}; profile: ${selected.profile_id}`
        : "Load and select a profile on a declared route with matching jurisdiction, policy and contract.",
      binding ? "Retries keep the original source, profile and request bytes. Open the child ID to recover after a page reload." : "",
    ].join("\n");
  }
  function show(record, retry = null) {
    loaded = appealSourceEligible(record) ? record : null;
    binding = loaded ? retry : null;
    const body = binding ? JSON.parse(binding.json) : null;
    for (const [name, field] of Object.entries(fields)) field.value = body?.[name] || "";
    route.value = body?.route_kind || "ESCALATION";
    credential.value = "";
    message.textContent = "";
    refresh();
  }
  appealViews.set(doc, { show, refresh });
  route.addEventListener("change", refresh);
  show(null);
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded) return;
    const token = credential.value;
    credential.value = "";
    const selected = binding?.profile || profile();
    const body = binding ? JSON.parse(binding.json) : {
      ...Object.fromEntries(Object.entries(fields).map(([name, field]) => [name, field.value])),
      expected_source_revision: loaded.storage_revision, source_context_digest: loaded.context_digest,
      source_receipt_digest: (loaded.decree || loaded.rejection).receipt_digest,
      profile_id: selected?.profile_id, profile_digest: selected?.profile_digest, route_kind: route.value };
    if (!token || !selected || !["child_session_id", "request_id", "motion_id"].every(key => actionIdValid(body[key]))
        || body.child_session_id === loaded.session_id || !actionTextValid(body.topic, 1024)
        || !actionTextValid(body.reason, 8192) || !actionTextValid(body.new_evidence_text, 65536)) {
      message.textContent = "Enter a fresh operator credential, valid IDs, a compatible profile and nonblank text within the UTF-8 byte limits.";
      return;
    }
    const source = loaded;
    const pinned = binding || { json: JSON.stringify(body), profile: structuredClone(selected) };
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(source, pinned);
    message.textContent = "Requesting a separate appeal proceeding…";
    const uncertain = "Appeal creation was not confirmed. Retry the original request with a fresh credential, or open the child ID to inspect its current record.";
    try {
      const response = await fetcher(`/api/councils/meetings/appeal?session_id=${encodeURIComponent(source.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: pinned.json, cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok || response.status !== 201) {
        let code = null;
        try { code = (await response.json()).detail?.code; } catch { /* The original request remains retryable. */ }
        if (isCurrentDisplay()) message.textContent = /^[A-Z][A-Z0-9_]{0,95}$/.test(code || "")
          ? `Service response: ${code}. ${uncertain}` : uncertain;
        return;
      }
      const child = await response.json();
      if (!isCurrentDisplay()) return;
      if (!appealAcknowledged(child, source, body, pinned.profile)) throw new Error("Unexpected appeal response");
      showDecision(doc, child);
      get("decision-session").value = child.session_id;
      get("decision-message").textContent = "Linked appeal opened. The source decision remains unchanged. This separate proceeding requires fresh voting grants and ballots.";
    } catch {
      if (isCurrentDisplay()) message.textContent = uncertain;
    } finally {
      busy = false;
      refresh();
    }
  });
}

function bindResumption(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("resume-form");
  const credential = get("resume-token");
  const childId = get("resume-session");
  const key = get("resume-request-id");
  const button = get("resume-create");
  const message = get("resume-message");
  let loaded = null;
  let binding = null;
  let boundBody = null;
  let busy = false;

  function profile() {
    const selected = configuredSelections.get(doc)?.();
    return loaded && selected && selected.council_id === loaded.context.council_id
      && sameJurisdiction(selected, loaded.context)
      && selected.policy_id === loaded.context.policy_id && selected.contract_digest === loaded.context.contract_digest
      ? selected : null;
  }

  function refresh() {
    form.hidden = !loaded;
    button.disabled = busy || !loaded || (!boundBody && !profile());
    childId.readOnly = key.readOnly = !!boundBody;
    const selected = profile();
    get("resume-target").textContent = !loaded ? "" : [
      `Source session: ${loaded.session_id}`, `Exact unfinished motion:\n${loaded.motion_text}`,
      boundBody ? `Bound profile: ${boundBody.profile_id}\nBound child: ${boundBody.session_id}\nRequest ID: ${boundBody.request_id}`
        : selected ? `Selected profile: ${selected.profile_id}` : "Load and select a profile with the same council, policy, contract and frozen jurisdiction.",
      boundBody ? "Retries keep these original bindings. Reopen the source to choose different values." : "",
    ].join("\n");
  }

  function show(record, retryBody = null) {
    loaded = record && record.status === "CLOSED_NO_QUORUM" && record.outcome === "NO_QUORUM"
      && !record.appeal_link && !Object.hasOwn(record.context || {}, "appeal_binding")
      && jurisdictionValid(record.context)
      && record.no_quorum_close && typeof record.motion_text === "string" && record.motion_text.length > 0 ? record : null;
    if (loaded) {
      const next = JSON.stringify([loaded.session_id, loaded.context_digest, loaded.no_quorum_close.receipt_digest]);
      if (binding !== next) childId.value = key.value = "";
      binding = next;
    }
    boundBody = loaded ? retryBody : null;
    if (boundBody) { childId.value = boundBody.session_id; key.value = boundBody.request_id; }
    credential.value = "";
    message.textContent = "";
    refresh();
  }

  resumptionViews.set(doc, { show, refresh });
  show(null);
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded || (!boundBody && !profile())) return;
    const token = credential.value;
    credential.value = "";
    if (!token || [childId.value, key.value].some(value => !value || value !== value.trim() || value.length > 256)) {
      message.textContent = "Enter a fresh operator credential, new session ID and request ID without surrounding spaces.";
      return;
    }
    const source = loaded;
    const selected = profile();
    const body = boundBody || { session_id: childId.value, request_id: key.value,
      profile_id: selected.profile_id, profile_digest: selected.profile_digest,
      source_context_digest: source.context_digest, source_receipt_digest: source.no_quorum_close.receipt_digest };
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(source, body);
    message.textContent = "Resuming in a separate meeting…";
    try {
      const response = await fetcher(`/api/councils/meetings/resume?session_id=${encodeURIComponent(source.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: JSON.stringify(body), cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok || response.status !== 201) {
        message.textContent = "Resumption was not confirmed. Retry with the original child ID, request ID and profile, or reopen the source to review a new request.";
        return;
      }
      const child = await response.json();
      if (!isCurrentDisplay()) return;
      const link = child.resumption_link;
      if (child.session_id !== body.session_id || !link || link.source_session_id !== source.session_id
          || !sameJurisdiction(child.context, source.context)
          || link.child_context_digest !== child.context_digest
          || ["request_id", "profile_id", "profile_digest", "source_context_digest", "source_receipt_digest"]
            .some(name => link[name] !== body[name])) throw new Error("Unexpected resumption response");
      showDecision(doc, child);
      get("decision-session").value = child.session_id;
      get("decision-message").textContent = "Linked meeting opened. This separate meeting requires fresh voting grants.";
    } catch {
      if (isCurrentDisplay()) {
        message.textContent = "Resumption could not be confirmed. Retry with the original child ID, request ID and profile, or reopen the source to review a new request.";
      }
    } finally {
      busy = false;
      refresh();
    }
  });
}

function bindNoQuorumClose(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("no-quorum-form");
  const credential = get("no-quorum-token");
  const key = get("no-quorum-request-id");
  const button = get("no-quorum-close");
  const message = get("no-quorum-message");
  let loaded = null;
  let binding = null;
  let busy = false;

  function show(record) {
    if (record) {
      const next = JSON.stringify([record.session_id, record.context_digest, record.motion_text]);
      if (binding !== next) key.value = "";
      binding = next;
    }
    loaded = record && ["CONVENED", "DELIBERATING"].includes(record.status)
      && jurisdictionValid(record.context)
      && record.outcome === "NO_QUORUM" && typeof record.motion_text === "string"
      && record.motion_text.length > 0 ? record : null;
    credential.value = "";
    message.textContent = "";
    form.hidden = !loaded;
    button.disabled = busy || !loaded;
    get("no-quorum-target").textContent = loaded
      ? `Session: ${loaded.session_id}\nExact motion to leave unfinished:\n${loaded.motion_text}` : "";
  }

  noQuorumViews.set(doc, { show });
  show(null);
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy || !loaded) return;
    const token = credential.value;
    credential.value = "";
    const requestId = key.value;
    if (!token || !requestId || requestId !== requestId.trim() || requestId.length > 256) {
      message.textContent = "Enter a fresh operator credential and a request ID without surrounding spaces.";
      return;
    }
    const selected = loaded;
    const body = { context_digest: selected.context_digest, motion_text: selected.motion_text, request_id: requestId };
    busy = true;
    const isCurrentDisplay = beginDecisionDisplay(doc);
    show(selected);
    message.textContent = "Closing without a decision…";
    try {
      const response = await fetcher(`/api/councils/meetings/no-quorum?session_id=${encodeURIComponent(selected.session_id)}`, {
        method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: JSON.stringify(body), cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok) {
        message.textContent = {
          401: "Enter the operator credential supplied by your host.",
          403: "The operator credential or ballot authorization was refused. Open this session again before retrying.",
          409: "Closure was refused. Open this session again to review its current vote and status.",
          422: "Check the closure request ID and reopen this session before retrying.",
        }[response.status] || "Closure could not be confirmed. Open this session, or retry with the same request ID.";
        return;
      }
      const closed = await response.json();
      if (!isCurrentDisplay()) return;
      if (closed.session_id !== selected.session_id || closed.context_digest !== selected.context_digest
          || !sameJurisdiction(closed.context, selected.context)
          || closed.status !== "CLOSED_NO_QUORUM" || closed.outcome !== "NO_QUORUM" || !closed.no_quorum_close) {
        throw new Error("Unexpected closure response");
      }
      showDecision(doc, closed);
      get("decision-message").textContent = "Closed without a decision. The motion remains unfinished.";
    } catch {
      if (isCurrentDisplay()) {
        message.textContent = "Closure could not be confirmed. Open this session, or retry with the same request ID.";
      }
    } finally {
      busy = false;
      button.disabled = !loaded;
    }
  });
}

function validDirectoryPage(page) {
  if (!page || page.authority_effect !== "None" || !Array.isArray(page.items) || page.items.length > 20) return false;
  const ids = new Set();
  for (const item of page.items) {
    if (!item || typeof item.session_id !== "string" || !/^[a-zA-Z0-9_\-.:/]{1,256}$/.test(item.session_id)
        || typeof item.council_name !== "string" || typeof item.topic !== "string" || ids.has(item.session_id)) return false;
    ids.add(item.session_id);
  }
  return page.next_cursor === null || (page.items.length > 0 && page.next_cursor === page.items.at(-1).session_id);
}

function bindSessionDirectory(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("directory-form");
  const credential = get("directory-token");
  const load = get("directory-load");
  const next = get("directory-next");
  const list = get("directory-list");
  const message = get("directory-message");
  let cursor = null;
  let busy = false;
  let generation = 0;

  function row(item) {
    const element = doc.createElement("li");
    const select = doc.createElement("button");
    select.type = "button";
    select.className = "btn btn-secondary";
    select.textContent = item.session_id;
    select.addEventListener("click", () => {
      beginDecisionDisplay(doc);
      get("decision-session").value = item.session_id;
      get("decision-token").value = "";
      get("decision-record").textContent = "";
      get("decision-message").textContent = "Meeting selected. Enter a fresh operator credential and open its full record.";
    });
    const detail = doc.createElement("p");
    detail.textContent = `Council: ${item.council_name}\nTopic: ${item.topic}`;
    element.replaceChildren(select, detail);
    return element;
  }

  async function readPage(after) {
    if (busy) return;
    const token = credential.value;
    credential.value = "";
    if (!token) {
      message.textContent = "Enter a fresh operator credential to read this directory page.";
      return;
    }
    const current = ++generation;
    busy = true;
    cursor = null;
    load.disabled = next.disabled = true;
    list.replaceChildren();
    message.textContent = "Loading stored meeting identifiers…";
    try {
      const url = "/api/councils/meetings?limit=20" + (after === null ? "" : `&cursor=${encodeURIComponent(after)}`);
      const response = await fetcher(url, {
        headers: { Authorization: `Bearer ${token}` }, cache: "no-store", credentials: "omit",
        redirect: "error", mode: "same-origin",
      });
      if (generation !== current) return;
      if (!response.ok || response.status !== 200) {
        message.textContent = "The directory could not be read. Check the operator credential and service, then refresh.";
        return;
      }
      const page = await response.json();
      if (generation !== current) return;
      if (!validDirectoryPage(page)) throw new Error("Unexpected directory response");
      cursor = page.next_cursor;
      list.replaceChildren(...page.items.map(row));
      message.textContent = page.items.length
        ? "Stored meeting identifiers loaded. Select a row, then open its full record with a fresh credential."
        : "No stored meeting identifiers on this page.";
    } catch {
      if (generation === current) message.textContent = "The directory could not be read. Refresh to try again.";
    } finally {
      if (generation === current) {
        busy = false;
        load.disabled = false;
        next.disabled = cursor === null;
      }
    }
  }

  next.disabled = true;
  form.addEventListener("submit", event => { event.preventDefault(); return readPage(null); });
  next.addEventListener("click", () => cursor === null ? undefined : readPage(cursor));
}

function bindDecisionView(doc, fetcher) {
  bindCouncilStatements(doc, fetcher);
  bindActionProposals(doc, fetcher);
  bindActionOwnerResponses(doc, fetcher);
  bindActionAttempts(doc, fetcher);
  bindActionReviews(doc, fetcher);
  bindSessionDirectory(doc, fetcher);
  bindFixtureObservation(doc, fetcher);
  bindNoQuorumClose(doc, fetcher);
  bindResumption(doc, fetcher);
  bindAppeal(doc, fetcher);
  const form = doc.getElementById("decision-form");
  const session = doc.getElementById("decision-session");
  const credential = doc.getElementById("decision-token");
  const button = doc.getElementById("decision-open");
  const message = doc.getElementById("decision-message");
  const record = doc.getElementById("decision-record");
  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (button.disabled) return;
    const token = credential.value;
    credential.value = "";
    const isCurrentDisplay = beginDecisionDisplay(doc);
    record.textContent = "";
    message.textContent = "Loading decision…";
    button.disabled = true;
    try {
      const response = await fetcher(`/api/councils/meetings/decision?session_id=${encodeURIComponent(session.value.trim())}`, {
        headers: { Authorization: `Bearer ${token}` },
        cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
      });
      if (!isCurrentDisplay()) return;
      if (!response.ok) {
        const messages = {
          401: "Enter the operator credential supplied by your host.",
          403: "The operator credential was refused.",
          404: "No stored session has that ID.",
          409: "This session has no configured decision context.",
          503: "The decision service is not configured or its storage is unavailable.",
        };
        message.textContent = messages[response.status] || "The decision could not be opened.";
        return;
      }
      const stored = await response.json();
      if (!isCurrentDisplay()) return;
      showDecision(doc, stored);
      message.textContent = "Stored decision opened.";
    } catch {
      if (isCurrentDisplay()) {
        message.textContent = "The decision could not be opened. Check the service and try again.";
      }
    } finally {
      if (isCurrentDisplay()) button.disabled = false;
    }
  });
}

function bindConfiguredMeetings(doc, fetcher) {
  const get = id => doc.getElementById(id);
  const form = get("configured-form");
  const credential = get("configured-token");
  const load = get("configured-load");
  const select = get("configured-profile");
  const create = get("configured-create");
  const summary = get("configured-profile-summary");
  const message = get("configured-message");
  let profiles = [];
  let busy = false;

  function options(token) {
    return {
      headers: { Authorization: `Bearer ${token}` },
      cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
    };
  }

  function selection() {
    return profiles.find(profile => profile.profile_id === select.value && jurisdictionValid(profile));
  }
  configuredSelections.set(doc, selection);

  function refreshSelection() {
    const profile = profiles.find(profile => profile.profile_id === select.value);
    create.disabled = busy || !selection();
    select.disabled = busy || profiles.length === 0;
    summary.textContent = profile ? [
      `Council: ${profile.council_id}`,
      `Roster revision: ${profile.roster_revision}`,
      `Policy: ${profile.policy_id}`,
      "Configured seats:",
      ...profile.seats.map(seat => `${seat.seat_id}: ${seat.weight[0]}/${seat.weight[1]} (${seat.role}${seat.recused ? ", recused" : ""})`),
      `Contract digest: ${profile.contract_digest}`,
      `Profile digest: ${profile.profile_digest}`,
      ...jurisdictionLines(profile),
    ].join("\n") : "";
    resumptionViews.get(doc)?.refresh();
    appealViews.get(doc)?.refresh();
  }

  function clearProfiles(label) {
    profiles = [];
    const placeholder = doc.createElement("option");
    placeholder.value = "";
    placeholder.textContent = label;
    select.replaceChildren(placeholder);
    select.value = "";
    refreshSelection();
  }

  function refusal(status, fallback) {
    return {
      401: "Enter the operator credential supplied by your host.",
      403: "The operator credential was refused.",
      422: "Check the meeting fields and try again.",
      503: "The decision service is not configured or its storage is unavailable.",
    }[status] || fallback;
  }

  select.addEventListener("change", refreshSelection);
  refreshSelection();
  load.addEventListener("click", async () => {
    if (busy) return;
    const token = credential.value;
    credential.value = "";
    busy = true;
    load.disabled = true;
    clearProfiles("Loading profiles…");
    message.textContent = "Loading council profiles…";
    try {
      const response = await fetcher("/api/councils/meetings/profiles", options(token));
      if (!response.ok) {
        clearProfiles("Load profiles first");
        message.textContent = refusal(response.status, "Council profiles could not be loaded.");
        return;
      }
      const payload = await response.json();
      if (!Array.isArray(payload.profiles)) throw new Error("Invalid profile catalog");
      profiles = payload.profiles;
      const placeholder = doc.createElement("option");
      placeholder.value = "";
      placeholder.textContent = profiles.length ? "Select a council profile" : "No profiles configured";
      const choices = profiles.map(profile => {
        const option = doc.createElement("option");
        option.value = profile.profile_id;
        option.textContent = `${profile.council_id} — ${profile.roster_revision} (${profile.profile_id})`;
        return option;
      });
      select.replaceChildren(placeholder, ...choices);
      select.value = "";
      message.textContent = profiles.length
        ? "Profiles loaded. Select one and enter the operator credential again to create a meeting."
        : "Your host has not configured any council profiles.";
    } catch {
      clearProfiles("Load profiles first");
      message.textContent = "Council profiles could not be loaded. Check the service and try again.";
    } finally {
      busy = false;
      load.disabled = false;
      refreshSelection();
    }
  });

  form.addEventListener("submit", async event => {
    event.preventDefault();
    if (busy) return;
    const token = credential.value;
    credential.value = "";
    const profile = selection();
    if (!profile) {
      message.textContent = "Load and select a council profile first.";
      return;
    }
    const revision = Number(get("configured-motion-revision").value);
    if (!Number.isSafeInteger(revision) || revision < 1) {
      message.textContent = "Motion revision must be a positive whole number.";
      return;
    }
    const body = {
      profile_id: profile.profile_id, profile_digest: profile.profile_digest,
      session_id: get("configured-session").value, topic: get("configured-topic").value,
      motion_id: get("configured-motion-id").value, motion_revision: revision,
      motion_text: get("configured-motion-text").value, evidence_digest: get("configured-evidence").value,
    };
    const isCurrentDisplay = beginDecisionDisplay(doc);
    get("decision-session").value = body.session_id;
    get("decision-record").textContent = "";
    get("decision-message").textContent = "";
    busy = true;
    load.disabled = true;
    refreshSelection();
    message.textContent = "Creating configured meeting…";
    try {
      const request = options(token);
      request.headers["Content-Type"] = "application/json";
      const response = await fetcher("/api/councils/meetings/configured", {
        ...request, method: "POST", body: JSON.stringify(body),
      });
      const ownsDisplayAtResponse = isCurrentDisplay();
      if (!response.ok || response.status !== 201) {
        if (response.status === 409) {
          let code;
          try { code = (await response.json()).detail?.code; } catch { /* Display only known errors. */ }
          if (code === "COUNCIL_PROFILE_CHANGED" || code === "COUNCIL_PROFILE_NOT_FOUND") {
            clearProfiles("Reload profiles before creating");
            message.textContent = "The selected profile changed or is unavailable. Reload profiles and review the selection before creating.";
          } else if (code === "SESSION_ALREADY_EXISTS") {
            message.textContent = "A session with this ID already exists. Open it below to recover its recorded state.";
          } else {
            message.textContent = "Creation was refused. Review the profile and fields, or open this session below if it already exists.";
          }
        } else {
          message.textContent = refusal(response.status, "Creation could not be confirmed. Open this session below before retrying.");
        }
        return;
      }
      const created = await response.json();
      if (!sameJurisdiction(created.context, profile)) throw new Error("Unexpected created jurisdiction");
      if (ownsDisplayAtResponse && isCurrentDisplay()) {
        showDecision(doc, created);
        get("decision-message").textContent = "Stored configured meeting created.";
      }
      message.textContent = "Meeting created. Voting still requires grants supplied by your host.";
    } catch {
      message.textContent = "Creation could not be confirmed. Open this session below before retrying.";
    } finally {
      busy = false;
      load.disabled = false;
      refreshSelection();
    }
  });
}

if (typeof document !== "undefined") {
  document.addEventListener("DOMContentLoaded", () => {
    bindDecisionView(document, fetch);
    bindConfiguredMeetings(document, fetch);
  });
}
if (typeof module !== "undefined") module.exports = { bindDecisionView, bindConfiguredMeetings, bindSessionDirectory, decisionText };
