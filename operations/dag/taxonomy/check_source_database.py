"""Compare selected native DAG nodes to a published local PostgreSQL edition."""
from __future__ import annotations

from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re

from apps.codex_search.atlas.infrastructure.git_dag_projection import locator_binding, locator_moves


ROOT = Path(__file__).resolve().parents[3]
SCOPE = ("Published claim_versions statements, digests, subject columns and subject_taxonomy, "
         "the card_json copy of subject_taxonomy, claim_subjects rows and node artifact_locators")
SUBJECT_FIELDS = ("role", "key", "system", "code", "label")
UNREVIEWED_TOPICS = {"no-metadata-match", "one-metadata-match", "several-metadata-matches"}


def check_database(revision, nodes, *, tree, repo_root=ROOT):
    """Read the exact commit used for the Git report. The ordinary Git audit is offline."""
    if not re.fullmatch(r"[0-9a-f]{40}", revision) or tree.revision != revision:
        raise ValueError("The database comparison needs the Git tree for the specified commit")
    selected = {}
    for node in nodes:
        identifier = node["dag_id"]
        if identifier in selected:
            raise ValueError(f"Duplicate database comparison node: {identifier}")
        selected[identifier] = node
    if not selected:
        raise ValueError("The database comparison needs at least one native DAG node")
    result = {"revision": revision, "scope": SCOPE, "status": "unavailable",
              "nodes_requested": len(selected), "nodes_checked": 0, "differences": []}
    try:
        import psycopg
        from apps.codex_search.atlas.infrastructure.local_postgres import local_postgres_dsn
    except ImportError:
        return {**result, "reason": "Local PostgreSQL dependencies are unavailable"}
    try:
        connection = psycopg.connect(local_postgres_dsn(Path(repo_root)))
    except (psycopg.Error, ValueError, OSError):
        # Driver errors can echo a DSN or credentials from a malformed connection setting.
        return {**result, "reason": "Local PostgreSQL configuration or connection failed"}
    try:
        with connection:
            connection.execute("SET TRANSACTION ISOLATION LEVEL REPEATABLE READ, READ ONLY")
            return _compare(connection, selected, result, tree)
    except psycopg.Error:
        return {**result, "reason": "Local PostgreSQL query failed"}


def _claim_checks(node, claim, subjects):
    statement, stored_digest, key, code, slug, stored_review, card_taxonomy_matches = claim
    expected_digest = node["statement_sha256"]
    assignments = node["subjects"]
    identities = [{field: subject[field] for field in SUBJECT_FIELDS} for subject in assignments]
    primary = next((subject for subject in identities if subject["role"] == "primary"), None)
    secondary = [subject for subject in identities if subject["role"] == "secondary"]
    expected_subjects = [tuple(subject.values()) for subject in identities]
    # A catalogued, unassigned node has empty strings. An absent card classification
    # leaves both scalar columns NULL.
    empty = "" if stored_review is not None else None
    expected_key_code = (primary["key"], primary["code"]) if primary else (empty, empty)
    checks = {
        "statement": sha256(statement.encode("utf-8")).hexdigest() == expected_digest,
        "statement_sha256": stored_digest == expected_digest,
        "primary_subject": (key, code) == expected_key_code,
        "subjects": sorted(subjects) == sorted(expected_subjects),
        "card_json.subject_taxonomy": card_taxonomy_matches,
    }
    stored = stored_review if isinstance(stored_review, dict) else {}
    review = node.get("taxonomy_review")
    if assignments or review or stored_review is not None:
        # These embedded subjects and the normalized claim_subjects rows are
        # separate published representations. The card retains secondary order.
        checks["subject_taxonomy.primary_subject"] = ("primary_subject" in stored
                                                      and stored["primary_subject"] == primary)
        checks["subject_taxonomy.secondary_subjects"] = stored.get("secondary_subjects") == secondary
    if review:
        comparison = review.get("comparison") or {}
        checks.update({
            "taxonomy_review.slug": slug == stored.get("descriptive_slug") == review["slug"],
            "taxonomy_review.topic_review": stored.get("topic_review") == review["topic_review"],
            "taxonomy_review.matching_source": stored.get("matching_subject_source") == review.get("matching_source", ""),
            "taxonomy_review.comparison": (stored.get("reviewed_against"), stored.get("review_comparison")) ==
                                          (comparison.get("dag_id", ""), comparison.get("basis", "")),
        })
        subject_slugs = [subject["review_slug"] for subject in assignments if "review_slug" in subject]
        if subject_slugs:
            checks["subjects.review_slug"] = all(value == slug for value in subject_slugs)
        # The two publishers write different explanations of an inherited discharge.
        # Its recorded source ID and topic are the common identity across projections.
        if review["topic_review"] != "identical-claim-text":
            checks["taxonomy_review.rationale"] = stored.get("rationale") == review["rationale"]
        # The SQL card stores the claim digest. A current v2 review binds that claim.
        if review.get("status") == "CURRENT":
            checks["taxonomy_review.statement_binding"] = review.get("reviewed_statement_sha256") == stored_digest
            bindings = [subject["statement_sha256"] for subject in assignments if "statement_sha256" in subject]
            if bindings:
                checks["subjects.statement_binding"] = all(value == stored_digest for value in bindings)
    elif stored_review is not None:
        # Unreviewed v2 nodes omit taxonomy_review. The catalogue may publish
        # metadata hints; its reviewed fields must then be empty.
        review_fields = ("descriptive_slug", "matching_subject_source", "reviewed_against", "review_comparison", "rationale")
        checks["taxonomy_review.absence"] = (
            stored.get("topic_review") in UNREVIEWED_TOPICS
            and slug == ""
            and all(stored.get(field) == "" for field in review_fields)
        )
    else:
        checks["taxonomy_review.absence"] = slug is None
    return checks


def _compare(connection, selected, result, tree):
    revision = result["revision"]
    publication = connection.execute(
        """SELECT s.is_published, m.database_sha256, m.studio_sha256, r.rev_sha256
           FROM omega_memory.snapshots s
           LEFT JOIN omega_memory.git_dag_sync_manifests m USING (snapshot_revision)
           LEFT JOIN codex_studio.snapshot_rev r ON r.rev_seq = m.studio_rev_seq
           WHERE s.snapshot_revision = %s""", (revision,)
    ).fetchone()
    if publication is None:
        return {**result, "status": "snapshot_missing"}
    published, seal, studio_digest, studio_anchor = publication
    if not published:
        return {**result, "status": "snapshot_unpublished"}
    if seal is None:
        return {**result, "status": "snapshot_unsealed"}
    differences = []
    if not studio_anchor or studio_digest != studio_anchor:
        differences.append({"field": "studio_snapshot_anchor"})

    params = (revision, sorted(selected))
    claims = {identifier: rest for identifier, *rest in connection.execute(
        """SELECT claim_id, statement, statement_sha256, primary_subject_key,
                  primary_subject_code, descriptive_slug, subject_taxonomy,
                  (card_json -> 'subject_taxonomy') IS NOT DISTINCT FROM subject_taxonomy
           FROM omega_memory.claim_versions WHERE claim_version = %s AND claim_id = ANY(%s)""", params
    )}
    subjects = defaultdict(list)
    for identifier, *assignment in connection.execute(
        """SELECT claim_id, subject_role, subject_key, subject_system, subject_code, subject_label
           FROM omega_memory.claim_subjects WHERE claim_version = %s AND claim_id = ANY(%s)""", params
    ):
        subjects[identifier].append(tuple(assignment))
    artifacts = defaultdict(dict)
    for identifier, ordinal, *locator in connection.execute(
        """SELECT target_id, locator_ordinal, kind, role, locator_payload, content_sha256, health_status
           FROM omega_memory.artifact_locators
           WHERE snapshot_revision = %s AND target_id = ANY(%s) AND target_kind = 'node'""", params
    ):
        artifacts[identifier][ordinal] = tuple(locator)

    moves = locator_moves(tree.locator_paths, tree.read)

    def current_path(path):
        return moves.get(path, path)

    for identifier in sorted(selected):
        node = selected[identifier]
        if identifier not in claims:
            differences.append({"dag_id": identifier, "field": "claim_version"})
            continue
        checks = _claim_checks(node, claims[identifier], subjects[identifier])
        differences.extend({"dag_id": identifier, "field": field}
                           for field, matched in checks.items() if not matched)

        expected = node["artifacts"]
        actual = artifacts[identifier]
        for ordinal in sorted(actual.keys() | set(range(len(expected)))):
            entry = {"dag_id": identifier, "field": "artifact_locator", "ordinal": ordinal}
            if ordinal not in actual or not 0 <= ordinal < len(expected):
                differences.append({**entry, "reason": "missing" if ordinal not in actual else "extra"})
                continue
            artifact = expected[ordinal]
            _, path, digest, health = locator_binding(artifact, tree.locator_paths, current_path)
            fields = ("kind", "role", "locator_payload", "content_sha256", "health_status")
            values = (artifact["kind"], artifact["role"], artifact, digest, health)
            changed = [field for field, a, b in zip(fields, actual[ordinal], values) if a != b]
            if digest and health == "PRESENT":
                # The writer checks presence among all Git blobs, but refuses to
                # bind a digest to a nonregular source. Never hash a link's text.
                if path not in tree.paths:
                    changed.append("nonregular_git_target")
                elif tree.sha256(path) != digest:
                    changed.append("git_content_sha256")
            if changed:
                differences.append({**entry, "different_fields": changed})
    return {**result, "status": "mismatch" if differences else "matched",
            "nodes_checked": len(claims), "differences": differences}
