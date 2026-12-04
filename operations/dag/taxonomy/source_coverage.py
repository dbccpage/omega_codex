"""Count tracked sources and the evidence actually registered by native DAG nodes."""

from collections import Counter, defaultdict


# Field names and role/kind pairs emitted by v2_tools.migrate_v1_to_v2.
# A TFQM source locator preserves the imported graph's custody.
SOURCE_ROLES = {
    "primary_lean_proof": ("lean_decl", "file", "lean", "source_sha256"),
    "secondary_lean_source": ("local_disk", "path", "lean", "content_sha256"),
    "rust_implementation": ("local_disk", "path", "rust", "content_sha256"),
    "rust_check": ("rust_check", "file", "rust", "bound_sha256"),
    "post_registration_receipt_checker": ("rust_check", "file", "rust", "bound_sha256"),
    "rust_adapter": ("local_disk", "path", "rust", "content_sha256"),
    "rust_diagnostic_counterexample": ("local_disk", "path", "rust", "content_sha256"),
    "tfq_primary_rust_module": ("local_disk", "path", "rust", "content_sha256"),
}
ESTATES = ("fm/lean", "code/rust", "lean4", "atlas/archive", "atlas", "experiments")


def source_path(artifact):
    """Return the typed path in a native Lean or Rust locator."""
    spec = SOURCE_ROLES.get(artifact.get("role"))
    if spec is None or artifact.get("kind") != spec[0]:
        return None
    path = artifact.get(spec[1])
    suffix = ".lean" if spec[2] == "lean" else ".rs"
    return path if isinstance(path, str) and path.endswith(suffix) else None


def source_digest(artifact):
    """Return the DAG's source pin when its digest field applies to this source."""
    spec = SOURCE_ROLES.get(artifact.get("role"))
    if not source_path(artifact):
        return None
    if spec[0] == "rust_check" and artifact.get("receipt_path"):
        return None
    return artifact.get(spec[3])


def _files_by_estate(paths):
    counts = {estate: {"lean": 0, "rust": 0} for estate in (*ESTATES, "other")}
    for path in paths:
        if path.endswith(".lean"):
            language = "lean"
        elif path.endswith(".rs"):
            language = "rust"
        else:
            continue
        estate = next((root for root in ESTATES if path.startswith(root + "/")), "other")
        counts[estate][language] += 1
    return counts


def _digest_state(tree, artifact, current, hashes):
    if current not in tree.paths:
        return "source_missing"
    if artifact["kind"] == "rust_check" and artifact.get("receipt_path"):
        return "receipt_target"
    expected = source_digest(artifact)
    if not expected:
        return "unrecorded"
    blob = tree.paths[current]
    if blob not in hashes:
        hashes[blob] = tree.sha256(current)
    return "match" if hashes[blob] == expected else "mismatch"


def coverage(tree, nodes, bindings):
    """Count file homes, registered evidence roles and verified source/contract bytes at one revision."""
    recorded = defaultdict(set)
    physical = defaultdict(set)
    by_role = {role: {"locators": 0, "without_typed_source_path": 0} for role in SOURCE_ROLES}
    digest_states = defaultdict(Counter)
    native_paths = {"lean": set(), "rust": set()}
    current_paths = {}
    contracts = {}
    editions = {}
    digests = {}
    node_counts = dict.fromkeys((
        "total", "with_primary_lean_proof", "with_rust_implementation",
        "with_rust_check_without_implementation", "with_primary_lean_and_rust_implementation",
        "with_primary_lean_and_rust_check_without_implementation",
        "with_at_least_one_digest_and_contract_bound_source_on_each_side",
    ), 0)

    for node in nodes:
        node_counts["total"] += 1
        roles = set()
        governed = set()
        for artifact in node["artifacts"]:
            role = artifact.get("role")
            spec = SOURCE_ROLES.get(role)
            if spec is None:
                continue
            language = spec[2]
            path = source_path(artifact)
            counts = by_role[role]
            counts["locators"] += 1
            if path is None:
                counts["without_typed_source_path"] += 1
                continue
            roles.add(role)
            recorded[role].add(path)
            if path not in current_paths:
                current_paths[path] = bindings.current_path(path)
            current = current_paths[path]
            if role != "tfq_primary_rust_module":
                native_paths[language].add(current)
            state = _digest_state(tree, artifact, current, digests)
            if state == "match" and current != path:
                if path not in editions:
                    editions[path] = bindings.matches_edition(path, current)
                if not editions[path]:
                    state = "relocation_edition_mismatch"
            digest_states[role][state] += 1
            if current in tree.paths:
                physical[role].add(current)
            if state == "match" and role in ("primary_lean_proof", "rust_implementation"):
                if current not in contracts:
                    contracts[current] = bindings.lookup(current)["status"]
                if contracts[current] in ("current", "relocated"):
                    governed.add(role)

        proof = "primary_lean_proof" in roles
        implementation = "rust_implementation" in roles
        check = bool(roles & {"rust_check", "post_registration_receipt_checker"})
        node_counts["with_primary_lean_proof"] += proof
        node_counts["with_rust_implementation"] += implementation
        node_counts["with_rust_check_without_implementation"] += check and not implementation
        node_counts["with_primary_lean_and_rust_implementation"] += proof and implementation
        node_counts["with_primary_lean_and_rust_check_without_implementation"] += proof and check and not implementation
        node_counts["with_at_least_one_digest_and_contract_bound_source_on_each_side"] += len(governed) == 2

    contract_states = {}
    for language, paths in native_paths.items():
        for path in paths - contracts.keys():
            contracts[path] = bindings.lookup(path)["status"]
        contract_states[language] = dict(sorted(Counter(contracts[path] for path in paths).items()))

    for role, counts in by_role.items():
        counts.update({
            "recorded_source_paths": len(recorded[role]),
            "recorded_paths_missing_at_recorded_location": sum(p not in tree.paths for p in recorded[role]),
            "distinct_present_sources_after_relocation": len(physical[role]),
            "recorded_paths_unresolved": sum(current_paths[p] not in tree.paths for p in recorded[role]),
        })
        if role != "tfq_primary_rust_module":
            distinct = {current_paths[p] for p in recorded[role]}
            counts["contracts_by_distinct_source"] = dict(sorted(Counter(contracts[p] for p in distinct).items()))

    return {
        "scope": (
            "The file inventory counts regular Git paths by location, including fixtures and archives inside the "
            "language roots. Native pair counts require explicit primary Lean proof and Rust implementation roles "
            "on the same node. The bound-pair count additionally requires matching DAG source digests and "
            "matching governance records for at least one source on each side. These counts measure custody "
            "and co-registration. Semantic equivalence, performed tests and L4D scores require separate evidence."
        ),
        "source_files_by_estate": _files_by_estate(tree.paths),
        "native_nodes": node_counts,
        "artifact_roles": {
            role: {**counts, "source_digest_by_locator": dict(sorted(digest_states[role].items()))}
            for role, counts in by_role.items()
        },
        "direct_source_contracts": contract_states,
    }
