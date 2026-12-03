"""Inventory the tracked lean4 sources at a pinned Git revision."""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import posixpath
import re
import subprocess
import tempfile
import tomllib
from collections import Counter, defaultdict
from itertools import chain
from pathlib import Path, PurePosixPath

import tfqm_contracts


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
MATH = "fm/lean/Math/"
FORMER_MATH = "fm/lean/math/"
MATH_HOMES = (MATH, FORMER_MATH)
DAG_INDEX = "dag/v2/indexes/lean_inventory.json"
RECEIPT_RELOCATIONS = "dag/derivations/lean_receipt_relocations.json"
MUB_HOME = "fm/lean/MUB/"
FORMER_MUB_HOME = "fm/lean/mub/"
MUB_SOURCE_MAP = MUB_HOME + "source_map.tsv"
FORMER_MUB_SOURCE_MAP = FORMER_MUB_HOME + "source_map.tsv"
LAKE_FILES = ("lakefile.toml", "fm/lean/lakefile.toml")
TFQM_MANIFESTS = (
    "lean4/Tfqm/Imported/import_manifest.json",
    "lean4/Tfqm/Imported/import_manifest_programmes.json",
)
STANDALONE_RECEIPT = "standalone_elaboration.json"
REVIEW_INPUT = "37ca8550acf142eed9ef6b0f68d6805dc4382019"
REVIEW_COLUMNS = ("path", "sha256", "disposition", "canonical_path", "reason", "evidence")
REVIEW_DISPOSITIONS = {
    "extract_math", "preserve_historical", "relocate_math", "retain_shared_implementation",
    "retain_verification_fixture", "retain_with_application", "reuse_existing_math_source",
}


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=REPO)


def pinned(revision: str, path: str) -> str:
    return git("show", f"{revision}:{path}").decode("utf-8")


def tree(revision: str, *paths: str):
    for entry in git("ls-tree", "-rz", "--full-tree", revision, "--", *paths).split(b"\0"):
        if entry:
            metadata, path = entry.decode("utf-8").split("\t", 1)
            mode, kind, oid = metadata.split()
            yield path, mode, kind, oid


def inventory_inputs(revision: str):
    sources = {}
    copies = defaultdict(list)
    lean4 = list(tree(revision, "lean4"))
    lean4_oids = {
        oid for path, _, kind, oid in lean4 if path.endswith(".lean") and kind == "blob"
    }
    toolchains = {".": pinned(revision, "lean-toolchain").strip()}
    for path, mode, kind, oid in chain(lean4, tree(revision, "fm/lean")):
        if path.startswith(MATH_HOMES):
            if path.endswith(".lean") and oid in lean4_oids and mode in ("100644", "100755"):
                copies[oid].append(path)
            continue
        if PurePosixPath(path).name == "lean-toolchain":
            toolchains[posixpath.dirname(path)] = pinned(revision, path).strip()
        if path.endswith(".lean"):
            if kind != "blob" or mode not in ("100644", "100755"):
                raise ValueError(f"Expected a regular Lean source at {path}")
            sources[path] = oid
            if oid in lean4_oids:
                copies[oid].append(path)
    return sources, copies, toolchains


def source_digests(sources: dict[str, str]) -> dict[str, str]:
    """Make sure the parser reads exactly the bytes named by the pinned tree."""
    object_format = git("rev-parse", "--show-object-format").decode().strip()
    result = {}
    for path, oid in sources.items():
        source = REPO / path
        if source.is_symlink():
            raise ValueError(f"Expected a regular checkout file at {path}")
        data = source.read_bytes()
        blob = hashlib.new(object_format, f"blob {len(data)}\0".encode())
        blob.update(data)
        if blob.hexdigest() != oid:
            raise ValueError(f"{path} differs from the pinned tree. Use a matching checkout.")
        result[path] = hashlib.sha256(data).hexdigest()
    return result


def scan(lean: str, paths: list[str], *, headers: bool = False) -> dict:
    command = [lean, "--run", str(HERE / "Scan.lean")]
    if headers:
        command.append("headers")
    requests = "".join(json.dumps(path) + "\n" for path in paths)
    with tempfile.TemporaryFile(mode="w+b") as output:
        completed = subprocess.run(
            command, cwd=REPO, input=requests, text=True, stdout=output, check=False,
        )
        output.seek(0)
        if completed.returncode:
            raise ValueError(output.read().decode("utf-8", errors="replace").strip()
                             or f"Lean scanner failed with exit code {completed.returncode}")
        rows = {}
        for line, expected in zip(output, paths, strict=True):
            row = json.loads(line)
            if row["path"] != expected:
                raise ValueError(f"Scanner returned {row['path']!r} for {expected!r}")
            rows[expected] = row
    return rows


def lake_routes(revision: str, sources: dict[str, str], toolchains: dict[str, str]):
    """Find TOML packages that declare targets in the scanned source trees."""
    targets = defaultdict(set)
    module_paths = defaultdict(set)
    source_dirs = {}
    configs = list(LAKE_FILES)
    project_pins = dict(toolchains)
    for path, _, _, _ in tree(revision, "lean4", "dag", "experiments"):
        if path.endswith("/lakefile.toml"):
            configs.append(path)
        elif path.endswith("/lean-toolchain"):
            parent = posixpath.dirname(path)
            if parent not in project_pins:
                project_pins[parent] = pinned(revision, path).strip()
    package_pins = {}
    for config_path in configs:
        config = tomllib.loads(pinned(revision, config_path))
        for kind in ("lean_lib", "lean_exe"):
            for target in config.get(kind, []):
                source_dir = posixpath.normpath(posixpath.join(
                    posixpath.dirname(config_path), target.get("srcDir", config.get("srcDir", ".")),
                ))
                if source_dir not in source_dirs:
                    prefix = "" if source_dir == "." else source_dir + "/"
                    modules = defaultdict(set)
                    for path in sources:
                        if path.startswith(prefix):
                            modules[path[len(prefix):-5].replace("/", ".")].add(path)
                    source_dirs[source_dir] = modules
                    for name, paths in modules.items():
                        module_paths[name].update(paths)
                modules = source_dirs[source_dir]
                if kind == "lean_lib":
                    roots = target.get("roots", [target["name"]])
                    globs = target.get("globs", roots)
                else:
                    roots = [target.get("root", target["name"])]
                    globs = roots
                if isinstance(globs, str):
                    globs = [globs]
                members = set(roots)
                for glob in globs:
                    if glob.endswith((".*", ".+")):
                        members.update(name for name in modules if name.startswith(glob[:-1]))
                        if glob.endswith(".*"):
                            members.add(glob[:-2])
                    else:
                        members.add(glob)
                for name in members & modules.keys():
                    for path in modules[name]:
                        targets[path].add(f"{config_path}#{target['name']}")
                        package_pins[config_path] = project_pin(config_path, project_pins)
    return targets, module_paths, package_pins


def pinned_blobs(revision: str, paths: set[str], *, allow_missing: bool = False):
    """Read selected Git file blobs in a single batch."""
    with subprocess.Popen(
        ["git", "cat-file", "--batch"], cwd=REPO,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    ) as batch:
        for path in sorted(paths):
            batch.stdin.write(f"{revision}:{path}\n".encode())
            batch.stdin.flush()
            header = batch.stdout.readline().split()
            if header[-1:] == [b"missing"]:
                if allow_missing:
                    continue
                raise ValueError(f"Missing pinned blob: {path}")
            if len(header) != 3 or header[1] != b"blob":
                raise ValueError(f"Expected a Git blob for {path}")
            size = int(header[2])
            data = batch.stdout.read(size)
            if len(data) != size or batch.stdout.read(1) != b"\n":
                raise ValueError(f"Incomplete Git blob for {path}")
            yield path, data
        batch.stdin.close()
        if batch.wait():
            raise ValueError("Git could not read the selected blobs")


def pinned_receipts(revision: str, paths: set[str]):
    for path, data in pinned_blobs(revision, paths, allow_missing=True):
        yield path, json.loads(data)


def mub_evidence(revision: str, digests: dict[str, str]) -> dict:
    maps = list(pinned_blobs(revision, {MUB_SOURCE_MAP, FORMER_MUB_SOURCE_MAP}, allow_missing=True))
    if len(maps) != 1:
        raise ValueError(f"Expected one MUB source map at {revision}, found {len(maps)}")
    reference, data = maps[0]
    matches = {}
    for row in csv.DictReader(io.StringIO(data.decode("utf-8")), delimiter="\t"):
        path = row["original_path"]
        digest = row["sha256"]
        if path in digests and digests[path] == digest and digests.get(row["current_path"]) == digest:
            matches[path] = {**row, "evidence": reference}
    return matches


def evidence_by_path(revision: str, digests: dict[str, str], toolchains: dict[str, str]):
    index = defaultdict(list)
    receipt_paths = set()
    maps = dict(pinned_blobs(revision, {RECEIPT_RELOCATIONS}, allow_missing=True))
    relocations = json.loads(maps.get(RECEIPT_RELOCATIONS, b"{}"))
    for entry in json.loads(pinned(revision, DAG_INDEX)):
        if entry.get("source") in digests:
            index[entry["source"]].append({key: entry[key] for key in ("module", "receipt")})
            receipt_paths.add(entry["receipt"])
    recorded = defaultdict(list)
    dependency_digests = dict(digests)
    for receipt_path, receipt in pinned_receipts(revision, receipt_paths):
        if not isinstance(receipt, dict):
            continue
        path = receipt.get("source")
        if (path not in index or receipt.get("verified") is not True
                or receipt.get("source_sha256") != digests[path]
                or receipt.get("toolchain") != project_pin(path, toolchains)):
            continue
        closure = receipt.get("import_closure")
        direct = receipt.get("direct_imports", {})
        if not isinstance(closure, dict) or not isinstance(direct, dict):
            continue
        # Scoped receipts may retain an archived or relocated dependency's original path.
        for dep in (closure.keys() | direct.keys()) - dependency_digests.keys():
            destination = relocations.get(dep, dep)
            blobs = dict(pinned_blobs(revision, {dep, destination}, allow_missing=True))
            data = blobs.get(dep, blobs.get(destination))
            dependency_digests[dep] = hashlib.sha256(data).hexdigest() if data is not None else None
        if (all(isinstance(sha, str) and dependency_digests[dep] == sha
                for dep, sha in chain(closure.items(), direct.items()))
                and any(entry["receipt"] == receipt_path for entry in index[path])):
            recorded[path].append(receipt_path)
    return index, recorded, mub_evidence(revision, digests)


def repo_path(value: str) -> bool:
    path = PurePosixPath(value)
    return (bool(path.parts) and not path.is_absolute() and ".." not in path.parts
            and path.as_posix() == value and value == value.strip()
            and "\\" not in value and all(char.isprintable() for char in value))


def load_reviews(directory: Path, input_paths: set[str] | None = None) -> dict[str, dict[str, str]]:
    decisions = {}
    for ledger in [directory / "reviews.tsv", *sorted((directory / "reviews").glob("*.tsv"))]:
        with ledger.open(encoding="utf-8", newline="") as stream:
            reader = csv.DictReader(stream, delimiter="\t")
            if tuple(reader.fieldnames or ()) != REVIEW_COLUMNS:
                raise ValueError(f"{ledger}: unexpected review columns")
            for row in reader:
                if None in row or not all(value and value.strip() for value in row.values()):
                    raise ValueError(f"{ledger}:{reader.line_num}: incomplete or extra review field")
                if re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is None:
                    raise ValueError(f"{ledger}:{reader.line_num}: invalid SHA-256")
                if row["disposition"] not in REVIEW_DISPOSITIONS:
                    raise ValueError(f"{ledger}:{reader.line_num}: unknown disposition {row['disposition']!r}")
                path = row["path"]
                if not (repo_path(path) and path.startswith("lean4/") and path.endswith(".lean")):
                    raise ValueError(f"{ledger}:{reader.line_num}: invalid Lean source path {path!r}")
                if input_paths is not None and path not in input_paths:
                    raise ValueError(f"{ledger}:{reader.line_num}: source outside the review input: {path}")
                dest = row["canonical_path"]
                disposition = row["disposition"]
                if not (repo_path(dest) and dest.endswith(".lean")):
                    raise ValueError(f"{ledger}:{reader.line_num}: invalid canonical path {dest!r}")
                if disposition == "relocate_math":
                    correct_home = dest.startswith(MATH_HOMES)
                elif disposition == "reuse_existing_math_source":
                    correct_home = dest.startswith((*MATH_HOMES, MUB_HOME, FORMER_MUB_HOME))
                elif disposition == "retain_shared_implementation":
                    correct_home = dest == path or dest.startswith("fm/lean/")
                else:
                    correct_home = dest == path
                if not correct_home:
                    raise ValueError(f"{ledger}:{reader.line_num}: {dest!r} is not a valid home for {disposition}")
                reference, _, fragment = row["evidence"].partition("#")
                if not repo_path(reference) or ("#" in row["evidence"] and
                                                 (not fragment or fragment != fragment.strip())):
                    raise ValueError(f"{ledger}:{reader.line_num}: invalid evidence reference {row['evidence']!r}")
                if path in decisions:
                    raise ValueError(f"{ledger}:{reader.line_num}: multiple review decisions for {path}")
                decisions[path] = row
    return decisions


def math_review_destinations(revision: str, decisions: dict) -> dict:
    """Render reviewed destinations against the directory spellings of the selected Git edition."""
    paths = git("ls-tree", "-rdz", "--name-only", revision, "--", MATH.rstrip("/")).decode().split("\0")
    if MATH.rstrip("/") not in paths:
        return decisions
    directories = defaultdict(set)
    for path in paths:
        if path.startswith(MATH):
            relative = path.removeprefix(MATH)
            key = relative.replace("_", "").casefold()
            directories[key].add(relative)
    result = dict(decisions)
    for source, row in decisions.items():
        old = row["canonical_path"]
        if not old.startswith(FORMER_MATH):
            continue
        *parents, name = old.removeprefix(FORMER_MATH).split("/")
        owner = []
        for part in parents:
            key = "/".join([*owner, part]).replace("_", "").casefold()
            matches = directories.get(key, set())
            if len(matches) > 1:
                raise ValueError(f"Ambiguous math directory spellings: {sorted(matches)}")
            if matches:
                owner = next(iter(matches)).split("/")
            else:
                # Proposed homes can be outside the existing forest. Preserve acronyms.
                spelling = "".join(word[:1].upper() + word[1:] for word in part.split("_"))
                owner.append("MUB" if part == "mub" else spelling)
        result[source] = {**row, "canonical_path": MATH + "/".join([*owner, name])}
    return result


def check_review_evidence(revision: str, decisions: dict):
    refs = {row["evidence"] for row in decisions.values()}
    # The standalone replay was recorded after the source snapshot and ships with this audit.
    refs.discard((HERE / STANDALONE_RECEIPT).relative_to(REPO).as_posix())
    paths = sorted({ref.partition("#")[0] for ref in refs})
    if not paths:
        return
    objects = subprocess.run(
        ["git", "cat-file", "--batch-check=%(objecttype)"], cwd=REPO,
        input="".join(f"{revision}:{path}\n" for path in paths),
        text=True, capture_output=True, check=True,
    ).stdout.splitlines()
    for path, kind in zip(paths, objects, strict=True):
        if kind != "blob":
            raise ValueError(f"Missing review evidence at {revision}: {path}")
    lake_targets = {}
    for ref in sorted(refs):
        path, _, anchor = ref.partition("#")
        if anchor and PurePosixPath(path).name == "lakefile.toml":
            if path not in lake_targets:
                config = tomllib.loads(pinned(revision, path))
                lake_targets[path] = {target["name"] for kind in ("lean_lib", "lean_exe")
                                      for target in config.get(kind, [])}
            if anchor not in lake_targets[path]:
                raise ValueError(f"Unknown Lake target in review evidence: {ref}")


def review(path: str, digest: str, peers: list[str], decisions: dict, mub: dict,
           fixture: dict | None = None) -> dict:
    map_row = mub.get(path)
    if path in decisions:
        decision = decisions[path]
        if decision["sha256"] == digest:
            destination = decision["canonical_path"]
            evidence = decision["evidence"]
            if evidence in (FORMER_MUB_SOURCE_MAP, MUB_SOURCE_MAP) and not map_row:
                return {"status": "stale", "disposition": "review_required",
                        "reason": "The MUB source map no longer binds both paths to the reviewed digest"}
            if map_row:
                if evidence == FORMER_MUB_SOURCE_MAP:
                    evidence = map_row["evidence"]
                if (decision["disposition"] == "reuse_existing_math_source"
                        and destination == FORMER_MUB_HOME + path.removeprefix("lean4/")
                        and map_row["evidence"] == MUB_SOURCE_MAP
                        and map_row["current_path"].startswith(MUB_HOME)):
                    destination = map_row["current_path"]
            if (decision["disposition"] in ("reuse_existing_math_source", "retain_shared_implementation")
                    and destination != path and destination not in peers):
                return {"status": "stale", "disposition": "review_required",
                        "reason": "The reviewed destination no longer has the same bytes"}
            return {"status": "reviewed", "disposition": decision["disposition"],
                    "canonical_path": destination, "reason": decision["reason"], "evidence": evidence}
        return {"status": "stale", "disposition": "review_required",
                "reason": "The source digest differs from the reviewed revision"}
    if map_row:
        disposition = map_row["disposition"]
        if disposition.startswith("registered at central path") and map_row["current_path"] in peers:
            return {"status": "reviewed", "disposition": "reuse_existing_math_source",
                    "canonical_path": map_row["current_path"], "evidence": map_row["evidence"],
                    "reason": disposition}
        if map_row["role"] in ("challenge", "solution", "historical or evidence", "contract support"):
            if disposition.startswith("historical"):
                return {"status": "reviewed", "disposition": "preserve_historical",
                        "canonical_path": path, "evidence": map_row["evidence"], "reason": disposition}
    if fixture:
        role = fixture["role"]
        if role == "challenge":
            reason = f"Generated statement fixture for {fixture['dag_node']} with an open proof for each statement"
        elif role == "solution":
            reason = f"Generated solution for {fixture['dag_node']} delegates each statement to its cited declaration"
        else:
            reason = f"Import list for {len(fixture['members'])} generated {role.split('_')[0]} fixtures"
        return {"status": "reviewed", "disposition": "retain_verification_fixture",
                "canonical_path": path, "evidence": fixture_score(path), "reason": reason}
    if peers:
        return {"status": "pending", "disposition": "check_duplicate",
                "reason": "Compare declaration identities, owning targets and callers"}
    return {"status": "pending", "disposition": "review_required",
            "reason": "Inspect the declarations and consumers to decide ownership"}


def project_pin(path: str, toolchains: dict[str, str]) -> str:
    return next(toolchains[str(directory)] for directory in PurePosixPath(path).parents
                if str(directory) in toolchains)


def fixture_score(path: str) -> str:
    return "governance/" + path.removesuffix(".lean") + ".contract.score.yaml"


def tfqm_fixtures(revision: str, digests: dict[str, str]):
    scores = {fixture_score(path): path for path in digests if path.startswith(tfqm_contracts.ROOT)}
    sources = {}
    for score_path, score in pinned_receipts(revision, set(scores)):
        path = scores[score_path]
        artifact = score.get("contract", {}).get("artifact", {})
        if artifact.get("path") == path and artifact.get("sha256") == digests[path]:
            sources[path] = (REPO / path).read_text(encoding="utf-8")
    graph = json.loads(pinned(revision, tfqm_contracts.GRAPH))
    return tfqm_contracts.fixture_roles(sources, {node["id"] for node in graph["nodes"]})


def tfqm_provenance(revision: str, digests: dict[str, str]):
    sources = defaultdict(list)
    counts = Counter()
    for manifest in TFQM_MANIFESTS:
        for entry in json.loads(pinned(revision, manifest))["files"]:
            imported_path = entry["repo_path"]
            path = "lean4/Tfqm/" + imported_path.removeprefix("lean4/")
            if path not in digests:
                counts["path_absent"] += 1
                continue
            recorded_digest = entry["repo_sha256"]
            status = "matches_import" if digests[path] == recorded_digest else "digest_differs"
            counts[status] += 1
            sources[path].append({
                "status": status, "manifest": manifest, "module_at_import": entry["module"],
                "path_at_import": imported_path, "sha256_at_import": recorded_digest,
            })
    return sources, counts


def standalone_passes(revision: str, lean_version: str, digests: dict[str, str], scanned: dict):
    receipt = json.loads((HERE / STANDALONE_RECEIPT).read_bytes())
    if receipt["revision"] != revision or receipt["lean_version"] != lean_version:
        return {}
    verified = {}
    for check in receipt["checks"]:
        path = check["source"]
        if (check["passed"] is not True or check["exit_code"] != 0
                or digests.get(path) != check["source_sha256"]
                or path not in scanned or scanned[path].get("imports") != []):
            continue
        names = {item["name"] for item in scanned[path]["declarations"]
                 if item["kind"] == "Lean.Parser.Command.theorem"}
        if names == check["axioms"].keys() and not check["unresolved_queries"]:
            verified[path] = {
                "status": "performed_pass",
                "receipt": (HERE / STANDALONE_RECEIPT).relative_to(REPO).as_posix(),
                "theorems_checked": len(names),
            }
    return verified


def write_catalog(revision: str, lean: str, out: Path) -> dict:
    sources, copies, toolchains = inventory_inputs(revision)
    pin = toolchains["."]
    version = pin.removeprefix("leanprover/lean4:v")
    actual = subprocess.check_output([lean, "--version"], cwd=REPO, text=True).strip()
    if not actual.startswith(f"Lean (version {version},"):
        raise ValueError(f"Expected {pin}, got {actual}")

    digests = source_digests(sources)
    paths = sorted(path for path in sources if path.startswith("lean4/"))
    if not paths:
        raise ValueError(f"No tracked Lean sources under lean4 at {revision}")
    # A moved or retired original path may be absent when scanning a later revision.
    # In the ledger's own snapshot every explicit decision must address an actual input.
    decisions = load_reviews(HERE, set(paths) if revision == REVIEW_INPUT else None)
    if revision == REVIEW_INPUT:
        check_review_evidence(revision, decisions)
    decisions = math_review_destinations(revision, decisions)
    scanned = scan(lean, paths)
    cross_package_headers = scan(lean, sorted(sources.keys() - scanned.keys()), headers=True)
    targets, module_paths, package_pins = lake_routes(revision, sources, toolchains)
    importers = defaultdict(set)
    for consumer, row in (scanned | cross_package_headers).items():
        for name in row.get("imports", []):
            for provider in module_paths.get(name, ()):
                importers[provider].add(consumer)

    index, recorded, mub = evidence_by_path(revision, digests, toolchains)
    provenance, provenance_counts = tfqm_provenance(revision, digests)
    fixtures, fixture_counts = tfqm_fixtures(revision, digests)
    performed = standalone_passes(revision, actual, digests, scanned)

    dispositions = Counter()
    review_states = Counter()
    syntax_states = Counter()
    elaboration_states = Counter()
    declaration_count = 0
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as scratch:
        catalog = Path(scratch) / "catalog.jsonl"
        summary_path = Path(scratch) / "summary.json"
        catalog_digest = hashlib.sha256()
        with catalog.open("wb") as stream:
            for path, parsed in scanned.items():
                oid, digest = sources[path], digests[path]
                peers = sorted(other for other in copies[oid] if other != path)
                decision = review(path, digest, peers, decisions, mub, fixtures.get(path))
                syntax = ("read_error" if "read_error" in parsed else
                          "stock_diagnostics" if parsed["stock_parser_errors"] else "parsed")
                elaboration = {"status": "not_run"}
                if recorded[path]:
                    elaboration = {"status": "recorded_pass", "receipts": recorded[path]}
                if path in performed:
                    elaboration = performed[path]
                row = {
                    **parsed, "revision": revision, "git_blob": oid, "sha256": digest,
                    "parser_toolchain": pin, "project_toolchain": project_pin(path, toolchains),
                    "syntax_status": syntax, "elaboration": elaboration,
                    "lake_targets": sorted(targets[path]),
                    "possible_importers": sorted(importers[path]),
                    "dag_index_entries": index[path],
                    "byte_identical_paths": peers, "review": decision,
                }
                if path in provenance:
                    row["import_provenance"] = provenance[path]
                if path in fixtures:
                    row["tfqm_contract_fixture"] = fixtures[path]
                line = (json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
                        + "\n").encode("utf-8")
                stream.write(line)
                catalog_digest.update(line)
                declaration_count += len(parsed.get("declarations", []))
                dispositions[decision["disposition"]] += 1
                review_states[decision["status"]] += 1
                syntax_states[syntax] += 1
                elaboration_states[elaboration["status"]] += 1
        summary = {
            "revision": revision, "parser_toolchain": pin, "lean_version": actual,
            "paths": len(paths), "declarations": declaration_count,
            "lake_package_toolchains": package_pins,
            "paths_in_dag_index": sum(bool(index[path]) for path in paths),
            "paths_with_math_copy": sum(
                any(peer.startswith(MATH_HOMES) for peer in copies[sources[path]]) for path in paths
            ),
            "related_header_paths": len(cross_package_headers),
            "related_header_diagnostics": sum(
                bool(row.get("stock_parser_errors") or row.get("read_error"))
                for row in cross_package_headers.values()
            ),
            "review_status": dict(review_states), "dispositions": dict(dispositions),
            "syntax_status": dict(syntax_states), "elaboration_status": dict(elaboration_states),
            "tfqm_import_provenance": dict(provenance_counts),
            "tfqm_contract_fixtures": fixture_counts,
            "catalog_sha256": catalog_digest.hexdigest(),
        }
        summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        catalog.replace(out / catalog.name)
        summary_path.replace(out / summary_path.name)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lean", default="lean", help="Lean executable matching the revision's pin")
    args = parser.parse_args()
    try:
        revision = git("rev-parse", "--verify", "--end-of-options",
                       args.revision + "^{commit}").decode().strip()
        summary = write_catalog(revision, args.lean, args.out)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
