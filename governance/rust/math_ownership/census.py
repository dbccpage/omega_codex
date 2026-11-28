"""Byte census and conservative Cargo source-reference graph; Python 3.12+."""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict, deque
import hashlib
from importlib.metadata import version
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import uuid
from jsonschema import Draft202012Validator
from tree_sitter import Language, Parser
import tree_sitter_rust

HERE = Path(__file__).resolve().parent
SCOPE = "code/rust"
NAMESPACE = uuid.UUID("405b081e-daaa-43ed-b05f-3d19d37449ad")
ARTIFACTS = ("files.jsonl", "cargo_targets.jsonl", "cargo_references.jsonl",
             "membership_issues.jsonl", "git_census.jsonl")


class CensusError(RuntimeError):
    pass


def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(root, *args):
    result = subprocess.run(args, cwd=root, capture_output=True, check=False)
    if result.returncode:
        raise CensusError(f"{args[0]} failed ({result.returncode}): "
                          + result.stderr.decode("utf-8", errors="replace"))
    return result.stdout


def relative(root, path):
    # Normalize '..' without following a link and losing its identity.
    try:
        return Path(os.path.abspath(path)).relative_to(root).as_posix()
    except ValueError as error:
        raise CensusError(f"Path outside repository: {path}") from error


def excluded(path, policy):
    return any(p in policy["directory_names"] for p in Path(path).parts[:-1])


def discover(root, policy):
    """Ignore-independent walk. Reject directory links rather than hide aliases."""
    files, roots, links = set(), [], []
    scope = root / SCOPE
    if scope.is_symlink() or scope.resolve() != scope:
        raise CensusError("Source scope must be a real directory, not a link")

    def walk(directory):
        with os.scandir(directory) as iterator:
            entries = sorted(iterator, key=lambda e: e.name)
        for entry in entries:
            path = Path(entry.path)
            name = relative(root, path)
            info = entry.stat(follow_symlinks=False)
            reparse = bool(getattr(info, "st_file_attributes", 0) & 0x400)
            if stat.S_ISLNK(info.st_mode) or reparse:
                try:
                    resolved = path.resolve(strict=True)
                except (OSError, RuntimeError) as error:
                    raise CensusError(f"Unresolved link: {name}") from error
                if not resolved.is_relative_to(scope) or resolved.is_dir():
                    raise CensusError(f"Directory or out-of-scope link: {name}")
                if excluded(relative(root, resolved), policy):
                    raise CensusError(f"Source link into an excluded cache: {name}")
                links.append({"path": name, "target": relative(root, resolved)})
            elif stat.S_ISDIR(info.st_mode):
                if entry.name in policy["directory_names"]:
                    roots.append({"path": name, "reason": policy["directory_names"][entry.name]})
                else:
                    walk(path)
                continue
            elif not stat.S_ISREG(info.st_mode):
                raise CensusError(f"Unsupported filesystem entry: {name}")
            if path.suffix == ".rs" or entry.name in ("Cargo.toml", "Cargo.lock"):
                files.add(name)
            elif path.suffix.lower() == ".rs":
                raise CensusError(f"Rust extension must be normalized explicitly: {name}")

    walk(scope)
    return files, roots, links


def snapshot(root, paths):
    result = {}
    for name in sorted(paths):
        path = root / name
        before = path.stat()
        data = path.read_bytes()
        after = path.stat()
        if (before.st_size, before.st_mtime_ns, before.st_ino) != (
                after.st_size, after.st_mtime_ns, after.st_ino):
            raise CensusError(f"Changed while reading: {name}")
        result[name] = data
    return result


def reconcile(root, paths, policy):
    census, excluded_git = [], []
    for label, flags in (
        ("tracked", ("--cached",)),
        ("untracked", ("--others", "--exclude-standard")),
        ("ignored", ("--others", "--ignored", "--exclude-standard")),
    ):
        raw = run(root, "git", "ls-files", "-z", *flags, "--", SCOPE)
        for name in sorted({p.decode("utf-8") for p in raw.split(b"\0") if p}):
            if not (name.endswith(".rs") or Path(name).name in ("Cargo.toml", "Cargo.lock")):
                continue
            row = {"path": name, "git_status": label}
            (excluded_git if excluded(name, policy) else census).append(row)
    expected = {r["path"] for r in census}
    if expected != paths:
        raise CensusError(f"Independent census differs: missing={sorted(expected - paths)}, "
                          f"filesystem_only={sorted(paths - expected)}")
    census.sort(key=lambda r: (r["path"], r["git_status"]))
    excluded_git.sort(key=lambda r: (r["path"], r["git_status"]))
    return census, excluded_git


def cargo_targets(root, inputs):
    metadata = json.loads(run(root, "cargo", "metadata", "--offline", "--locked",
                              "--no-deps", "--format-version", "1", "--manifest-path",
                              f"{SCOPE}/Cargo.toml"))
    rows = []
    for package in metadata["packages"]:
        manifest = relative(root, Path(package["manifest_path"]))
        if manifest not in inputs:
            raise CensusError(f"Cargo manifest outside declared inputs: {manifest}")
        for target in package["targets"]:
            source = relative(root, Path(target["src_path"]))
            if source not in inputs:
                raise CensusError(f"Missing or excluded Cargo target: {source}")
            rows.append({"package": package["name"], "manifest": manifest,
                         "target": ":".join(sorted(target["kind"])) + ":" + target["name"],
                         "path": source, "kind": sorted(target["kind"]),
                         "required_features": sorted(target.get("required-features", []))})
    return sorted(rows, key=lambda r: (r["package"], r["target"], r["path"]))


def text(node, data):
    return data[node.start_byte:node.end_byte].decode("utf-8")


def identifier_name(value):
    return value.removeprefix("r#")


def literal(node, data):
    """Use parser nodes; escapes and expressions remain unresolved."""
    if node.type not in ("string_literal", "raw_string_literal"):
        return None
    if any(c.type == "escape_sequence" for c in node.named_children):
        return None
    return "".join(text(c, data) for c in node.named_children if c.type == "string_content")


class References:
    def __init__(self, root, inputs):
        self.root, self.inputs = root, inputs
        self.parser = Parser(Language(tree_sitter_rust.language()))
        self.cache = {}
        self.edges, self.issues = set(), set()

    def issue(self, path, node, reason):
        self.issues.add((path, node.start_point.row + 1, reason))

    def scan(self, path, module_dir):
        key = (path, module_dir)
        if key in self.cache:
            return self.cache[key]
        data = self.inputs[path]
        try:
            data.decode("utf-8")
        except UnicodeDecodeError as error:
            line = data[:error.start].count(b"\n") + 1
            self.issues.add((path, line, "invalid_utf8"))
            self.cache[key] = []
            return []
        tree = self.parser.parse(data)
        if tree.root_node.has_error:
            self.issue(path, tree.root_node, "syntax_error_or_parser_gap")
        found = []

        def reference(node, candidates, kind, explicit_path=False):
            existing = []
            for candidate in candidates:
                try:
                    name = relative(self.root, candidate)
                except CensusError:
                    self.issue(path, node, "reference_outside_repository")
                    continue
                if name in self.inputs and name.endswith(".rs"):
                    existing.append(name)
            if len(existing) != 1:
                self.issue(path, node, kind + ("_ambiguous" if existing else "_missing"))
            for name in existing:
                self.edges.add((path, node.start_point.row + 1, kind, name))
                child = self.root / name
                # #[path] files and include! own their physical parent directory.
                # Only ordinary foo.rs modules imply a foo/ child directory.
                next_dir = (child.parent if kind == "include" or explicit_path
                            or child.name == "mod.rs" else child.with_suffix(""))
                found.append((name, str(next_dir)))

        def visit(parent, directory, inline=False):
            attrs = []
            for node in parent.named_children:
                if node.type in ("line_comment", "block_comment"):
                    continue
                if node.type == "attribute_item":
                    attrs.append(node)
                    continue
                if node.type == "mod_item":
                    name_node = node.child_by_field_name("name")
                    if name_node is None:
                        self.issue(path, node, "module_name_unresolved")
                        continue
                    name = identifier_name(text(name_node, data))
                    path_values = []
                    for attr in attrs:
                        attribute = next((c for c in attr.named_children if c.type == "attribute"), None)
                        if attribute is None:
                            continue
                        head = next((c for c in attribute.named_children if c.type == "identifier"), None)
                        head_text = text(head, data) if head else text(attribute, data).split("(")[0].strip()
                        head_text = identifier_name(head_text)
                        if head_text == "path":
                            strings = [c for c in attribute.named_children
                                       if c.type in ("string_literal", "raw_string_literal")]
                            value = literal(strings[0], data) if len(strings) == 1 else None
                            if value is None:
                                self.issue(path, attr, "module_path_expression_unresolved")
                            else:
                                path_values.append(value)
                        elif head_text.startswith("cfg_attr"):
                            self.issue(path, attr, "cfg_attr_requires_review")
                    body = node.child_by_field_name("body")
                    if body is not None:
                        base = directory if inline else (self.root / path).parent
                        next_dir = (base / path_values[0] if len(path_values) == 1
                                    else directory / name)
                        visit(body, next_dir, True)
                    else:
                        if len(path_values) > 1:
                            self.issue(path, node, "multiple_path_attributes")
                        base = directory if inline else (self.root / path).parent
                        candidates = ([base / p for p in path_values] if path_values else
                                      [directory / f"{name}.rs", directory / name / "mod.rs"])
                        reference(node, candidates, "module", explicit_path=bool(path_values))
                elif node.type == "macro_invocation":
                    macro = node.child_by_field_name("macro")
                    if macro is not None:
                        macro = macro.child_by_field_name("name") or macro
                    if macro is not None and identifier_name(text(macro, data)) == "include":
                        tokens = next((c for c in node.named_children if c.type == "token_tree"), None)
                        children = tokens.named_children if tokens else []
                        value = literal(children[0], data) if len(children) == 1 else None
                        if value is None:
                            self.issue(path, node, "include_expression_unresolved")
                        else:
                            reference(node, [(self.root / path).parent / value], "include")
                elif node.type == "macro_definition":
                    self.issue(path, node, "macro_expansion_not_evaluated")
                else:
                    visit(node, directory, inline)
                attrs = []

        visit(tree.root_node, self.root / module_dir)
        self.cache[key] = found
        return found

    def memberships(self, targets):
        memberships = defaultdict(list)
        for target in targets:
            queue = deque([(target["path"], str(Path(target["path"]).parent), True, frozenset())])
            seen = set()
            while queue:
                path, directory, is_root, ancestors = queue.popleft()
                # A different directory context is a different Rust source route.
                # Ancestry separately bounds recursive routes whose directories grow.
                if path in ancestors:
                    self.issues.add((path, 1, "recursive_source_reference"))
                    continue
                if (path, directory) in seen:
                    continue
                seen.add((path, directory))
                member = {k: target[k] for k in ("package", "manifest", "target")}
                member["status"] = "resolved" if is_root else "unresolved"
                if member not in memberships[path]:
                    memberships[path].append(member)
                for name, next_dir in self.scan(path, directory):
                    queue.append((name, relative(self.root, next_dir), False, ancestors | {path}))
        for path in sorted(p for p in self.inputs if p.endswith(".rs")):
            p = Path(path)
            if not any(key[0] == path for key in self.cache):
                self.scan(path, str(p.parent if p.name in ("lib.rs", "main.rs", "mod.rs")
                                    else p.with_suffix("")))
        return memberships

    def records(self):
        edges = [{"source": a, "line": b, "kind": c, "destination": d,
                  "status": "syntactic_reference_cfg_and_macros_not_evaluated"}
                 for a, b, c, d in sorted(self.edges)]
        issues = [{"path": a, "line": b, "reason": c, "status": "unresolved"}
                  for a, b, c in sorted(self.issues)]
        return edges, issues


def role_for(path, targets, memberships):
    kinds = {k for t in targets if t["path"] == path for k in t["kind"]}
    roles = {"test": "integration_test", "bench": "benchmark", "example": "example",
             "custom-build": "build_hook"}
    specific = {roles[k] for k in kinds if k in roles}
    if len(specific) == 1:
        return specific.pop()
    if len(specific) > 1:
        return "unknown"
    if kinds.intersection({"lib", "rlib", "proc-macro", "bin"}):
        return "implementation"
    parts = Path(path).parts
    for directory, role in (("fixtures", "fixture"), ("examples", "example"), ("benches", "benchmark")):
        if directory in parts:
            return role
    if "tests" in parts:
        return "unknown"  # Could be an external integration or cfg(test) module.
    return "implementation" if memberships else "unknown"


def make_records(inputs, targets, memberships, previous):
    records = []
    # Retained IDs are reserved before any newly encountered path is allocated.
    used = set(previous.values())
    for path, data in sorted(inputs.items()):
        if not path.endswith(".rs"):
            continue
        members = memberships.get(path) or [{"package": None, "manifest": None,
                                            "target": None, "status": "unresolved"}]
        file_id = previous.get(path)
        if file_id is None:
            generation = 0
            while True:
                seed = path if generation == 0 else f"{path}\0{generation}"
                file_id = "rust:" + str(uuid.uuid5(NAMESPACE, seed))
                if file_id not in used:
                    used.add(file_id)
                    break
                generation += 1
        records.append({
            "schema": "omega.rust-math-ownership.file/v1",
            "file_id": file_id,
            "path": path, "name": Path(path).name, "sha256": digest(data), "bytes": len(data),
            "role": role_for(path, targets, memberships.get(path)),
            "cargo_memberships": sorted(members, key=encode),
            "classification": None, "dirty": None,
            "review": {"status": "not_reviewed", "reviewed_sha256": None,
                       "actual_behavior": None, "evidence": []},
            "findings": [], "coverage": {"status": "not_measured", "scope": "unit_only",
                                        "eligible": None, "covered_lines": None,
                                        "executable_lines": None, "report": None, "commands": []},
        })
    return records


def validate_records(records, schema):
    validator = Draft202012Validator(schema)
    seen, ids = set(), set()
    for row in records:
        validator.validate(row)
        if row["path"] in seen or row["file_id"] in ids:
            raise CensusError("Duplicate path or file ID")
        if row["name"] != Path(row["path"]).name:
            raise CensusError("Basename differs from path")
        if row["classification"] is not None or row["dirty"] is not None or row["findings"]:
            raise CensusError("Slice 1 cannot contain mathematical review results")
        if row["review"] != {"status": "not_reviewed", "reviewed_sha256": None,
                             "actual_behavior": None, "evidence": []}:
            raise CensusError("Slice 1 review must be empty")
        if row["coverage"] != {"status": "not_measured", "scope": "unit_only", "eligible": None,
                               "covered_lines": None, "executable_lines": None,
                               "report": None, "commands": []}:
            raise CensusError("Slice 1 coverage must be empty")
        seen.add(row["path"])
        ids.add(row["file_id"])
    if [r["path"] for r in records] != sorted(seen):
        raise CensusError("Records must be sorted by path")


def read_ledger(out):
    try:
        return (out / "files.jsonl").read_bytes()
    except FileNotFoundError:
        return None


def collect(root, out, revision, prerequisite):
    previous_ledger = read_ledger(out)
    tool_paths = (HERE / "census.py", HERE / "requirements.txt",
                  *sorted((HERE / "tests").glob("test*.py")), out / "file_record.schema.json")
    tool_inputs = {p: p.read_bytes() for p in tool_paths}
    policy_bytes = (out / "exclusions.json").read_bytes()
    policy = json.loads(policy_bytes)
    paths, excluded_roots, links = discover(root, policy)
    inputs = snapshot(root, paths)
    git_census, excluded_git = reconcile(root, paths, policy)
    targets = cargo_targets(root, inputs)
    refs = References(root, inputs)
    memberships = refs.memberships(targets)
    old_records = [json.loads(line) for line in previous_ledger.splitlines()] if previous_ledger is not None else []
    if len({r["file_id"] for r in old_records}) != len(old_records):
        raise CensusError("Previous ledger has duplicate IDs")
    if any(r["review"]["status"] != "not_reviewed" or r["classification"] is not None
           or r["dirty"] is not None or r["findings"] for r in old_records):
        raise CensusError("Refuse to overwrite reviewed records; use a later-slice refresh routine")
    records = make_records(inputs, targets, memberships, {r["path"]: r["file_id"] for r in old_records})
    schema_bytes = (out / "file_record.schema.json").read_bytes()
    if old_records:
        validate_records(old_records, json.loads(schema_bytes))
    validate_records(records, json.loads(schema_bytes))
    edges, issues = refs.records()
    artifacts = dict(zip(ARTIFACTS, (b"".join(map(encode, rows)) for rows in
                                   (records, targets, edges, issues, git_census))))
    paths2, roots2, links2 = discover(root, policy)
    if (paths, excluded_roots, links) != (paths2, roots2, links2) or inputs != snapshot(root, paths2):
        raise CensusError("Sources changed during census; no complete output published")
    if (git_census, excluded_git) != reconcile(root, paths2, policy):
        raise CensusError("Git census changed during scan")
    if any(p.read_bytes() != data for p, data in tool_inputs.items()) or (
            out / "exclusions.json").read_bytes() != policy_bytes:
        raise CensusError("Census tooling changed during scan")
    if read_ledger(out) != previous_ledger:
        raise CensusError("Input ledger changed during census")
    manifest = {
        "schema": "omega.rust-math-ownership.census/v1", "status": "complete",
        "source_revision": revision, "layout_prerequisite_merge": prerequisite,
        "scope": SCOPE, "file_count": len(records), "target_count": len(targets),
        "package_count": len({t["manifest"] for t in targets}),
        "roles": dict(sorted(Counter(r["role"] for r in records).items())),
        "membership": {"declared_roots": sum(any(m["status"] == "resolved" for m in r["cargo_memberships"]) for r in records),
                       "referenced_files": sum(r["path"] in memberships for r in records),
                       "without_target_reference": sum(r["path"] not in memberships for r in records),
                       "issues": len(issues), "reference_edges": len(edges)},
        "independent_census": {"method": "git ls-files --cached; --others --exclude-standard; --others --ignored --exclude-standard (NUL delimited)",
                               "counts": dict(sorted(Counter(r["git_status"] for r in git_census if r["path"].endswith(".rs")).items())),
                               "missing": [], "filesystem_only": [], "excluded_git_paths": excluded_git},
        "exclusions": {"policy_sha256": digest(policy_bytes), "encountered_roots": excluded_roots},
        "links": links,
        "inputs": [{"path": p, "sha256": digest(data), "bytes": len(data)} for p, data in sorted(inputs.items())],
        "tool_inputs": [{"path": relative(root, p), "sha256": digest(data)}
                        for p, data in tool_inputs.items()],
        "commands": ["py -3.12 governance/rust/math_ownership/census.py",
                     "cargo metadata --offline --locked --no-deps --format-version 1 --manifest-path code/rust/Cargo.toml"],
        "schema_sha256": digest(schema_bytes),
        "artifacts": {p: {"sha256": digest(data), "bytes": len(data)} for p, data in artifacts.items()},
        "dependencies": {p: version(p) for p in ("jsonschema", "tree-sitter", "tree-sitter-rust")},
        "limits": ["Membership resolved means a Cargo-declared target root, not successful compilation.",
                   "Module/include reachability is syntactic and unresolved: cfg, features, build scripts and macro expansion are not evaluated.",
                   "Nonliteral includes, cfg_attr, syntax gaps and missing modules are recorded for Slice 2.",
                   "A file without a target reference is unresolved, not proven unused or not compiled.",
                   "Roles combine declared target kinds and directory hints; unknown preserves ambiguity.",
                   "IDs are seeded once by path and preserved by path on refresh; future moves must explicitly carry their IDs.",
                   "Double snapshots detect persistent changes, not a transient change restored between reads."],
    }
    artifacts["census_manifest.json"] = (json.dumps(manifest, ensure_ascii=False,
                                                    sort_keys=True, indent=2) + "\n").encode("utf-8")
    return artifacts


def publish(out, artifacts, previous_ledger):
    # Manifest last: a failed replacement cannot pass --check.
    for name, data in artifacts.items():
        with tempfile.NamedTemporaryFile(dir=out, delete=False) as handle:
            temp = Path(handle.name)
            handle.write(data)
        try:
            if name == "files.jsonl" and read_ledger(out) != previous_ledger:
                raise CensusError("Input ledger changed before publication")
            os.replace(temp, out / name)
        finally:
            temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=HERE.parents[2])
    parser.add_argument("--check", action="store_true", help="recompute and compare without writing")
    args = parser.parse_args()
    root = args.root.resolve()
    if root != HERE.parents[2].resolve():
        raise CensusError("Run census.py located in the requested checkout; --root must match that checkout")
    out = root / "governance/rust/math_ownership"
    head = run(root, "git", "rev-parse", "HEAD").decode().strip()
    prerequisite = "2f2bb82e997771d43c2a5b5ce8299faad25ca2bf"
    run(root, "git", "merge-base", "--is-ancestor", prerequisite, head)
    revision = head
    if args.check:
        recorded = json.loads((out / "census_manifest.json").read_bytes())
        revision = recorded["source_revision"]
        run(root, "git", "merge-base", "--is-ancestor", revision, head)
    previous_ledger = read_ledger(out)
    artifacts = collect(root, out, revision, prerequisite)
    if args.check:
        for name, data in artifacts.items():
            if (out / name).read_bytes() != data:
                raise CensusError(f"Stale or altered census artifact: {name}")
    else:
        publish(out, artifacts, previous_ledger)
    manifest = json.loads(artifacts["census_manifest.json"])
    print(json.dumps({"status": "verified" if args.check else "written",
                      "files": manifest["file_count"], "targets": manifest["target_count"],
                      "membership": manifest["membership"]}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (CensusError, OSError, ValueError) as error:
        print(f"Census incomplete: {error}", file=sys.stderr)
        sys.exit(1)
