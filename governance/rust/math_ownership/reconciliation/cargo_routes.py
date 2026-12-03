"""Resolve Cargo target roots and conservative source routes at one Git revision."""
from collections import Counter, defaultdict
import json
import posixpath
from pathlib import Path
from tempfile import TemporaryDirectory
import tomllib

from governance.rust.math_ownership import census
from .git_sources import SCOPE, read_blobs, tree


def routes(inputs, revision):
    manifests = sorted(p for p in inputs if Path(p).name == "Cargo.toml")
    main = f"{SCOPE}/Cargo.toml"
    workspaces = [p for p in manifests if "workspace" in tomllib.loads(inputs[p].decode())]
    # The standalone Zed workspace declares a member under experiments/.
    # Materialize its Cargo inputs for metadata, keeping census counts scoped.
    scoped_paths = set(inputs)
    inputs = dict(inputs)
    for manifest in workspaces:
        workspace = tomllib.loads(inputs[manifest].decode())["workspace"]
        for member in workspace.get("members", []):
            folder = posixpath.normpath(posixpath.join(posixpath.dirname(manifest), member))
            if folder.startswith(SCOPE + "/"):
                continue
            if folder.startswith(("../", "/")) or folder in (".", ".."):
                raise ValueError(f"Workspace member outside repository: {member}")
            extra = tree(revision, folder)
            blobs = read_blobs(extra.values())
            inputs.update({p: blobs[oid] for p, oid in extra.items()})
    roots, packages, targets = {}, {}, []
    with TemporaryDirectory(prefix="rust-ownership-") as directory:
        root = Path(directory).resolve()
        for path, data in inputs.items():
            output = root / path
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(data)

        for candidate in dict.fromkeys([main, *workspaces, *manifests]):
            if candidate in roots or candidate in packages:
                continue
            raw = census.run(root, "cargo", "metadata", "--locked", "--offline", "--no-deps",
                             "--format-version", "1", "--manifest-path", candidate)
            metadata = json.loads(raw)
            workspace = census.relative(root, Path(metadata["workspace_root"]) / "Cargo.toml")
            scope = "main_workspace" if workspace == main else "standalone_workspace"
            roots[workspace] = scope
            for package in metadata["packages"]:
                manifest = census.relative(root, Path(package["manifest_path"]))
                if manifest not in inputs or package["id"] not in metadata["workspace_members"]:
                    raise ValueError(f"Unexpected Cargo package in metadata for {candidate}")
                if manifest in packages:
                    if packages[manifest] != workspace:
                        raise ValueError(f"Conflicting workspaces for {manifest}")
                    continue
                packages[manifest] = workspace
                for target in package["targets"]:
                    path = census.relative(root, Path(target["src_path"]))
                    if path not in inputs:
                        raise ValueError(f"Missing tracked Cargo target {path}")
                    targets.append({"package": package["name"], "manifest": manifest,
                                    "target": ":".join(sorted(target["kind"])) + ":" + target["name"],
                                    "path": path})
            if candidate not in packages and candidate not in roots:
                raise ValueError(f"No Cargo workspace accounts for {candidate}")

        refs = census.References(root, inputs)
        memberships = refs.memberships(targets)
        _, issues = refs.records()
    per_file_issues = defaultdict(list)
    for item in issues:
        per_file_issues[item["path"]].append({"line": item["line"], "reason": item["reason"]})
    by_path = {}
    scope_totals = Counter()
    for path in sorted(p for p in scoped_paths if p.endswith(".rs")):
        bindings = []
        for member in memberships.get(path, []):
            workspace = packages[member["manifest"]]
            bindings.append({"package": member["package"], "manifest": member["manifest"],
                             "workspace": workspace, "scope": roots[workspace],
                             "target": member["target"],
                             "route": "target_root" if member["status"] == "resolved"
                                      else "syntactic_reference"})
        bindings.sort(key=lambda r: (r["workspace"], r["manifest"], r["target"], r["route"]))
        scopes = sorted({b["scope"] for b in bindings})
        scope_totals["+".join(scopes) or "unrouted"] += 1
        by_path[path] = {"memberships": bindings, "issues": per_file_issues.get(path, [])}
    summary = {}
    for scope in sorted(set(roots.values())):
        summary[scope] = {
            "workspaces": sum(s == scope for s in roots.values()),
            "packages": sum(roots[w] == scope and p in scoped_paths for p, w in packages.items()),
            "targets": sum(roots[packages[t["manifest"]]] == scope and t["path"] in scoped_paths
                           for t in targets),
        }
    summary["files_by_workspace_scope"] = dict(scope_totals)
    summary["static_route_issues"] = sum(i["path"] in scoped_paths for i in issues)
    return by_path, summary
