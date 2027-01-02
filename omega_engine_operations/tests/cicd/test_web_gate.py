"""Production lane P1: web impact selection follows real imports and fails closed.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest
import yaml

from omega_engine_operations.use_cases.cicd import pr_fast_gate, web_gate

REPO_ROOT = Path(__file__).resolve().parents[3]
APP = web_gate.WEB_ROOT


def _tree(tmp_path: Path, files: dict[str, str]) -> Path:
    for rel, text in files.items():
        path = tmp_path / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    return tmp_path


def _manifest(root: Path) -> None:
    deps = web_gate.compute_dependencies(root)
    (root / web_gate.MANIFEST).write_text(json.dumps(deps.as_manifest()), encoding="utf-8")


def test_committed_manifest_matches_the_tree():
    assert web_gate.manifest_problems(REPO_ROOT) == []


def test_live_tree_names_the_provider_imports():
    deps = web_gate.compute_dependencies(REPO_ROOT)
    assert "omega_engine/moscow/woland/infrastructure/providers/openrouter_pricing.ts" in deps.build
    assert not any(p.startswith(APP) for p in deps.build + deps.tests)


def test_external_imports_are_followed_transitively(tmp_path):
    root = _tree(tmp_path, {
        f"{APP}/lib/a.ts": 'import { x } from "../../../omega_shared/x";\n',
        f"{APP}/lib/b.ts": 'import type {\n  Y,\n} from "@/lib/a";\nexport * from "./a";\n',
        "omega_shared/x.ts": 'export { y } from "./deep/y";\nimport "zod";\n',
        "omega_shared/deep/y.ts": "export const y = 1;\n",
    })
    deps = web_gate.compute_dependencies(root)
    assert deps.build == ["omega_shared/deep/y.ts", "omega_shared/x.ts"]
    assert deps.unresolved == []


def test_an_escaping_import_that_does_not_resolve_is_refused(tmp_path):
    root = _tree(tmp_path, {f"{APP}/lib/a.ts": 'import { x } from "../../../omega_gone/x";\n'})
    assert web_gate.compute_dependencies(root).unresolved == [f"{APP}/lib/a.ts: ../../../omega_gone/x"]
    assert web_gate.write_manifest(root) == 1
    assert not (root / web_gate.MANIFEST).exists()
    assert any("unresolved import" in p for p in web_gate.manifest_problems(root))


def test_test_inputs_are_paths_the_tests_name_that_exist(tmp_path):
    root = _tree(tmp_path, {
        f"{APP}/tests/a.test.mjs": f'const s = "omega_engine/fixtures"; const m = "omega_engine/missing.json"; const w = "{APP}/lib";\n',
        "omega_engine/fixtures/one.json": "{}\n",
    })
    assert web_gate.compute_dependencies(root).tests == ["omega_engine/fixtures"]


def test_stale_manifest_names_the_missing_dependency(tmp_path):
    root = _tree(tmp_path, {f"{APP}/lib/a.ts": "export const a = 1;\n", "omega_shared/x.ts": "export const x = 1;\n"})
    _manifest(root)
    assert web_gate.manifest_problems(root) == []
    (root / APP / "lib/a.ts").write_text('import { x } from "../../../omega_shared/x";\n', encoding="utf-8")
    problems = web_gate.manifest_problems(root)
    assert "build: omega_shared/x.ts missing from manifest" in problems
    assert problems[-1].startswith("regenerate with:")


@pytest.mark.parametrize(("path", "selected"), [
    (f"{APP}/app/page.tsx", True),
    ("omega_shared/x.ts", True),
    ("omega_engine/fixtures/one.json", True),
    (".github/workflows/pr-fast.yml", True),
    ("omega_engine/crates_rs/omega_mub/src/lib.rs", False),
    ("README.md", False),
])
def test_web_impact_uses_the_manifest(tmp_path, path, selected):
    root = _tree(tmp_path, {
        f"{APP}/lib/a.ts": 'import { x } from "../../../omega_shared/x";\n',
        f"{APP}/tests/a.test.mjs": 'const s = "omega_engine/fixtures";\n',
        "omega_shared/x.ts": "export const x = 1;\n",
        "omega_engine/fixtures/one.json": "{}\n",
    })
    _manifest(root)
    assert web_gate.web_impacted(root, [path]) is selected


def test_missing_manifest_selects_the_web_lane(tmp_path):
    assert web_gate.web_impacted(tmp_path, ["README.md"]) is True


def test_product_checks_fail_without_node_modules(tmp_path):
    (tmp_path / APP).mkdir(parents=True)
    problems = web_gate.product_check_problems(tmp_path)
    assert problems and ("node_modules missing" in problems[0] or "not found" in problems[0])


def test_hub_rebuild_must_reproduce_committed_pages(tmp_path):
    app = _tree(tmp_path, {
        "hub/build.py": "import sys, pathlib\nout = pathlib.Path(sys.argv[2])\n(out / 'index.html').write_text('fresh')\n",
        "public/index.html": "fresh",
    })
    assert web_gate.hub_rebuild_problems(app) == []
    (app / "public/index.html").write_text("edited by hand", encoding="utf-8")
    assert web_gate.hub_rebuild_problems(app) == ["hub build: public/index.html differs from a fresh build"]
    (app / "public/index.html").unlink()
    assert web_gate.hub_rebuild_problems(app) == ["hub build: public/index.html is generated but not committed"]


@pytest.mark.parametrize(("files", "engine"), [
    ([f"{APP}/app/page.tsx", f"{APP}/web_dependencies.json"], False),
    ([f"{APP}/hub/build.py"], True),
    ([f"{APP}/app/page.tsx", "omega_engine/moscow/woland/infrastructure/providers/openrouter_pricing.ts"], True),
    ([], True),
])
def test_engine_lane_is_skipped_only_for_web_only_changes(files, engine):
    assert pr_fast_gate.engine_needed(files) is engine


def test_pr_fast_routes_before_installing_toolchains():
    fast = yaml.load((REPO_ROOT / ".github/workflows/pr-fast.yml").read_text(), Loader=yaml.BaseLoader)
    jobs = fast["jobs"]
    route = "\n".join(s.get("run", "") for s in jobs["route"]["steps"])
    assert "--plan" in route and "rustup" not in route and "cargo" not in route and "pip install" not in route
    assert jobs["fast-gate"]["needs"] == "route" and "engine" in jobs["fast-gate"]["if"]
    assert "--no-web" in "\n".join(s.get("run", "") for s in jobs["fast-gate"]["steps"])
    web = "\n".join(s.get("run", "") for s in jobs["web"]["steps"])
    assert "npm ci" in web and "--web-only" in web
    node = next(s for s in jobs["web"]["steps"] if s.get("uses", "").startswith("actions/setup-node"))
    assert node["with"]["node-version-file"] == f"{APP}/.nvmrc"
    assert set(jobs["development"]["needs"]) == {"route", "fast-gate", "web", "integration", "wdp"}
    assert jobs["wdp"]["needs"] == "route"


def test_toolchain_pins_agree():
    versions = set()
    for workflow in (REPO_ROOT / ".github/workflows").glob("*.yml"):
        text = yaml.load(workflow.read_text(), Loader=yaml.BaseLoader)
        for job in text["jobs"].values():
            for step in job.get("steps", []):
                if step.get("uses", "").startswith("actions/setup-python"):
                    versions.add(step["with"]["python-version"])
    assert versions == {"3.12"}
    assert (REPO_ROOT / APP / ".nvmrc").read_text().strip().count(".") == 2  # exact, not a range


def test_vercel_skip_rule_reads_the_manifest():
    config = json.loads((REPO_ROOT / APP / "vercel.json").read_text())
    assert config["ignoreCommand"] == "node scripts/vercel-ignore-build.mjs"
    assert "web_dependencies.json" in (REPO_ROOT / APP / "scripts/vercel-ignore-build.mjs").read_text()


def _red_on_base_run(monkeypatch, tmp_path, release):
    test = "omega_engine_x/tests/test_x.py"
    monkeypatch.setattr(pr_fast_gate, "configure_native_environment", lambda root: None)
    monkeypatch.setattr(pr_fast_gate, "select_tests", lambda root, files: ([test], set()))
    monkeypatch.setattr(pr_fast_gate, "_run_pytest", lambda root, rel: (rel, 1, "boom"))
    monkeypatch.setattr(pr_fast_gate, "_failures_on_base", lambda root, base, tests, workers: set(tests))
    return pr_fast_gate.check_tests(tmp_path, "base", ["omega_engine_x/x.py"], 40, 1, release=release)


def test_red_on_base_passes_for_development(monkeypatch, tmp_path):
    result = _red_on_base_run(monkeypatch, tmp_path, release=False)
    assert result.status == "PASS" and "not blocking" in result.details[0]


def test_red_on_base_blocks_a_release_candidate(monkeypatch, tmp_path):
    result = _red_on_base_run(monkeypatch, tmp_path, release=True)
    assert result.status == "FAIL" and "blocking: release candidate" in result.details[0]


def test_release_candidate_forces_the_web_checks(monkeypatch, tmp_path):
    monkeypatch.setattr(web_gate, "web_impacted", lambda root, files: False)
    monkeypatch.setattr(web_gate, "product_check_problems", lambda root: [])
    monkeypatch.setattr(web_gate, "manifest_problems", lambda root: [])
    assert pr_fast_gate.check_web(tmp_path, ["README.md"]).status == "NOT_CHECKED"
    assert pr_fast_gate.check_web(tmp_path, ["README.md"], force=True).status == "PASS"
    assert pr_fast_gate.check_web_dependencies(tmp_path, ["README.md"], force=True).status == "PASS"


def test_e2e_runs_only_for_a_release_candidate(monkeypatch, tmp_path):
    assert pr_fast_gate.check_web_e2e(tmp_path, release=False).status == "NOT_CHECKED"
    monkeypatch.setattr(web_gate, "release_e2e_problems", lambda root: ["playwright e2e: exit 1"])
    assert pr_fast_gate.check_web_e2e(tmp_path, release=True).status == "FAIL"


def test_e2e_fails_closed_without_node_modules(tmp_path):
    (tmp_path / APP).mkdir(parents=True)
    problems = web_gate.release_e2e_problems(tmp_path)
    assert problems and ("node_modules missing" in problems[0] or "not found" in problems[0])


def test_release_verification_runs_the_web_release_lane():
    release = yaml.load((REPO_ROOT / ".github/workflows/release-verification.yml").read_text(), Loader=yaml.BaseLoader)
    web = "\n".join(s.get("run", "") for s in release["jobs"]["web"]["steps"])
    assert "--release-candidate" in web and "--web-only" in web and "playwright@1.63.0" in web
    assert "web" in release["jobs"]["result"]["needs"]


def test_rust_pin_matches_the_bound_evidence_compiler():
    import re
    import tomllib
    channel = tomllib.loads((REPO_ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    manifest = json.loads((REPO_ROOT / "omega_engine/crates_rs/omega_contracts/evidence/"
                           "observation_cost_pilot.evidence_manifest.json").read_text())
    releases = set(re.findall(r"release: (\d+\.\d+\.\d+)", json.dumps(manifest)))
    assert re.fullmatch(r"\d+\.\d+\.\d+", channel)
    assert releases == {channel}


# --- Review of #1608: routing outputs, aggregate fail-closed, WDP scope, grammar.

def _workflow(name):
    return yaml.load((REPO_ROOT / ".github/workflows" / name).read_text(), Loader=yaml.BaseLoader)


def test_route_outputs_come_from_its_own_plan_step():
    import re
    route = _workflow("pr-fast.yml")["jobs"]["route"]
    plan_keys = set(pr_fast_gate.development_plan.__code__.co_consts) | {"dev_tests"}
    for name, value in route["outputs"].items():
        match = re.fullmatch(r"\$\{\{ steps\.plan\.outputs\.(\w+) \}\}", value)
        assert match, f"route output {name} = {value} must read steps.plan.outputs"
        assert match.group(1) in plan_keys, f"route output {name} reads an unknown plan key {match.group(1)}"


def test_every_route_output_used_downstream_is_declared():
    import re
    text = (REPO_ROOT / ".github/workflows/pr-fast.yml").read_text()
    used = set(re.findall(r"needs\.route\.outputs\.(\w+)", text))
    declared = set(_workflow("pr-fast.yml")["jobs"]["route"]["outputs"])
    assert used and used <= declared


def _aggregate(results: dict) -> int:
    import subprocess
    import sys
    run = _workflow("pr-fast.yml")["jobs"]["development"]["steps"][0]["run"]
    script = run.split("<<'PY'\n", 1)[1].rsplit("PY", 1)[0]
    import textwrap
    script = textwrap.dedent(script)
    env = {"RESULTS": json.dumps(results), "PATH": "/usr/bin:/bin"}
    return subprocess.run([sys.executable, "-c", script], env=env, capture_output=True, check=False).returncode


def _results(outputs, **jobs):
    base = {"route": {"result": "success", "outputs": outputs}}
    for job in ("fast-gate", "web", "integration", "wdp"):
        base[job] = {"result": jobs.get(job.replace("-", "_"), "skipped")}
    return base


SELECTION = {"engine": "true", "web": "false", "integration": "false", "wdp": "false"}


def test_aggregate_passes_a_complete_selection():
    assert _aggregate(_results(SELECTION, fast_gate="success")) == 0


@pytest.mark.parametrize("outputs", [{}, {**SELECTION, "web": ""}, {**SELECTION, "engine": "yes"}])
def test_aggregate_fails_on_missing_or_invalid_routing(outputs):
    assert _aggregate(_results(outputs, fast_gate="success")) != 0


def test_aggregate_fails_when_no_lane_is_selected():
    assert _aggregate(_results({**SELECTION, "engine": "false"})) != 0


def test_aggregate_fails_when_a_selected_lane_was_skipped():
    assert _aggregate(_results({**SELECTION, "web": "true"}, fast_gate="success")) != 0


def test_aggregate_fails_when_routing_failed():
    results = _results(SELECTION, fast_gate="success")
    results["route"]["result"] = "failure"
    assert _aggregate(results) != 0


def test_css_only_web_change_selects_web_not_engine_or_wdp(monkeypatch, tmp_path):
    monkeypatch.setattr(pr_fast_gate, "affected_paths", lambda root, base: [f"{APP}/app/globals.css"])
    monkeypatch.setattr(pr_fast_gate, "select_tests", lambda root, paths: ([], set()))
    monkeypatch.setattr(pr_fast_gate, "_git", lambda *args: "a" * 40)
    plan = pr_fast_gate.development_plan(tmp_path, "base")
    assert plan["web"] and not plan["engine"] and not plan["wdp"] and not plan["integration"]


def test_other_applications_still_select_wdp(monkeypatch, tmp_path):
    monkeypatch.setattr(pr_fast_gate, "affected_paths", lambda root, base: ["omega_engine_applications/wdp_kernel/x.py"])
    monkeypatch.setattr(pr_fast_gate, "select_tests", lambda root, paths: ([], set()))
    monkeypatch.setattr(pr_fast_gate, "_git", lambda *args: "a" * 40)
    assert pr_fast_gate.development_plan(tmp_path, "base")["wdp"]


def test_external_css_import_is_a_build_dependency(tmp_path):
    root = _tree(tmp_path, {
        f"{APP}/app/globals.css": '@import "tailwindcss";\n@import "../../../omega_shared/theme.css";\n',
        "omega_shared/theme.css": '@import url("./tokens.css");\n',
        "omega_shared/tokens.css": ":root { --a: 1; }\n",
    })
    deps = web_gate.compute_dependencies(root)
    assert deps.build == ["omega_shared/theme.css", "omega_shared/tokens.css"] and deps.unresolved == []
    _manifest(root)
    assert web_gate.web_impacted(root, ["omega_shared/tokens.css"])


def test_external_filesystem_read_is_a_build_dependency(tmp_path):
    root = _tree(tmp_path, {
        f"{APP}/lib/data.ts": 'const raw = readFileSync(path.join(__dirname, "../../../omega_shared/data.json"));\n',
        "omega_shared/data.json": "{}\n",
    })
    deps = web_gate.compute_dependencies(root)
    assert deps.build == ["omega_shared/data.json"] and deps.unresolved == []
    _manifest(root)
    assert web_gate.web_impacted(root, ["omega_shared/data.json"])


def test_unresolved_filesystem_read_is_refused(tmp_path):
    root = _tree(tmp_path, {f"{APP}/lib/data.ts": 'readFileSync("../../../omega_gone/data.json");\n'})
    assert any("filesystem read" in u for u in web_gate.compute_dependencies(root).unresolved)


def test_computed_import_in_app_source_is_refused(tmp_path):
    root = _tree(tmp_path, {
        f"{APP}/lib/load.ts": "export const load = (name: string) => import(`./plugins/${name}`);\n",
        f"{APP}/tests/helper.test.mjs": "const mod = { require(name) { return name; } };\n",
    })
    unresolved = web_gate.compute_dependencies(root).unresolved
    assert unresolved == [f"{APP}/lib/load.ts:1: computed import/require is outside the supported grammar"]


def test_unsupported_path_alias_is_refused(tmp_path):
    root = _tree(tmp_path, {
        f"{APP}/tsconfig.json": json.dumps({"compilerOptions": {"paths": {"@/*": ["./*"], "@shared/*": ["../../omega_shared/*"]}}}),
    })
    unresolved = web_gate.compute_dependencies(root).unresolved
    assert unresolved and "@shared/*" in unresolved[0]


def test_live_tsconfig_uses_only_the_supported_alias():
    assert web_gate._alias_problems(REPO_ROOT / APP) == []


def test_node_pin_matches_the_vercel_major():
    # Vercel's project setting is Node 24.x (reported by the #1608 review); CI and
    # local runs pin an exact 24 release so the major cannot drift from production.
    pin = (REPO_ROOT / APP / ".nvmrc").read_text().strip()
    assert pin.startswith("24.") and pin.count(".") == 2


# --- Review of #1612: external sources are scanned like app sources; routing checks freshness.

def test_computed_import_in_an_external_dependency_is_refused(tmp_path):
    root = _tree(tmp_path, {
        f"{APP}/lib/main.ts": 'import { load } from "../../../omega_shared/loader";\n',
        "omega_shared/loader.ts": "export const load = (name: string) => import(`./plugins/${name}.ts`);\n",
        "omega_shared/plugins/example.ts": "export {};\n",
    })
    deps = web_gate.compute_dependencies(root)
    assert deps.build == ["omega_shared/loader.ts"]
    assert deps.unresolved == ["omega_shared/loader.ts:1: computed import/require is outside the supported grammar"]


def test_literal_read_in_an_external_dependency_is_a_build_dependency(tmp_path):
    root = _tree(tmp_path, {
        f"{APP}/lib/main.ts": 'import { table } from "../../../omega_shared/table";\n',
        "omega_shared/table.ts": 'export const table = readFileSync(join(__dirname, "../omega_data/rates.json"));\n',
        "omega_data/rates.json": "{}\n",
    })
    deps = web_gate.compute_dependencies(root)
    assert deps.build == ["omega_data/rates.json", "omega_shared/table.ts"] and deps.unresolved == []
    _manifest(root)
    assert web_gate.web_impacted(root, ["omega_data/rates.json"])


@pytest.mark.parametrize("literal", ["../omega_gone/rates.json", "../../../../outside.json"])
def test_unresolved_or_escaping_read_in_an_external_dependency_is_refused(tmp_path, literal):
    root = _tree(tmp_path, {
        f"{APP}/lib/main.ts": 'import { table } from "../../../omega_shared/table";\n',
        "omega_shared/table.ts": f'export const table = readFileSync("{literal}");\n',
    })
    (tmp_path.parent / "outside.json").write_text("{}\n", encoding="utf-8")
    unresolved = web_gate.compute_dependencies(root).unresolved
    assert len(unresolved) == 1 and "omega_shared/table.ts: filesystem read" in unresolved[0]


def test_stale_manifest_selects_the_web_lane_whatever_changed(tmp_path):
    # The committed manifest omits omega_shared/b.ts, which the app now reaches.
    # A change to b.ts alone must still select P1 rather than trust the manifest.
    root = _tree(tmp_path, {
        f"{APP}/lib/main.ts": 'import "../../../omega_shared/a";\n',
        "omega_shared/a.ts": "export {};\n",
        "omega_shared/b.ts": "export {};\n",
    })
    _manifest(root)
    assert not web_gate.web_impacted(root, ["omega_shared/b.ts"])
    (root / "omega_shared/a.ts").write_text('import "./b";\n', encoding="utf-8")
    assert not web_gate.manifest_is_current(root)
    assert web_gate.web_impacted(root, ["omega_shared/b.ts"])


def test_unresolved_closure_selects_the_web_lane(tmp_path):
    root = _tree(tmp_path, {f"{APP}/lib/main.ts": 'import "../../../omega_gone/a";\n'})
    (root / web_gate.MANIFEST).write_text(json.dumps(web_gate.compute_dependencies(root).as_manifest()), encoding="utf-8")
    assert web_gate.web_impacted(root, ["README.md"])


def test_live_manifest_is_current():
    assert web_gate.manifest_is_current(REPO_ROOT)
