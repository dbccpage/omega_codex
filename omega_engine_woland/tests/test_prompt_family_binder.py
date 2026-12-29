"""The real renderer binds reviewed guidance before PFP task preparation."""

from copy import deepcopy

import pytest

from omega_engine_pfp.infrastructure.immune_fence import ImmuneFenceRefusal
from omega_engine_pfp.infrastructure.task_turn import prepare_task_turn
from omega_engine_woland.infrastructure.prompt_family_binder import PromptFamilyBinder
from omega_engine.moscow.operads.domain.prompt_hierarchy.parser import (
    load_prompt_node_from_binding_dict,
)


URI = "prompt://mathematics/hadamard/pilot035/answer/tao-cross-ratios-v1"


def node(**overrides):
    fence = dict(template_id="pilot035", template_version="v1", domain="mathematics",
        tags=["tao-s6"], stage="answer", prompt_field="claims", required_antibody_ids=["a"])
    fence.update(overrides)
    return load_prompt_node_from_binding_dict(dict(prompt_uri=URI, immune_fence=fence))


class Search:
    def __init__(self):
        self.result = dict(catalog_digest="c" * 64, selected=[dict(antibody_id="a",
            rule_digest="a" * 64, guidance_text="Keep finite evidence scoped. λ",
            admission_reference={"decision_id": "review-1"})], exclusions=[])

    def search(self, query):
        if query["scope"] != URI or query["stage"] != "answer":
            raise AssertionError("Wrong trusted search scope")
        return deepcopy(self.result)


def test_session_suspensions_are_forwarded_to_the_existing_search_owner():
    class Suspended(Search):
        def search(self, query):
            if query["suspended_ids"] != ["a"]:
                raise AssertionError("Lost effective in-run suspension")
            raise ValueError("OBSERVED_SUSPENSION")
    with pytest.raises(ValueError, match="OBSERVED_SUSPENSION"):
        PromptFamilyBinder(Suspended()).bind(template_text="[IMMUNE_FENCE]", node=node(),
            operation_id="x", suspended_ids=("a",))


def test_actual_render_is_deterministic_and_pfp_digest_binds_rule_revision():
    search = Search()
    binder = PromptFamilyBinder(search)
    first = binder.bind(template_text="Task.\n[IMMUNE_FENCE]", node=node(), operation_id="tao-check")
    again = binder.bind(template_text="Task.\n[IMMUNE_FENCE]", node=node(), operation_id="tao-check")
    assert first == again
    assert first.text.count("[IMMUNE_FENCE]") == 1
    assert "Keep finite evidence scoped." in first.text
    assert first.metadata["selected"][0]["rule_digest"] == "a" * 64
    old = prepare_task_turn(system="Check", user=first.text, task_id="p035", attempt_id="initial",
        context={"immune_binding": first.metadata})
    search.result["selected"][0]["rule_digest"] = "b" * 64
    changed = binder.bind(template_text="Task.\n[IMMUNE_FENCE]", node=node(), operation_id="tao-check")
    new = prepare_task_turn(system="Check", user=changed.text, task_id="p035", attempt_id="initial",
        context={"immune_binding": changed.metadata})
    assert old.binding["input_sha256"] != new.binding["input_sha256"]


def test_only_reviewed_guidance_is_projected_and_missing_admission_refuses():
    search = Search()
    search.result["selected"][0].update(negative_fixture="SECRET_ANSWER", description="PRIVATE_DIAGNOSTIC")
    bound = PromptFamilyBinder(search).bind(template_text="[IMMUNE_FENCE]", node=node(), operation_id="x")
    assert "SECRET_ANSWER" not in bound.text and "PRIVATE_DIAGNOSTIC" not in bound.text
    search.result["selected"] = []
    with pytest.raises(ImmuneFenceRefusal, match="IMMUNE_REQUIRED_BINDING_MISSING"):
        PromptFamilyBinder(search).bind(template_text="[IMMUNE_FENCE]", node=node(), operation_id="x")


def test_unbound_legacy_template_never_queries_pharmacy():
    class Unused:
        def search(self, query):
            raise AssertionError("Legacy templates do not search")
    legacy = load_prompt_node_from_binding_dict(dict(prompt_uri=URI))
    bound = PromptFamilyBinder(Unused()).bind(template_text="Keep [IMMUNE_FENCE] literally.",
        node=legacy, operation_id="legacy")
    assert bound.text == "Keep [IMMUNE_FENCE] literally."
    assert bound.metadata is None


@pytest.mark.parametrize("template", ["Missing", "[IMMUNE_FENCE] [IMMUNE_FENCE]"])
def test_anchor_contract_refuses(template):
    with pytest.raises(ImmuneFenceRefusal, match="IMMUNE_FENCE_ANCHOR_COUNT"):
        PromptFamilyBinder(Search()).bind(template_text=template, node=node(), operation_id="x")


def test_sidecar_scope_must_agree_with_prompt_uri():
    with pytest.raises(ValueError, match="IMMUNE_SCOPE_MISMATCH"):
        PromptFamilyBinder(Search()).bind(template_text="[IMMUNE_FENCE]",
            node=node(stage="other"), operation_id="x")


def test_pfp_yaml_loader_honors_explicit_sidecar_scope(tmp_path):
    import yaml
    from omega_engine.moscow.operads.infrastructure.parser.prompt_hierarchy_loader import (
        load_prompt_node_from_pfp_yaml,
    )
    path = tmp_path / "tao.yaml"
    path.write_text("lineage:\n  prompt_id: tao\n", encoding="utf-8")
    path.with_suffix(".binding.yaml").write_text(yaml.safe_dump(dict(prompt_uri=URI,
        immune_fence=dict(template_id="p035", template_version="v1", domain="mathematics",
            tags=["tao-s6"], stage="answer", prompt_field="claims"))), encoding="utf-8")
    loaded = load_prompt_node_from_pfp_yaml(path)
    assert str(loaded.uri) == URI
    assert loaded.immune_fence.domain == "mathematics"


@pytest.mark.parametrize("overrides", [dict(max_bytes=True), dict(max_antibodies=4),
    dict(tags="tao-s6"), dict(required_antibody_ids=["a", "a"])])
def test_sidecar_rejects_incompatible_limits_and_metadata(overrides):
    with pytest.raises(ValueError):
        node(**overrides)


def test_missing_native_renderer_is_typed_unavailability():
    from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
    from omega_engine_pfp.infrastructure.immune_fence import NativeImmuneFenceRenderer
    from pathlib import Path
    renderer = NativeImmuneFenceRenderer(RustSymbolGameHost(binary=Path(__file__).with_suffix(".missing.exe")))
    with pytest.raises(ImmuneFenceRefusal, match="HOST_BINARY_NOT_FOUND"):
        PromptFamilyBinder(Search(), renderer).bind(template_text="[IMMUNE_FENCE]", node=node(), operation_id="x")


def test_stale_native_render_cannot_enter_the_prepared_prompt():
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_pfp.infrastructure.immune_fence import NativeImmuneFenceRenderer

    class StaleHost:
        def invoke_runtime(self, action, payload):
            return Ok(dict(success=True, result=dict(request_digest="0" * 64,
                rendered_text="another task's prompt", binding={}, omissions=[])))

    with pytest.raises(ImmuneFenceRefusal, match="IMMUNE_FENCE_INPUT_BINDING_MISMATCH"):
        PromptFamilyBinder(Search(), NativeImmuneFenceRenderer(StaleHost())).bind(
            template_text="[IMMUNE_FENCE]", node=node(), operation_id="x")
