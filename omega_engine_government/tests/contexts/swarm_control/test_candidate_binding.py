from __future__ import annotations

from dataclasses import replace
from types import MappingProxyType

import pytest

from omega_engine_governance.domain.swarm_control.candidate_binding import (
    CandidateBinding,
    bindings_equal,
    build_candidate_binding,
    compute_content_binding_id,
)
from omega_engine_governance.domain.swarm_control.binding_error import (
    BindingError,
)

def test_missing_head_fails():
    with pytest.raises(BindingError) as e:
        build_candidate_binding(
            repository="r",
            pr_number=1,
            base_sha="b" * 40,
            head_sha="",
            merge_base_sha="m" * 40,
            tree_sha="t" * 40,
        )
    assert e.value.residual == "MISSING_HEAD_OR_BASE"

def test_same_path_different_blob_different_binding():
    a = build_candidate_binding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        blob_manifest={"a.py": "blob1"},
    )
    b = build_candidate_binding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        blob_manifest={"a.py": "blob2"},
    )
    assert not bindings_equal(a, b)

def test_same_content_different_path_set_different():
    a = build_candidate_binding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        blob_manifest={"a.py": "blob1"},
    )
    b = build_candidate_binding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        blob_manifest={"a.py": "blob1", "b.py": "blob1"},
    )
    assert not bindings_equal(a, b)

def test_path_set_only_insufficient():
    a = build_candidate_binding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        tree_sha="t" * 40,
        path_set=["a.py"],
    )
    assert a.review_valid_with_path_set_only() is False

def test_replace_forged_head_fails_closed():
    """P1: dataclasses.replace(binding, head_sha=evil) must not keep old binding id."""
    a = build_candidate_binding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        tree_sha="t" * 40,
    )
    with pytest.raises(BindingError) as e:
        replace(a, head_sha="evil" * 10)
    assert e.value.residual == "BINDING_ID_MISMATCH"

def test_blob_manifest_immutable():
    """P1: frozen binding must not expose a mutable dict."""
    a = build_candidate_binding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        blob_manifest={"a.py": "blob1"},
    )
    assert isinstance(a.blob_manifest, MappingProxyType)
    with pytest.raises(TypeError):
        a.blob_manifest["a.py"] = "mutated"  # type: ignore[index]

def test_manual_mismatch_id_fails():
    with pytest.raises(BindingError) as e:
        CandidateBinding(
            repository="r",
            pr_number=1,
            base_sha="b" * 40,
            head_sha="h" * 40,
            merge_base_sha="m" * 40,
            tree_sha="t" * 40,
            blob_manifest=None,
            path_set_digest="x",
            policy_digest="p",
            evaluator_digest="e",
            content_binding_id="forged",
        )
    assert e.value.residual == "BINDING_ID_MISMATCH"

def test_caller_proxy_backing_dict_cannot_mutate_binding():
    """P1: proxy over live dict must be deep-copied; mutating backing leaves binding stable."""
    backing = {"a.py": "blob1"}
    proxy = MappingProxyType(backing)
    a = build_candidate_binding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        blob_manifest=proxy,
    )
    id_before = a.content_binding_id
    # Mutate the original backing dict (proxy forbids item assign; backing still mutable)
    backing["a.py"] = "evil"
    assert a.blob_manifest["a.py"] == "blob1"
    assert a.content_binding_id == id_before
    # Direct construct with caller proxy also copies
    path_set_digest = a.path_set_digest
    bid = compute_content_binding_id(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        tree_sha=None,
        blob_manifest={"a.py": "blob1"},
        path_set_digest=path_set_digest,
        policy_digest="policy:unset",
        evaluator_digest="eval:unset",
    )
    backing2 = {"a.py": "blob1"}
    b = CandidateBinding(
        repository="r",
        pr_number=1,
        base_sha="b" * 40,
        head_sha="h" * 40,
        merge_base_sha="m" * 40,
        tree_sha=None,
        blob_manifest=MappingProxyType(backing2),
        path_set_digest=path_set_digest,
        policy_digest="policy:unset",
        evaluator_digest="eval:unset",
        content_binding_id=bid,
    )
    backing2["a.py"] = "mutated"
    assert b.blob_manifest["a.py"] == "blob1"
