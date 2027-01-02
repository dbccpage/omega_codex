"""Mutation-sensitive tests for protectors and encrypted artifact custody."""

from __future__ import annotations

import base64
import hashlib
import json
import os
import sys
from dataclasses import replace

import pytest

from omega_engine_operating_system.adapters.security import (
    FixtureOnlyAeadProtector,
    WindowsDpapiKeyProtector,
)
from omega_engine_operating_system.application import SecurityPortError
from omega_engine_operating_system.domain import EncryptedArtifactRefV1
from omega_engine_operating_system.infrastructure import EncryptedArtifactCas


def fixture_protector(byte: bytes = b"k") -> FixtureOnlyAeadProtector:
    return FixtureOnlyAeadProtector(byte * 32)


def envelope_digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def test_fixture_protector_authenticates_context_ciphertext_and_key() -> None:
    protector = fixture_protector()
    protected = protector.protect(b"governed bytes", entropy=b"context-one")
    assert protected != b"governed bytes"
    assert protector.unprotect(protected, entropy=b"context-one") == b"governed bytes"

    for candidate, entropy, alternate in (
        (protected[:-1] + bytes([protected[-1] ^ 1]), b"context-one", protector),
        (protected, b"context-two", protector),
        (protected, b"context-one", fixture_protector(b"q")),
    ):
        with pytest.raises(SecurityPortError) as refusal:
            alternate.unprotect(candidate, entropy=entropy)
        assert refusal.value.code == "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED"


@pytest.mark.skipif(
    sys.platform != "win32", reason="DPAPI CurrentUser is Windows-bound"
)
def test_windows_dpapi_current_user_round_trip_and_wrong_entropy_refusal() -> None:
    protector = WindowsDpapiKeyProtector(context_entropy=b"test-context")
    protected = protector.protect(b"dpapi sentinel", entropy=b"artifact-one")
    assert b"dpapi sentinel" not in protected
    assert protector.unprotect(protected, entropy=b"artifact-one") == b"dpapi sentinel"
    with pytest.raises(SecurityPortError) as refusal:
        protector.unprotect(protected, entropy=b"artifact-two")
    assert refusal.value.code == "DPAPI_OPERATION_FAILED"
    assert protector.diagnostic() == {
        "fixture_only": False,
        "protector_id": "windows-dpapi-current-user.v1",
        "scope": "CurrentUser",
        "status": "HEALTHY",
    }


def test_encrypted_cas_round_trip_contains_no_plaintext_and_is_crash_safe(
    tmp_path, monkeypatch
) -> None:
    root = tmp_path / "_intelligence" / "_oeos" / "artifacts"
    store = EncryptedArtifactCas(root, fixture_protector())
    sentinel = b"PRIVATE-OEOS-PROMPT-SENTINEL"
    reference = store.put(sentinel, artifact_schema="omega.oeos.prompt.v1")

    assert type(reference) is EncryptedArtifactRefV1
    assert reference.byte_length == len(sentinel)
    assert reference.plaintext_sha256 == envelope_digest(sentinel)
    assert store.get(reference) == sentinel
    stored = store.object_path(reference).read_bytes()
    assert sentinel not in stored
    assert (
        reference.to_canonical()
        == EncryptedArtifactRefV1.from_canonical(
            reference.to_canonical()
        ).to_canonical()
    )
    assert tuple(root.rglob("*.tmp")) == ()

    real_link = os.link

    def fail_link(source, destination):
        del source, destination
        raise OSError("fixture commit interruption")

    monkeypatch.setattr(os, "link", fail_link)
    with pytest.raises(SecurityPortError) as failure:
        store.put(b"different prompt", artifact_schema="omega.oeos.prompt.v1")
    assert failure.value.code == "CAS_ATOMIC_COMMIT_FAILED"
    assert tuple(root.rglob("*.tmp")) == ()
    monkeypatch.setattr(os, "link", real_link)


def test_encrypted_cas_refuses_digest_metadata_ciphertext_and_protector_tamper(
    tmp_path,
) -> None:
    store = EncryptedArtifactCas(tmp_path / "cas", fixture_protector())
    reference = store.put(b"sealed bytes", artifact_schema="omega.oeos.response.v1")
    path = store.object_path(reference)
    original = path.read_bytes()

    path.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
    with pytest.raises(SecurityPortError) as digest_failure:
        store.get(reference)
    assert digest_failure.value.code == "CAS_ENVELOPE_DIGEST_MISMATCH"
    path.write_bytes(original)

    with pytest.raises(SecurityPortError) as length_failure:
        store.get(replace(reference, byte_length=reference.byte_length + 1))
    assert length_failure.value.code == "CAS_ENVELOPE_METADATA_MISMATCH"

    altered_hash = "sha256:" + ("f" * 64)
    hash_value = json.loads(original)
    hash_value["plaintext_sha256"] = altered_hash
    hash_raw = json.dumps(
        hash_value, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode()
    hash_ref = replace(
        reference,
        plaintext_sha256=altered_hash,
        encrypted_envelope_digest=envelope_digest(hash_raw),
    )
    hash_path = store.object_path(hash_ref)
    hash_path.parent.mkdir(parents=True, exist_ok=True)
    hash_path.write_bytes(hash_raw)
    with pytest.raises(SecurityPortError) as hash_failure:
        store.get(hash_ref)
    assert hash_failure.value.code == "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED"

    with pytest.raises(SecurityPortError) as protector_failure:
        EncryptedArtifactCas(tmp_path / "cas", fixture_protector(b"q")).get(reference)
    assert protector_failure.value.code == "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED"

    value = json.loads(original)
    protected = bytearray(base64.b64decode(value["ciphertext_base64"]))
    protected[len(protected) // 2] ^= 1
    value["ciphertext_base64"] = base64.b64encode(protected).decode("ascii")
    tampered_raw = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode()
    tampered_ref = replace(
        reference, encrypted_envelope_digest=envelope_digest(tampered_raw)
    )
    tampered_path = store.object_path(tampered_ref)
    tampered_path.parent.mkdir(parents=True, exist_ok=True)
    tampered_path.write_bytes(tampered_raw)
    with pytest.raises(SecurityPortError) as ciphertext_failure:
        store.get(tampered_ref)
    assert ciphertext_failure.value.code == "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED"


def test_encrypted_cas_rejects_wrong_type_reparse_root_and_existing_mismatch(
    tmp_path,
) -> None:
    with pytest.raises(SecurityPortError) as missing:
        EncryptedArtifactCas(tmp_path / "cas", object())
    assert missing.value.code == "INVALID_KEY_PROTECTOR"

    link = tmp_path / "linked"
    target = tmp_path / "target"
    target.mkdir()
    try:
        link.symlink_to(target, target_is_directory=True)
    except OSError:
        link = None
    if link is not None:
        with pytest.raises(SecurityPortError) as reparse:
            EncryptedArtifactCas(link, fixture_protector())
        assert reparse.value.code == "CAS_REPARSE_PATH_REFUSED"

    store = EncryptedArtifactCas(tmp_path / "other-cas", fixture_protector())
    reference = store.put(b"first", artifact_schema="omega.oeos.stream.v1")
    store.object_path(reference).write_bytes(b"not-the-envelope")
    with pytest.raises(SecurityPortError) as mismatch:
        store.get(reference)
    assert mismatch.value.code == "CAS_ENVELOPE_DIGEST_MISMATCH"
