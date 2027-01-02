"""A missing authority_effect is not "None".

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_pfp.domain.packet_codec import PacketCodec, canonical_json_bytes, compute_sha256


def test_sealed_envelope_verifies():
    envelope = PacketCodec.seal({"x": 1}, "demo")
    assert PacketCodec.verify(envelope)[0] is True


def test_deleted_authority_effect_with_rehashed_envelope_does_not_verify():
    envelope = PacketCodec.seal({"x": 1}, "demo")
    del envelope["authority_effect"]
    del envelope["envelope_sha256"]
    envelope["envelope_sha256"] = compute_sha256(canonical_json_bytes(envelope))
    ok, _sha, detail = PacketCodec.verify(envelope)
    assert ok is False
    assert "authority" in detail.lower()


def test_non_none_authority_effect_still_does_not_verify():
    envelope = PacketCodec.seal({"x": 1}, "demo")
    envelope["authority_effect"] = "Admit"
    del envelope["envelope_sha256"]
    envelope["envelope_sha256"] = compute_sha256(canonical_json_bytes(envelope))
    assert PacketCodec.verify(envelope)[0] is False


def test_seal_normalizes_stored_payload_to_nfc_and_verify_refuses_nfd_tampering():
    nfd_value = "e\u0301"
    nfc_value = "\u00e9"
    assert nfd_value != nfc_value

    sealed = PacketCodec.seal({"label": nfd_value}, "demo")
    assert sealed["payload"]["label"] == nfc_value
    assert PacketCodec.verify(sealed)[0] is True

    tampered = dict(sealed)
    tampered["payload"] = {"label": nfd_value}
    ok, _sha, detail = PacketCodec.verify(tampered)
    assert ok is False
    assert "non-nfc" in detail.lower()


def test_seal_and_verify_with_optional_hmac_key():
    envelope = PacketCodec.seal({"x": 1}, "demo", hmac_key="secret-key-v1")
    assert "envelope_hmac_sha256" in envelope
    assert PacketCodec.verify(envelope, hmac_key="secret-key-v1")[0] is True
    assert PacketCodec.verify(envelope, hmac_key="wrong-key")[0] is False
    assert PacketCodec.verify(envelope)[0] is False
