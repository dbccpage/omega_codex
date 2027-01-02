"""The ingress ceilings, tested at the boundary in bytes rather than characters.

Wave 2 of the defense against the adversarial campaign, covering its section 4
size matrix. Every ceiling is exercised at ``limit - 1``, ``limit``, and
``limit + 1``, in ASCII and in multibyte Unicode, because a ceiling that is only
ever tested with ASCII is a ceiling that has never distinguished bytes from
characters -- and that distinction is worth a factor of four to an attacker.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib

import pytest

from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    MAX_PROVIDER_PROMPT_BYTES,
    MAX_PROVIDER_REPLY_BYTES,
    MAX_REQUEST_BODY_BYTES,
    REFUSAL_CODES,
    REFUSAL_CONTENT_ENCODING_UNSUPPORTED,
    REFUSAL_TEXT_INVALID_UTF8,
    REFUSAL_TEXT_TOO_LARGE,
    IngressRefusal,
    OversizeReceipt,
    bounded_reply_chunks,
    bounded_utf8_prefix,
    check_content_encoding,
    check_text_bytes,
    read_bounded,
)

# A four-byte code point, so character count and byte count cannot be confused
# by accident. U+1F4A3 is a bomb, which is on the nose but memorable.
FOUR_BYTE = "\U0001f4a3"
# A two-byte code point, to catch an implementation that special-cases only the
# widest case.
TWO_BYTE = "é"


def _ascii_of(nbytes: int) -> str:
    return "a" * nbytes


def _multibyte_of(nbytes: int) -> str:
    """A string whose UTF-8 encoding is exactly `nbytes` long."""
    whole, remainder = divmod(nbytes, 4)
    return FOUR_BYTE * whole + "a" * remainder


class TestTheCeilingIsMeasuredInBytes:
    """`len(str)` and `len(str.encode())` differ by up to 4x. Only one is right."""

    @pytest.mark.parametrize("build", [_ascii_of, _multibyte_of])
    @pytest.mark.parametrize("limit", [64, 1024, MAX_ADMITTED_TEXT_BYTES])
    def test_one_byte_under_the_limit_is_admitted(self, build, limit: int) -> None:
        check_text_bytes(build(limit - 1), limit=limit, refusal_code=REFUSAL_TEXT_TOO_LARGE)

    @pytest.mark.parametrize("build", [_ascii_of, _multibyte_of])
    @pytest.mark.parametrize("limit", [64, 1024, MAX_ADMITTED_TEXT_BYTES])
    def test_exactly_the_limit_is_admitted(self, build, limit: int) -> None:
        # The limit is inclusive. Stated here rather than left to a reader to
        # infer, because off-by-one at a ceiling is the classic disagreement
        # between a document and its enforcement.
        check_text_bytes(build(limit), limit=limit, refusal_code=REFUSAL_TEXT_TOO_LARGE)

    @pytest.mark.parametrize("build", [_ascii_of, _multibyte_of])
    @pytest.mark.parametrize("limit", [64, 1024, MAX_ADMITTED_TEXT_BYTES])
    def test_one_byte_over_the_limit_is_refused(self, build, limit: int) -> None:
        with pytest.raises(IngressRefusal) as caught:
            check_text_bytes(
                build(limit + 1), limit=limit, refusal_code=REFUSAL_TEXT_TOO_LARGE
            )
        assert caught.value.receipt.refusal_code == REFUSAL_TEXT_TOO_LARGE

    def test_a_short_multibyte_string_can_still_exceed_a_byte_ceiling(self) -> None:
        """The decisive case for bytes-not-characters.

        Sixteen code points, sixty-four bytes. An implementation counting
        characters admits this against a 32-byte ceiling; one counting bytes
        refuses it. If this test ever passes for the wrong reason, the ceiling
        has quietly become a character count.
        """
        value = FOUR_BYTE * 16
        assert len(value) == 16
        assert len(value.encode("utf-8")) == 64

        check_text_bytes(value, limit=64, refusal_code=REFUSAL_TEXT_TOO_LARGE)
        with pytest.raises(IngressRefusal):
            check_text_bytes(value, limit=32, refusal_code=REFUSAL_TEXT_TOO_LARGE)

    def test_two_byte_code_points_are_measured_too(self) -> None:
        value = TWO_BYTE * 20
        assert len(value) == 20 and len(value.encode("utf-8")) == 40
        with pytest.raises(IngressRefusal):
            check_text_bytes(value, limit=39, refusal_code=REFUSAL_TEXT_TOO_LARGE)
        check_text_bytes(value, limit=40, refusal_code=REFUSAL_TEXT_TOO_LARGE)


class TestTheWorkIsBoundedBeforeTheRefusal:
    def test_the_prefix_never_exceeds_the_ceiling(self) -> None:
        """A huge string costs a small encode, not a full one."""
        huge = "a" * 5_000_000
        prefix, overflows = bounded_utf8_prefix(huge, 1024)
        assert overflows is True
        assert len(prefix) == 1025

    def test_the_prefix_is_the_true_head_of_the_full_encoding(self) -> None:
        """Slicing the string before encoding must not shift the bytes.

        This is the assertion that makes the optimisation safe. If
        `bounded_utf8_prefix` sliced characters and the encoding of that slice
        did not align with the encoding of the whole, the digest would name
        bytes that were never sent.
        """
        for build in (_ascii_of, _multibyte_of):
            value = build(4096)
            full = value.encode("utf-8")
            prefix, _ = bounded_utf8_prefix(value, 100)
            assert prefix == full[:101]

    def test_a_prefix_may_end_mid_sequence(self) -> None:
        # Deliberate: this is an octet prefix being digested, not text being
        # decoded. Truncating to a code point boundary would make the digest
        # cover something other than what arrived.
        value = FOUR_BYTE * 10
        prefix, overflows = bounded_utf8_prefix(value, 6)
        assert overflows is True
        assert len(prefix) == 7
        with pytest.raises(UnicodeDecodeError):
            prefix.decode("utf-8")

    @pytest.mark.parametrize("value", ["\ud800", "safe-prefix\udfffsecret"])
    def test_an_unpaired_surrogate_is_a_typed_nonreflecting_refusal(
        self, value: str
    ) -> None:
        with pytest.raises(IngressRefusal) as caught:
            check_text_bytes(value, limit=1024, refusal_code=REFUSAL_TEXT_TOO_LARGE)

        assert caught.value.receipt.refusal_code == REFUSAL_TEXT_INVALID_UTF8
        assert "secret" not in str(caught.value)
        assert "surrogate" not in str(caught.value).lower()

    def test_size_wins_when_the_ceiling_was_crossed_before_a_surrogate(self) -> None:
        with pytest.raises(IngressRefusal) as caught:
            check_text_bytes(
                FOUR_BYTE * 17 + "\ud800",
                limit=64,
                refusal_code=REFUSAL_TEXT_TOO_LARGE,
            )
        assert caught.value.receipt.refusal_code == REFUSAL_TEXT_TOO_LARGE


class TestTheReceiptDisclosesLittleAndClaimsLess:
    def test_no_hostile_text_reaches_the_receipt_or_the_message(self) -> None:
        marker = "CANARY-INJECTED-SECRET"
        value = marker + "a" * 100_000
        with pytest.raises(IngressRefusal) as caught:
            check_text_bytes(value, limit=1024, refusal_code=REFUSAL_TEXT_TOO_LARGE)

        rendered = repr(caught.value.receipt.to_dict()) + str(caught.value)
        assert marker not in rendered

    def test_the_observed_count_is_bounded_not_the_real_size(self) -> None:
        with pytest.raises(IngressRefusal) as caught:
            check_text_bytes(
                "a" * 10_000_000, limit=1024, refusal_code=REFUSAL_TEXT_TOO_LARGE
            )
        receipt = caught.value.receipt
        assert receipt.observed_bytes == 1025
        assert receipt.observed_truncated is True
        # And the message says "at least", so 1025 cannot be read as the size.
        assert ">= 1025" in str(caught.value)

    def test_the_digest_covers_exactly_the_observed_prefix(self) -> None:
        value = "a" * 100_000
        with pytest.raises(IngressRefusal) as caught:
            check_text_bytes(value, limit=1024, refusal_code=REFUSAL_TEXT_TOO_LARGE)
        expected = hashlib.sha256(value.encode("utf-8")[:1025]).hexdigest()
        assert caught.value.receipt.observed_prefix_sha256 == expected

    def test_a_receipt_cannot_claim_to_have_observed_past_the_ceiling(self) -> None:
        with pytest.raises(ValueError, match="bounded by limit"):
            OversizeReceipt(
                refusal_code=REFUSAL_TEXT_TOO_LARGE,
                limit_bytes=1024,
                observed_bytes=99_999,
                observed_truncated=True,
                observed_prefix_sha256="0" * 64,
            )

    def test_a_receipt_cannot_invent_a_refusal_code(self) -> None:
        # A refusal must name a stable mechanism; an unregistered string does
        # not name one.
        with pytest.raises(ValueError, match="unregistered refusal code"):
            OversizeReceipt(
                refusal_code="SWARM_SOMETHING_BAD_HAPPENED",
                limit_bytes=1,
                observed_bytes=0,
                observed_truncated=False,
                observed_prefix_sha256="0" * 64,
            )

    def test_a_receipt_cannot_carry_authority(self) -> None:
        with pytest.raises(ValueError, match="AuthorityEffect None"):
            OversizeReceipt(
                refusal_code=REFUSAL_TEXT_TOO_LARGE,
                limit_bytes=1,
                observed_bytes=0,
                observed_truncated=False,
                observed_prefix_sha256="0" * 64,
                authority_effect="Promoted",
            )


class TestTheStreamingReaderStopsReading:
    def test_it_abandons_the_stream_at_the_ceiling(self) -> None:
        """The decisive property: a stream is not drained to refuse it.

        `pulled` counts chunks the generator was actually asked for; three
        512-byte chunks is the least that can establish a 1024-byte ceiling was
        crossed.

        The generator refuses to be endless on purpose. A truly infinite one
        would *hang* against a reader with no stop condition rather than fail,
        and a mutation run proved that is not theoretical: removing the guard
        turned this test into a stall, which reports as a timeout somewhere
        upstream instead of as a dead test here. A test that hangs when the code
        breaks is worse than one that fails, because only one of them tells you
        what happened.
        """
        pulled = 0
        patience = 64

        def nearly_endless():
            nonlocal pulled
            while True:
                pulled += 1
                if pulled > patience:
                    raise AssertionError(
                        f"the reader pulled more than {patience} chunks; it is "
                        "draining the stream rather than stopping at the ceiling"
                    )
                yield b"x" * 512

        with pytest.raises(IngressRefusal):
            read_bounded(
                nearly_endless(), limit=1024, refusal_code=REFUSAL_TEXT_TOO_LARGE
            )

        assert pulled == 3, f"read {pulled} chunks to refuse a 1024-byte ceiling"

    def test_it_explicitly_closes_the_source_on_refusal(self) -> None:
        closed = False

        def source():
            nonlocal closed
            try:
                yield b"a" * 8
                yield b"b"
            finally:
                closed = True

        with pytest.raises(IngressRefusal):
            read_bounded(source(), limit=8, refusal_code=REFUSAL_TEXT_TOO_LARGE)
        assert closed is True

    @pytest.mark.parametrize("size", [1023, 1024])
    def test_a_stream_at_or_under_the_ceiling_is_returned_whole(self, size: int) -> None:
        chunks = [b"a" * 100] * (size // 100) + [b"a" * (size % 100)]
        assert len(read_bounded(chunks, limit=1024, refusal_code=REFUSAL_TEXT_TOO_LARGE)) == size

    def test_chunk_boundaries_do_not_move_the_ceiling(self) -> None:
        """Split the same 1025 bytes every way; the verdict must not change."""
        for split in (1, 512, 1024, 1025):
            body = [b"a" * split, b"a" * (1025 - split)]
            with pytest.raises(IngressRefusal):
                read_bounded(body, limit=1024, refusal_code=REFUSAL_TEXT_TOO_LARGE)

    def test_a_multibyte_sequence_split_across_chunks_is_still_counted(self) -> None:
        """The reason the ceiling lives on octets.

        A four-byte code point arriving one byte per chunk is four bytes. A
        reader that decoded before counting would either fail on the partial
        sequence or count one character; both are wrong.
        """
        encoded = (FOUR_BYTE * 257).encode("utf-8")  # 1028 bytes
        one_byte_at_a_time = [encoded[i : i + 1] for i in range(len(encoded))]
        with pytest.raises(IngressRefusal) as caught:
            read_bounded(
                one_byte_at_a_time, limit=1024, refusal_code=REFUSAL_TEXT_TOO_LARGE
            )
        assert caught.value.receipt.observed_bytes == 1025


class TestTheReplyCeiling:
    def test_a_reply_under_the_ceiling_streams_through_unchanged(self) -> None:
        chunks = [b"a" * 1000] * 10
        assert b"".join(bounded_reply_chunks(chunks, limit=MAX_PROVIDER_REPLY_BYTES)) == b"a" * 10_000

    def test_an_endless_reply_is_cancelled(self) -> None:
        # Bounded for the same reason as the reader test above: a broken
        # generator must fail this test, not hang it.
        pulled = 0

        def nearly_endless():
            nonlocal pulled
            while True:
                pulled += 1
                if pulled > 64:
                    raise AssertionError("the reply generator was not cancelled")
                yield b"y" * 4096

        consumed = 0
        with pytest.raises(IngressRefusal) as caught:
            for chunk in bounded_reply_chunks(nearly_endless(), limit=8192):
                consumed += len(chunk)
        assert consumed == 8192
        assert caught.value.receipt.observed_bytes == 8193

    def test_the_streamed_digest_covers_the_observed_prefix(self) -> None:
        """Not merely the last chunk.

        The first version of this generator hashed only the chunk that crossed
        the ceiling, which would have made `observed_prefix_sha256` name bytes
        it did not cover. Pinned here so it cannot regress to that.
        """
        chunks = [bytes([i % 256]) * 100 for i in range(200)]
        with pytest.raises(IngressRefusal) as caught:
            list(bounded_reply_chunks(chunks, limit=8192))
        expected = hashlib.sha256(b"".join(chunks)[:8193]).hexdigest()
        assert caught.value.receipt.observed_prefix_sha256 == expected

    def test_refusal_explicitly_closes_the_provider_stream(self) -> None:
        closed = False

        def source():
            nonlocal closed
            try:
                yield b"a" * 8
                yield b"b"
            finally:
                closed = True

        with pytest.raises(IngressRefusal):
            list(bounded_reply_chunks(source(), limit=8))
        assert closed is True

    def test_caller_cancellation_closes_the_provider_stream(self) -> None:
        closed = False

        def source():
            nonlocal closed
            try:
                while True:
                    yield b"a"
            finally:
                closed = True

        bounded = bounded_reply_chunks(source(), limit=8)
        assert next(bounded) == b"a"
        bounded.close()
        assert closed is True


class TestContentEncodingIsRefusedBeforeDecompression:
    @pytest.mark.parametrize("header", [None, "", "identity", " Identity "])
    def test_identity_and_absent_are_admitted(self, header) -> None:
        check_content_encoding(header)

    @pytest.mark.parametrize("header", ["gzip", "br", "deflate", "zstd", "gzip, br"])
    def test_every_compressed_encoding_is_refused(self, header: str) -> None:
        with pytest.raises(IngressRefusal) as caught:
            check_content_encoding(header)
        assert caught.value.receipt.refusal_code == REFUSAL_CONTENT_ENCODING_UNSUPPORTED
        # Nothing was read, and the receipt says so rather than implying an
        # inspection that did not happen.
        assert caught.value.receipt.observed_bytes == 0


class TestNoParserOrExecutorSitsOnTheIngressPath:
    """The campaign's decisive invariant for its file-shaped corpus.

    Its fixtures are archive listings, magic bytes, patch text, and executable
    headers rendered as strings. The requirement is that no archive parser,
    shell, evaluator, or uploader ever receives them.

    That was true by construction, which is a weaker thing to say than it
    sounds: "no such call site exists" is a claim about the code as it is today,
    and nothing was watching for one appearing. This test is what turns it into
    a property.

    It walks the AST rather than searching source text. The first version
    searched text and failed immediately on `limits.py`, which mentions `gzip`
    in a comment explaining why gzip is *refused*. A check that cannot tell a
    refusal from a capability would have been switched off within a week, and
    would have deserved it.
    """

    #: Modules that interpret bytes. The archive formats matter because the
    #: campaign's corpus is deliberately archive-shaped; `pickle` and `marshal`
    #: matter more, because they execute.
    FORBIDDEN_IMPORTS = frozenset(
        {
            "zipfile",
            "tarfile",
            "gzip",
            "bz2",
            "lzma",
            "zlib",
            "pickle",
            "marshal",
            "shelve",
            "subprocess",
        }
    )

    #: Callables that turn a string into behaviour.
    FORBIDDEN_CALLS = frozenset({"eval", "exec", "compile", "__import__"})

    #: Attribute calls of the same kind, as (module, attribute).
    FORBIDDEN_ATTRS = frozenset(
        {("os", "system"), ("os", "popen"), ("shutil", "unpack_archive")}
    )

    PATHS = (
        "omega_engine_governance/domain/ingress/limits.py",
        "omega_engine_operations/frontend/api/internal_api.py",
        "omega_engine_woland/domain/models.py",
        "omega_engine_woland/controllers/woland_controller.py",
        "omega_engine_woland/domain/providers/types.py",
        "omega_engine_woland/infrastructure/providers/gateway.py",
    )

    def _offences(self, source: str) -> list[str]:
        import ast

        found: list[str] = []
        for node in ast.walk(ast.parse(source)):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".")[0]
                    if root in self.FORBIDDEN_IMPORTS:
                        found.append(f"import {alias.name}")
            elif isinstance(node, ast.ImportFrom):
                root = (node.module or "").split(".")[0]
                if root in self.FORBIDDEN_IMPORTS:
                    found.append(f"from {node.module} import ...")
            elif isinstance(node, ast.Call):
                func = node.func
                if isinstance(func, ast.Name) and func.id in self.FORBIDDEN_CALLS:
                    found.append(f"{func.id}()")
                elif (
                    isinstance(func, ast.Attribute)
                    and isinstance(func.value, ast.Name)
                    and (func.value.id, func.attr) in self.FORBIDDEN_ATTRS
                ):
                    found.append(f"{func.value.id}.{func.attr}()")
        return sorted(set(found))

    @pytest.mark.parametrize("relative", PATHS)
    def test_no_module_on_the_path_can_interpret_admitted_text(
        self, relative: str
    ) -> None:
        from pathlib import Path

        repo_root = Path(__file__).resolve().parents[2]
        source = (repo_root / relative).read_text(encoding="utf-8")
        found = self._offences(source)
        assert not found, (
            f"{relative} reaches {found}. Admitted text is carried, never "
            "interpreted: an archive parser, shell, or evaluator on this path "
            "turns a bounded string into an execution surface."
        )

    def test_the_check_catches_what_it_claims_to(self) -> None:
        """Negative control.

        Without this, an `_offences` that returned `[]` unconditionally -- a
        typo in a node type, say -- would make every case above pass while
        checking nothing.
        """
        assert self._offences("import zipfile") == ["import zipfile"]
        assert self._offences("from tarfile import open") == [
            "from tarfile import ..."
        ]
        assert self._offences("eval(user_text)") == ["eval()"]
        assert self._offences("os.system(cmd)") == ["os.system()"]
        # And the case that broke the first version: prose is not a call.
        assert self._offences('X = 1  # gzip is refused\n"""zipfile"""') == []


class TestTheLimitsAgreeWithTheEstate:
    def test_the_admitted_text_ceiling_matches_the_woland_domain_limit(self) -> None:
        """These two must not drift.

        The ingress ceiling exists to refuse *earlier* than the domain's
        `text()` validator, not to disagree with it. If someone raises one, this
        fails until they raise both -- which is the only way a ceiling stated in
        two packages stays one ceiling.
        """
        from omega_engine_woland.domain.canonical import MAX_TEXT_BYTES

        assert MAX_ADMITTED_TEXT_BYTES == MAX_TEXT_BYTES

    def test_the_ceilings_are_ordered_as_the_plan_states(self) -> None:
        assert MAX_ADMITTED_TEXT_BYTES < MAX_REQUEST_BODY_BYTES
        assert MAX_PROVIDER_PROMPT_BYTES == MAX_REQUEST_BODY_BYTES
        assert MAX_PROVIDER_REPLY_BYTES > MAX_PROVIDER_PROMPT_BYTES

    def test_the_declared_values_are_the_ones_the_plan_asked_for(self) -> None:
        # Written from section 4.1 of the campaign document, so that changing a
        # ceiling is a decision someone has to make here and defend, rather than
        # an edit that slips through.
        assert MAX_REQUEST_BODY_BYTES == 64 * 1024
        assert MAX_ADMITTED_TEXT_BYTES == 16 * 1024
        assert MAX_PROVIDER_PROMPT_BYTES == 64 * 1024
        assert MAX_PROVIDER_REPLY_BYTES == 1024 * 1024

    def test_every_refusal_code_is_registered(self) -> None:
        assert len(REFUSAL_CODES) == 6
        assert all(code.startswith("SWARM_") for code in REFUSAL_CODES)
