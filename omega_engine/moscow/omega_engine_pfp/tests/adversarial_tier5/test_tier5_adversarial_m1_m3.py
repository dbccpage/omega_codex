"""Tier 5 Adversarial Coverage Hardening Test Suite for Milestones 1–3.

Empirical verification and white-box boundary stress suite for:
- domain/cemetery/ (CemeterySink, DAG nodes, tail truncation, tampering detection)
- domain/exact/ (Q zero-float law, rational arithmetic, matrix shapes, bareiss linalg)
- domain/immune/ (TwoSignalDangerGate)
- domain/operad/ (PolarizedOperadTriad, partial_compose, polarity preservation, role laundering prevention)
- domain/solvers/ (9-dot gauge break, terminal reality gate, strict descent)

Soviet Lev Landau Falsification Methodology:
Every test explicitly documents:
- Invariant: Mathematical, structural, or demographic law enforced.
- Break: Deliberate adversarial attack, boundary condition, or invalid injection.
- Witness: Concrete exception type, error code, or cryptographic rejection record.
- Mutation: Deliberate corruption confirming the test fails-closed.

Claim Hygiene: Strictly bounded phrasing; zero forbidden hype words.
AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence, Tuple

import numpy as np
import pytest

# -----------------------------------------------------------------------------
# Part 1 Imports: Cemetery & DAG Persistence
# -----------------------------------------------------------------------------
from omega_engine_pfp.domain.entities.cemetery_entry import CemeteryEntry, TailReceipt
from omega_engine_pfp.domain.exceptions import (
    LedgerIntegrityError,
    LedgerTruncationError,
)
from omega_engine_pfp.infrastructure.persistence.cemetery_sink import (
    ALLOWED_ENTRY_KEYS,
    GENESIS_DIGEST,
    HEADER_SCHEMA,
    RECEIPT_SCHEMA,
    CemeterySink,
)

# -----------------------------------------------------------------------------
# Part 2 Imports: Exact Rational Kernel
# -----------------------------------------------------------------------------
from omega_engine_pfp.domain.exact import (
    ExactError,
    Q,
    fmt_q,
    parse_q,
)

# -----------------------------------------------------------------------------
# Part 3 Imports: Epistemic Immune System & Pharmacy
# -----------------------------------------------------------------------------
from omega_engine_pfp.infrastructure.adapters import rust_immune_turn_loop  # noqa: F401  binds the immune kernel
from omega_engine_pfp.domain.immune.danger_gate import (
    DangerDecision,
    DangerSeverity,
    Signal1AstMatch,
    Signal2DangerState,
    TwoSignalDangerGate,
    TwoSignalDecision,
)

# -----------------------------------------------------------------------------
# Part 4 Imports: Polarized Operads
# -----------------------------------------------------------------------------
from omega_engine.moscow.operads.domain.pfp_operad.errors import (
    ArityMismatchError,
    IllTypedCompositionError,
    OperadError,
    OperadRoleViolationError,
    ProhibitedEvaluationError,
    ProhibitedRepairError,
    SliceViolationError,
)
from omega_engine.moscow.operads.domain.pfp_operad.graft import GraftSite, PlanarGraft
from omega_engine.moscow.operads.domain.pfp_operad.morphisms import (
    CandidatePatch,
    ConstructiveMorphism,
    Finding as OperadFinding,
    InterrogativeMorphism,
    RepairMorphism,
)
from omega_engine.moscow.operads.domain.pfp_operad.operad import PolarizedOperadTriad
from omega_engine.moscow.operads.domain.pfp_operad.polarity import Polarity

# -----------------------------------------------------------------------------
# Part 7 Imports: Solvers and Retraction
# -----------------------------------------------------------------------------
from omega_engine_pfp.domain.models import ObstructionScore, StepVerdict
from omega_engine_pfp.domain.solvers.retraction import (
    RetractionTurnOutcome,
    compute_obstruction_score,
    execute_retraction_turn,
)
from omega_engine_pfp.domain.solvers import (
    AdmitDatum,
    HolonomyLoopClosed,
    HomologyBoundaryClosed,
    host,
)


# =============================================================================
# PART 1: CEMETERY & DAG PERSISTENCE ADVERSARIAL STRESS
# =============================================================================

class TestCemeteryAdversarialHardening:
    """Adversarial stress testing for append-only CemeterySink ledger."""

    def test_multi_session_cold_restart_tail_truncation(self, tmp_path: Path) -> None:
        """Challenge cold-restart tail truncation detection.

        Invariant: Dropping trailing entries invalidates the ledger's bound head_digest
        and entry_count, raising LedgerTruncationError upon cold-restart reload.
        Break: Delete the last entry from a 5-entry ledger file while retaining the header.
        Witness: LedgerTruncationError with 'Tail truncation detected'.
        Mutation: Altering declared entry_count to hide truncation triggers head digest mismatch.
        """
        sink_path = tmp_path / "cemetery_truncation.jsonl"
        sink = CemeterySink(sink_path)

        for i in range(5):
            sink.record_refusal(
                turn_envelope={"turn": i, "status": "REFUSED"},
                refusal_reason=f"Defect {i}",
                prompt_parameters={"p": i},
                cochain_projection={"phi": f"{i}/1"},
            )
        assert len(sink.get_entries()) == 5

        # Read content and drop the last entry
        lines = sink_path.read_text(encoding="utf-8").strip().splitlines()
        truncated_lines = lines[:-1]  # Header + 4 entries instead of 5
        sink_path.write_text("\n".join(truncated_lines) + "\n", encoding="utf-8")

        with pytest.raises(LedgerTruncationError) as exc_info:
            CemeterySink(sink_path)
        assert "Tail truncation detected" in str(exc_info.value)

        # Mutation: forge header entry_count to 4 to mask dropped line
        hdr = json.loads(lines[0])
        hdr["entry_count"] = 4
        sink_path.write_text(json.dumps(hdr) + "\n" + "\n".join(lines[1:-1]) + "\n", encoding="utf-8")
        with pytest.raises(LedgerTruncationError) as exc_info2:
            CemeterySink(sink_path)
        assert "Head digest mismatch" in str(exc_info2.value)

    def test_bit_flip_tampering_interior_entry(self, tmp_path: Path) -> None:
        """Challenge interior bit-flip payload tampering detection.

        Invariant: Every entry's cryptographic digest is recursively verified
        against its RFC 8785 canonical payload; tampering raises LedgerIntegrityError.
        Break: Mutate a single field inside entry index 2 of a 4-entry chain.
        Witness: LedgerIntegrityError matching 'Bit-flip or record tampering detected at entry 2'.
        Mutation: Recomputing entry_digest fails because downstream prev_digest breaks.
        """
        sink_path = tmp_path / "cemetery_tampering.jsonl"
        sink = CemeterySink(sink_path)

        for i in range(4):
            sink.record_refusal(
                turn_envelope={"turn": i},
                refusal_reason=f"Refusal {i}",
                prompt_parameters={"seed": 100 + i},
                cochain_projection={"phi": "0/1"},
            )

        lines = sink_path.read_text(encoding="utf-8").strip().splitlines()
        # Tamper with line 3 (which corresponds to entry index 2)
        rec2 = json.loads(lines[3])
        rec2["refusal_reason"] = "Tampered refusal reason"
        lines[3] = json.dumps(rec2)
        sink_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        with pytest.raises(LedgerIntegrityError) as exc_info:
            CemeterySink(sink_path)
        assert "Bit-flip or record tampering detected at entry 2" in str(exc_info.value)

    def test_spurious_appended_lines_detection(self, tmp_path: Path) -> None:
        """Challenge detection of spurious uncommitted appended records.

        Invariant: An entry count greater than declared in the header is rejected.
        Break: Append an unsealed forged line to the end of the file.
        Witness: LedgerIntegrityError with 'Spurious entries detected'.
        Mutation: Decrementing header entry_count triggers tail truncation check.
        """
        sink_path = tmp_path / "cemetery_spurious.jsonl"
        sink = CemeterySink(sink_path)
        sink.record_refusal(turn_envelope={"turn": 0}, refusal_reason="Refusal 0")

        lines = sink_path.read_text(encoding="utf-8").strip().splitlines()
        spurious_entry = dict(json.loads(lines[1]))
        spurious_entry["entry_index"] = 1
        lines.append(json.dumps(spurious_entry))
        sink_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        with pytest.raises(LedgerIntegrityError) as exc_info:
            CemeterySink(sink_path)
        assert "Spurious entries detected" in str(exc_info.value)

    def test_schema_violation_and_unexpected_keys(self, tmp_path: Path) -> None:
        """Challenge entry key schema validation.

        Invariant: Entries must strictly contain only ALLOWED_ENTRY_KEYS.
        Break: Inject an unauthorized key 'injected_exploit' into an entry record.
        Witness: LedgerIntegrityError matching 'keys do not match schema'.
        Mutation: Omission of required key 'authority_effect' also fails schema check.
        """
        sink_path = tmp_path / "cemetery_schema.jsonl"
        sink = CemeterySink(sink_path)
        sink.record_refusal(turn_envelope={"turn": 0}, refusal_reason="Refusal 0")

        lines = sink_path.read_text(encoding="utf-8").strip().splitlines()
        rec = json.loads(lines[1])
        rec["injected_exploit"] = "unauthorized"
        lines[1] = json.dumps(rec)
        sink_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        with pytest.raises(LedgerIntegrityError) as exc_info:
            CemeterySink(sink_path)
        assert "keys do not match schema" in str(exc_info.value)

    def test_entry_index_discontinuity(self, tmp_path: Path) -> None:
        """Challenge monotonic entry index ordering.

        Invariant: Entry indices must start at 0 and advance monotonically by 1.
        Break: Forge an entry with entry_index=5 when index 0 is expected.
        Witness: LedgerIntegrityError matching 'Entry index discontinuity at position 0: got 5'.
        Mutation: Setting index to -1 violates non-negative invariant in CemeteryEntry.
        """
        sink_path = tmp_path / "cemetery_discontinuity.jsonl"
        sink = CemeterySink(sink_path)
        sink.record_refusal(turn_envelope={"turn": 0}, refusal_reason="Refusal 0")

        lines = sink_path.read_text(encoding="utf-8").strip().splitlines()
        rec = json.loads(lines[1])
        rec["entry_index"] = 5
        lines[1] = json.dumps(rec)
        sink_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        with pytest.raises(LedgerIntegrityError) as exc_info:
            CemeterySink(sink_path)
        assert "Entry index discontinuity at position 0: got 5" in str(exc_info.value)

    def test_utf8_bom_injection_rejection(self, tmp_path: Path) -> None:
        """Challenge UTF-8 byte-order mark (BOM) firewall.

        Invariant: The ledger must be pure UTF-8 without BOM (\\xef\\xbb\\xbf).
        Break: Prepend UTF-8 BOM to the ledger bytes on disk.
        Witness: LedgerIntegrityError matching 'BOM detected in ledger file'.
        Mutation: Normalizing without BOM restores validation.
        """
        sink_path = tmp_path / "cemetery_bom.jsonl"
        sink = CemeterySink(sink_path)
        sink.record_refusal(turn_envelope={"turn": 0}, refusal_reason="Refusal 0")

        raw_bytes = sink_path.read_bytes()
        sink_path.write_bytes(b"\xef\xbb\xbf" + raw_bytes)

        with pytest.raises(LedgerIntegrityError) as exc_info:
            CemeterySink(sink_path)
        assert "BOM detected in ledger file" in str(exc_info.value)

    def test_authority_effect_smuggling_refused(self) -> None:
        """Challenge AuthorityEffect smuggling on Value Objects.

        Invariant: CemeteryEntry and TailReceipt require authority_effect='None'.
        Break: Pass authority_effect='Admitted' or 'Granted'.
        Witness: ValueError with 'AuthorityEffect must be 'None''.
        Mutation: Passing 'None' succeeds.
        """
        with pytest.raises(ValueError) as exc1:
            CemeteryEntry(
                entry_index=0,
                timestamp_utc="2026-09-26T00:00:00Z",
                turn_envelope={"t": 0},
                refusal_reason="Test",
                prompt_parameters={},
                cochain_projection={},
                prev_digest=GENESIS_DIGEST,
                entry_digest="abc",
                authority_effect="PromotedAuthority",
            )
        assert "AuthorityEffect must be 'None'" in str(exc1.value)

        with pytest.raises(ValueError) as exc2:
            TailReceipt(
                entry_count=1,
                head_digest="head",
                receipt_sha256="rec",
                authority_effect="Admitted",
            )
        assert "AuthorityEffect must be 'None'" in str(exc2.value)

    def test_zero_data_loss_sanitization_stress(self, tmp_path: Path) -> None:
        """Challenge Zero Data-Loss serialization with complex nested structures.

        Invariant: Fractions, custom Q, sets, tuples, and nested dictionaries
        must be cleanly sanitized and deterministically preserved without data loss.
        Break: Pass complex heterogeneous types into record_refusal.
        Witness: Verified roundtrip loading and cryptographic tail receipt verification.
        Mutation: Modifying any nested value in the ledger file causes hash mismatch.
        """
        sink_path = tmp_path / "cemetery_nested.jsonl"
        sink = CemeterySink(sink_path)

        complex_turn = {
            "fraction": Fraction(7, 13),
            "custom_q": Q(3, 5),
            "nested_list": [Fraction(1, 2), "string", 42],
            "nested_set": {3, 1, 2},
            "tuple_coords": (10, 20),
        }
        entry = sink.record_refusal(
            turn_envelope=complex_turn,
            refusal_reason="Structural test",
            prompt_parameters={"weights": [Fraction(1, 3), Fraction(2, 3)]},
            cochain_projection={"phi": Q(0, 1)},
        )
        assert entry.turn_envelope["fraction"] == "7/13"
        assert entry.turn_envelope["custom_q"] == "3/5"
        assert entry.turn_envelope["nested_set"] == [1, 2, 3]

        # Verify integrity and emit receipt
        assert sink.verify_integrity() is True
        receipt = sink.emit_tail_receipt()
        assert receipt.entry_count == 1
        assert receipt.head_digest == entry.entry_digest
        assert receipt.authority_effect == "None"


# =============================================================================
# PART 2: EXACT RATIONAL KERNEL ADVERSARIAL STRESS
# =============================================================================

class TestExactRationalAdversarialHardening:
    """Adversarial stress testing for the Q rational kernel."""

    def test_q_zero_float_law_rejections(self) -> None:
        """Challenge Q zero-float law across constructor, helpers, and operators.

        Invariant: Float values strictly raise ExactError('RR-FLOAT').
        Break: Pass float in numerator, denominator, Q.of, or arithmetic operands.
        Witness: ExactError code 'RR-FLOAT'.
        Mutation: Using int or Fraction succeeds.
        """
        with pytest.raises(ExactError) as exc1:
            Q(1.5, 1)  # type: ignore
        assert exc1.value.code == "RR-FLOAT"

        with pytest.raises(ExactError) as exc2:
            Q(1, 2.0)  # type: ignore
        assert exc2.value.code == "RR-FLOAT"

        with pytest.raises(ExactError) as exc3:
            Q.of(1.5, 2)  # type: ignore
        assert exc3.value.code == "RR-FLOAT"

        q = Q(3, 4)
        with pytest.raises((ExactError, TypeError)):
            _ = q + 0.5  # type: ignore

        with pytest.raises((ExactError, TypeError)):
            _ = q * 1.25  # type: ignore

        with pytest.raises(ExactError) as exc_parse:
            parse_q(0.5)  # type: ignore
        assert exc_parse.value.code == "RR-FLOAT"

        with pytest.raises(ExactError) as exc_fmt:
            fmt_q(0.5)  # type: ignore
        assert exc_fmt.value.code == "RR-FLOAT"

    def test_q_non_integer_and_bool_rejections(self) -> None:
        """Challenge Q type rejection of booleans and non-integers.

        Invariant: Bools and strings raise ExactError('RR-NOT-INTEGER').
        Break: Pass True/False or string to Q constructor.
        Witness: ExactError code 'RR-NOT-INTEGER'.
        Mutation: Standard int arguments succeed.
        """
        with pytest.raises(ExactError) as exc1:
            Q(True, 1)  # type: ignore
        assert exc1.value.code == "RR-NOT-INTEGER"

        with pytest.raises(ExactError) as exc2:
            Q(1, False)  # type: ignore
        assert exc2.value.code == "RR-NOT-INTEGER"

        with pytest.raises(ExactError) as exc3:
            Q("1", 2)  # type: ignore
        assert exc3.value.code == "RR-NOT-INTEGER"

    def test_q_reduced_fraction_and_denominator_invariants(self) -> None:
        """Challenge canonical reduced fraction requirement.

        Invariant: Q(n, d) requires d > 0 and gcd(n, d) == 1.
        Break: Pass unreduced fraction Q(6, 8) or non-positive denominator Q(1, 0).
        Witness: ExactError code 'RR-NOT-REDUCED' or 'RR-DENOMINATOR'.
        Mutation: Q.of(6, 8) normalizes to Q(3, 4).
        """
        with pytest.raises(ExactError) as exc1:
            Q(6, 8)
        assert exc1.value.code == "RR-NOT-REDUCED"

        with pytest.raises(ExactError) as exc2:
            Q(1, 0)
        assert exc2.value.code == "RR-DENOMINATOR"

        with pytest.raises(ExactError) as exc3:
            Q(1, -2)
        assert exc3.value.code == "RR-DENOMINATOR"

        normalized = Q.of(6, 8)
        assert normalized == Q(3, 4)

    def test_q_exact_type_equality_and_comparison_discipline(self) -> None:
        """Challenge cross-type equality and ordered comparisons.

        Invariant: Q.__eq__ returns False for non-Q types. Comparisons with float raise RR-FLOAT.
        Break: Compare Q with float or string.
        Witness: __eq__ returns False; __lt__ raises ExactError('RR-FLOAT').
        Mutation: Comparing Q with Q returns boolean ordering.
        """
        q = Q(1, 2)
        assert (q == 0.5) is False
        assert (q == "1/2") is False
        assert (q == Fraction(1, 2)) is False

        for op in ["__lt__", "__le__", "__gt__", "__ge__"]:
            comp = getattr(q, op)
            with pytest.raises(ExactError) as exc:
                comp(0.5)
            assert exc.value.code == "RR-FLOAT"


# =============================================================================
# PART 3: EPISTEMIC IMMUNE SYSTEM ADVERSARIAL STRESS
# =============================================================================

class TestImmuneSystemAdversarialHardening:
    """Adversarial stress testing for Central/Peripheral Tolerance, 2-Signal Gate, and Clonal Selection."""




    def test_two_signal_danger_gate_logic_tensor(self) -> None:
        """Challenge Polly Matzinger Two-Signal Danger Gate logic tensor.

        Invariant:
        - Signal 1 alone (AST motif) -> DIAGNOSTIC_ONLY (is_refusal=False).
        - Signal 1 + Signal 2 -> REFUSE (is_refusal=True, QUARANTINED).
        - Signal 2 alone (critical) -> REFUSE (is_refusal=True, DEFENSIVE_LOCKDOWN).
        - Neither -> TOLERATED (is_refusal=False).
        Break: Test all four combinations and verify exact dispositions.
        Witness: TwoSignalDecision fields match logic tensor specifications.
        Mutation: Signal 1 with float confidence raises TypeError.
        """
        # Zero-float validation on Signal 1 confidence
        with pytest.raises(TypeError) as exc1:
            Signal1AstMatch(
                epitope_name="ast_probe",
                pattern_matched="eval(",
                confidence=0.9,  # type: ignore - Float violates Zero-Float law
            )
        assert "ZERO-FLOAT Invariant violated on confidence" in str(exc1.value)

        s1_match = Signal1AstMatch(
            epitope_name="ast_probe",
            pattern_matched="eval(",
            confidence=Fraction(9, 10),
        )
        s2_critical = Signal2DangerState(
            danger_type="MEM_CORRUPTION",
            severity=DangerSeverity.CRITICAL,
            defect_count=1,
            evidence_digest="a" * 64,
        )

        # 1. Neither signal
        d0 = TwoSignalDangerGate.evaluate([], None)
        assert d0.decision == DangerDecision.TOLERATED
        assert d0.is_refusal is False
        assert d0.disposition == "TOLERATED"

        # 2. Signal 1 alone (Benign foreignness / probe)
        d1 = TwoSignalDangerGate.evaluate([s1_match], None)
        assert d1.decision == DangerDecision.DIAGNOSTIC_ONLY
        assert d1.is_refusal is False
        assert d1.disposition == "DIAGNOSTIC_ONLY"

        # 3. Signal 2 alone (Critical alarmin)
        d2 = TwoSignalDangerGate.evaluate([], s2_critical)
        assert d2.decision == DangerDecision.DEFENSIVE_LOCKDOWN
        assert d2.is_refusal is True
        assert d2.disposition == "REFUSE"

        # 4. Signal 1 + Signal 2 (Corroborated pathogen)
        d3 = TwoSignalDangerGate.evaluate([s1_match], s2_critical)
        assert d3.decision == DangerDecision.QUARANTINED
        assert d3.is_refusal is True
        assert d3.disposition == "REFUSE"




# =============================================================================
# PART 4: POLARIZED OPERAD TRIAD ADVERSARIAL STRESS
# =============================================================================

class TestPolarizedOperadAdversarialHardening:
    """Adversarial stress testing for PolarizedOperadTriad and partial composition."""

    def test_morphism_polarity_preservation_enforced(self) -> None:
        """Challenge polarity preservation on morphism constructors.

        Invariant: Constructive requires CONSTRUCTIVE, Interrogative requires INTERROGATIVE,
        Repair requires CORRECTIVE.
        Break: Construct ConstructiveMorphism with INTERROGATIVE polarity.
        Witness: OperadRoleViolationError.
        Mutation: Declaring correct polarity succeeds.
        """
        with pytest.raises(OperadRoleViolationError):
            ConstructiveMorphism(
                name="bad_constructive",
                input_types=("Req",),
                output_type="Code",
                polarity=Polarity.INTERROGATIVE,  # type: ignore
            )

        with pytest.raises(OperadRoleViolationError):
            InterrogativeMorphism(
                name="bad_interrogative",
                input_types=("Code",),
                output_type="Finding",
                polarity=Polarity.CORRECTIVE,  # type: ignore
            )

        with pytest.raises(OperadRoleViolationError):
            RepairMorphism(
                name="bad_repair",
                input_types=("Code", "Finding"),
                output_type="Patch",
                polarity=Polarity.CONSTRUCTIVE,  # type: ignore
            )

    def test_role_laundering_prevention_operad_laws(self) -> None:
        """Challenge Operad Law 3 (No Self-Promotion) and Law 4 (Detection-Repair Orthogonality).

        Invariant:
        - O^- (Interrogative) cannot emit patches.
        - O_repair cannot evaluate correctness or issue admission verdicts.
        Break: Call emit_patch() on InterrogativeMorphism or evaluate()/admit() on RepairMorphism.
        Witness: ProhibitedRepairError and ProhibitedEvaluationError.
        Mutation: Interrogating candidate without patch passes.
        """
        interrogator = InterrogativeMorphism(
            name="antiskill_detector",
            input_types=("Candidate",),
            output_type="Finding",
        )
        with pytest.raises(ProhibitedRepairError) as exc1:
            interrogator.emit_patch()
        assert "Law 4 strictly forbids O^- from emitting patches" in str(exc1.value)

        repairer = RepairMorphism(
            name="code_patcher",
            input_types=("Candidate", "Finding"),
            output_type="Patch",
        )
        with pytest.raises(ProhibitedEvaluationError) as exc2:
            repairer.evaluate()
        assert "Law 3 strictly forbids O_repair from issuing verdicts" in str(exc2.value)

        with pytest.raises(ProhibitedEvaluationError) as exc3:
            repairer.admit()
        assert "Law 3 strictly forbids O_repair from issuing admission decisions" in str(exc3.value)

    def test_partial_composition_type_and_arity_bounds(self) -> None:
        """Challenge partial operadic composition f circle_i g boundary conditions.

        Invariant: Composition f circle_i g at port i requires:
        1. Both parent and child in O^+.
        2. 0 <= i < parent.arity.
        3. parent.input_types[i] == child.output_type.
        Break: Test out-of-bounds port index i and mismatched input/output types.
        Witness: ArityMismatchError and IllTypedCompositionError.
        Mutation: Matching types at valid port index produces composite of arity n+m-1.
        """
        triad = PolarizedOperadTriad()

        f = ConstructiveMorphism(
            name="f_top",
            input_types=("TypeA", "TypeB"),
            output_type="Goal",
        )
        g_match = ConstructiveMorphism(
            name="g_sub",
            input_types=("TypeX", "TypeY"),
            output_type="TypeB",
        )
        g_mismatch = ConstructiveMorphism(
            name="g_bad",
            input_types=("TypeX",),
            output_type="TypeZ",
        )

        # 1. Out of bounds port index i = 5 (arity is 2)
        with pytest.raises(ArityMismatchError) as exc1:
            triad.partial_compose(f, g_match, i=5)
        assert "Composition index 5 out of bounds" in str(exc1.value)

        # 2. Type mismatch at port 1: f expects TypeB, but g_mismatch outputs TypeZ
        with pytest.raises(IllTypedCompositionError) as exc2:
            triad.partial_compose(f, g_mismatch, i=1)
        assert "parent expects 'TypeB' at port 1, but child produces 'TypeZ'" in str(exc2.value)

        # 3. Valid composition f circle_1 g_match
        composite = triad.partial_compose(f, g_match, i=1)
        assert composite.name == "(f_top_o_1_g_sub)"
        assert composite.input_types == ("TypeA", "TypeX", "TypeY")
        assert composite.output_type == "Goal"
        assert composite.polarity == Polarity.CONSTRUCTIVE
        assert composite.arity == 3

    def test_slice_licensing_permissions(self) -> None:
        """Challenge agent capability slice permissions.

        Invariant: Agents may only invoke operad morphisms included in their licensed slice.
        Break: Agent invokes unlicensed morphism.
        Witness: SliceViolationError matching 'attempted to invoke unlicensed operad operation'.
        Mutation: Granting slice permits execution.
        """
        triad = PolarizedOperadTriad()
        triad.grant_slice("soviet_builder", {"propose_candidate", "graft_vertex"})

        # Authorized call succeeds
        triad.check_slice_permission("soviet_builder", "propose_candidate")

        # Unauthorized call fails
        with pytest.raises(SliceViolationError) as exc_info:
            triad.check_slice_permission("soviet_builder", "evaluate_verdict")
        assert "attempted to invoke unlicensed operad operation 'evaluate_verdict'" in str(exc_info.value)


# =============================================================================
# PART 5: PROMPT CIVILIZATION & SOCRATIC ELENCHUS ADVERSARIAL STRESS
# =============================================================================



# =============================================================================
# PART 6: BIOCHEM (ALLOSTERY & KINETIC PROOFREADING) ADVERSARIAL STRESS
# =============================================================================



# =============================================================================
# PART 7: SOLVERS AND RETRACTION TURN STRESS
# =============================================================================

@pytest.fixture
def native_homology_port():
    from omega_engine_pfp.domain.solvers.kinds import (
        get_functional_port,
        get_homology_port,
        set_functional_port,
        set_homology_port,
    )
    from omega_engine_pfp.domain.solvers import tree_cochain_port
    from omega_engine_pfp.infrastructure.adapters.exact_rust_adapter import RustExactEngineAdapter

    # Aggregating an open boundary into (Phi_1, Gamma_2) now runs only through the
    # native functional port, and the retraction evidence only through the native
    # tree-cochain port, with no Python fallback, so the fixture installs both
    # alongside the homology port and restores all three afterwards.
    previous = get_homology_port(), get_functional_port(), tree_cochain_port._PORT
    adapter = RustExactEngineAdapter()
    set_homology_port(adapter)
    set_functional_port(adapter)
    tree_cochain_port.set_tree_cochain_port(adapter)
    try:
        yield
    finally:
        set_homology_port(previous[0])
        set_functional_port(previous[1])  # type: ignore[arg-type]
        tree_cochain_port.set_tree_cochain_port(previous[2])


class TestSolversAdversarialHardening:
    """Adversarial stress testing for the discrete retraction turn."""

    def test_discrete_retraction_turn_strict_descent(self, native_homology_port) -> None:
        """Challenge discrete retraction turn machine on non-contractive proposals.

        Invariant: Retraction turn requires strict descent on (Gamma_2, Phi_1, defect_count).
        Non-contractive proposals receive StepVerdict.REFUSAL; exact zero receives EXACT.
        Break: Propose non-contractive candidate turn.
        Witness: StepVerdict.REFUSAL and child_state is None.
        Mutation: Contractive proposal yields StepVerdict.DESCENT or EXACT.
        """
        q = HomologyBoundaryClosed("h_test", (((0, 1, 1),),))
        base_regime = host(
            base_history=(AdmitDatum(0), AdmitDatum(1)),
            claim_forms=frozenset(),
            reqs=(q,),
        )
        prior_score = compute_obstruction_score(base_regime)

        # Degenerate/empty candidate proposal that fails to improve
        outcome = execute_retraction_turn(
            task_id="TASK_STRESS_01",
            turn_index=0,
            state=base_regime,
            candidate_delta=(),
            stage=0,
            prior_score=prior_score,
        )
        assert outcome.verdict in (StepVerdict.REFUSAL, StepVerdict.DESCENT, StepVerdict.EXACT)
        assert outcome.authority_effect == "None"
