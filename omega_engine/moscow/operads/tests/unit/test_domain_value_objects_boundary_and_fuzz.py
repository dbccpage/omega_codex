"""Comprehensive boundary and fuzz test suite for OEWAS V3 domain value objects and events."""

from __future__ import annotations

import unittest
from datetime import datetime, timezone

from omega_engine.moscow.operads.domain.entities.operation_v3 import PortSpecV3
from omega_engine.moscow.operads.domain.errors.domain_errors import (
    AuthorityCeilingExceededError,
    DomainInvariantError,
    InvalidCompositionError,
    OeopDomainError,
    SchemaMismatchError,
    UnresolvedResidualError,
)
from omega_engine.moscow.operads.domain.events.catalog_compiled_v3 import CatalogCompiledV3
from omega_engine.moscow.operads.domain.events.estate_captured_v3 import EstateCapturedV3
from omega_engine.moscow.operads.domain.value_objects import (
    AUTHORITY_RANK,
    CANONICAL_SKILL_BUDGET_POLICY,
    AdmissionFacet,
    ArtifactOperandRef,
    AuthorityEffect,
    DeclarationFacet,
    ExecutorBindingFacet,
    InstructionOperand,
    PlanSearchRequestV1,
    ResidualPackageSpan,
    SchemaBindingFacet,
    SkillBudgetPolicy,
    SkillLifecycleState,
    SkillLifecycleV3,
    ValidationFacet,
    authority_rank,
    compare_authority,
)
from omega_engine.moscow.operads.domain.value_objects.byte_span import SourceByteSpan
from omega_engine.moscow.operads.domain.value_objects.content_digest import ContentDigest
from omega_engine.moscow.operads.domain.value_objects.identifier import (
    CausationId,
    ColourId,
    CorrelationId,
    DocumentId,
    EstateRef,
    IdempotencyKey,
    OperandId,
    OperationId,
    SchemaRef,
    SkillId,
    WorkflowId,
)


class TestDomainValueObjectsBoundaryAndFuzz(unittest.TestCase):
    def test_identifiers_type_and_length_fuzz(self) -> None:
        id_classes = [
            SkillId,
            OperationId,
            DocumentId,
            OperandId,
            WorkflowId,
            ColourId,
            SchemaRef,
            CorrelationId,
            CausationId,
            IdempotencyKey,
            EstateRef,
        ]

        # 1. Non-string types rejected
        invalid_types = [123, 45.67, True, False, None, [], {}, object()]
        for cls in id_classes:
            for bad_val in invalid_types:
                with self.assertRaises(TypeError, msg=f"{cls.__name__} should reject {bad_val}"):
                    cls(bad_val)  # type: ignore

        # 2. Empty or whitespace-only strings rejected
        empty_vals = ["", "   ", "\t", "\n\r", "   \t\n  "]
        for cls in id_classes:
            for empty_val in empty_vals:
                with self.assertRaises(ValueError, msg=f"{cls.__name__} should reject '{empty_val}'"):
                    cls(empty_val)

        # 3. Giant string (> 512 chars) rejected
        giant_string = "a" * 1024
        for cls in id_classes:
            with self.assertRaises(ValueError, msg=f"{cls.__name__} should reject giant string of length 1024"):
                cls(giant_string)

        # 4. Valid identifier trimming & exact-type equality
        valid_id = SkillId("  my_skill_01  ")
        self.assertEqual(valid_id.value, "my_skill_01")
        self.assertEqual(str(valid_id), "my_skill_01")
        self.assertEqual(valid_id, SkillId("my_skill_01"))
        self.assertNotEqual(valid_id, OperationId("my_skill_01"))

    def test_byte_span_boundary_and_type_fuzz(self) -> None:
        # 1. Reject floats, bools, strings
        bad_types = [1.5, "10", True, None, []]
        for bad in bad_types:
            with self.assertRaises(TypeError):
                SourceByteSpan(start_byte=bad, end_byte=10, start_line=1, start_col=0, end_line=1, end_col=10)  # type: ignore
            with self.assertRaises(TypeError):
                SourceByteSpan(start_byte=0, end_byte=bad, start_line=1, start_col=0, end_line=1, end_col=10)  # type: ignore
            with self.assertRaises(TypeError):
                SourceByteSpan(start_byte=0, end_byte=10, start_line=bad, start_col=0, end_line=1, end_col=10)  # type: ignore

        # 2. Reject negative start byte or inverted span
        with self.assertRaises(ValueError):
            SourceByteSpan(start_byte=-1, end_byte=10, start_line=1, start_col=0, end_line=1, end_col=10)
        with self.assertRaises(ValueError):
            SourceByteSpan(start_byte=20, end_byte=10, start_line=1, start_col=0, end_line=1, end_col=10)

        # 3. Reject invalid line span (line 0 or inverted line)
        with self.assertRaises(ValueError):
            SourceByteSpan(start_byte=0, end_byte=10, start_line=0, start_col=0, end_line=1, end_col=10)
        with self.assertRaises(ValueError):
            SourceByteSpan(start_byte=0, end_byte=10, start_line=5, start_col=0, end_line=2, end_col=10)

        # 4. Reject inverted columns on same line
        with self.assertRaises(ValueError):
            SourceByteSpan(start_byte=0, end_byte=10, start_line=1, start_col=15, end_line=1, end_col=5)

        # 5. Valid span
        span = SourceByteSpan(start_byte=100, end_byte=250, start_line=5, start_col=2, end_line=12, end_col=40)
        self.assertEqual(span.byte_length, 150)

    def test_content_digest_boundary_and_fuzz(self) -> None:
        # 1. Reject non-string types
        for bad in [123, 4.56, True, None, {}]:
            with self.assertRaises(TypeError):
                ContentDigest(algorithm=bad, hex_digest="a" * 64)  # type: ignore
            with self.assertRaises(TypeError):
                ContentDigest(algorithm="sha256", hex_digest=bad)  # type: ignore

        # 2. Reject empty strings
        with self.assertRaises(ValueError):
            ContentDigest(algorithm="  ", hex_digest="a" * 64)
        with self.assertRaises(ValueError):
            ContentDigest(algorithm="sha256", hex_digest="   ")

        # 3. Reject invalid hex characters or incorrect length for sha256
        with self.assertRaises(ValueError):
            ContentDigest("sha256", "not_a_valid_hex_string")
        with self.assertRaises(ValueError):
            ContentDigest("sha256", "a" * 63)
        with self.assertRaises(ValueError):
            ContentDigest("sha256", "a" * 65)

        # 4. Valid digest
        d = ContentDigest.sha256("A" * 64)
        self.assertEqual(d.algorithm, "sha256")
        self.assertEqual(d.hex_digest, "a" * 64)
        self.assertEqual(str(d), f"sha256:{'a'*64}")

    def test_domain_event_base_interface_and_polymorphism(self) -> None:
        # 1. Base DomainEventV3 type checks
        now = datetime.now(timezone.utc)
        corr = CorrelationId("corr-123")
        cause = CausationId("cause-456")

        # Must reject invalid types on creation
        with self.assertRaises(ValueError):
            EstateCapturedV3(event_id="", occurred_at=now, correlation_id=corr, causation_id=cause)
        with self.assertRaises(TypeError):
            EstateCapturedV3(event_id="e1", occurred_at="not_a_datetime", correlation_id=corr, causation_id=cause)  # type: ignore
        with self.assertRaises(TypeError):
            EstateCapturedV3(event_id="e1", occurred_at=now, correlation_id="raw_str", causation_id=cause)  # type: ignore

        # 2. Factory method create
        evt = CatalogCompiledV3.create(
            event_id="evt_001",
            correlation_id="corr-99",
            causation_id="cause-99",
            catalog_id="cat_alpha",
            epoch=2,
            total_skills=10,
            total_operations=25,
            catalog_digest=ContentDigest.empty_sha256(),
        )
        self.assertEqual(evt.event_name, "CatalogCompiledV3")
        self.assertEqual(evt.catalog_id, "cat_alpha")
        self.assertEqual(evt.epoch, 2)

        # 3. Serialization to dict
        d = evt.to_dict()
        self.assertEqual(d["event_id"], "evt_001")
        self.assertEqual(d["event_type"], "CatalogCompiledV3")
        self.assertEqual(d["correlation_id"], "corr-99")
        self.assertEqual(d["catalog_id"], "cat_alpha")
        self.assertEqual(d["epoch"], 2)
        self.assertEqual(d["schema_version"], 1)

    def test_domain_errors_hierarchy_and_formatting(self) -> None:
        err1 = DomainInvariantError(code="INVALID_EPOCH", message="Epoch must be >= 1", locus="CatalogV3.epoch")
        self.assertEqual(str(err1), "[INVALID_EPOCH @ CatalogV3.epoch] Epoch must be >= 1")
        self.assertTrue(isinstance(err1, OeopDomainError))

        err2 = SchemaMismatchError(code="SCHEMA_MISMATCH", message="Input schema mismatch")
        self.assertEqual(str(err2), "[SCHEMA_MISMATCH] Input schema mismatch")

        err3 = UnresolvedResidualError(code="UNRESOLVED_RESIDUAL", message="Missing residual evidence")
        err4 = AuthorityCeilingExceededError(code="AUTHORITY_EXCEEDED", message="Ceiling violated")
        err5 = InvalidCompositionError(code="INVALID_TREE", message="Cycle in tree")

        for err in (err1, err2, err3, err4, err5):
            self.assertTrue(issubclass(type(err), OeopDomainError))
            self.assertTrue(issubclass(type(err), Exception))

    def test_source_byte_span_negative_ending_column_rejection(self) -> None:
        # Multi-line span with negative end_column must be rejected
        with self.assertRaises(DomainInvariantError) as ctx:
            SourceByteSpan(0, 1, 1, 0, 2, -7)
        self.assertEqual(ctx.exception.code, "INVALID_COL_SPAN")

        # Negative start_column must be rejected
        with self.assertRaises(DomainInvariantError) as ctx:
            SourceByteSpan(0, 1, 1, -1, 2, 5)
        self.assertEqual(ctx.exception.code, "INVALID_COL_SPAN")

        # Valid multi-line span
        span = SourceByteSpan(0, 10, 1, 0, 2, 5)
        self.assertEqual(span.start_col, 0)
        self.assertEqual(span.end_col, 5)

    def test_instruction_operand_invariants_and_mutation_defense(self) -> None:
        span = SourceByteSpan(0, 10, 1, 0, 1, 10)
        dep1 = OperandId("dep1")
        dep2 = OperandId("dep2")
        deps_list = [dep1]
        obs_list = ["obs_one"]

        operand = InstructionOperand(
            operand_id=OperandId("op_1"),
            kind="instruction",
            instruction_body="execute verified task",
            span=span,
            dependencies=deps_list,  # caller-owned list
            emitted_observations=obs_list,  # caller-owned list
        )

        # Mutating caller lists must NOT affect the operand
        deps_list.append(dep2)
        obs_list.append("obs_two")
        self.assertEqual(operand.dependencies, (dep1,))
        self.assertEqual(operand.emitted_observations, ("obs_one",))

        # Hash must succeed and be stable
        h1 = hash(operand)
        h2 = hash(operand)
        self.assertEqual(h1, h2)

        # Non-OperandId element in dependencies must raise TypeError
        with self.assertRaises(TypeError):
            InstructionOperand(
                operand_id=OperandId("op_2"),
                kind="instruction",
                instruction_body="body",
                span=span,
                dependencies=["not_an_operand_id"],  # type: ignore
            )

        # Non-string observation must raise TypeError
        with self.assertRaises(TypeError):
            InstructionOperand(
                operand_id=OperandId("op_3"),
                kind="instruction",
                instruction_body="body",
                span=span,
                emitted_observations=[123],  # type: ignore
            )

        # Empty observation string must raise DomainInvariantError
        with self.assertRaises(DomainInvariantError):
            InstructionOperand(
                operand_id=OperandId("op_4"),
                kind="instruction",
                instruction_body="body",
                span=span,
                emitted_observations=["   "],
            )

    def test_skill_lifecycle_constructor_and_evidence_invariants(self) -> None:
        valid_digest = ContentDigest.sha256("b" * 64)
        exec_digest = ContentDigest.sha256("c" * 64)

        # 1. Raw string facets rejected
        with self.assertRaises(TypeError):
            SkillLifecycleV3(
                "Declared",  # type: ignore
                "Bound",  # type: ignore
                "Bound",  # type: ignore
                "Validated",  # type: ignore
                "Admitted",  # type: ignore
                schema_digest="not-a-digest",  # type: ignore
                executor_digest=False,  # type: ignore
            )

        # 2. Non-digest or boolean digests rejected
        with self.assertRaises(TypeError):
            SkillLifecycleV3(
                declaration=DeclarationFacet.DECLARED,
                schema_binding=SchemaBindingFacet.BOUND,
                executor_binding=ExecutorBindingFacet.BOUND,
                validation=ValidationFacet.VALIDATED,
                admission=AdmissionFacet.ADMITTED,
                schema_digest="not-a-digest",  # type: ignore
                executor_digest=exec_digest,
            )

        with self.assertRaises(TypeError):
            SkillLifecycleV3(
                declaration=DeclarationFacet.DECLARED,
                schema_binding=SchemaBindingFacet.BOUND,
                executor_binding=ExecutorBindingFacet.BOUND,
                validation=ValidationFacet.VALIDATED,
                admission=AdmissionFacet.ADMITTED,
                schema_digest=valid_digest,
                executor_digest=False,  # type: ignore
            )

        # 3. Invalid facet combinations rejected
        with self.assertRaises(DomainInvariantError):
            SkillLifecycleV3(
                declaration=DeclarationFacet.DECLARED,
                schema_binding=SchemaBindingFacet.BOUND,
                executor_binding=ExecutorBindingFacet.BOUND,
                validation=ValidationFacet.FAILED,
                admission=AdmissionFacet.ADMITTED,
            )

        with self.assertRaises(DomainInvariantError):
            SkillLifecycleV3(
                declaration=DeclarationFacet.ABSTRACT,
                schema_binding=SchemaBindingFacet.BOUND,
                executor_binding=ExecutorBindingFacet.BOUND,
                validation=ValidationFacet.VALIDATED,
                admission=AdmissionFacet.ADMITTED,
            )

        # 4. Valid executable lifecycle and alias check
        lifecycle = SkillLifecycleV3(
            declaration=DeclarationFacet.DECLARED,
            schema_binding=SchemaBindingFacet.BOUND,
            executor_binding=ExecutorBindingFacet.BOUND,
            validation=ValidationFacet.VALIDATED,
            admission=AdmissionFacet.ADMITTED,
            schema_digest=valid_digest,
            executor_digest=exec_digest,
        )
        self.assertTrue(lifecycle.is_executable)
        self.assertIs(SkillLifecycleState, SkillLifecycleV3)

    def test_artifact_operand_ref_invariants(self) -> None:
        digest = ContentDigest.sha256("d" * 64)
        colour = ColourId("Code")
        schema = SchemaRef("s:code")

        # Rejection of invalid types
        with self.assertRaises(TypeError):
            ArtifactOperandRef(None, [], "", False, {})  # type: ignore

        # Valid construction
        ref = ArtifactOperandRef(
            provenance_digest=digest,
            colour_id=colour,
            schema_ref=schema,
            schema_digest=digest,
            validator_digest=digest,
        )
        self.assertEqual(ref.colour_id, colour)
        self.assertEqual(ref.schema_ref, schema)

    def test_residual_package_span_invariants(self) -> None:
        span = SourceByteSpan(0, 5, 1, 0, 1, 5)

        # Rejection of invalid types
        with self.assertRaises(TypeError):
            ResidualPackageSpan([], None, {}, False)  # type: ignore

        # Rejection of empty residuals
        with self.assertRaises(DomainInvariantError):
            ResidualPackageSpan("   ", span, "out_res")

        with self.assertRaises(DomainInvariantError):
            ResidualPackageSpan("in_res", span, "")

        # Valid construction
        res = ResidualPackageSpan(
            input_residual="in_residual",
            evidence_span=span,
            output_residual="out_residual",
            evidence_digest=ContentDigest.sha256("e" * 64),
        )
        self.assertEqual(res.input_residual, "in_residual")
        self.assertEqual(res.output_residual, "out_residual")

    def test_authority_rank_immutability_and_comparisons(self) -> None:
        # In-place mutation must be rejected
        with self.assertRaises(TypeError):
            AUTHORITY_RANK[AuthorityEffect.STATE_TRANSITION] = 0  # type: ignore

        # Comparison function tests
        self.assertLess(compare_authority(AuthorityEffect.NONE, AuthorityEffect.EVIDENCE_ONLY), 0)
        self.assertEqual(compare_authority(AuthorityEffect.FACT_ONLY, AuthorityEffect.FACT_ONLY), 0)
        self.assertGreater(compare_authority(AuthorityEffect.STATE_TRANSITION, AuthorityEffect.NONE), 0)
        self.assertEqual(authority_rank(AuthorityEffect.STATE_TRANSITION), 3)

    def test_skill_budget_policy_invariants(self) -> None:
        # Reject negative measurements
        with self.assertRaises(ValueError):
            SkillBudgetPolicy().is_within_budget(-100, -200)

        with self.assertRaises(ValueError):
            SkillBudgetPolicy().is_within_budget(10, -5)

        # Reject booleans as measurements
        with self.assertRaises(TypeError):
            SkillBudgetPolicy().is_within_budget(True, 100)  # type: ignore

        with self.assertRaises(TypeError):
            SkillBudgetPolicy().is_within_budget(100, False)  # type: ignore

        # Reject negative limits
        with self.assertRaises(ValueError):
            SkillBudgetPolicy(max_lines=-1)

        # Reject boolean limits
        with self.assertRaises(TypeError):
            SkillBudgetPolicy(max_lines=True)  # type: ignore

        # Zero limits allowed
        zero_policy = SkillBudgetPolicy(max_lines=0, max_bytes=0)
        self.assertTrue(zero_policy.is_within_budget(0, 0))
        self.assertFalse(zero_policy.is_within_budget(1, 0))
        self.assertFalse(zero_policy.is_within_budget(0, 1))

        # Default canonical policy
        self.assertTrue(CANONICAL_SKILL_BUDGET_POLICY.is_within_budget(300, 20480))
        self.assertFalse(CANONICAL_SKILL_BUDGET_POLICY.is_within_budget(301, 1000))

    def test_port_spec_and_plan_search_request_invariants(self) -> None:
        digest = ContentDigest.sha256("f" * 64)
        colour = ColourId("Code")
        schema = SchemaRef("s:code")

        # PortSpecV3 rejects mutable list as name
        with self.assertRaises(TypeError):
            PortSpecV3(["bad", "name"], colour, schema, digest, "val", digest)  # type: ignore

        # PortSpecV3 rejects whitespace-only name
        with self.assertRaises(DomainInvariantError):
            PortSpecV3("   ", colour, schema, digest, "val", digest)

        # Valid PortSpecV3
        port = PortSpecV3("code_port", colour, schema, digest, "val", digest)
        self.assertEqual(port.name, "code_port")

        # PlanSearchRequestV1 rejects whitespace-only operation IDs
        res = PlanSearchRequestV1.create(
            inputs=(port,),
            output=port,
            allowed_operation_ids=frozenset({"   "}),
        )
        self.assertTrue(res.is_err)
        self.assertEqual(res.unwrap_err().code, "PLAN_CEILING_INVALID")


if __name__ == "__main__":
    unittest.main()

