"""Comprehensive verification of aggregate root, entity identity, event payload, and ROP contracts.
====================================================================================================

AuthorityEffect: None.
"""

from __future__ import annotations

import unittest
from datetime import datetime, timezone

from omega_engine.moscow.operads.domain.entities.catalog_v3 import EstateCatalogV3
from omega_engine.moscow.operads.domain.entities.composition_v3 import CompositionV3
from omega_engine.moscow.operads.domain.entities.operation_v3 import OperationV3
from omega_engine.moscow.operads.domain.entities.skill_document_v3 import (
    SkillDocumentV3,
)
from omega_engine.moscow.operads.domain.errors import (
    CallableBool,
    DomainInvariantError,
    Err,
    Ok,
)
from omega_engine.moscow.operads.domain.events import (
    CatalogCompiledV3,
    CompositionBoundV3,
)
from omega_engine.moscow.operads.domain.value_objects import (
    AdmissionFacet,
    CausationId,
    ColourId,
    ContentDigest,
    CorrelationId,
    DeclarationFacet,
    DocumentId,
    EstateRef,
    ExecutorBindingFacet,
    OperationId,
    PortSpecV3,
    SchemaBindingFacet,
    SchemaRef,
    SkillId,
    SkillLifecycleV3,
    ValidationFacet,
)


class TestAggregateInvariantsAndIdentityRepairs(unittest.TestCase):
    def setUp(self) -> None:
        self.digest = ContentDigest.sha256("a" * 64)
        self.digest2 = ContentDigest.sha256("b" * 64)
        self.port_in = PortSpecV3("code_in", ColourId("Code"), SchemaRef("schema:v1"), self.digest, "val", self.digest)
        self.port_out = PortSpecV3("code_out", ColourId("Code"), SchemaRef("schema:v1"), self.digest, "val", self.digest)
        self.lifecycle = SkillLifecycleV3(
            declaration=DeclarationFacet.DECLARED,
            schema_binding=SchemaBindingFacet.BOUND,
            executor_binding=ExecutorBindingFacet.BOUND,
            validation=ValidationFacet.VALIDATED,
            admission=AdmissionFacet.ADMITTED,
            schema_digest=self.digest,
            executor_digest=self.digest,
        )

    # -------------------------------------------------------------------------
    # 1. CallableBool and Result Contract
    # -------------------------------------------------------------------------
    def test_callable_bool_equality_and_hash_contract(self) -> None:
        cb_true = CallableBool(True)
        cb_false = CallableBool(False)

        # Python equality contract: CallableBool(True) must NOT equal 2
        self.assertFalse(cb_true == 2)
        self.assertTrue(cb_true != 2)

        # CallableBool(True) equals True and 1
        self.assertTrue(cb_true == True)  # noqa: E712
        self.assertTrue(cb_true == 1)
        self.assertEqual(hash(cb_true), hash(True))
        self.assertEqual(hash(cb_true), hash(1))

        # CallableBool(False) equals False and 0
        self.assertTrue(cb_false == False)  # noqa: E712
        self.assertTrue(cb_false == 0)
        self.assertFalse(cb_false == 1)
        self.assertEqual(hash(cb_false), hash(False))
        self.assertEqual(hash(cb_false), hash(0))

        # Callable usage (backward compatibility)
        self.assertTrue(cb_true())
        self.assertFalse(cb_false())

        # Boolean truthiness
        self.assertTrue(bool(cb_true))
        self.assertFalse(bool(cb_false))

    def test_result_boolean_properties(self) -> None:
        ok_res = Ok(42)
        err_res = Err("something went wrong")

        self.assertTrue(ok_res.is_ok)
        self.assertIs(type(ok_res.is_ok), bool)
        self.assertFalse(ok_res.is_err)
        self.assertIs(type(ok_res.is_err), bool)
        self.assertFalse(ok_res.is_ok == 2)

        self.assertFalse(err_res.is_ok)
        self.assertTrue(err_res.is_err)
        self.assertIs(type(err_res.is_err), bool)

    # -------------------------------------------------------------------------
    # 2. PortSpecV3 Dedicated Value Object
    # -------------------------------------------------------------------------
    def test_port_spec_validation(self) -> None:
        port = PortSpecV3("in_port", ColourId("Code"), SchemaRef("s"), self.digest, "val", self.digest)
        self.assertEqual(port.name, "in_port")

        with self.assertRaises(TypeError):
            PortSpecV3(123, ColourId("Code"), SchemaRef("s"), self.digest, "val", self.digest)  # type: ignore

        with self.assertRaises(DomainInvariantError):
            PortSpecV3("   ", ColourId("Code"), SchemaRef("s"), self.digest, "val", self.digest)

    # -------------------------------------------------------------------------
    # 3. OperationV3 Invariants, Immutability, and Mathematical Projection
    # -------------------------------------------------------------------------
    def test_operation_v3_collection_immutability(self) -> None:
        caller_inputs = [self.port_in]
        caller_effects = ["audit"]
        caller_tools = ["pytest"]
        op = OperationV3(
            operation_id=OperationId("op1"),
            inputs=caller_inputs,  # type: ignore
            output=self.port_out,
            operand_refs=(),
            lifecycle=self.lifecycle,
            residual_status="ok",
            effects=caller_effects,  # type: ignore
            tool_refs=caller_tools,  # type: ignore
            description="desc",
        )
        # Mutating caller lists must NOT affect the operation
        caller_inputs.clear()
        caller_effects.append("mutate")
        caller_tools.append("tamper")

        self.assertEqual(len(op.inputs), 1)
        self.assertEqual(op.effects, ("audit",))
        self.assertEqual(op.tool_refs, ("pytest",))

    def test_operation_v3_equality_includes_description(self) -> None:
        op1 = OperationV3(
            operation_id=OperationId("op1"),
            inputs=(self.port_in,),
            output=self.port_out,
            operand_refs=(),
            lifecycle=self.lifecycle,
            residual_status="ok",
            description="first description",
        )
        op2 = OperationV3(
            operation_id=OperationId("op1"),
            inputs=(self.port_in,),
            output=self.port_out,
            operand_refs=(),
            lifecycle=self.lifecycle,
            residual_status="ok",
            description="second description",
        )
        # Equality and hash must distinguish different descriptions
        self.assertNotEqual(op1, op2)
        self.assertNotEqual(hash(op1), hash(op2))

    def test_operation_v3_to_operation_signature_unit_projection(self) -> None:
        # Identity operation
        id_port = PortSpecV3("code", ColourId("Code"), SchemaRef("s"), self.digest, "val", self.digest)
        unit_op = OperationV3(
            operation_id=OperationId.unit_for("Code"),
            inputs=(id_port,),
            output=id_port,
            operand_refs=(),
            lifecycle=self.lifecycle,
            residual_status="identity",
            description="unit identity operation",
        )
        sig = unit_op.to_operation_signature()
        self.assertTrue(sig.is_unit)

    # -------------------------------------------------------------------------
    # 4. CompositionV3 Constructor Validation
    # -------------------------------------------------------------------------
    def test_composition_v3_validation_and_immutability(self) -> None:
        caller_children = [OperationId("child1")]
        caller_slots = [(0, OperationId("child1"))]
        comp = CompositionV3(
            composition_id="comp1",
            term_kind="primitive",
            root_operation_id=OperationId("root"),
            child_operation_ids=caller_children,  # type: ignore
            slot_bindings=caller_slots,  # type: ignore
        )
        caller_children.clear()
        caller_slots.clear()
        self.assertEqual(len(comp.child_operation_ids), 1)
        self.assertEqual(len(comp.slot_bindings), 1)

        # Reject invalid term kinds
        with self.assertRaises(DomainInvariantError):
            CompositionV3(
                composition_id="comp2",
                term_kind="unadmitted_kind",
                root_operation_id=OperationId("root"),
            )

        # Reject negative slot indices
        with self.assertRaises(DomainInvariantError):
            CompositionV3(
                composition_id="comp3",
                term_kind="primitive",
                root_operation_id=OperationId("root"),
                slot_bindings=[(-1, OperationId("child1"))],  # type: ignore
            )

    # -------------------------------------------------------------------------
    # 5. SkillDocumentV3 Entity Identity and Revision Key
    # -------------------------------------------------------------------------
    def test_skill_document_v3_unhashable_and_identity_equality(self) -> None:
        doc1 = SkillDocumentV3(
            document_id=DocumentId("doc_1"),
            skill_id=SkillId("skill_1"),
            source_relative_path="skills/s1/SKILL.md",
            raw_digest=self.digest,
            semantic_digest=self.digest,
        )
        doc2 = SkillDocumentV3(
            document_id=DocumentId("doc_1"),
            skill_id=SkillId("skill_1"),
            source_relative_path="skills/s1/SKILL.md",
            raw_digest=self.digest2,  # Different revision
            semantic_digest=self.digest2,
        )
        # Mutable entity is explicitly unhashable
        with self.assertRaises(TypeError):
            hash(doc1)
        with self.assertRaises(TypeError):
            {doc1}  # insertion into set must fail

        # Entity equality is persistent identity (same document_id)
        self.assertEqual(doc1, doc2)

        # Revision equality is checked separately via DocumentRevisionKey
        rev1 = doc1.revision_key
        rev2 = doc2.revision_key
        self.assertNotEqual(rev1, rev2)
        # Revision keys ARE hashable
        self.assertIn(rev1, {rev1})
        self.assertNotIn(rev2, {rev1})

    # -------------------------------------------------------------------------
    # 6. EstateCatalogV3 Immutable Compiled Snapshot
    # -------------------------------------------------------------------------
    def test_estate_catalog_v3_snapshot_immutability(self) -> None:
        op = OperationV3(
            operation_id=OperationId("run"),
            inputs=(self.port_in,),
            output=self.port_out,
            operand_refs=(),
            lifecycle=self.lifecycle,
            residual_status="ok",
            description="run op",
        )
        doc = SkillDocumentV3(
            document_id=DocumentId("doc_run"),
            skill_id=SkillId("skill_run"),
            source_relative_path="skills/run/SKILL.md",
            raw_digest=self.digest,
            semantic_digest=self.digest,
            operations=(op,),
        )
        ops_dict = {OperationId("run"): op}
        skills_dict = {SkillId("skill_run"): doc}
        aliases_dict = {"run_alias": OperationId("run")}

        catalog = EstateCatalogV3(
            catalog_id="cat_1",
            estate_ref=EstateRef("canonical"),
            epoch=1,
            compiled_at=datetime.now(timezone.utc),
            skills=skills_dict,
            operations=ops_dict,
            capability_slices={},
            aliases=aliases_dict,
            catalog_digest=self.digest,
        )

        # Caller clears original dictionary:
        ops_dict.clear()
        skills_dict.clear()
        aliases_dict.clear()

        # Catalog invariants must remain preserved!
        self.assertEqual(catalog.resolve_operation_id("run_alias"), OperationId("run"))
        self.assertIsNotNone(catalog.get_operation(OperationId("run")))
        self.assertEqual(catalog.get_operation(OperationId("run")), op)
        self.assertEqual(len(catalog.operations), 1)

    def test_estate_catalog_v3_rejects_mismatched_keys_and_inconsistent_docs(self) -> None:
        op = OperationV3(
            operation_id=OperationId("run"),
            inputs=(self.port_in,),
            output=self.port_out,
            operand_refs=(),
            lifecycle=self.lifecycle,
            residual_status="ok",
            description="run op",
        )
        # Mismatched operation dictionary key
        with self.assertRaises(DomainInvariantError) as ctx:
            EstateCatalogV3(
                catalog_id="cat_bad_key",
                estate_ref=EstateRef("canonical"),
                epoch=1,
                compiled_at=datetime.now(timezone.utc),
                skills={},
                operations={OperationId("other"): op},  # key != op.operation_id
                capability_slices={},
                aliases={},
                catalog_digest=self.digest,
            )
        self.assertEqual(ctx.exception.code, "MISMATCHED_OPERATION_KEY")

        # Document contains operation missing from catalog operations
        doc_with_unregistered_op = SkillDocumentV3(
            document_id=DocumentId("doc_run"),
            skill_id=SkillId("skill_run"),
            source_relative_path="skills/run/SKILL.md",
            raw_digest=self.digest,
            semantic_digest=self.digest,
            operations=(op,),
        )
        with self.assertRaises(DomainInvariantError) as ctx2:
            EstateCatalogV3(
                catalog_id="cat_missing_doc_op",
                estate_ref=EstateRef("canonical"),
                epoch=1,
                compiled_at=datetime.now(timezone.utc),
                skills={SkillId("skill_run"): doc_with_unregistered_op},
                operations={},  # op is missing from catalog operations
                capability_slices={},
                aliases={},
                catalog_digest=self.digest,
            )
        self.assertEqual(ctx2.exception.code, "MISSING_DOCUMENT_OPERATION")

    # -------------------------------------------------------------------------
    # 7. Concrete Domain Events Payload and Envelope Invariants
    # -------------------------------------------------------------------------
    def test_domain_event_envelope_validation(self) -> None:
        now = datetime.now(timezone.utc)
        corr = CorrelationId("corr")
        cause = CausationId("cause")

        # Rejects schema_version=False (boolean cannot masquerade as int)
        with self.assertRaises(DomainInvariantError) as ctx:
            CatalogCompiledV3(
                event_id="e1",
                occurred_at=now,
                correlation_id=corr,
                causation_id=cause,
                schema_version=False,  # type: ignore
                catalog_id="cat1",
            )
        self.assertEqual(ctx.exception.code, "INVALID_SCHEMA_VERSION")

        # Rejects naive datetime without timezone
        naive_dt = datetime.now()
        with self.assertRaises(DomainInvariantError) as ctx2:
            CatalogCompiledV3(
                event_id="e2",
                occurred_at=naive_dt,
                correlation_id=corr,
                causation_id=cause,
                catalog_id="cat1",
            )
        self.assertEqual(ctx2.exception.code, "TIMEZONE_REQUIRED")

    def test_catalog_compiled_v3_payload_validation(self) -> None:
        now = datetime.now(timezone.utc)
        corr = CorrelationId("corr")
        cause = CausationId("cause")

        # Rejects empty catalog_id
        with self.assertRaises(DomainInvariantError) as ctx:
            CatalogCompiledV3(
                event_id="e3",
                occurred_at=now,
                correlation_id=corr,
                causation_id=cause,
                catalog_id="",
            )
        self.assertEqual(ctx.exception.code, "INVALID_CATALOG_ID")

        # Rejects negative epoch
        with self.assertRaises(DomainInvariantError) as ctx:
            CatalogCompiledV3(
                event_id="e4",
                occurred_at=now,
                correlation_id=corr,
                causation_id=cause,
                catalog_id="cat1",
                epoch=-1,
            )
        self.assertEqual(ctx.exception.code, "INVALID_CATALOG_EPOCH")

        # Rejects negative operations count
        with self.assertRaises(DomainInvariantError) as ctx:
            CatalogCompiledV3(
                event_id="e5",
                occurred_at=now,
                correlation_id=corr,
                causation_id=cause,
                catalog_id="cat1",
                total_operations=-8,
            )
        self.assertEqual(ctx.exception.code, "INVALID_OPERATION_COUNT")

    def test_composition_bound_v3_collection_immutability(self) -> None:
        caller_ops = [OperationId("op1"), OperationId("op2")]
        evt = CompositionBoundV3.create(
            event_id="evt_cb",
            correlation_id="corr",
            causation_id="cause",
            composition_id="comp_1",
            term_kind="primitive",
            source_operation_ids=caller_ops,
        )
        caller_ops.clear()
        # Event's serialized representation and internal collection must be unaffected
        self.assertEqual(len(evt.source_operation_ids), 2)
        d = evt.to_dict()
        self.assertEqual(d["source_operation_ids"], ["op1", "op2"])


if __name__ == "__main__":
    unittest.main()
