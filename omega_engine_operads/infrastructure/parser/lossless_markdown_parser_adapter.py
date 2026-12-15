from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from typing import Any, List
import yaml
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ...application.ports.skill_document_parser_port import SkillDocumentParserPort
from ...domain.entities.composition_v3 import CompositionV3
from ...domain.entities.operation_v3 import OperationV3, PortSpecV3
from ...domain.entities.skill_document_v3 import DocumentLeafNode, SkillDocumentV3
from ...domain.errors.domain_errors import DomainInvariantError, OeopDomainError
from ...domain.value_objects.authority import AuthorityEffect
from ...domain.value_objects.byte_span import SourceByteSpan
from ...domain.value_objects.content_digest import ContentDigest
from ...domain.value_objects.identifier import (
    ColourId,
    DocumentId,
    OperandId,
    OperationId,
    SchemaRef,
    SkillId,
)
from ...domain.value_objects.lifecycle_facets import (
    AdmissionFacet,
    DeclarationFacet,
    ExecutorBindingFacet,
    SchemaBindingFacet,
    SkillLifecycleV3,
    ValidationFacet,
)
from ...domain.value_objects.operands import InstructionOperand
from ..capability_catalog_compiler import CatalogCompileRefusal, _frontmatter
from .markdown_parser_adapter_support import (
    _ATTR_NAME,
    _ATTR_VALUE,
    _BLOCK_TAGS,
    _DECLARATION_INFOS,
    _FENCE_OPENER,
    _HTML_BLOCK_TAG,
    _HTML_COMPLETE_TAG,
    _HTML_RAW_END,
    _HTML_RAW_START,
    _LINE_PATTERN,
    _LIST_MARKER,
    _deindent,
    _fence_opener,
    _fenced_blocks,
    _html_rule,
    _indent,
    _interrupts_paragraph,
    _list_prefix,
    _quote_prefix,
    _string_list,
    _thematic,
)


class LosslessMarkdownParserAdapter(SkillDocumentParserPort):
    def parse_document(
        self, skill_id: SkillId, relative_path: str, content: bytes
    ) -> Result[SkillDocumentV3, OeopDomainError]:
        from ._unique_declaration_loader import _UniqueDeclarationLoader

        def _load_declaration(body: str | bytes) -> Any:
            loader = _UniqueDeclarationLoader(body)
            try:
                return loader.get_single_data()
            finally:
                loader.dispose()

        try:
            text = content.decode("utf-8")
        except UnicodeDecodeError as e:
            return Err(
                DomainInvariantError(code="ENCODING_ERROR", message=f"UTF-8 decode failed: {e}")
            )
        raw_digest = ContentDigest.sha256(hashlib.sha256(content).hexdigest())
        byte_line_offsets: List[int] = [0]
        for ending in re.finditer(b"\\r\\n|\\r|\\n", content):
            byte_line_offsets.append(ending.end())

        def get_span(start_b: int, end_b: int) -> SourceByteSpan:
            start_line = 1
            for l_idx, offset in enumerate(byte_line_offsets):
                if offset <= start_b:
                    start_line = l_idx + 1
                else:
                    break
            start_col = start_b - byte_line_offsets[start_line - 1]
            end_line = 1
            for l_idx, offset in enumerate(byte_line_offsets):
                if offset <= end_b:
                    end_line = l_idx + 1
                else:
                    break
            end_col = (
                end_b - byte_line_offsets[end_line - 1] if end_line <= len(byte_line_offsets) else 0
            )
            return SourceByteSpan(
                start_byte=start_b,
                end_byte=end_b,
                start_line=start_line,
                start_col=start_col,
                end_line=end_line,
                end_col=end_col,
            )

        leaf_nodes: List[DocumentLeafNode] = []
        operands: List[InstructionOperand] = []
        operations: List[OperationV3] = []
        compositions: List[CompositionV3] = []
        semantic_blocks: List[tuple[str, str]] = []
        scan_start = 0
        try:
            _frontmatter(content, relative_path)
        except CatalogCompileRefusal:
            pass
        else:
            header_lines = _LINE_PATTERN.finditer(text)
            next(header_lines)
            for physical in header_lines:
                if physical.group().rstrip("\r\n") == "---":
                    scan_start = physical.end()
                    break
        last_pos_char = 0
        for m_start_char, m_end_char, info, body, closed in _fenced_blocks(text, scan_start):
            m_start_byte = len(text[:m_start_char].encode("utf-8"))
            m_end_byte = len(text[:m_end_char].encode("utf-8"))
            last_pos_byte = len(text[:last_pos_char].encode("utf-8"))
            if m_start_char > last_pos_char:
                prose_text = text[last_pos_char:m_start_char]
                leaf_nodes.append(
                    DocumentLeafNode(
                        kind="prose", span=get_span(last_pos_byte, m_start_byte), content=prose_text
                    )
                )
            fence_span = get_span(m_start_byte, m_end_byte)
            if not closed and info in _DECLARATION_INFOS:
                return Err(
                    DomainInvariantError(
                        code="UNCLOSED_OEWAS_FENCE",
                        message=f"Declared {info} block requires a matching closing fence",
                        locus=f"{relative_path}:{fence_span.start_line}",
                    )
                )
            leaf_nodes.append(
                DocumentLeafNode(kind="code_fence", span=fence_span, content=body, info_string=info)
            )
            try:
                if info == "oewas.operand.v3":
                    raw_data = _load_declaration(body)
                    if not isinstance(raw_data, dict):
                        return Err(
                            DomainInvariantError(
                                code="MALFORMED_OPERAND_BLOCK",
                                message=f"OEWAS operand block must be a YAML dictionary, got {type(raw_data).__name__}",
                                locus=f"{relative_path}:{fence_span.start_line}",
                            )
                        )
                    data = raw_data
                    semantic_blocks.append(
                        (info, yaml.safe_dump(data, sort_keys=True, allow_unicode=True))
                    )
                    op_id = data.get("operand_id", f"op_{len(operands) + 1}")
                    kind = data.get("kind", "instruction")
                    inst_body = data.get("body", "")
                    deps_raw = _string_list(data, "dependencies")
                    deps = tuple((OperandId(d) for d in deps_raw))
                    obs = tuple(_string_list(data, "emitted_observations"))
                    operands.append(
                        InstructionOperand(
                            operand_id=OperandId(op_id),
                            kind=str(kind),
                            instruction_body=str(inst_body),
                            span=fence_span,
                            dependencies=deps,
                            emitted_observations=obs,
                        )
                    )
                elif info == "oewas.operation.v3":
                    raw_data = _load_declaration(body)
                    if not isinstance(raw_data, dict):
                        return Err(
                            DomainInvariantError(
                                code="MALFORMED_OPERATION_BLOCK",
                                message=f"OEWAS operation block must be a YAML dictionary, got {type(raw_data).__name__}",
                                locus=f"{relative_path}:{fence_span.start_line}",
                            )
                        )
                    data = raw_data
                    semantic_blocks.append(
                        (info, yaml.safe_dump(data, sort_keys=True, allow_unicode=True))
                    )
                    op_id = data.get("operation_id", f"{skill_id}:op")
                    inputs_data = data.get("inputs", [])
                    if not isinstance(inputs_data, list):
                        return Err(
                            DomainInvariantError(
                                code="MALFORMED_OPERATION_INPUTS",
                                message=f"Operation inputs must be a YAML list, got {type(inputs_data).__name__}",
                                locus=f"{relative_path}:{fence_span.start_line}",
                            )
                        )
                    for index, port_data in enumerate(inputs_data):
                        if not isinstance(port_data, dict):
                            return Err(
                                DomainInvariantError(
                                    code="MALFORMED_OPERATION_INPUTS",
                                    message=f"Operation inputs[{index}] must be a YAML dictionary, got {type(port_data).__name__}",
                                    locus=f"{relative_path}:{fence_span.start_line}:inputs[{index}]",
                                )
                            )
                    output_data = data.get("output", {})
                    if not isinstance(output_data, dict):
                        return Err(
                            DomainInvariantError(
                                code="MALFORMED_OPERATION_OUTPUT",
                                message="Operation output must be a YAML dictionary",
                                locus=f"{relative_path}:{fence_span.start_line}:output",
                            )
                        )
                    inputs = tuple(
                        (
                            PortSpecV3(
                                name=str(p.get("name", "in")),
                                colour_id=ColourId(str(p.get("colour_id", "Data"))),
                                schema_ref=SchemaRef(str(p.get("schema_ref", "schema:any:v1"))),
                                schema_digest=ContentDigest.sha256(
                                    str(p.get("schema_digest", "0" * 64))
                                ),
                                validator_ref=str(p.get("validator_ref", "")),
                                validator_digest=ContentDigest.sha256(
                                    str(p.get("validator_digest", "0" * 64))
                                ),
                            )
                            for p in inputs_data
                        )
                    )
                    output = PortSpecV3(
                        name=str(output_data.get("name", "out")),
                        colour_id=ColourId(str(output_data.get("colour_id", "Data"))),
                        schema_ref=SchemaRef(str(output_data.get("schema_ref", "schema:any:v1"))),
                        schema_digest=ContentDigest.sha256(
                            str(output_data.get("schema_digest", "0" * 64))
                        ),
                        validator_ref=str(output_data.get("validator_ref", "")),
                        validator_digest=ContentDigest.sha256(
                            str(output_data.get("validator_digest", "0" * 64))
                        ),
                    )
                    op_refs = tuple((OperandId(r) for r in _string_list(data, "operand_refs")))
                    lifecycle = SkillLifecycleV3(
                        declaration=DeclarationFacet(data.get("declaration", "Declared")),
                        schema_binding=SchemaBindingFacet(data.get("schema_binding", "Unbound")),
                        executor_binding=ExecutorBindingFacet(
                            data.get("executor_binding", "Unbound")
                        ),
                        validation=ValidationFacet(data.get("validation", "Unchecked")),
                        admission=AdmissionFacet.RETIRED
                        if data.get("admission") == "Retired"
                        else AdmissionFacet.UNADMITTED,
                        schema_digest=ContentDigest.sha256(str(data["schema_digest"]))
                        if "schema_digest" in data
                        else None,
                        executor_digest=ContentDigest.sha256(str(data["executor_digest"]))
                        if "executor_digest" in data
                        else None,
                    )
                    effects_raw = _string_list(data, "effects")
                    tools_raw = _string_list(data, "tool_refs")
                    operations.append(
                        OperationV3(
                            operation_id=OperationId(str(op_id)),
                            inputs=inputs,
                            output=output,
                            operand_refs=op_refs,
                            lifecycle=lifecycle,
                            residual_status=str(data.get("residual_status", "unknown")),
                            effects=tuple(effects_raw),
                            tool_refs=tuple(tools_raw),
                            authority_effect=AuthorityEffect(data.get("authority_effect", "None")),
                            authority_ceiling=AuthorityEffect(
                                data.get("authority_ceiling", "None")
                            ),
                            invocation_grade=str(data.get("invocation_grade", "entry")),
                            description=str(data.get("description", "")),
                            replacement_operation_id=OperationId(data["replacement_operation_id"])
                            if "replacement_operation_id" in data
                            else None,
                        )
                    )
                elif info == "oewas.composition.v3":
                    raw_data = _load_declaration(body)
                    if not isinstance(raw_data, dict):
                        return Err(
                            DomainInvariantError(
                                code="MALFORMED_COMPOSITION_BLOCK",
                                message=f"OEWAS composition block must be a YAML dictionary, got {type(raw_data).__name__}",
                                locus=f"{relative_path}:{fence_span.start_line}",
                            )
                        )
                    data = raw_data
                    semantic_blocks.append(
                        (info, yaml.safe_dump(data, sort_keys=True, allow_unicode=True))
                    )
                    comp_id = str(data.get("composition_id", f"comp_{len(compositions) + 1}"))
                    t_kind = str(data.get("term_kind", "primitive"))
                    root_op = OperationId(str(data.get("root_operation_id", f"{skill_id}:root")))
                    child_ops = tuple(
                        (OperationId(c) for c in _string_list(data, "child_operation_ids"))
                    )
                    slots_raw = data.get("slot_bindings", [])
                    if not isinstance(slots_raw, list):
                        return Err(
                            DomainInvariantError(
                                code="MALFORMED_SLOT_BINDINGS",
                                message="slot_bindings must be a list",
                                locus=f"{relative_path}:{fence_span.start_line}",
                            )
                        )
                    if any(
                        (
                            not isinstance(s, (list, tuple)) or len(s) != 2 or type(s[0]) is not int
                            for s in slots_raw
                        )
                    ):
                        return Err(
                            DomainInvariantError(
                                code="MALFORMED_SLOT_BINDINGS",
                                message="each slot binding must be [integer slot, operation id]",
                                locus=f"{relative_path}:{fence_span.start_line}",
                            )
                        )
                    slot_bindings = tuple(((s[0], OperationId(str(s[1]))) for s in slots_raw))
                    compositions.append(
                        CompositionV3(
                            composition_id=comp_id,
                            term_kind=t_kind,
                            root_operation_id=root_op,
                            child_operation_ids=child_ops,
                            slot_bindings=slot_bindings,
                            expected_boundary=str(data.get("expected_boundary", "")),
                        )
                    )
            except (yaml.YAMLError, ValueError, TypeError) as parse_exc:
                return Err(
                    DomainInvariantError(
                        code="MALFORMED_OEWAS_DECLARATION",
                        message=f"Failed to parse {info} block: {parse_exc}",
                        locus=f"{relative_path}:{fence_span.start_line}",
                    )
                )
            last_pos_char = m_end_char
        if last_pos_char < len(text):
            last_pos_byte = len(text[:last_pos_char].encode("utf-8"))
            prose_text = text[last_pos_char:]
            leaf_nodes.append(
                DocumentLeafNode(
                    kind="prose", span=get_span(last_pos_byte, len(content)), content=prose_text
                )
            )
        sem_hasher = hashlib.sha256()
        for kind, normalized_data in semantic_blocks:
            sem_hasher.update(kind.encode("utf-8"))
            sem_hasher.update(b"\x00")
            sem_hasher.update(normalized_data.encode("utf-8"))
            sem_hasher.update(b"\x00")
        semantic_digest = ContentDigest.sha256(sem_hasher.hexdigest())
        doc_id = DocumentId(f"doc_{str(skill_id)}")
        proven_root = operations[0].operation_id if operations else None
        return Ok(
            SkillDocumentV3(
                document_id=doc_id,
                skill_id=skill_id,
                source_relative_path=relative_path,
                raw_digest=raw_digest,
                semantic_digest=semantic_digest,
                leaf_nodes=tuple(leaf_nodes),
                operands=tuple(operands),
                operations=tuple(operations),
                compositions=tuple(compositions),
                proven_root_operation_id=proven_root,
            )
        )
