'StructureBench relational contract evaluation over a Woland bout bundle.\n\n`EPIC-OE-OEWAS-007` asks for a `StructureBenchEvaluator` "checking syntactic and\nstructural AST invariants against formal contracts", under the invariant:\n\n    Strict Structural Evidence: Claims must map to concrete StructureBench AST\n    nodes; natural language consensus alone is inadmissible.\n\nThe contracts themselves are specified in\n`omega_engine_woland/_design_docs/05_spec_structurebench_artifact_contracts_and_lossless_rendering.md`,\nwhich defines three tiers over the four canonical files a bout emits\n(`receipt.json`, `novella.md`, `ddc.jsonl`, `summary.json`). Run folders written\nbefore the tape copy was retired hold the tape as `dda_actions.jsonl`; the\nevaluator reads that name when it is present, so old bundles keep their verdicts:\n\n* **C1 unary** -- each file valid on its own: strict schema, deterministically\n  sorted JSON keys, UTF-8 with no byte-order mark.\n* **C2 binary** -- cross-file agreement: a receipt/summary bijection on\n  `task_key`, `receipt_id` and `selected_candidate_id`; a novella/action step\n  bijection; and hash binding, where the receipt records the digest of each of\n  the other three files.\n* **C3 triplet** -- context-dependent: a `PASS_TO_MASTER` verdict obliges an\n  untruncated Act VII scene, a terminal DDC step at `Phi_1 = 0, Gamma_2 = 0`,\n  and a non-empty `lean4_proof_hash` in the receipt.\n\n`persist_bout_run_folder` writes `novella.md`, then `ddc.jsonl`, then\n`summary.json`, then `receipt.json`. Summary and receipt use sorted-key JSON.\nThe ordering check is a named Python Unicode-key ordering profile, not a claim\nof RFC-8785 canonicalization. Every JSON/JSONL object must have unique keys and\nfinite numbers; duplicate keys,\nnonfinite tokens and malformed UTF-8 are typed malformed-JSON evidence, never\nlast-key-wins terminal evidence.\nThe receipt then stores SHA-256 hex digests `novella_sha256`, `ddc_sha256`,\nand `summary_sha256` of those three files. Those fields are not BLAKE3. A legacy\nbundle records its tape as `dda_actions_sha256`; when such a bundle also holds\na `ddc.jsonl` copy with `ddc_sha256`, C2 checks that digest and that the two\ntapes are byte-identical. `WolandBoutReceiptV1.lean4_proof_hash` is present on the bout\nreceipt; `bout_service` sets it to `None`. For `PASS_TO_MASTER`, a present\nnull or empty hash is `VIOLATED` (`lean4_proof_hash` is empty). A missing\nfield stays `UNVERIFIABLE`.\n\nEach DDC step is written as ``{"payload": {...}, "parent_sha256",\n"record_sha256", "sequence"}``, so `phi_1` and `gamma_2` sit under `payload`.\n\nThis module does not arbitrate a debate and does not discover skills from a\nliterature spine. It does not define `PolarizedDebateArbitrator` or\n`CorpusGroundedDiscoveryEngine`.\n\nA constraint whose field is absent is not a pass. A validator that treated a\nmissing field as satisfied would report a clean bundle for a check it did not\nmake.\n\nSo every constraint returns one of **four** outcomes -- `SATISFIED`,\n`VIOLATED`, `UNVERIFIABLE`, `NOT_APPLICABLE` -- and only the first two are\ndecisions. `UNVERIFIABLE` (the evidence could not be reached, wholly or in\npart) and `NOT_APPLICABLE` (the constraint\'s antecedent is false or its subject\nis empty, so it would hold only vacuously) are never folded into either of the\nothers and never counted as decided. The report states all four counts, and\n`is_clean()` requires every constraint to be `SATISFIED`. This is sprint 017\'s\nrule applied at the point of design rather than discovered afterwards: a check\nthat does not say how much of its subject it could actually reach reports a\nsample in the shape of a verdict. An earlier version reported the vacuous cases\n(a non-`PASS_TO_MASTER` verdict, a bundle with no actions) as `SATISFIED`, and\nchecked only the files and fields that happened to be present.\n\n`AuthorityEffect: None`. Structural conformance is not semantic soundness --\nthe spec\'s own claim-hygiene ledger says so, and this module does not exceed it.\n'

from __future__ import annotations
import hashlib
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any
from .errors import StructureBenchError
from .pass_to_master import inspect_obligations
from .path_bundle_reader import PathBundleReader
from .ports import BundleReader
from .strict_json import decode_json as _decode_json
from .strict_json import jsonl_key_order_findings
from .strict_json import keys_in_order as _keys_in_order
from .evaluator_support import DDC_TAPE
from .evaluator_support import LEGACY_DDA_TAPE
from .evaluator_support import BUNDLE_FILES
from .evaluator_support import JSON_FILES
from .evaluator_support import HASHED_FILES
from .evaluator_support import UTF8_BOM
from .evaluator_support import ACT_HEADERS
from .evaluator_support import TRUNCATION_MARKERS
from .evaluator_support import CONSTRAINT_IDS
from .evaluator_support import VALID_TERMINAL_VERDICTS
from .evaluator_support import BIJECTION_KEYS
from .evaluator_support import GATE_INCIDENCE
from .gate_incidence_audit_report import GateIncidenceAuditReport
from .constraint_outcome import ConstraintOutcome
from .evaluator_decided_outcomes_binding import DECIDED_OUTCOMES
from .constraint_result import ConstraintResult
from .structure_bench_report import StructureBenchReport
from .structure_bench_evaluator import StructureBenchEvaluator
from .evaluator_support import build_gate_incidence_matrix
from .evaluator_support import audit_gate_incidence
from .evaluator_support import evaluate_bundle
from .evaluator_support import _EXPORTS as __all__
