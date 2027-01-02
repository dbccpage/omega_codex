"""Reviewed non-executing context and quotation counts."""

from __future__ import annotations

import hashlib
import re
import stat
from collections import Counter
from collections.abc import Iterable, Mapping
from pathlib import Path, PurePosixPath

if __package__ in (None, ""):
    from challenge_harness_historical import (
        EVALUATOR_ROOT,
        HistoricalCustodyError,
        _historical_relative,
        _plain_directory_ancestry,
        _plain_stat,
    )
    from challenge_harness_rules import (
        _CLAIM_RE,
        _NEGATION_RE,
        CLAIM_DETAIL,
        LINT_NAMES,
        Finding,
        finding_counts,
    )
else:
    from .challenge_harness_historical import (
        EVALUATOR_ROOT,
        HistoricalCustodyError,
        _historical_relative,
        _plain_directory_ancestry,
        _plain_stat,
    )
    from .challenge_harness_rules import (
        _CLAIM_RE,
        _NEGATION_RE,
        CLAIM_DETAIL,
        LINT_NAMES,
        Finding,
        finding_counts,
    )

# Human-approved exact-context handling, 2026-10-25. These are reviewed inert
# fixture strings, checker predicates, expected-value assertions and bounded
# diagnostic labels/caveats, NOT provider calls or full-conformance assertions.
# No path/test-directory exemption: the whole source bytes, lint/detail
# and exact raw count must all agree. Raw reports and baseline bytes stay intact.
REVIEWED_CONTEXT_ROOT = EVALUATOR_ROOT
REVIEWED_NONEXECUTING_CONTEXTS = (
    # W01 owner decision on 2026-11-21. See ci_repair/w01_compatibility_contexts.json.
    (
        "omega_engine/crates_rs/omega_symbol_game/src/context/admission.rs",
        "95bd2572e159b01ad60605fbe173cd74ff34bcc175ae7f4af0f9296d63d77d14",
        "canonical_json_claim", CLAIM_DETAIL, 1,
        "Published encoding-profile constant",
    ),
    (
        "omega_engine/crates_rs/omega_woland/src/abstention_receipt.rs",
        "fe76cabcbf87f4c957d8bf6c99a9dd4bcc306feed59cffed74d573dcda408c39",
        "canonical_json_claim", CLAIM_DETAIL, 24,
        "Published limits, their uses, refusal values and test expectations",
    ),
    (
        "omega_engine/moscow/woland/domain/debate/hella.py",
        "42c564ff28b415bac73f01994efc40fcba0a320cfe354f97111680b47183d335",
        "canonical_json_claim", CLAIM_DETAIL, 17,
        "Existing Python refusal messages",
    ),
    (
        "omega_engine/moscow/woland/tests/test_test4_descent_gate.py",
        "38b465591a7a625e72a13d5fce571131a3813f8d46f23fb057b1d22a611e64e2",
        "canonical_json_claim", CLAIM_DETAIL, 2,
        "Exact cross-language syntax-refusal expectations",
    ),
    (
        "SCORING.md",
        "6ee94fcc05012701184da584f062ec235917c15f8e068718a4968a1ed00bb6de",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 1,
        "bibliography entry's exact standard title, not implementation evidence",
    ),
    (
        "tests/e2e_symbol_game_suite/test_tier4_real_world_application.py",
        "2eb9d29358e2a95f72ebe975a419cca6c320ffcacdc777f972a4112995af1f27",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 1,
        "synthetic wire-label fixture with explicit nonconformance caveat; no native execution",
    ),
    (
        "omega_engine_operations/domain/claim_hygiene/enums.py",
        "a1ceeb878dbcdee27d398a1e698601038007d737d3e5f51009c0141642af8769",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 1,
        "diagnostic enum value, not a serialized-format conformance claim",
    ),
    (
        "omega_engine_operations/use_cases/claim_hygiene/lint_documents.py",
        "80d6a55380481cd1b7b38481e69874c54ae47e7742108805488868be4f61093d",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 2,
        "checker documentation and needle description, not an encoder implementation",
    ),
    (
        "omega_engine_operations/tests/claim_hygiene/test_readme_linter.py",
        "8027c67151d94b7fb6fb96a48989430efe2c4776eb6fd30889b5391a549eae5a",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 3,
        "checker description, deliberately flawed quotation and expected diagnostic",
    ),
    (
        "omega_engine/moscow/operads/tests/unit/test_typed_workflow_wire.py",
        "604ec1e6f54ac09ca9cd0aa930d81b626b20d29a535534f6921cee63379b8c81",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 1,
        "invalid profile fixture explicitly asserted to raise, not an accepted format",
    ),
    (
        "tests/audit_fixtures/test_diagnostic_views.py",
        "e174c1a52965934fba3ca2b9f88fe997050c0b59b753dcb9fa0572087ee59427",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 3,
        "two synthetic type identifiers and one schema format enum, not encoder evidence",
    ),
    (
        "omega_engine/moscow/symbol_game/tests/test_canonical_claims.py",
        "8d5cbe8ca154180891fcce3a4bc2a74718626674b9fc92eb61958f9d54729ed9",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 4,
        "three preserved compatibility-name references and one standard sorting reference",
    ),
    (
        "omega_engine/moscow/symbol_game/tests/test_" + "rfc" + "8785_parity.py",
        "cedc698480874112b7fba1e859083b1bb0da997b480a211da7944646289ef39e",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 6,
        "two standard sorting references and four expected error labels; no native execution",
    ),
    (
        "omega_engine/moscow/symbol_game/tests/test_pfp_r51_05_encoder_shared_subset.py",
        "b2fcf450744e68a9476150699f510c77977707cbe82736d4c4476d7532811446",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 2,
        "two exact compatibility-format assertions in bounded shared-subset tests",
    ),
    (
        "omega_engine/moscow/symbol_game/tests/test_omega_canonical_v1_packet_sealer.py",
        "91ad74934936e56f188dc2c3cd5521f70ba4256982ed38e6941fc513c02ab2fe",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 2,
        "explicit profile distinction and compatibility-format assertion, not conformance",
    ),
    (
        "omega_engine/crates_rs/" + "j" + "cs_subset.rs",
        "24003522b86b59471fd0ad751c552f153ce39462d0fabd482983f81a66b786ea",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 1,
        "safe-range error label, not a claim that the implementation conforms fully",
    ),
    (
        "omega_engine/crates_rs/omega_symbol_game/src/invoke/wire.rs",
        "af325d2e7d25f3745ee28ef9df04ece684febed1c6d39752ea6c03bb20740ee1",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 2,
        "two error-arm diagnostic labels, not successful conformance evidence",
    ),
    (
        "omega_engine/crates_rs/omega_symbol_game_runtime/src/" + "j" + "cs.rs",
        "12c527fa20aaf4a7e0c5a2517c9c15f39926f1ebe27ee855365daa06f584ec74",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 1,
        "nonfinite-number error label in a module with explicit implementation limits",
    ),
    (
        "omega_engine/moscow/symbol_game/domain/services/canonical.py",
        "39b08e2b07c22a5892888bbd426c7665d2a6b02f6f7bdcb7924e724e0e1a0a44",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 7,
        "relocated bounded serializer: five error labels and two module-caveat lines, not full conformance",
    ),
    (
        "omega_engine/moscow/symbol_game/infrastructure/serialization/" + "rfc" + "8785.py",
        "12e722ccee7a314733f9ea965904865da1337fbf22fe528dcaa57f38d814c2d6",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 2,
        "bounded profile documentation and error label; compatibility format name unchanged",
    ),
    (
        "omega_engine/moscow/symbol_game/domain/shared_kernel/canonical.py",
        "52ae02f562b592957c638429dde11fa9d5505bea5b9a0f297387b4850be5639f",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 1,
        "continuation of explicit nonconformance caveat for the tagged sealer profile",
    ),
    (
        "omega_engine_epistemic_immune_system/domain/pharmacy_templates.py",
        "f528e4625b93a1a8ba3a5a4674820b49506744e7266e8fe29f7d321657eb90a2",
        "provider_path", "load_dotenv_call", 1,
        "negative_fixture literal; reviewed current consumers serialize and hash its text",
    ),
    (
        "omega_engine_operations/tests/verification/test_agentshield_audit.py",
        "2f05064616a65e3800c5850b8dd7eb34cbff4b09807f1bcf267545cf937870eb",
        "provider_path", "load_dotenv_call", 3,
        "docstring and two negative fixture strings inspected as text, never executed",
    ),
    (
        "omega_engine/moscow/woland/tests/providers/test_single_openrouter_call_site.py",
        "972bfd0acb620258455a66974aee4894099ccbb9348d2c4c43c600712e0b6316",
        "provider_path", "raw_openrouter_host", 2,
        "Python and Rust source-scanner needle literals, not HTTP destinations",
    ),
    (
        "omega_engine_operations/tests/cicd/test_reviewed_nonexecuting_contexts.py",
        "04e4e6342313838dd21efddc3efbe576d278439f7ee783d28776160342fab908",
        "provider_path", "load_dotenv_call", 1,
        "synthetic negative source written to temporary fixtures, never executed",
    ),
    (
        "omega_engine_operations/tests/cicd/test_reviewed_quotation_contexts.py",
        "e0445ec380456282e5065210df5e437f6a336e5d90308f1da55d0b03cbebd321",
        "canonical_json_claim", "claims the RFC-numbered canonical JSON scheme", 1,
        "synthetic overclaim fixture written as temporary Markdown, not an adopted claim",
    ),
)

# Exact dated quotations already marked non-authoritative. Only these regions
# are handled, not whole documents. Maintained prose outside them stays live.
REVIEWED_QUOTATION_REGIONS = ()


class ReviewedContextError(ValueError):
    """Reviewed inert source changed or no longer matches its narrow finding scope."""


def reviewed_context_counts(repo_argument: Path, names: Iterable[str],
                            results: Mapping[str, list[Finding]] | None = None) -> dict[str, Counter]:
    """Verify fixed reviewed bytes before/after scanning; leave all other code live."""
    root = repo_argument.absolute()
    if root.resolve() != REVIEWED_CONTEXT_ROOT.resolve():
        return {}
    counts: dict[str, Counter] = {}
    seen = set()
    selected = set(names)
    try:
        if ".." in root.parts:
            raise ReviewedContextError("parent traversal cannot receive context handling")
        _plain_directory_ancestry(root)
        for descriptor in REVIEWED_NONEXECUTING_CONTEXTS:
            if type(descriptor) is not tuple or len(descriptor) != 6:
                raise ReviewedContextError("malformed protected context descriptor")
            path, pin, lint, detail, count, reason = descriptor
            _historical_relative(path)
            if (type(pin) is not str or not re.fullmatch(r"[0-9a-f]{64}", pin)
                    or type(lint) is not str or lint not in LINT_NAMES
                    or type(detail) is not str or not detail
                    or type(count) is not int or count <= 0
                    or type(reason) is not str or not reason):
                raise ReviewedContextError("malformed protected context binding")
            key = (path.casefold(), lint, detail)
            if key in seen:
                raise ReviewedContextError("duplicate protected context binding")
            seen.add(key)
            if lint not in selected:
                continue
            target = root / path
            _plain_directory_ancestry(target.parent)
            if not stat.S_ISREG(_plain_stat(target).st_mode):
                raise ReviewedContextError("not a regular reviewed context source")
            if hashlib.sha256(target.read_bytes()).hexdigest() != pin:
                raise ReviewedContextError(f"reviewed context source digest mismatch: {path}")
            finding_key = f"{path}::{detail}"
            if results is not None and finding_counts(results.get(lint, [])).get(finding_key, 0) != count:
                raise ReviewedContextError(f"reviewed context raw count mismatch: {path}")
            counts.setdefault(lint, Counter())[finding_key] = count
    except (OSError, HistoricalCustodyError, TypeError, ValueError) as error:
        raise ReviewedContextError(str(error)) from error
    return counts


def _quotation_boundary(raw: bytes, marker: str) -> int:
    if type(marker) is not str or not marker.startswith("## ") or "\n" in marker or "\r" in marker:
        raise ReviewedContextError("invalid protected quotation heading")
    encoded = marker.encode("utf-8")
    positions = [match.start() for match in re.finditer(rb"(?m)^" + re.escape(encoded) + rb"(?:\r?\n|\Z)", raw)]
    if len(positions) != 1:
        raise ReviewedContextError("missing or ambiguous quotation heading")
    return positions[0]


def reviewed_quotation_counts(repo_argument: Path, names: Iterable[str],
                              results: Mapping[str, list[Finding]] | None = None) -> tuple[dict[str, Counter], dict[str, str]]:
    """Bind reviewed quote spans and the complete document read by this scan."""
    root = repo_argument.absolute()
    if root.resolve() != REVIEWED_CONTEXT_ROOT.resolve() or "canonical_json_claim" not in names:
        return {}, {}
    counts: Counter = Counter()
    snapshots, contents, spans = {}, {}, {}
    try:
        if ".." in root.parts:
            raise ReviewedContextError("parent traversal cannot receive quotation handling")
        _plain_directory_ancestry(root)
        for descriptor in REVIEWED_QUOTATION_REGIONS:
            if type(descriptor) is not tuple or len(descriptor) != 6:
                raise ReviewedContextError("malformed protected quotation descriptor")
            path, start, end, pin, count, reason = descriptor
            _historical_relative(path)
            if (PurePosixPath(path).suffix != ".md" or type(pin) is not str
                    or not re.fullmatch(r"[0-9a-f]{64}", pin)
                    or type(count) is not int or count <= 0
                    or type(reason) is not str or not reason):
                raise ReviewedContextError("malformed protected quotation binding")
            if path not in contents:
                target = root / path
                _plain_directory_ancestry(target.parent)
                if not stat.S_ISREG(_plain_stat(target).st_mode):
                    raise ReviewedContextError("not a regular quotation source")
                contents[path] = target.read_bytes()
                snapshots[path] = hashlib.sha256(contents[path]).hexdigest()
            raw = contents[path]
            a = 0 if start is None else _quotation_boundary(raw, start)
            b = _quotation_boundary(raw, end)
            if a >= b or any(a < old_b and old_a < b for old_a, old_b in spans.get(path.casefold(), [])):
                raise ReviewedContextError("reversed or overlapping quotation regions")
            spans.setdefault(path.casefold(), []).append((a, b))
            fragment = raw[a:b]
            if hashlib.sha256(fragment).hexdigest() != pin:
                raise ReviewedContextError(f"quotation byte drift: {path}")
            observed = sum(bool(_CLAIM_RE.search(line)) and not bool(_NEGATION_RE.search(line))
                           for line in fragment.decode("utf-8").splitlines())
            if observed != count:
                raise ReviewedContextError(f"quotation raw count mismatch: {path}")
            counts[f"{path}::{CLAIM_DETAIL}"] += count
        if results is not None:
            actual = finding_counts(results.get("canonical_json_claim", []))
            if any(actual.get(key, 0) < count for key, count in counts.items()):
                raise ReviewedContextError("quotation counts exceed complete raw findings")
    except (OSError, HistoricalCustodyError, TypeError, ValueError) as error:
        raise ReviewedContextError(str(error)) from error
    return ({"canonical_json_claim": counts} if counts else {}), snapshots

