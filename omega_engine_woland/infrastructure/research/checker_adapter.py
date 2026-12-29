"""Versioned adapter for the flow, linear-system and SQL checker corpus.

The C052, C054 and C059 checkers moved to proposal_fidelity_protocol_pfp under
``workflows/wf11_dual_certificate_synthesis/pilots``. This adapter loads exactly
the pinned files from an explicitly supplied corpus root. Each file's bytes are
hashed first, and the hashed bytes are the ones executed, so a file changed after
the check cannot run. The adapter's digest binds the version, the corpus layout
and every file digest; a frozen experiment records it, and resume or replay with
a different corpus refuses.

Nothing is imported from an ambient corpus namespace: every load executes the
verified bytes in a fresh private package and removes its temporary module entries
after capturing the checker functions. The adapter record remains deterministic.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import importlib.abc
import importlib.util
import sys
from dataclasses import dataclass, field
from pathlib import Path
from uuid import uuid4

from omega_engine.moscow.operads.domain.autopoiesis.learning import digest

ADAPTER_VERSION = "pfp.wf11.dual_certificate_checkers.v1"
CORPUS_LAYOUT = "workflows/wf11_dual_certificate_synthesis/pilots"
# Pinned from proposal_fidelity_protocol_pfp 2c5526f103b723a1bd9338b03ab9d367fbc1d4a8.
PINNED_FILES = {
    "c052_maxflow_mincut_certificates/judge_packet/exact_checker.py": "67e21ef21bc8ebd52fcdb3c4db2aa3e81cb946229407906cdb665d3fdf23b4ae",
    "c052_maxflow_mincut_certificates/judge_packet/independent_checker.py": "2a3bbb0ba20db0fff5decd1f0204c79d4580f24943051b15bcdcd6c8c269904e",
    "c054_exact_linear_systems/judge_packet/canonical_rational.py": "8d86d131e6c5d8d853649cb1fe20a988ecfb98668efc1038d15b9c26e27c7108",
    "c054_exact_linear_systems/judge_packet/exact_checker.py": "0b362b4727910366025d352ce9752958c5b1525523a938d08a3f1e5e397a8399",
    "c054_exact_linear_systems/judge_packet/independent_checker.py": "5f24010418533c41e9978a40e0a9417e7e4e47b4203265165b6873bb1e8bc0e9",
    "c059_sql_null_total_query_synthesis/relational_contract.py": "5b85c5fe579eaabf2db547a3d065357c2d9475f01698dbcf24d62d50caa77e1f",
    "c059_sql_null_total_query_synthesis/sqlite_read_boundary.py": "d6967b32f171464940d1eb1eb6d8166e934eff5bd6c43613179a409aca1a100c",
    "c059_sql_null_total_query_synthesis/judge_packet/relational_interpreter.py": "769b84fd82be2faaba5ddc6115fb9f8ba7dcf15568b6791ea99219cb7d213466",
    "c059_sql_null_total_query_synthesis/judge_packet/sqlite_relational_oracle.py": "afe339d90104f64f996c13c3cda656879f07458cfb4d6a512d0c1c1977ab049b",
    "c059_sql_null_total_query_synthesis/judge_packet/exact_checker.py": "c5a2ca3e86e5e477b29e79887b5292c2adf9aa6007f162f11247824221ec79ca",
    "c059_sql_null_total_query_synthesis/judge_packet/independent_checker.py": "38dfd64e83f366f0aabde18aaf3662ab5273bfc97fff13af23f6961e5304eb6d",
}
ENTRYPOINTS = {
    "flow": (
        ("c052_maxflow_mincut_certificates/judge_packet/exact_checker.py", "check_solution"),
        ("c052_maxflow_mincut_certificates/judge_packet/independent_checker.py", "check_solution"),
    ),
    "linear": (
        ("c054_exact_linear_systems/judge_packet/exact_checker.py", "check_exact"),
        ("c054_exact_linear_systems/judge_packet/independent_checker.py", "independent_check"),
    ),
    "sql": (
        ("c059_sql_null_total_query_synthesis/judge_packet/exact_checker.py", "verify_candidate"),
        ("c059_sql_null_total_query_synthesis/judge_packet/independent_checker.py", "independent_check"),
    ),
}


class CheckerAdapterRefusal(ValueError):
    """The supplied corpus is not the pinned one; nothing from it was executed."""


def adapter_record(files=None):
    """The frozen record of an adapter: version, layout and every file digest."""
    return {
        "adapter_version": ADAPTER_VERSION,
        "corpus_layout": CORPUS_LAYOUT,
        "files": dict(sorted((PINNED_FILES if files is None else files).items())),
    }


class _VerifiedCorpus(importlib.abc.MetaPathFinder, importlib.abc.Loader):
    """Serves only the verified bytes, only under one private package name."""

    def __init__(self, package, sources):
        self.package = package
        self.sources = sources  # dotted relative name -> (bytes, path)

    def find_spec(self, fullname, path=None, target=None):
        if fullname != self.package and not fullname.startswith(self.package + "."):
            return None
        relative = fullname[len(self.package) + 1 :]
        if relative not in self.sources:
            if fullname == self.package or any(k.startswith(relative + ".") for k in self.sources):
                spec = importlib.util.spec_from_loader(fullname, self, is_package=True)
                spec.submodule_search_locations = []
                return spec
            return None
        return importlib.util.spec_from_loader(fullname, self, is_package=False)

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        relative = module.__name__[len(self.package) + 1 :]
        if relative not in self.sources:
            return
        raw, origin = self.sources[relative]
        module.__file__ = origin
        exec(compile(raw, origin, "exec"), module.__dict__)


@dataclass(frozen=True)
class CheckerAdapterV1:
    """Loaded, digest-checked checker pairs from one corpus root."""

    corpus_root: Path
    digest: str
    _pairs: dict = field(repr=False, compare=False)
    _record: dict = field(repr=False, compare=False, default_factory=dict)

    @classmethod
    def load(cls, corpus_root, *, pinned=None):
        pinned = dict(PINNED_FILES if pinned is None else pinned)
        root = Path(corpus_root) / CORPUS_LAYOUT
        sources = {}
        for relative, expected in sorted(pinned.items()):
            path = root / relative
            try:
                raw = path.read_bytes()
            except OSError as error:
                raise CheckerAdapterRefusal(
                    "HARNESS_CHECKER_FILE_MISSING:" + relative
                ) from error
            observed = hashlib.sha256(raw).hexdigest()
            if observed != expected:
                raise CheckerAdapterRefusal(
                    f"HARNESS_CHECKER_DIGEST_MISMATCH:{relative}: expected {expected}, found {observed}"
                )
            sources[relative[: -len(".py")].replace("/", ".")] = (raw, str(path))
        record = adapter_record(pinned)
        adapter_digest = digest(record)
        # A digest identifies source bytes, not the mutable objects in sys.modules.
        # Each load must execute those verified bytes even if an earlier import's
        # module or entrypoint has been replaced in this process.
        package = "_woland_checker_corpus_" + adapter_digest.split(":")[-1] + "_" + uuid4().hex
        finder = _VerifiedCorpus(package, sources)
        pairs = {}
        sys.meta_path.insert(0, finder)
        try:
            for kind, entries in ENTRYPOINTS.items():
                loaded = []
                for relative, entrypoint in entries:
                    name = package + "." + relative[: -len(".py")].replace("/", ".")
                    module = importlib.import_module(name)
                    loaded.append(getattr(module, entrypoint))
                pairs[kind] = tuple(loaded)
        finally:
            sys.meta_path.remove(finder)
            for name in tuple(sys.modules):
                if name == package or name.startswith(package + "."):
                    del sys.modules[name]
        return cls(Path(corpus_root), adapter_digest, pairs, record)

    def pair(self, kind):
        return self._pairs[kind]

    def record(self):
        return {**self._record, "files": dict(self._record["files"])}


__all__ = [
    "ADAPTER_VERSION",
    "CORPUS_LAYOUT",
    "CheckerAdapterRefusal",
    "CheckerAdapterV1",
    "ENTRYPOINTS",
    "PINNED_FILES",
    "adapter_record",
]
