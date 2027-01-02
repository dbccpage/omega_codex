"""Published contract corpus inventory for omega_contracts Python."""

from __future__ import annotations
from pydantic import ConfigDict



from .contract_corpus import (
    CONTRACT_CORPUS_ROOT,
    corpus_hash,
    corpus_paths,
    iter_corpus_items,
    load_corpus_item,
)


def published_contract_count() -> int:
    """Count contract-named assets, not validated contracts or publication credit."""
    return sum(path.name.endswith(".contract.yaml") for path in corpus_paths())


def published_corpus_sha256() -> str:
    return corpus_hash()


__all__ = [
    "CONTRACT_CORPUS_ROOT",
    "corpus_hash",
    "corpus_paths",
    "iter_corpus_items",
    "load_corpus_item",
    "published_contract_count",
    "published_corpus_sha256",
]

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs
# Rust sha256: fbcb6047f5519a23259a1a81e9db0cbdde7fbef27ad7301cab0bdf1d84fcd015
# Structural parity only; no behavioral or authority claim.
from pydantic.dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402
from typing import Any  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


def by_paper_id(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``by_paper_id``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs::by_paper_id"
    )


def is_claim_ledger_name(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_claim_ledger_name``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs::is_claim_ledger_name"
    )


def paper_id_of(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``paper_id_of``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs::paper_id_of"
    )


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class PaperId(_RustSurfaceObject):
    """Structural mirror of Rust ``PaperId``."""

    scope: Any = None
    leaf: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("scope", "leaf")
        if len(args) > len(names):
            raise TypeError("PaperId received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def compose(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compose``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs::compose"
    )


def scope(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``scope``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs::scope"
    )


def leaf(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``leaf``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs::leaf"
    )


def is_self_scoped(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_self_scoped``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs::is_self_scoped"
    )


ParsePaperIdError = Enum(
    "ParsePaperIdError",
    {"NotScoped": "NotScoped", "MalformedComponent": "MalformedComponent"},
    type=str,
)
ParsePaperIdError.__doc__ = "Structural mirror of Rust ``ParsePaperIdError`` variants."


def is_gt_tower_prefix(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_gt_tower_prefix``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/published_corpus.rs::is_gt_tower_prefix"
    )


# END GENERATED RUST SURFACE



