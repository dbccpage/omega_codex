"""Cross-repository SHA-256 convergence manifest and offline verifier.

AuthorityEffect: None.
"""

from __future__ import annotations

__all__ = ["MANIFEST_PATH", "PFP_COMMIT", "TFQM_COMMIT", "verify_convergence"]


def __getattr__(name: str):
    if name in __all__:
        from omega_engine_pfp.convergence import verify

        return getattr(verify, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
