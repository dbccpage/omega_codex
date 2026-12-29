"""GovernanceCorpus compatibility module for governance digest and apply.

AuthorityEffect: None. Forwarding facade to corpus_snapshot.py.
"""

from __future__ import annotations

from .corpus_snapshot import CorpusSnapshot, GovernanceCorpus

__all__ = ["CorpusSnapshot", "GovernanceCorpus"]
