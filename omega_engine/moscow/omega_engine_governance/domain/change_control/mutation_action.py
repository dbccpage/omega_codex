"""Mutation Action Enum for Change Control.

AuthorityEffect: None.
"""

from enum import Enum


class MutationAction(str, Enum):
    """Supported file mutation actions."""

    CREATE = "CREATE"
    MODIFY = "MODIFY"
    DELETE = "DELETE"
