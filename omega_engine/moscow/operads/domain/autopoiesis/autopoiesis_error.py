"""Expected operational failures retain evidence of work already performed."""

from __future__ import annotations

from ..domain_error import DomainError


class AutopoiesisError(DomainError):
    def __init__(
        self, code: str, message: str, *, partial: dict | None = None, blocked: bool = False
    ):
        super().__init__(code, message)
        self.partial = dict(partial or {})
        self.blocked = blocked

    def with_partial(self, **evidence: object) -> AutopoiesisError:
        return AutopoiesisError(
            self.code, self.message, partial={**self.partial, **evidence}, blocked=self.blocked
        )
