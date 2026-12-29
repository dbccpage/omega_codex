"""Common base for OEOP error payloads carried by the canonical Result."""

from __future__ import annotations


class DomainError(Exception):
    """Preserve exception compatibility while expected failures travel in Err."""

    def __init__(self, code_or_message: str, message: str | None = None) -> None:
        if message is None:
            self.message = code_or_message
            if not hasattr(self, "code"):
                self.code = "DOMAIN_ERROR"
            super().__init__(code_or_message)
        else:
            self.code = code_or_message
            self.message = message
            super().__init__(f"{code_or_message}: {message}")

    def __repr__(self) -> str:
        return f"{type(self).__name__}({self.message!r})"
