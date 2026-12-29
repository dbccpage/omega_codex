"""Receipt persistence port, owned by OEOP."""

from os import PathLike
from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .receipt_write_error import ReceiptWriteError


class ReceiptWriterPort(Protocol):
    def write(
        self, path: str, payload: str, root: PathLike[str]
    ) -> Result[None, ReceiptWriteError]: ...
