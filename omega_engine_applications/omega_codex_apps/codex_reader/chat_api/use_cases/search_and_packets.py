"""Pure use cases for snapshot-pinned hybrid search and token-budgeted context packets."""

from __future__ import annotations

from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    ContextPacketRequest,
    ContextPacketResult,
    Err,
    HybridSearchRequest,
    HybridSearchResult,
    Result,
)
from ..domain.v2_ports import DagV2ReadPort


class HybridSearchUseCase:
    def __init__(self, read_port: DagV2ReadPort) -> None:
        self._read = read_port

    def execute(self, req: HybridSearchRequest) -> Result[HybridSearchResult, ApiError]:
        if req.limit < 1 or req.limit > 200:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "limit must be between 1 and 200", 400))
        return self._read.search_hybrid(req)


class BuildContextPacketUseCase:
    def __init__(self, read_port: DagV2ReadPort) -> None:
        self._read = read_port

    def execute(self, req: ContextPacketRequest) -> Result[ContextPacketResult, ApiError]:
        if not req.question.strip():
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "question cannot be empty", 400))
        if req.token_budget < 64 or req.token_budget > 4000:
            return Err(
                ApiError(ApiErrorCode.VALIDATION_ERROR, "token_budget must be between 64 and 4000", 400)
            )
        return self._read.build_context_packet(req)
