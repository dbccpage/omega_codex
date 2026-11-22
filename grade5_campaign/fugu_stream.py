"""Decode a single Fugu Responses SSE stream; recovery belongs to the attempt journal."""

import json
import re
from collections.abc import Callable
from typing import BinaryIO

# Leave room for the final full response after the preceding incremental events.
_MAX_EVENT_BYTES = 8 * 1024 * 1024
_MAX_STREAM_BYTES = 64 * 1024 * 1024
_RESPONSE_ID = re.compile(r"resp[-_][A-Za-z0-9_-]{1,200}\Z")
_TERMINAL = {
    "response.completed": "completed",
    "response.incomplete": "incomplete",
    "response.failed": "failed",
    "response.cancelled": "cancelled",
}


class FuguStreamError(OSError):
    """The caller must reconcile this attempt without automatically repeating its POST."""


def read_response(
    stream: BinaryIO,
    on_response_id: Callable[[str], None],
    on_chunk: Callable[[bytes], None] | None = None,
) -> bytes:
    """Journal the first response ID, then return the terminal response object's JSON.

    on_chunk receives exact wire bytes through the terminal event. Partial deltas
    never become an answer. The provider's usage, including any absent fields,
    passes through untouched.
    """
    response_id = None
    event_name = ""
    data = []
    event_bytes = 0
    total_bytes = 0
    while True:
        line = stream.readline(_MAX_EVENT_BYTES + 1)
        if not line:
            raise FuguStreamError("Fugu stream ended before a terminal response")
        total_bytes += len(line)
        event_bytes += len(line)
        if event_bytes > _MAX_EVENT_BYTES or total_bytes > _MAX_STREAM_BYTES:
            raise FuguStreamError("Fugu stream exceeded its byte limit")
        if on_chunk is not None:
            on_chunk(line)
        content = line.rstrip(b"\r\n")
        if total_bytes == len(line):
            content = content.removeprefix(b"\xef\xbb\xbf")
        if content:
            field, _, value = content.partition(b":")
            value = value.removeprefix(b" ")
            if field == b"data":
                data.append(value)
            elif field == b"event":
                try:
                    event_name = value.decode("ascii")
                except UnicodeDecodeError:
                    raise FuguStreamError("Fugu stream has an invalid event name") from None
            continue

        payload = b"\n".join(data)
        name = event_name
        event_name, data, event_bytes = "", [], 0
        if not payload:
            continue
        if payload == b"[DONE]":
            raise FuguStreamError("Fugu stream finished without a terminal response")
        try:
            event = json.loads(payload.decode("utf-8"))
        except (ValueError, RecursionError):
            raise FuguStreamError("Fugu stream has an invalid event payload") from None
        if not isinstance(event, dict):
            raise FuguStreamError("Fugu stream has an invalid event payload")
        kind = event.get("type", name)
        if not isinstance(kind, str) or not kind or name not in ("", "message", kind):
            raise FuguStreamError("Fugu stream event type mismatch")

        response = event.get("response")
        if response is not None and not isinstance(response, dict):
            raise FuguStreamError("Fugu stream has an invalid response envelope")
        identifiers = []
        if isinstance(response, dict) and "id" in response:
            identifiers.append(response["id"])
        if "response_id" in event:
            identifiers.append(event["response_id"])
        for identifier in identifiers:
            if not isinstance(identifier, str) or not _RESPONSE_ID.fullmatch(identifier):
                raise FuguStreamError("Fugu stream has an invalid response identifier")
            if response_id is None:
                on_response_id(identifier)
                response_id = identifier
            elif response_id != identifier:
                raise FuguStreamError("Fugu stream switched response identifiers")

        if kind == "error":
            raise FuguStreamError("Fugu stream reported an error without a terminal response")
        if kind in _TERMINAL:
            if not isinstance(response, dict) or not response_id or response.get("id") != response_id:
                raise FuguStreamError("Fugu terminal response lacks its bound identifier")
            if response.get("status") != _TERMINAL[kind]:
                raise FuguStreamError("Fugu terminal response status mismatch")
            try:
                return json.dumps(response, ensure_ascii=False, allow_nan=False).encode("utf-8")
            except (ValueError, RecursionError):
                raise FuguStreamError("Fugu terminal response has invalid JSON data") from None
