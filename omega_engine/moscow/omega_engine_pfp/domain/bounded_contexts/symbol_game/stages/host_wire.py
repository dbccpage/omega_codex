"""Tagged-value wire helpers for the Symbol Game native host stages.

AuthorityEffect: None.

Values travel as tagged nodes so dict order, tuples, exact float ratios and Python
``repr`` text survive the sorted-key transport. A host failure raises
``HostWireUnavailable``; there is no Python fallback.
"""

from __future__ import annotations

from typing import Any

ACTION = "pfp_fail_closed_gate"


class HostWireUnavailable(RuntimeError):
    """The native host could not be reached or answered without a verdict."""

def _tag(value: Any) -> dict[str, Any]:
    """Encode one Python value as a tagged node; no decision is made here."""
    if value is None:
        return {"t": "none"}
    if isinstance(value, bool):
        return {"t": "bool", "v": value}
    if isinstance(value, int):
        node: dict[str, Any] = {"t": "int", "v": str(int(value))}
        if type(value) is not int:
            node.update(name=type(value).__name__, r=repr(value))
        return node
    if isinstance(value, float):
        try:
            numerator, denominator = value.as_integer_ratio()
        except (OverflowError, ValueError):
            return {"t": "float", "r": repr(value)}
        return {"t": "float", "r": repr(value), "n": str(numerator), "d": str(denominator)}
    if isinstance(value, str):
        node = {"t": "str", "v": str.__str__(value), "r": repr(value)}
        if type(value) is not str:
            node["name"] = type(value).__name__
        return node
    if isinstance(value, (list, tuple)):
        node = {"t": "list" if isinstance(value, list) else "tuple", "v": [_tag(item) for item in value]}
        if type(value) not in (list, tuple):
            node["name"] = type(value).__name__
        return node
    if isinstance(value, dict):
        node = {"t": "dict", "v": [[_tag(key), _tag(item)] for key, item in value.items()]}
        if type(value) is not dict:
            node["name"] = type(value).__name__
        return node
    return {"t": "other", "name": type(value).__name__, "r": repr(value)}


def _child(value: Any, index: int) -> Any:
    if isinstance(value, dict):
        return list(value.values())[index]
    return value[index]


def _untag(node: Any, roots: dict[str, Any]) -> Any:
    tag = node["t"]
    if tag == "ref":
        value = roots[node["root"]]
        for index in node["path"]:
            value = _child(value, index)
        return value
    if tag == "none":
        return None
    if tag == "bool":
        return bool(node["v"])
    if tag == "int":
        return int(node["v"])
    if tag == "float":
        return float(node["r"])
    if tag == "str":
        return node["v"]
    if tag == "list":
        return [_untag(item, roots) for item in node["v"]]
    if tag == "tuple":
        return tuple(_untag(item, roots) for item in node["v"])
    if tag == "dict":
        return {_untag(key, roots): _untag(item, roots) for key, item in node["v"]}
    raise HostWireUnavailable(f"native gate answered an unknown node tag {tag!r}")


def _invoke(payload: dict[str, Any], action: str = ACTION) -> dict[str, Any]:
    from omega_engine_pfp.ffi import get_default_host

    try:
        response = get_default_host().invoke_runtime(action, payload)
    except Exception as error:  # the host could not be started at all
        raise HostWireUnavailable(type(error).__name__) from error
    value = getattr(response, "value", None)
    if not isinstance(value, dict):
        raise HostWireUnavailable(str(getattr(response, "error", response)))
    if not value.get("success"):
        raise HostWireUnavailable(str(value.get("error")))
    result = value.get("result")
    if not isinstance(result, dict):
        raise HostWireUnavailable("the host answered without a result")
    return result

