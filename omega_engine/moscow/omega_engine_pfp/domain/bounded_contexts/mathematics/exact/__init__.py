"""Lazy public exports; optional adapters load only on use."""

from importlib import import_module

_EXPORTS = {
    "ExactError": ".errors",
    "ExactRefusal": ".errors",
    "ONE": ".q",
    "ZERO": ".q",
    "Q": ".q",
    "fmt_q": ".q",
    "parse_q": ".q",
}
__all__ = list(_EXPORTS)


def __getattr__(name):
    if name not in _EXPORTS:
        raise AttributeError(name)
    value = getattr(import_module(_EXPORTS[name], __name__), name)
    globals()[name] = value
    return value
