"""Module names and `.olean` paths, Windows and POSIX (domain, pure).

AuthorityEffect: None.

The same rules as `fm/lean/AlephIR/ExportIR.lean` (`libRootOf`,
`modRelPath`): separators are normalised to `/`, a module `A.«b.c»` lives at
`A/b.c.olean` under its library root.  No file system access here; the
checks are string checks on the paths given.

Drive letters compare case-insensitively (`C:` == `c:`); everything else is
compared exactly, including case, because Lean module names are
case-sensitive.
"""
from __future__ import annotations

import re

from .module_identity import components_from_relpath, display_module, module_components

_DRIVE = re.compile(r"^([A-Za-z]):(?=/|$)")


def normalize_path(path) -> str:
    """`\\` -> `/`, repeated separators collapsed (a leading `//` UNC prefix
    is kept), lower-case drive letter.  `.` components are dropped."""
    text = str(path).replace("\\", "/")
    unc = text.startswith("//")
    parts = [p for p in text.split("/") if p not in ("", ".")]
    out = "/".join(parts)
    if unc:
        out = "//" + out
    elif text.startswith("/"):
        out = "/" + out
    match = _DRIVE.match(out)
    if match:
        out = match.group(1).lower() + out[1:]
    return out


def is_absolute(path) -> bool:
    text = normalize_path(path)
    return text.startswith("/") or bool(_DRIVE.match(text))


def olean_relpath(module: str) -> str:
    """`Aleph.«0.0.0.0.1.Mark»` -> `Aleph/0.0.0.0.1.Mark.olean`."""
    parts = module_components(module)
    if not parts:
        raise ValueError(f"empty module name: {module!r}")
    return "/".join(parts) + ".olean"


def module_from_olean_path(olean_path, lib_root) -> str:
    """Module display name of `olean_path` relative to `lib_root`.

    Raises ValueError when the file is not under the root or is not an
    `.olean` file.
    """
    path = normalize_path(olean_path)
    root = normalize_path(lib_root)
    if not path.endswith(".olean"):
        raise ValueError(f"not an .olean artifact: {olean_path}")
    prefix = root + "/" if root not in ("", "/") else root
    if root == "":
        rel = path
    elif path.startswith(prefix):
        rel = path[len(prefix):]
    else:
        raise ValueError(f"{olean_path} is not under library root {lib_root}")
    rel = rel[: -len(".olean")]
    comps = components_from_relpath(rel)
    if not comps:
        raise ValueError(f"no module components in {olean_path}")
    return display_module(comps)


def lib_root_of(olean_path, module: str) -> str:
    """Library root for `module` at `olean_path`; ValueError if the path does
    not end with the module's relative path."""
    path = normalize_path(olean_path)
    rel = olean_relpath(module)
    if path == rel:
        return "."
    if path.endswith("/" + rel):
        root = path[: -len(rel) - 1]
        return root or "/"
    raise ValueError(f"{olean_path} does not end with {rel} (module {module})")


def same_artifact_path(a, b) -> bool:
    """Equal after normalisation (no symlink resolution)."""
    return normalize_path(a) == normalize_path(b)
