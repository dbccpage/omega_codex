#!/usr/bin/env python3
"""Read-only four-repository Rust inventory, deduplication, pin, and hygiene audit."""

from __future__ import annotations

import difflib
import hashlib
import json
import os
import re
import tomllib
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

SKIP_DIRS = {
    "target",
    ".git",
    ".agents",
    "node_modules",
    ".venv",
    "venv",
    "__pycache__",
    ".cache",
    "build",
    "dist",
    "archive",
    "archived",
    "_archive",
}

RE_LGGR_PKG = re.compile(r"\b(?:omega|core)_local_green_global_red_lggr\b")
RE_CRATE_PREFIX = re.compile(r"\b(?:engine|omega|core)_([a-z0-9_]+)\b")
RE_HYPHEN_PREFIX = re.compile(r"\b(?:engine|omega|core)-([a-z0-9-]+)\b")
RE_CODE_RUST_REF = re.compile(r"code[/\\]rust[/\\]([A-Za-z0-9_.\-/\\]+)")
RE_ORIGIN_LINE = re.compile(r"(?m)^//\s*Origin:.*$")
RE_CLAIM_LINE = re.compile(r"(?m)^//\s*Claim:\s*urn:(?:omega|core|engine|tfqm):.*$")
RE_BANNER_PREFIX = re.compile(r"(?m)^(//!\s*)(?:Omega|Core|Engine)\b")


def read_lf_text(path: Path) -> str:
    return path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8", errors="replace")


def raw_lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def normalize_rust_text(text: str) -> str:
    text = text.replace("\r\n", "\n")
    text = RE_LGGR_PKG.sub("CANON_epk", text)
    text = RE_CRATE_PREFIX.sub(r"CANON_\1", text)
    return text


def normalize_stamp_text(text: str) -> str:
    text = normalize_rust_text(text)
    text = RE_ORIGIN_LINE.sub("// Origin: <CANON>", text)
    text = RE_CLAIM_LINE.sub("// Claim: <CANON>", text)
    text = RE_HYPHEN_PREFIX.sub(r"CANON-\1", text)
    text = RE_BANNER_PREFIX.sub(r"\1<CANON>", text)
    text = text.replace("CANON_engines", "engines")
    text = text.replace("urn:omega:", "urn:CANON:").replace("urn:core:", "urn:CANON:")
    text = text.replace("schema_version: \"omega.", "schema_version: \"CANON.").replace("schema_version: \"core.", "schema_version: \"CANON.")
    text = text.replace("omega_engine/crates_rs/", "CANON_ROOT/").replace("engine/crates_rs/", "CANON_ROOT/").replace("code/rust/src/engine/", "CANON_ROOT/")
    return text


def norm_sha256_text(text: str) -> str:
    return hashlib.sha256(normalize_rust_text(text).encode("utf-8")).hexdigest()


def stamp_sha256_text(text: str) -> str:
    return hashlib.sha256(normalize_stamp_text(text).encode("utf-8")).hexdigest()


def stem_pkg(pkg_name: str) -> str:
    for prefix in ("engine_", "omega_", "core_", "tfqm_"):
        if pkg_name.startswith(prefix):
            return pkg_name[len(prefix) :]
    return pkg_name


def parse_cargo_toml(toml_path: Path) -> dict[str, Any]:
    with toml_path.open("rb") as fh:
        return tomllib.load(fh)


def lex_rust_code_only(text: str) -> tuple[str, list[tuple[str, str]]]:
    """Return code text with comments/strings blanked plus extracted module/include events.

    Events returned:
      ('path_attr', literal)
      ('include', literal)
      ('mod_decl', ident)
      ('mod_block_enter', ident)
      ('brace_open', '')
      ('brace_close', '')
      ('semicolon', '')
    Also blanks comments/strings in `code_only` so token counting ignores strings/comments.
    """
    n = len(text)
    out: list[str] = []
    tokens: list[tuple[str, str]] = []
    i = 0

    def skip_line_comment(pos: int) -> int:
        while pos < n and text[pos] != "\n":
            out.append(" ")
            pos += 1
        return pos

    def skip_block_comment(pos: int) -> int:
        depth = 1
        out.append("  ")
        pos += 2
        while pos < n and depth > 0:
            if pos + 1 < n and text[pos : pos + 2] == "/*":
                depth += 1
                out.append("  ")
                pos += 2
            elif pos + 1 < n and text[pos : pos + 2] == "*/":
                depth -= 1
                out.append("  ")
                pos += 2
            else:
                out.append("\n" if text[pos] == "\n" else " ")
                pos += 1
        return pos

    def read_raw_string(pos: int) -> tuple[int, str, int]:
        # Starts at `r` or `br` or `cr` followed by #*"
        j = pos
        if text[j] in ("b", "c"):
            j += 1
        assert text[j] == "r"
        j += 1
        hashes = 0
        while j < n and text[j] == "#":
            hashes += 1
            j += 1
        assert j < n and text[j] == '"'
        j += 1
        content_start = j
        closing = '"' + ("#" * hashes)
        end_idx = text.find(closing, j)
        if end_idx == -1:
            end_pos = n
            lit = text[content_start:]
        else:
            lit = text[content_start:end_idx]
            end_pos = end_idx + len(closing)
        out.append(" " * (end_pos - pos))
        return end_pos, lit, end_pos

    def read_quoted_string(pos: int) -> tuple[int, str]:
        j = pos
        if text[j] == "b":
            j += 1
        assert text[j] == '"'
        j += 1
        chars: list[str] = []
        while j < n:
            ch = text[j]
            if ch == "\\":
                if j + 1 < n:
                    chars.append(text[j : j + 2])
                    j += 2
                else:
                    j += 1
                continue
            if ch == '"':
                j += 1
                break
            chars.append(ch)
            j += 1
        out.append("".join("\n" if c == "\n" else " " for c in text[pos:j]))
        return j, "".join(chars)

    def try_char_literal(pos: int) -> int | None:
        # Handle byte char b'..' or char '..' without consuming lifetimes like 'a
        j = pos + (1 if text.startswith("b'", pos) else 0)
        if j >= n or text[j] != "'":
            return None
        k = j + 1
        if k >= n or text[k] in ("\n", "'"):
            return None
        if text[k] == "\\":
            k += 2
            while k < n and text[k] not in ("'", "\n", ";", " ", ")"):
                k += 1
            if k < n and text[k] == "'":
                return k + 1
            return None
        if k + 1 < n and text[k + 1] == "'":
            return k + 2
        return None

    # Lightweight token collector on code (excluding strings/comments, retaining literals on demand)
    # Instead of full parser state, record byte ranges or clean word/punct tokens!
    raw_tokens: list[tuple[str, str]] = []  # (kind: WORD|PUNCT|STR, val)
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            i = skip_line_comment(i)
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            i = skip_block_comment(i)
            continue
        # Check raw string: r#"..."# or br#"..."#
        m_raw = re.match(r'(?:[bc])?r#*"', text[i : i + 16])
        if m_raw and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            end_pos, lit, _ = read_raw_string(i)
            raw_tokens.append(("STR", lit))
            i = end_pos
            continue
        if (ch == '"' or (ch == "b" and i + 1 < n and text[i + 1] == '"' and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")))):
            end_pos, lit = read_quoted_string(i)
            raw_tokens.append(("STR", lit))
            i = end_pos
            continue
        if ch == "'" or (ch == "b" and i + 1 < n and text[i + 1] == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"))):
            char_end = try_char_literal(i)
            if char_end is not None:
                out.append(" " * (char_end - i))
                raw_tokens.append(("STR", ""))
                i = char_end
                continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] == "_"):
                j += 1
            word = text[i:j]
            out.append(word)
            raw_tokens.append(("WORD", word))
            i = j
            continue
        out.append(ch)
        if not ch.isspace():
            raw_tokens.append(("PUNCT", ch))
        i += 1

    # Parse extracted token stream for #[path = "literal"], mod ident;|{, include!("literal")
    idx = 0
    ntok = len(raw_tokens)
    while idx < ntok:
        kind, val = raw_tokens[idx]
        if kind == "PUNCT" and val == "#":
            # Look for #[ ... path = "lit" ... ] without crossing ']'
            if idx + 1 < ntok and raw_tokens[idx + 1] == ("PUNCT", "["):
                j = idx + 2
                depth = 1
                attr_toks: list[tuple[str, str]] = []
                while j < ntok and depth > 0:
                    if raw_tokens[j] == ("PUNCT", "["):
                        depth += 1
                    elif raw_tokens[j] == ("PUNCT", "]"):
                        depth -= 1
                        if depth == 0:
                            break
                    attr_toks.append(raw_tokens[j])
                    j += 1
                if len(attr_toks) == 3 and attr_toks[0] == ("WORD", "path") and attr_toks[1] == ("PUNCT", "=") and attr_toks[2][0] == "STR":
                    tokens.append(("path_attr", attr_toks[2][1]))
                idx = j + 1
                continue
        if kind == "WORD" and val == "include" and idx + 4 < ntok:
            if (
                raw_tokens[idx + 1] == ("PUNCT", "!")
                and raw_tokens[idx + 2] == ("PUNCT", "(")
                and raw_tokens[idx + 3][0] == "STR"
                and raw_tokens[idx + 4] == ("PUNCT", ")")
            ):
                tokens.append(("include", raw_tokens[idx + 3][1]))
                idx += 5
                continue
        if kind == "WORD" and val == "mod" and idx + 2 < ntok:
            nxt_kind, nxt_val = raw_tokens[idx + 1]
            after_kind, after_val = raw_tokens[idx + 2]
            if nxt_kind == "WORD" and after_kind == "PUNCT" and after_val in (";", "{"):
                if after_val == ";":
                    tokens.append(("mod_decl", nxt_val))
                    idx += 3
                else:
                    tokens.append(("mod_block_enter", nxt_val))
                    idx += 3
                continue
        if kind == "PUNCT" and val == "{":
            tokens.append(("brace_open", ""))
        elif kind == "PUNCT" and val == "}":
            tokens.append(("brace_close", ""))
        elif kind == "PUNCT" and val == ";":
            tokens.append(("semicolon", ""))
        idx += 1

    return "".join(out), tokens


def collect_crate_files(crate_dir: Path, nested_crate_dirs: set[Path]) -> list[Path]:
    files: list[Path] = []
    for dp, dns, fns in os.walk(crate_dir):
        dpath = Path(dp)
        kept = []
        for d in dns:
            if d in SKIP_DIRS or d.startswith("target_"):
                continue
            sub = (dpath / d).resolve()
            if sub != crate_dir.resolve() and sub in nested_crate_dirs:
                continue
            kept.append(d)
        dns[:] = kept
        for fn in sorted(fns):
            if fn.endswith(".rs"):
                files.append(dpath / fn)
    return sorted(files)


def discover_crates(repo_root: Path) -> tuple[dict[str, dict[str, Any]], list[dict[str, Any]]]:
    """Return (packages_by_name, all_manifests)."""
    cargo_paths: list[Path] = []
    for dp, dns, fns in os.walk(repo_root):
        dns[:] = [d for d in dns if d not in SKIP_DIRS and not d.startswith("target_")]
        if "Cargo.toml" in fns:
            cargo_paths.append(Path(dp) / "Cargo.toml")
    crate_dirs = {p.parent.resolve() for p in cargo_paths}
    manifests: list[dict[str, Any]] = []
    by_pkg: dict[str, list[dict[str, Any]]] = defaultdict(list)

    for tp in sorted(cargo_paths):
        data = parse_cargo_toml(tp)
        pkg = data.get("package", {})
        pkg_name = pkg.get("name")
        is_ws = "workspace" in data
        cdir = tp.parent.resolve()
        rs_files = collect_crate_files(cdir, crate_dirs) if pkg_name else []
        file_map: dict[str, dict[str, Any]] = {}
        total_loc = 0
        for fp in rs_files:
            rel = fp.relative_to(cdir).as_posix()
            canon_rel = rel[4:] if rel.startswith("src/") else rel
            txt = read_lf_text(fp)
            loc = len(txt.splitlines())
            total_loc += loc
            file_map[rel] = {
                "abs": fp,
                "rel": rel,
                "canon_rel": canon_rel,
                "raw_sha": hashlib.sha256(txt.encode("utf-8")).hexdigest(),
                "norm_sha": norm_sha256_text(txt),
                "stamp_sha": stamp_sha256_text(txt),
                "loc": loc,
                "text": txt,
            }
        entry = {
            "toml_rel": tp.relative_to(repo_root).as_posix(),
            "dir_rel": cdir.relative_to(repo_root).as_posix() if cdir != repo_root.resolve() else ".",
            "crate_dir": cdir,
            "pkg_name": pkg_name,
            "stem": stem_pkg(pkg_name) if pkg_name else None,
            "is_ws": is_ws,
            "ws_members": data.get("workspace", {}).get("members", []),
            "files": file_map,
            "file_count": len(file_map),
            "loc": total_loc,
            "toml_data": data,
        }
        manifests.append(entry)
        if pkg_name:
            by_pkg[pkg_name].append(entry)

    # Resolve duplicate pkg names (e.g., workflows snapshot in PFP): prefer code/rust over workflows/snapshots
    chosen: dict[str, dict[str, Any]] = {}
    for pkg_name, cands in by_pkg.items():
        if len(cands) == 1:
            chosen[pkg_name] = cands[0]
        else:
            ranked = sorted(
                cands,
                key=lambda c: (
                    0 if c["toml_rel"].startswith("code/rust/") else 1,
                    1 if "snapshot" in c["toml_rel"] else 0,
                    c["toml_rel"],
                ),
            )
            chosen[pkg_name] = ranked[0]
    return chosen, manifests


def diff_crate_pair(src_crate: dict[str, Any], base_crate: dict[str, Any], src_label: str, base_label: str) -> dict[str, Any]:
    """Compare src_crate against base_crate using prefix- and stamp-normalized hashing."""
    base_files = base_crate["files"]
    base_norm_shas = {f["norm_sha"] for f in base_files.values()}
    base_stamp_shas = {f["stamp_sha"] for f in base_files.values()}
    base_by_canon_rel: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for f in base_files.values():
        base_by_canon_rel[f["canon_rel"]].append(f)

    norm_identical: list[dict[str, Any]] = []
    stamp_only_identical: list[dict[str, Any]] = []
    divergent: list[dict[str, Any]] = []
    src_only: list[dict[str, Any]] = []

    for rel, sf in sorted(src_crate["files"].items()):
        if sf["norm_sha"] in base_norm_shas:
            norm_identical.append({"rel": rel, "loc": sf["loc"]})
            continue
        if sf["stamp_sha"] in base_stamp_shas:
            stamp_only_identical.append({"rel": rel, "loc": sf["loc"]})
            continue
        cands = base_by_canon_rel.get(sf["canon_rel"], [])
        if cands:
            bf = cands[0]
            src_lines = normalize_stamp_text(sf["text"]).splitlines()
            base_lines = normalize_stamp_text(bf["text"]).splitlines()
            diff_lines = list(difflib.unified_diff(base_lines, src_lines, lineterm=""))
            hunks = sum(1 for ln in diff_lines if ln.startswith("@@"))
            divergent.append(
                {
                    "src_rel": rel,
                    "base_rel": bf["rel"],
                    "src_loc": sf["loc"],
                    "base_loc": bf["loc"],
                    "loc_delta": sf["loc"] - bf["loc"],
                    "diff_hunks": hunks,
                }
            )
        else:
            src_only.append({"rel": rel, "loc": sf["loc"]})

    return {
        "src": f"{src_label}:{src_crate['pkg_name']}",
        "base": f"{base_label}:{base_crate['pkg_name']}",
        "src_files": src_crate["file_count"],
        "src_loc": src_crate["loc"],
        "base_files": base_crate["file_count"],
        "base_loc": base_crate["loc"],
        "normalized_identical_count": len(norm_identical) + len(stamp_only_identical),
        "strict_norm_identical_count": len(norm_identical),
        "stamp_only_identical_count": len(stamp_only_identical),
        "divergent_count": len(divergent),
        "src_only_count": len(src_only),
        "normalized_identical": norm_identical,
        "stamp_only_identical": stamp_only_identical,
        "divergent": divergent,
        "src_only": src_only,
    }


def collect_target_entrypoints(crate_entry: dict[str, Any]) -> tuple[list[tuple[Path, str]], list[tuple[Path, str]]]:
    """Return (runtime_entrypoints, build_entrypoints) as (abs_path, kind)."""
    cdir = crate_entry["crate_dir"]
    data = crate_entry["toml_data"]
    pkg = data.get("package", {})
    runtime_eps: list[tuple[Path, str]] = []
    build_eps: list[tuple[Path, str]] = []

    def add_if_exists(rel: str, kind: str, target_list: list[tuple[Path, str]]) -> None:
        p = (cdir / rel).resolve()
        if p.is_file():
            target_list.append((p, kind))

    # [lib]
    lib_tbl = data.get("lib")
    if isinstance(lib_tbl, dict):
        add_if_exists(lib_tbl.get("path", "src/lib.rs"), "lib", runtime_eps)
    else:
        add_if_exists("src/lib.rs", "lib", runtime_eps)

    # [[bin]] + autobins
    seen_bins: set[Path] = set()
    for b in data.get("bin", []):
        p_str = b.get("path") or f"src/bin/{b['name']}.rs"
        p = (cdir / p_str).resolve()
        if p.is_file():
            seen_bins.add(p)
            runtime_eps.append((p, "bin"))
    if pkg.get("autobins", True):
        add_if_exists("src/main.rs", "bin", runtime_eps)
        bin_dir = cdir / "src/bin"
        if bin_dir.is_dir():
            for child in sorted(bin_dir.iterdir()):
                if child.is_file() and child.suffix == ".rs" and child.resolve() not in seen_bins:
                    runtime_eps.append((child.resolve(), "bin"))
                elif child.is_dir() and (child / "main.rs").is_file():
                    runtime_eps.append(((child / "main.rs").resolve(), "bin"))

    # [[test]] + autotests
    seen_tests: set[Path] = set()
    for t in data.get("test", []):
        p_str = t.get("path") or f"tests/{t['name']}.rs"
        p = (cdir / p_str).resolve()
        if p.is_file():
            seen_tests.add(p)
            runtime_eps.append((p, "test"))
    if pkg.get("autotests", True):
        tdir = cdir / "tests"
        if tdir.is_dir():
            for child in sorted(tdir.iterdir()):
                if child.is_file() and child.suffix == ".rs" and child.resolve() not in seen_tests:
                    runtime_eps.append((child.resolve(), "test"))
                elif child.is_dir() and (child / "main.rs").is_file():
                    runtime_eps.append(((child / "main.rs").resolve(), "test"))

    # [[example]] + autoexamples
    seen_examples: set[Path] = set()
    for ex in data.get("example", []):
        p_str = ex.get("path") or f"examples/{ex['name']}.rs"
        p = (cdir / p_str).resolve()
        if p.is_file():
            seen_examples.add(p)
            runtime_eps.append((p, "example"))
    if pkg.get("autoexamples", True):
        edir = cdir / "examples"
        if edir.is_dir():
            for child in sorted(edir.iterdir()):
                if child.is_file() and child.suffix == ".rs" and child.resolve() not in seen_examples:
                    runtime_eps.append((child.resolve(), "example"))
                elif child.is_dir() and (child / "main.rs").is_file():
                    runtime_eps.append(((child / "main.rs").resolve(), "example"))

    # [[bench]] + autobenches
    seen_benches: set[Path] = set()
    for bn in data.get("bench", []):
        p_str = bn.get("path") or f"benches/{bn['name']}.rs"
        p = (cdir / p_str).resolve()
        if p.is_file():
            seen_benches.add(p)
            runtime_eps.append((p, "bench"))
    if pkg.get("autobenches", True):
        bdir = cdir / "benches"
        if bdir.is_dir():
            for child in sorted(bdir.iterdir()):
                if child.is_file() and child.suffix == ".rs" and child.resolve() not in seen_benches:
                    runtime_eps.append((child.resolve(), "bench"))

    # build.rs
    build_cfg = pkg.get("build", True)
    if build_cfg is True:
        add_if_exists("build.rs", "build", build_eps)
    elif isinstance(build_cfg, str):
        add_if_exists(build_cfg, "build", build_eps)

    return runtime_eps, build_eps


def trace_reachability(
    entrypoints: list[tuple[Path, str]],
    parsed_cache: dict[Path, tuple[str, list[tuple[str, str]]]],
    code_rust_root: Path,
) -> tuple[set[Path], set[Path], set[Path]]:
    """Trace reachable `.rs` files via mod, #[path], and include! edges.

    Returns (all_reachable, mod_reachable, include_only_reachable).
    """
    visited_states: set[tuple[Path, Path, bool]] = set()
    all_files: set[Path] = set()
    mod_files: set[Path] = set()
    include_files: set[Path] = set()
    queue: list[tuple[Path, Path, bool, str]] = []

    for ep_path, _kind in entrypoints:
        ep_res = ep_path.resolve()
        if ep_res.is_file():
            is_root = True
            queue.append((ep_res, ep_res.parent, is_root, "entrypoint"))

    while queue:
        fpath, mod_dir, is_crate_root, via = queue.pop(0)
        state = (fpath, mod_dir, is_crate_root)
        if state in visited_states or not fpath.is_file():
            continue
        visited_states.add(state)
        all_files.add(fpath)
        if via == "include":
            include_files.add(fpath)
        else:
            mod_files.add(fpath)

        if fpath not in parsed_cache:
            parsed_cache[fpath] = lex_rust_code_only(read_lf_text(fpath))
        _, events = parsed_cache[fpath]

        # Determine child directory for nested `mod sub;` declarations from this file
        # In Rust 2018+, if file is `<dir>/foo.rs` (non-root, not mod.rs/lib.rs/main.rs), child mods look under `<dir>/foo/`.
        # When #[path = "..."] explicitly placed this file, Rust looks relative to fpath.parent or fpath.stem depending on filename!
        if is_crate_root or fpath.name in ("mod.rs", "lib.rs", "main.rs"):
            base_mod_dir = fpath.parent
        else:
            base_mod_dir = fpath.parent / fpath.stem

        pending_path_attr: str | None = None
        brace_stack: list[Path | None] = []  # None for non-mod braces, Path for inline `mod name { ... }` dir
        cur_mod_dir = base_mod_dir

        for ev_kind, ev_val in events:
            if ev_kind == "path_attr":
                pending_path_attr = ev_val
            elif ev_kind == "include":
                target = (fpath.parent / ev_val).resolve()
                if target.is_file() and code_rust_root.resolve() in target.parents:
                    queue.append((target, target.parent, False, "include"))
                pending_path_attr = None
            elif ev_kind == "mod_decl":
                if pending_path_attr is not None:
                    cand = (cur_mod_dir / pending_path_attr).resolve()
                    if not cand.is_file():
                        cand = (fpath.parent / pending_path_attr).resolve()
                    if cand.is_file():
                        queue.append((cand, cand.parent, False, "path_mod"))
                else:
                    c1 = (cur_mod_dir / f"{ev_val}.rs").resolve()
                    c2 = (cur_mod_dir / ev_val / "mod.rs").resolve()
                    if c1.is_file():
                        queue.append((c1, c1.parent / c1.stem, False, "mod"))
                    if c2.is_file():
                        queue.append((c2, c2.parent, False, "mod"))
                pending_path_attr = None
            elif ev_kind == "mod_block_enter":
                if pending_path_attr is not None:
                    nxt = (cur_mod_dir / pending_path_attr).resolve()
                    if not nxt.is_dir():
                        nxt = (fpath.parent / pending_path_attr).resolve()
                else:
                    nxt = cur_mod_dir / ev_val
                brace_stack.append(cur_mod_dir)
                cur_mod_dir = nxt
                pending_path_attr = None
            elif ev_kind == "brace_open":
                brace_stack.append(None)
                pending_path_attr = None
            elif ev_kind == "brace_close":
                if brace_stack:
                    prev = brace_stack.pop()
                    if prev is not None:
                        cur_mod_dir = prev
                pending_path_attr = None
            elif ev_kind == "semicolon":
                pending_path_attr = None

    include_only = include_files - mod_files
    return all_files, mod_files, include_only


def scan_path_pins(repo_root: Path) -> dict[str, Any]:
    scan_roots = [
        ("dag", repo_root / "dag"),
        ("operations", repo_root / "operations"),
        ("checks", repo_root / "code/rust/src/checks"),
        ("rust_tests", repo_root / "code/rust/tests"),
        ("root_workspace_toml", repo_root / "code/rust/Cargo.toml"),
    ]
    # Also note governance/rust/records intentionally holds migrated records; keep separate from runtime/dag pin check
    pins_by_bucket: dict[str, dict[str, Any]] = defaultdict(
        lambda: {"hard_pinned_sources": set(), "workspace_toml": False, "sample_paths": set()}
    )
    hard_pinned_exact: dict[str, list[str]] = defaultdict(list)

    for source_kind, target_path in scan_roots:
        if not target_path.exists():
            continue
        files = [target_path] if target_path.is_file() else [
            p for p in target_path.rglob("*") if p.is_file() and "target" not in p.relative_to(repo_root).parts
        ]
        for fp in files:
            # Skip binary/huge sqlite or compressed artifacts
            if fp.suffix in {".sqlite3", ".zip", ".pdf", ".png", ".exe", ".rlib"}:
                continue
            try:
                txt = fp.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            src_rel = fp.relative_to(repo_root).as_posix()
            for m in RE_CODE_RUST_REF.finditer(txt):
                sub = m.group(1).replace("\\", "/").rstrip(".,:;)`'\"")
                parts = sub.split("/")
                if parts[0] == "src" and len(parts) >= 2:
                    bucket = f"src/{parts[1]}"
                    if parts[1] in {"checks", "core", "runtime", "atpu", "autop", "lggr", "tools"} and len(parts) >= 3:
                        bucket = f"src/{parts[1]}/{parts[2]}"
                elif parts[0] == "tests" and len(parts) >= 2:
                    bucket = f"tests/{parts[1]}"
                else:
                    bucket = parts[0]
                rec = pins_by_bucket[bucket]
                rec["sample_paths"].add(f"code/rust/{sub}")
                if source_kind == "root_workspace_toml":
                    rec["workspace_toml"] = True
                else:
                    rec["hard_pinned_sources"].add(f"{source_kind}:{src_rel}")
                    if len(hard_pinned_exact[bucket]) < 8 and src_rel not in hard_pinned_exact[bucket]:
                        hard_pinned_exact[bucket].append(src_rel)

    summary = {}
    for bucket, info in sorted(pins_by_bucket.items()):
        hard_sources = sorted(info["hard_pinned_sources"])
        summary[bucket] = {
            "hard_pinned": len(hard_sources) > 0,
            "hard_pin_source_count": len(hard_sources),
            "sample_pin_files": hard_pinned_exact.get(bucket, []),
            "workspace_toml_ref": info["workspace_toml"],
            "distinct_code_rust_paths": len(info["sample_paths"]),
            "sample_code_rust_paths": sorted(info["sample_paths"])[:8],
        }
    return summary


def resolve_workspace_members(root_cargo: Path, rust_root: Path) -> set[Path]:
    data = parse_cargo_toml(root_cargo)
    members = data.get("workspace", {}).get("members", [])
    resolved: set[Path] = set()
    for pat in members:
        for match in rust_root.glob(pat):
            if (match / "Cargo.toml").is_file():
                resolved.add(match.resolve())
    return resolved


def run_audit(worktree_root: Path) -> dict[str, Any]:
    an_root = Path(r"C:\Users\a343o\source\repos\anomalon")
    pfp_root = Path(r"C:\Users\a343o\source\repos\proposal_fidelity_protocol_pfp")
    tfqm_rust_root = Path(r"C:\Users\a343o\source\repos\theory_of_finite_quantum_mechanics\code\rust")
    oc_rust_root = worktree_root / "code/rust"

    oc_crates, oc_manifests = discover_crates(oc_rust_root)
    an_crates, _ = discover_crates(an_root)
    pfp_crates, _ = discover_crates(pfp_root)
    tfqm_crates, _ = discover_crates(tfqm_rust_root)

    # Index crates by stem per repo
    def by_stem(crates: dict[str, dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
        m: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for c in crates.values():
            if c["stem"]:
                m[c["stem"]].append(c)
        return m

    oc_stems = by_stem(oc_crates)
    an_stems = by_stem(an_crates)
    pfp_stems = by_stem(pfp_crates)

    # 1. Three-way twin diff for all stems in oc shared with anomalon or pfp
    three_way_twins: list[dict[str, Any]] = []
    shared_stems = sorted(set(oc_stems.keys()) & (set(an_stems.keys()) | set(pfp_stems.keys())))
    for st in shared_stems:
        oc_list = oc_stems[st]
        # Prefer primary crate in oc if multiple match
        oc_primary = sorted(oc_list, key=lambda c: (0 if c["pkg_name"] != "tfqm_fixture_register_review" else 1, c["toml_rel"]))[0]
        an_c = an_stems[st][0] if st in an_stems else None
        pfp_c = pfp_stems[st][0] if st in pfp_stems else None
        entry: dict[str, Any] = {
            "stem": st,
            "oc_pkg": oc_primary["pkg_name"],
            "oc_dir": oc_primary["dir_rel"],
            "oc_files": oc_primary["file_count"],
            "oc_loc": oc_primary["loc"],
        }
        if an_c:
            d_an = diff_crate_pair(an_c, oc_primary, "anomalon", "oc")
            entry["anomalon"] = {
                "pkg": an_c["pkg_name"],
                "dir": an_c["dir_rel"],
                "files": an_c["file_count"],
                "loc": an_c["loc"],
                "strict_norm_identical": d_an["strict_norm_identical_count"],
                "stamp_only_identical": d_an["stamp_only_identical_count"],
                "norm_identical": d_an["normalized_identical_count"],
                "divergent": d_an["divergent_count"],
                "anomalon_only": d_an["src_only_count"],
                "divergent_paths": [x["src_rel"] for x in d_an["divergent"]],
                "anomalon_only_paths": [x["rel"] for x in d_an["src_only"]],
                "divergent_details": d_an["divergent"],
            }
        if pfp_c:
            d_pfp = diff_crate_pair(pfp_c, oc_primary, "pfp", "oc")
            # Also check how much of pfp matches anomalon if both exist
            pfp_extra_vs_an = None
            if an_c:
                d_pfp_an = diff_crate_pair(pfp_c, an_c, "pfp", "anomalon")
                pfp_extra_vs_an = {
                    "norm_identical_to_anomalon": d_pfp_an["normalized_identical_count"],
                    "strict_norm_identical_to_anomalon": d_pfp_an["strict_norm_identical_count"],
                    "stamp_only_identical_to_anomalon": d_pfp_an["stamp_only_identical_count"],
                    "divergent_vs_anomalon": [x["src_rel"] for x in d_pfp_an["divergent"]],
                    "pfp_only_vs_anomalon": [x["rel"] for x in d_pfp_an["src_only"]],
                }
            entry["pfp"] = {
                "pkg": pfp_c["pkg_name"],
                "dir": pfp_c["dir_rel"],
                "files": pfp_c["file_count"],
                "loc": pfp_c["loc"],
                "strict_norm_identical_vs_oc": d_pfp["strict_norm_identical_count"],
                "stamp_only_identical_vs_oc": d_pfp["stamp_only_identical_count"],
                "norm_identical_vs_oc": d_pfp["normalized_identical_count"],
                "divergent_vs_oc": d_pfp["divergent_count"],
                "pfp_only_vs_oc": d_pfp["src_only_count"],
                "pfp_only_paths": [x["rel"] for x in d_pfp["src_only"]],
                "divergent_paths": [x["src_rel"] for x in d_pfp["divergent"]],
                "vs_anomalon": pfp_extra_vs_an,
            }
        three_way_twins.append(entry)

    # 2. Anomalon vs PFP shared crates not in oc (plus cross-overlap vs oc)
    an_pfp_shared_stems = sorted((set(an_stems.keys()) & set(pfp_stems.keys())) - set(oc_stems.keys()))
    an_pfp_shared: list[dict[str, Any]] = []
    for st in an_pfp_shared_stems:
        an_c = an_stems[st][0]
        pfp_c = pfp_stems[st][0]
        d_pfp_an = diff_crate_pair(pfp_c, an_c, "pfp", "anomalon")
        d_an_pfp = diff_crate_pair(an_c, pfp_c, "anomalon", "pfp")
        an_pfp_shared.append(
            {
                "stem": st,
                "anomalon_pkg": an_c["pkg_name"],
                "anomalon_files": an_c["file_count"],
                "anomalon_loc": an_c["loc"],
                "pfp_pkg": pfp_c["pkg_name"],
                "pfp_files": pfp_c["file_count"],
                "pfp_loc": pfp_c["loc"],
                "norm_identical": d_pfp_an["normalized_identical_count"],
                "divergent": [x["src_rel"] for x in d_pfp_an["divergent"]],
                "anomalon_only": [x["rel"] for x in d_an_pfp["src_only"]],
                "pfp_only": [x["rel"] for x in d_pfp_an["src_only"]],
            }
        )

    # Cross-overlap checks requested in Plan Step 2.2
    def cross_overlap(src_crates: list[dict[str, Any]], oc_sub_crates: list[dict[str, Any]]) -> dict[str, Any]:
        oc_norm_map: dict[str, str] = {}
        oc_canon_map: dict[str, str] = {}
        oc_basenames: dict[str, list[str]] = defaultdict(list)
        oc_total_files = 0
        for c in oc_sub_crates:
            for f in c["files"].values():
                oc_total_files += 1
                rel_oc = f["abs"].relative_to(oc_rust_root).as_posix()
                oc_norm_map[f["norm_sha"]] = rel_oc
                oc_canon_map[f["canon_rel"]] = rel_oc
                oc_basenames[f["abs"].name].append(rel_oc)
        rows = {}
        for c in src_crates:
            norm_hits = []
            canon_hits = []
            base_hits = []
            for rel, f in sorted(c["files"].items()):
                if f["norm_sha"] in oc_norm_map:
                    norm_hits.append({"src_rel": rel, "oc_path": oc_norm_map[f["norm_sha"]]})
                elif f["canon_rel"] in oc_canon_map:
                    canon_hits.append({"src_rel": rel, "oc_path": oc_canon_map[f["canon_rel"]]})
                elif f["abs"].name in oc_basenames and f["abs"].name not in {"lib.rs", "mod.rs", "main.rs", "types.rs", "error.rs", "errors.rs", "tests.rs"}:
                    base_hits.append({"src_rel": rel, "oc_paths": oc_basenames[f["abs"].name]})
            rows[c["pkg_name"]] = {
                "src_files": c["file_count"],
                "norm_sha_matches_in_oc": len(norm_hits),
                "canon_rel_matches_in_oc": len(canon_hits),
                "basename_matches_in_oc": base_hits,
                "sample_norm_hits": norm_hits[:10],
                "sample_canon_hits": canon_hits[:10],
            }
        return {"oc_files": oc_total_files, "comparisons": rows}

    cross_checks = {
        "epk_vs_lggr": cross_overlap(
            [c for c in [an_crates.get("omega_epk"), pfp_crates.get("core_epk")] if c],
            [c for c in [oc_crates.get("lggr_derivations"), oc_crates.get("lggr_evaluation")] if c],
        ),
        "prompt_civilization_vs_prompt_evolution": cross_overlap(
            [c for c in [an_crates.get("omega_prompt_civilization"), pfp_crates.get("core_prompt_civilization")] if c],
            [c for c in [oc_crates.get("engine_prompt_evolution")] if c],
        ),
        "omega_atpu_vs_oc_atpu": cross_overlap(
            [c for c in [an_crates.get("omega_atpu")] if c],
            [c for c in [oc_crates.get("omega_atpu_c5"), oc_crates.get("omega_atpu_c5_protocol"), oc_crates.get("omega_atpu_c5_firmware")] if c],
        ),
    }

    # 3. Remaining theory_of_finite_quantum_mechanics/code/rust comparison
    oc_all_rs = [
        p
        for p in sorted(oc_rust_root.rglob("*.rs"))
        if not any(part in SKIP_DIRS or part.startswith("target_") for part in p.relative_to(oc_rust_root).parts)
    ]
    oc_by_raw: dict[str, list[str]] = defaultdict(list)
    oc_by_norm: dict[str, list[str]] = defaultdict(list)
    oc_by_stamp: dict[str, list[str]] = defaultdict(list)
    oc_by_name: dict[str, list[str]] = defaultdict(list)
    for p in oc_all_rs:
        rel = p.relative_to(oc_rust_root).as_posix()
        txt = read_lf_text(p)
        oc_by_raw[hashlib.sha256(txt.encode("utf-8")).hexdigest()].append(rel)
        oc_by_norm[norm_sha256_text(txt)].append(rel)
        oc_by_stamp[stamp_sha256_text(txt)].append(rel)
        oc_by_name[p.name].append(rel)

    tfqm_files = [
        p
        for p in sorted(tfqm_rust_root.rglob("*.rs"))
        if not any(part in SKIP_DIRS or part.startswith("target_") for part in p.relative_to(tfqm_rust_root).parts)
    ]
    tfqm_exact_raw: list[dict[str, Any]] = []
    tfqm_exact_norm: list[dict[str, Any]] = []
    tfqm_unique_with_name_hit: list[dict[str, Any]] = []
    tfqm_unique_novel_name: list[dict[str, Any]] = []
    for p in tfqm_files:
        rel = p.relative_to(tfqm_rust_root).as_posix()
        txt = read_lf_text(p)
        loc = len(txt.splitlines())
        rsha = hashlib.sha256(txt.encode("utf-8")).hexdigest()
        nsha = norm_sha256_text(txt)
        ssha = stamp_sha256_text(txt)
        if rsha in oc_by_raw:
            tfqm_exact_raw.append({"tfqm_rel": rel, "loc": loc, "oc_matches": oc_by_raw[rsha]})
        elif nsha in oc_by_norm or ssha in oc_by_stamp:
            tfqm_exact_norm.append({"tfqm_rel": rel, "loc": loc, "oc_matches": oc_by_norm.get(nsha) or oc_by_stamp[ssha]})
        elif p.name in oc_by_name and p.name not in {"lib.rs", "mod.rs", "main.rs"}:
            tfqm_unique_with_name_hit.append({"tfqm_rel": rel, "loc": loc, "oc_same_name": oc_by_name[p.name]})
        else:
            tfqm_unique_novel_name.append({"tfqm_rel": rel, "loc": loc})

    # 4. Path-pin census
    path_pins = scan_path_pins(worktree_root)

    # 5. Internal hygiene, reachability / orphan census, duplicates, standalone workspaces, unwrap/panic/unsafe counts
    root_ws_dirs = resolve_workspace_members(oc_rust_root / "Cargo.toml", oc_rust_root)
    parsed_cache: dict[Path, tuple[str, list[tuple[str, str]]]] = {}

    ws_runtime_eps: list[tuple[Path, str]] = []
    ws_build_eps: list[tuple[Path, str]] = []
    standalone_runtime_eps: list[tuple[Path, str]] = []
    standalone_build_eps: list[tuple[Path, str]] = []

    standalone_workspaces: list[dict[str, Any]] = []
    for m in oc_manifests:
        if m["toml_rel"] == "Cargo.toml":
            continue
        cdir = m["crate_dir"]
        in_ws = cdir in root_ws_dirs
        r_eps, b_eps = collect_target_entrypoints(m)
        if in_ws:
            ws_runtime_eps.extend(r_eps)
            ws_build_eps.extend(b_eps)
        else:
            standalone_runtime_eps.extend(r_eps)
            standalone_build_eps.extend(b_eps)
        if m["is_ws"]:
            standalone_workspaces.append(
                {
                    "toml_rel": m["toml_rel"],
                    "pkg_name": m["pkg_name"],
                    "in_root_workspace": in_ws,
                    "members": m["ws_members"],
                    "direct_rs_files": m["file_count"],
                    "direct_loc": m["loc"],
                }
            )

    ws_all, ws_mod, ws_inc_only = trace_reachability(ws_runtime_eps + ws_build_eps, parsed_cache, oc_rust_root)
    st_all, st_mod, st_inc_only = trace_reachability(standalone_runtime_eps + standalone_build_eps, parsed_cache, oc_rust_root)

    all_oc_resolved = {p.resolve() for p in oc_all_rs}
    only_standalone = sorted((st_all - ws_all) & all_oc_resolved)
    orphans = sorted(all_oc_resolved - ws_all - st_all)

    orphan_by_dir: dict[str, list[str]] = defaultdict(list)
    for p in orphans:
        rel = p.relative_to(oc_rust_root).as_posix()
        parts = rel.split("/")
        bucket = "/".join(parts[:2]) if len(parts) >= 2 else parts[0]
        if len(parts) >= 3 and parts[0] == "src" and parts[1] in {"checks", "core", "runtime", "atpu", "autop", "lggr", "tools", "wdp", "spine", "po"}:
            bucket = "/".join(parts[:3])
        orphan_by_dir[bucket].append(rel)

    intra_dups = []
    for nsha, rels in sorted(oc_by_norm.items(), key=lambda kv: (-len(kv[1]), kv[1][0])):
        if len(rels) >= 2:
            intra_dups.append({"norm_sha": nsha, "count": len(rels), "paths": sorted(rels)})

    # Hygiene scan on code_only text across crates in oc_crates (workspace + non-ws Cargo.tomls)
    crate_hygiene = []
    # Map each .rs file to nearest enclosing Cargo.toml crate (preferring deepest)
    crates_with_pkg = sorted([m for m in oc_manifests if m["pkg_name"]], key=lambda m: len(m["crate_dir"].parts), reverse=True)
    for m in crates_with_pkg:
        unwraps = 0
        panics = 0
        allow_dead = 0
        unsafes = 0
        for rel, f in m["files"].items():
            fpath = f["abs"].resolve()
            if fpath not in parsed_cache:
                parsed_cache[fpath] = lex_rust_code_only(f["text"])
            code_only, _ = parsed_cache[fpath]
            unwraps += len(re.findall(r"\.\s*unwrap\s*\(", code_only))
            panics += len(re.findall(r"\bpanic\s*!", code_only))
            allow_dead += len(re.findall(r"#\s*\[\s*allow\s*\([^)]*dead_code", code_only))
            unsafes += len(re.findall(r"\bunsafe\b", code_only))
        crate_hygiene.append(
            {
                "pkg_name": m["pkg_name"],
                "dir_rel": m["dir_rel"],
                "in_root_workspace": m["crate_dir"] in root_ws_dirs,
                "files": m["file_count"],
                "loc": m["loc"],
                "unwrap": unwraps,
                "panic": panics,
                "allow_dead_code": allow_dead,
                "unsafe": unsafes,
            }
        )

    # Also count hygiene on truly unowned .rs files outside all crates
    owned_files = {f["abs"].resolve() for m in crates_with_pkg for f in m["files"].values()}
    unowned_rs = sorted(all_oc_resolved - owned_files)
    unowned_by_bucket: dict[str, int] = Counter()
    for p in unowned_rs:
        rel = p.relative_to(oc_rust_root).as_posix()
        parts = rel.split("/")
        unowned_by_bucket["/".join(parts[:2]) if len(parts) >= 2 else parts[0]] += 1

    # Anomalon-only & PFP-only crate lists
    an_only_crates = [
        {"pkg": c["pkg_name"], "dir": c["dir_rel"], "files": c["file_count"], "loc": c["loc"]}
        for st in sorted(set(an_stems.keys()) - set(oc_stems.keys()) - set(pfp_stems.keys()))
        for c in an_stems[st]
    ]
    pfp_only_crates = [
        {"pkg": c["pkg_name"], "dir": c["dir_rel"], "files": c["file_count"], "loc": c["loc"]}
        for st in sorted(set(pfp_stems.keys()) - set(oc_stems.keys()) - set(an_stems.keys()))
        for c in pfp_stems[st]
    ]

    return {
        "schema_version": "omega.golden-rust-audit.v1",
        "counts": {
            "omega_codex_total_rs": len(oc_all_rs),
            "omega_codex_reachable_root_ws": len(ws_all & all_oc_resolved),
            "omega_codex_reachable_via_include_only": len(ws_inc_only & all_oc_resolved),
            "omega_codex_reachable_only_standalone": len(only_standalone),
            "omega_codex_truly_unreferenced_orphans": len(orphans),
            "omega_codex_unowned_by_any_crate": len(unowned_rs),
            "omega_codex_intra_dup_groups": len(intra_dups),
            "standalone_workspace_manifests": len(standalone_workspaces),
            "three_way_twin_families": len(three_way_twins),
            "anomalon_pfp_shared_not_in_oc": len(an_pfp_shared),
            "anomalon_only_crates": len(an_only_crates),
            "pfp_only_crates": len(pfp_only_crates),
            "tfqm_total_rs": len(tfqm_files),
            "tfqm_exact_raw_match_in_oc": len(tfqm_exact_raw),
            "tfqm_exact_norm_match_in_oc": len(tfqm_exact_norm),
            "tfqm_unique_with_basename_hit": len(tfqm_unique_with_name_hit),
            "tfqm_unique_novel_name": len(tfqm_unique_novel_name),
        },
        "three_way_twins": three_way_twins,
        "anomalon_pfp_shared_not_in_oc": an_pfp_shared,
        "anomalon_only_crates": an_only_crates,
        "pfp_only_crates": pfp_only_crates,
        "cross_overlap_checks": cross_checks,
        "tfqm_remaining": {
            "exact_raw_matches": tfqm_exact_raw,
            "exact_norm_matches": tfqm_exact_norm,
            "unique_with_basename_hit": tfqm_unique_with_name_hit,
            "unique_novel_name": tfqm_unique_novel_name,
        },
        "path_pins": path_pins,
        "reachability": {
            "only_standalone_files": [p.relative_to(oc_rust_root).as_posix() for p in only_standalone],
            "orphan_by_dir": {k: sorted(v) for k, v in sorted(orphan_by_dir.items())},
            "unowned_by_bucket": dict(sorted(unowned_by_bucket.items())),
        },
        "intra_duplicates": intra_dups,
        "standalone_workspaces": standalone_workspaces,
        "crate_hygiene_top20_unwrap": sorted(crate_hygiene, key=lambda x: (-x["unwrap"], -x["panic"], x["pkg_name"]))[:20],
        "crate_hygiene_top20_unsafe": [x for x in sorted(crate_hygiene, key=lambda x: (-x["unsafe"], x["pkg_name"])) if x["unsafe"] > 0][:20],
        "crate_hygiene_totals": {
            "unwrap": sum(x["unwrap"] for x in crate_hygiene),
            "panic": sum(x["panic"] for x in crate_hygiene),
            "allow_dead_code": sum(x["allow_dead_code"] for x in crate_hygiene),
            "unsafe": sum(x["unsafe"] for x in crate_hygiene),
        },
    }


def render_markdown(audit: dict[str, Any]) -> str:
    c = audit["counts"]
    lines = [
        "# Four-Repo Golden Rust Architecture & Deduplication Audit",
        "",
        "## Overview Counts",
        f"- `omega_codex/code/rust` `.rs` files: **{c['omega_codex_total_rs']}**",
        f"- Reachable from root 76-member Cargo workspace (`mod` + `#[path]` + `include!`): **{c['omega_codex_reachable_root_ws']}** (`include!`-only: **{c['omega_codex_reachable_via_include_only']}**)",
        f"- Reachable only from standalone manifests outside root workspace: **{c['omega_codex_reachable_only_standalone']}**",
        f"- Truly unreferenced orphan `.rs` files: **{c['omega_codex_truly_unreferenced_orphans']}**",
        f"- Standalone `[workspace]` manifests outside root workspace: **{c['standalone_workspace_manifests']}**",
        f"- Intra-`omega_codex` normalized duplicate groups: **{c['omega_codex_intra_dup_groups']}**",
        f"- Twin crate families (`omega_codex` vs `anomalon` / `pfp`): **{c['three_way_twin_families']}**",
        f"- Shared `anomalon` + `pfp` crates not in `omega_codex`: **{c['anomalon_pfp_shared_not_in_oc']}**",
        f"- Remaining `theory_of_finite_quantum_mechanics/code/rust` (`.rs` total **{c['tfqm_total_rs']}**): raw match **{c['tfqm_exact_raw_match_in_oc']}**, norm match **{c['tfqm_exact_norm_match_in_oc']}**, unique w/ basename collision **{c['tfqm_unique_with_basename_hit']}**, novel unique **{c['tfqm_unique_novel_name']}**",
        "",
        "## 1. Twin Families (`omega_codex` vs `anomalon` vs `pfp`)",
        "| Stem | OC Files/LOC | Anomalon (ident / div / only) | PFP (ident_oc / div_oc / only_oc / only_vs_an) |",
        "|---|---:|---|---|",
    ]
    for t in audit["three_way_twins"]:
        an_s = "-"
        if "anomalon" in t:
            a = t["anomalon"]
            an_s = f"{a['files']}f ({a['norm_identical']} / {a['divergent']} / {a['anomalon_only']})"
        pfp_s = "-"
        if "pfp" in t:
            p = t["pfp"]
            v = len(p["vs_anomalon"]["pfp_only_vs_anomalon"]) if p["vs_anomalon"] else "-"
            pfp_s = f"{p['files']}f ({p['norm_identical_vs_oc']} / {p['divergent_vs_oc']} / {p['pfp_only_vs_oc']} / {v})"
        lines.append(f"| `{t['stem']}` | {t['oc_files']}f / {t['oc_loc']}L | {an_s} | {pfp_s} |")

    lines.extend(["", "## 2. Anomalon + PFP Shared (Absent from `omega_codex`)", "| Stem | Anomalon | PFP | Norm Identical | Divergent | Anomalon-Only | PFP-Only |", "|---|---:|---:|---:|---:|---:|---:|"])
    for s in audit["anomalon_pfp_shared_not_in_oc"]:
        lines.append(
            f"| `{s['stem']}` | {s['anomalon_files']}f / {s['anomalon_loc']}L | {s['pfp_files']}f / {s['pfp_loc']}L | {s['norm_identical']} | {len(s['divergent'])} | {len(s['anomalon_only'])} | {len(s['pfp_only'])} |"
        )

    lines.extend(["", "## 3. Remaining TFQM Unique Files", f"Total unique files not matching `omega_codex` raw or normalized SHA-256: **{c['tfqm_unique_with_basename_hit'] + c['tfqm_unique_novel_name']}**"])
    for item in audit["tfqm_remaining"]["unique_with_basename_hit"]:
        lines.append(f"- `{item['tfqm_rel']}` ({item['loc']}L) — basename also in OC: {', '.join(item['oc_same_name'])}")
    for item in audit["tfqm_remaining"]["unique_novel_name"]:
        lines.append(f"- `{item['tfqm_rel']}` ({item['loc']}L) — novel basename")

    lines.extend(["", "## 4. Hard-Pinned `code/rust` Path Buckets"])
    for bucket, info in audit["path_pins"].items():
        if info["hard_pinned"]:
            lines.append(f"- `{bucket}`: **{info['hard_pin_source_count']}** hard-pin sources (e.g. {', '.join(info['sample_pin_files'][:3])})")

    lines.extend(["", "## 5. Truly Unreferenced Orphan `.rs` Files by Dir"])
    for d, files in audit["reachability"]["orphan_by_dir"].items():
        lines.append(f"- `{d}`: **{len(files)}** files (e.g. {', '.join(files[:4])})")

    return "\n".join(lines) + "\n"


def main() -> int:
    worktree_root = Path(__file__).resolve().parents[2]
    audit = run_audit(worktree_root)
    manifests_dir = worktree_root / "governance/rust/manifests"
    manifests_dir.mkdir(parents=True, exist_ok=True)
    json_path = manifests_dir / "golden_rust_audit.json"
    md_path = manifests_dir / "golden_rust_audit.md"
    json_path.write_bytes((json.dumps(audit, indent=2) + "\n").encode("utf-8"))
    md_path.write_bytes(render_markdown(audit).encode("utf-8"))

    c = audit["counts"]
    print("=== COUNTS ===")
    for k, v in c.items():
        print(f"  {k}: {v}")

    print("\n=== TWIN FAMILIES SUMMARY (anomalon/pfp diffs vs oc) ===")
    for t in audit["three_way_twins"]:
        a = t.get("anomalon")
        p = t.get("pfp")
        a_str = f"an={a['files']}f(id={a['norm_identical']},div={a['divergent']},only={a['anomalon_only']})" if a else "an=-"
        p_str = (
            f"pfp={p['files']}f(id_oc={p['norm_identical_vs_oc']},div_oc={p['divergent_vs_oc']},only_oc={p['pfp_only_vs_oc']},only_an={len(p['vs_anomalon']['pfp_only_vs_anomalon']) if p['vs_anomalon'] else '-'},div_an={len(p['vs_anomalon']['divergent_vs_anomalon']) if p['vs_anomalon'] else '-'})"
            if p
            else "pfp=-"
        )
        print(f"  {t['stem']:26s} oc={t['oc_files']:3d}f | {a_str:34s} | {p_str}")

    print("\n=== ANOMALON+PFP SHARED (NOT IN OC) ===")
    for s in audit["anomalon_pfp_shared_not_in_oc"]:
        print(f"  {s['stem']:26s} an={s['anomalon_files']:3d}f pfp={s['pfp_files']:3d}f ident={s['norm_identical']:3d} div={len(s['divergent']):2d} an_only={len(s['anomalon_only']):2d} pfp_only={len(s['pfp_only']):2d}")

    print("\n=== CROSS OVERLAPS ===")
    for name, res in audit["cross_overlap_checks"].items():
        print(f"  {name} (oc_files={res['oc_files']}): { {k: (v['src_files'], v['norm_sha_matches_in_oc'], v['canon_rel_matches_in_oc'], len(v['basename_matches_in_oc'])) for k, v in res['comparisons'].items()} }")

    print("\n=== HARD-PINNED BUCKETS ===")
    for bucket, info in audit["path_pins"].items():
        if info["hard_pinned"]:
            print(f"  {bucket:28s} pins={info['hard_pin_source_count']:4d} samples={info['sample_pin_files'][:2]}")

    print("\n=== TRULY UNREFERENCED ORPHANS BY DIR ===")
    for d, files in audit["reachability"]["orphan_by_dir"].items():
        print(f"  {d:32s} {len(files):4d}  ({files[:3]})")

    print("\n=== UNOWNED BY ANY CARGO.TOML BUCKET ===")
    for d, cnt in audit["reachability"]["unowned_by_bucket"].items():
        print(f"  {d:32s} {cnt:4d}")

    print("\n=== STANDALONE WORKSPACES ===")
    for sw in audit["standalone_workspaces"]:
        print(f"  {sw['toml_rel']:48s} pkg={sw['pkg_name']} in_ws={sw['in_root_workspace']} rs={sw['direct_rs_files']}")

    print("\n=== HYGIENE TOTALS ===")
    print(" ", audit["crate_hygiene_totals"])
    print("  Top 10 unwrap crates:", [(x["pkg_name"], x["unwrap"], x["panic"]) for x in audit["crate_hygiene_top20_unwrap"][:10]])
    print("  Unsafe crates:", [(x["pkg_name"], x["unsafe"]) for x in audit["crate_hygiene_top20_unsafe"][:10]])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
