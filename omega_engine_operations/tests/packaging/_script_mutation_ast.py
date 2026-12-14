"""Bounded R48 Python census; parses source, never imports an estate script.

Supported safety witnesses are an unchanged default-false ``apply`` parameter,
strict bool validation, a positive branch/early plan return, and pytest tmp_path
fixture provenance in undecorated tests with literal non-traversing children. Unproved mutation seams
are findings. A module-level text write outside that apply branch is a finding.
Sibling-temp publication is informational, NOT non-clobber proof.
Validation helpers must validate as their first unconditional statement.
This is not general Python control-flow or shell-language verification.
"""

from __future__ import annotations

import ast
import os
import stat
import subprocess
from dataclasses import dataclass
from pathlib import Path, PurePosixPath, PureWindowsPath
from typing import Callable, Iterator, Mapping


@dataclass(frozen=True)
class Finding:
    path: str
    line: int
    code: str
    detail: str


@dataclass(frozen=True)
class AuditReport:
    python_files: tuple[str, ...]
    findings: tuple[Finding, ...]
    operations: tuple[Finding, ...]
    non_python_executables: tuple[tuple[str, str], ...] = ()
    unsupported_executables: tuple[str, ...] = ()


Binding = tuple[str, str]
UNKNOWN: Binding = ("unknown", "")
MAX_SOURCE_BYTES = 1024 * 1024
PATH_TYPES = {"pathlib.Path", "pathlib.PurePath", "pathlib.PurePosixPath", "pathlib.PureWindowsPath"}
DELETE_NAMES = {"shutil.rmtree", "shutil.move", "os.unlink", "os.remove", "os.rmdir", "os.removedirs", "os.rename", "os.replace"}
DELETE_NAMES |= {prefix + "." + method for prefix in ("pathlib.Path", "bound") for method in ("unlink", "rmdir", "rename", "replace")}
DELETE_NAMES |= {"unproven." + method for method in ("rmtree", "move", "unlink", "rmdir", "rename")}
TEXT_WRITE_ATTRS = {"write", "writelines", "write_text", "write_bytes"}


def _callee(node: ast.AST) -> str:
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        return node.attr
    return ""


def _literal_open_mode(call: ast.Call) -> str | None:
    mode: ast.AST | None = call.args[1] if len(call.args) >= 2 else None
    for keyword in call.keywords:
        if keyword.arg == "mode":
            mode = keyword.value
    if isinstance(mode, ast.Constant) and isinstance(mode.value, str):
        return mode.value
    return None


def _is_text_write(call: ast.Call) -> bool:
    name = _callee(call.func)
    if name in TEXT_WRITE_ATTRS:
        return True
    if name != "open":
        return False
    mode = _literal_open_mode(call)
    return mode is not None and any(flag in mode for flag in "wax+")


class _ModuleLevelTextWrites(ast.NodeVisitor):
    """Text writes evaluated while importing a module, outside any function body.

    Function and lambda bodies are not import-time. Their defaults and
    decorators are. A supported apply branch exists only inside a function,
    so every hit here is outside that branch.
    """

    def __init__(self) -> None:
        self.found: list[ast.Call] = []

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        for header in node.decorator_list + node.args.defaults:
            self.visit(header)
        for header in node.args.kw_defaults:
            if header is not None:
                self.visit(header)

    visit_AsyncFunctionDef = visit_FunctionDef

    def visit_Lambda(self, node: ast.Lambda) -> None:
        for header in node.args.defaults:
            self.visit(header)
        for header in node.args.kw_defaults:
            if header is not None:
                self.visit(header)

    def visit_Call(self, node: ast.Call) -> None:
        if _is_text_write(node):
            self.found.append(node)
        self.generic_visit(node)


def _module_level_text_writes(tree: ast.AST) -> list[ast.Call]:
    visitor = _ModuleLevelTextWrites()
    visitor.visit(tree)
    return visitor.found


def _absolute(value: str) -> bool:
    return PureWindowsPath(value).is_absolute() or PurePosixPath(value).is_absolute()


def _relative(value: str) -> bool:
    return bool(value) and not _absolute(value) and not PureWindowsPath(value).drive and ".." not in value.replace("\\", "/").split("/")


def _value(node: ast.AST | None, env: Mapping[str, Binding]) -> Binding:
    if isinstance(node, ast.Name):
        return env.get(node.id, ("symbol", "open") if node.id == "open" else UNKNOWN)
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return "string", node.value
    if isinstance(node, ast.Attribute):
        kind, text = _value(node.value, env)
        if kind in {"path", "temp", "stage"} and node.attr in {"unlink", "rmdir", "rename", "replace"}:
            return "symbol", "bound." + node.attr
        if kind == "unknown" and node.attr in {"rmtree", "move", "unlink", "rmdir", "rename"}:
            return "symbol", "unproven." + node.attr
        return ("symbol", text + "." + node.attr) if kind == "symbol" else UNKNOWN
    if isinstance(node, ast.BinOp):
        left, right = _value(node.left, env), _value(node.right, env)
        if isinstance(node.op, ast.Add) and left[0] == right[0] == "string":
            return "string", left[1] + right[1]
        if isinstance(node.op, ast.Div) and left[0] in {"path", "temp"}:
            return ("temp", "") if left[0] == "temp" and right[0] == "string" and _relative(right[1]) else ("path", "")
    if isinstance(node, ast.Call):
        symbol = _value(node.func, env)[1]
        if symbol in PATH_TYPES:
            return "path", ""
        if isinstance(node.func, ast.Attribute):
            receiver = node.func.value
            if node.func.attr == "with_name" and len(node.args) == 1:
                expected = ast.BinOp(ast.Attribute(receiver, "name", ast.Load()), ast.Add(), ast.Constant(".tmp"))
                if ast.dump(node.args[0]) == ast.dump(expected):
                    return "stage", ast.dump(receiver)
            if node.func.attr in {"resolve", "absolute", "with_name", "with_suffix"} and _value(receiver, env)[0] in {"path", "temp"}:
                return "path", ""
        if isinstance(node.func, ast.Name) and node.func.id == "getattr" and len(node.args) >= 2:
            owner, member = _value(node.args[0], env), _value(node.args[1], env)
            if owner[0] == "symbol" and member[0] == "string":
                return "symbol", owner[1] + "." + member[1]
            if member[0] == "string" and member[1] in {"unlink", "rmdir", "rename", "replace"}:
                return "symbol", "bound." + member[1]
    return UNKNOWN


def _scope_nodes(tree: ast.AST) -> Iterator[ast.AST]:
    """Walk one lexical scope, not nested function/class/lambda bodies."""
    yield tree
    for child in ast.iter_child_nodes(tree):
        if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            yield child
        else:
            yield from _scope_nodes(child)


def _imports(tree: ast.AST, module: str) -> dict[str, Binding]:
    env: dict[str, Binding] = {}
    def bind(name: str, symbol: str) -> None:
        previous = env.get(name)
        if previous is None or previous == ("symbol", symbol):
            env[name] = ("symbol", symbol)
        elif previous[0] == "symbol" and (previous[1].endswith("." + symbol) or symbol.endswith("." + previous[1])):
            env[name] = ("symbol", max(previous[1], symbol, key=len))
        else:
            env[name] = ("ambiguous", name)
    for node in _scope_nodes(tree):
        if isinstance(node, ast.Import):
            for item in node.names:
                bind(item.asname or item.name.split(".")[0], item.name if item.asname else item.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            prefix = (module.rpartition(".")[0] + "." if node.level else "") + (node.module or "")
            for item in node.names:
                bind(item.asname or item.name, prefix + "." + item.name)
    return env


def _shadowed_builtins(tree: ast.AST) -> dict[str, Binding]:
    reserved = {"type", "bool", "TypeError"}
    return {name: UNKNOWN for node in _scope_nodes(tree) for name in [node.id if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)) else node.arg if isinstance(node, ast.arg) else node.name if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.ExceptHandler)) else None] if name in reserved}


def _module_scope(tree: ast.Module, module: str) -> dict[str, Binding]:
    env = _imports(tree, module)
    env.update({node.name: ("symbol", module + "." + node.name) for node in tree.body if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))})
    for node in tree.body:
        if isinstance(node, (ast.Assign, ast.AnnAssign)):
            for target in node.targets if isinstance(node, ast.Assign) else [node.target]:
                if isinstance(target, ast.Name):
                    env[target.id] = _value(node.value, env)
    env.update(_shadowed_builtins(tree))
    return env


def _validating_call(node: ast.AST | None, env: Mapping[str, Binding], validators: set[str], positions: Mapping[str, int]) -> bool:
    if not isinstance(node, ast.Call) or _value(node.func, env)[1] not in validators:
        return False
    arguments = [kw.value for kw in node.keywords if kw.arg == "apply"]
    position = positions.get(_value(node.func, env)[1])
    if position is not None and len(node.args) > position:
        arguments.append(node.args[position])
    return any(isinstance(argument, ast.Name) and argument.id == "apply" for argument in arguments)


def _bool_check(node: ast.AST, env: Mapping[str, Binding]) -> bool:
    if any(name in env for name in ("type", "bool", "TypeError")):
        return False
    if not isinstance(node, ast.If) or not node.body or not isinstance(node.body[0], ast.Raise):
        return False
    return ast.dump(node.test) == ast.dump(ast.parse("type(apply) is not bool", mode="eval").body) and isinstance(node.body[0].exc, ast.Call) and isinstance(node.body[0].exc.func, ast.Name) and node.body[0].exc.func.id == "TypeError"


def _exits(body: list[ast.stmt]) -> bool:
    return bool(body) and isinstance(body[-1], (ast.Return, ast.Raise))


def _default_false(fn: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    args = fn.args
    defaults = dict(zip((arg.arg for arg in (args.posonlyargs + args.args)[-len(args.defaults):]), args.defaults)) if args.defaults else {}
    defaults.update(zip((arg.arg for arg in args.kwonlyargs), args.kw_defaults))
    value = defaults.get("apply")
    unchanged = not any(isinstance(node, ast.Name) and node.id == "apply" and isinstance(node.ctx, (ast.Store, ast.Del)) for node in ast.walk(fn))
    return unchanged and isinstance(value, ast.Constant) and value.value is False


def _required_arguments(fn: ast.FunctionDef | ast.AsyncFunctionDef) -> set[str]:
    positional = fn.args.posonlyargs + fn.args.args
    return {arg.arg for arg in positional[:len(positional) - len(fn.args.defaults)]} | {arg.arg for arg, default in zip(fn.args.kwonlyargs, fn.args.kw_defaults) if default is None}


def _fixture_name(fn: ast.FunctionDef, env: Mapping[str, Binding]) -> str | None:
    for decorator in fn.decorator_list:
        if _value(decorator.func if isinstance(decorator, ast.Call) else decorator, env)[1] == "pytest.fixture":
            for keyword in decorator.keywords if isinstance(decorator, ast.Call) else ():
                if keyword.arg == "name":
                    return keyword.value.value if isinstance(keyword.value, ast.Constant) and isinstance(keyword.value.value, str) else ""
            return fn.name
    return None


def audit_sources(sources: Mapping[str, str]) -> AuditReport:
    """Analyse supplied tracked-source bytes without importing/executing them."""
    findings: list[Finding] = []
    operations: list[Finding] = []
    trees: dict[str, ast.Module] = {}
    files = tuple(sorted(path for path in sources if path.endswith(".py")))
    if not files:
        findings.append(Finding("scripts/;tools/", 0, "EMPTY_PYTHON_ESTATE", "No tracked Python sources"))
    for path in files:
        try:
            if sources[path].startswith("\ufeff") or len(sources[path].encode("utf-8")) > MAX_SOURCE_BYTES:
                raise ValueError("UTF-8 without BOM, at most 1 MiB, required")
            trees[path] = ast.parse(sources[path], filename=path)
        except (SyntaxError, ValueError, UnicodeError, RecursionError) as error:
            findings.append(Finding(path, getattr(error, "lineno", 0) or 0, "SOURCE_PARSE_ERROR", str(error)))
    validators: set[str] = set()
    apply_positions: dict[str, int] = {}
    summaries: list[tuple[ast.stmt, dict[str, Binding], set[str]]] = []
    for path, tree in trees.items():
        module = path[:-3].replace("/", ".")
        scope = _module_scope(tree, module)
        for node in tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for index, arg in enumerate(node.args.posonlyargs + node.args.args):
                    if arg.arg == "apply":
                        for prefix in (module, module.rsplit(".", 1)[-1]):
                            apply_positions[prefix + "." + node.name] = index
            if isinstance(node, ast.FunctionDef) and not node.decorator_list and any(arg.arg == "apply" for arg in node.args.posonlyargs + node.args.args + node.args.kwonlyargs):
                body = node.body[1:] if isinstance(node.body[0], ast.Expr) and isinstance(node.body[0].value, ast.Constant) and isinstance(node.body[0].value.value, str) else node.body
                if body and not any(isinstance(n, ast.Name) and n.id == "apply" and isinstance(n.ctx, ast.Store) for n in ast.walk(node)):
                    local_scope = scope.copy()
                    local_scope.update(_imports(node, module))
                    local_scope.update({arg.arg: UNKNOWN for arg in node.args.posonlyargs + node.args.args + node.args.kwonlyargs})
                    local_scope.update(_shadowed_builtins(node))
                    summaries.append((body[0], local_scope, {module + "." + node.name, module.rsplit(".", 1)[-1] + "." + node.name}))
    # Only the first unconditional statement can certify a helper's input.
    # No try/conditional/async validation, decorators, or general CFG inference.
    previous = -1
    while previous != len(validators):
        previous = len(validators)
        for first, scope, names in summaries:
            call = first.value if isinstance(first, (ast.Expr, ast.Assign, ast.AnnAssign)) else None
            if _bool_check(first, scope) or _validating_call(call, scope, validators, apply_positions):
                validators.update(names)
    for path, tree in trees.items():
        module = path[:-3].replace("/", ".")
        env = _module_scope(tree, module)
        for name, value in _imports(tree, module).items():
            if value[0] == "ambiguous":
                findings.append(Finding(path, 0, "AMBIGUOUS_IMPORT_BINDING", name))
        fixtures: set[str] = set()
        candidates = [(fn, _fixture_name(fn, env)) for fn in ast.walk(tree) if isinstance(fn, ast.FunctionDef)]
        fixture_counts: dict[str, int] = {}
        for _, name in candidates:
            if name is not None:
                fixture_counts[name] = fixture_counts.get(name, 0) + 1
        tmp_unshadowed = "tmp_path" not in env and all(fn.name != "tmp_path" and name not in {"tmp_path", ""} for fn, name in candidates)
        for fn, fixture_name in candidates:
            if fn in tree.body and fixture_name and fixture_counts[fixture_name] == 1 and tmp_unshadowed and "tmp_path" in _required_arguments(fn):
                returns = [node for node in _scope_nodes(fn) if isinstance(node, ast.Return)]
                if returns and isinstance(fn.body[-1], ast.Return) and all(isinstance(node.value, ast.Name) and node.value.id == "tmp_path" for node in returns) and not any(isinstance(n, (ast.Yield, ast.YieldFrom)) for n in _scope_nodes(fn)) and not any(isinstance(n, ast.Name) and n.id == "tmp_path" and isinstance(n.ctx, (ast.Store, ast.Del)) for n in ast.walk(fn)):
                    fixtures.add(fixture_name)

        def emit(node: ast.AST, code: str, detail: str, *, informational: bool = False) -> None:
            (operations if informational else findings).append(Finding(path, getattr(node, "lineno", 0), code, detail))

        def expression(node: ast.AST, scope: dict[str, Binding], guarded: bool, eligible: bool, validated: bool, written: set[str]) -> None:
            for part in ast.walk(node):
                if not isinstance(part, ast.Call):
                    continue
                symbol = _value(part.func, scope)[1]
                attr = part.func.attr if isinstance(part.func, ast.Attribute) else ""
                receiver = _value(part.func.value, scope) if isinstance(part.func, ast.Attribute) else UNKNOWN
                path_api = symbol in PATH_TYPES | DELETE_NAMES | {"open", "os.chdir", "io.open"}
                for arg in part.args if path_api else ():
                    value = _value(arg, scope)
                    if value[0] == "string" and _absolute(value[1]):
                        emit(part, "ABSOLUTE_FILESYSTEM_ROOT", value[1])
                if attr == "write_text" and receiver[0] == "stage":
                    written.add(ast.dump(part.func.value))
                publication = attr == "replace" and len(part.args) == 1 and receiver == ("stage", ast.dump(part.args[0])) and ast.dump(part.func.value) in written
                mutation = symbol in DELETE_NAMES or attr in {"rmtree", "move", "unlink", "rmdir", "rename"} or (attr == "replace" and len(part.args) == 1)
                if publication:
                    emit(part, "STAGED_PUBLICATION", "Sibling .tmp was written; destination ownership/non-clobbering NOT verified", informational=True)
                elif mutation:
                    target = _value(part.args[0], scope) if symbol in DELETE_NAMES and part.args else receiver
                    temporary = target[0] == "temp" and (attr not in {"move", "rename", "replace"} and symbol not in {"shutil.move", "os.rename", "os.replace"})
                    if temporary:
                        emit(part, "TEMP_FIXTURE_CLEANUP", ast.unparse(part), informational=True)
                    elif guarded and eligible and validated:
                        emit(part, "APPLY_GUARDED_MUTATION", ast.unparse(part), informational=True)
                    else:
                        emit(part, "UNGUARDED_DESTRUCTIVE_CALL", "Supported default-false, strict-bool apply guard not proven: " + ast.unparse(part))
                if (
                    _is_text_write(part)
                    and path.replace("\\", "/").endswith("scripts/migrate_markdown_packets_to_asi_regime.py")
                    and not (guarded and eligible and validated)
                ):
                    emit(part, "UNGUARDED_TEXT_WRITE", "text write outside a default-false apply branch: " + ast.unparse(part))
                forwarded = [kw.value for kw in part.keywords if kw.arg == "apply"]
                position = apply_positions.get(symbol)
                if position is not None and len(part.args) > position:
                    forwarded.append(part.args[position])
                if any(isinstance(value, ast.Constant) and value.value is True for value in forwarded) and not (guarded and eligible and validated):
                    emit(part, "UNCONDITIONAL_APPLY_FORWARDING", ast.unparse(part))
                if isinstance(part.func, ast.Name) and part.func.id == "getattr" and part.args:
                    owner = _value(part.args[0], scope)
                    if (owner in {("symbol", "shutil"), ("symbol", "os")} or owner[0] in {"path", "temp", "stage"}) and (len(part.args) < 2 or _value(part.args[1], scope)[0] != "string"):
                        emit(part, "UNSUPPORTED_MUTATOR_DISPATCH", ast.unparse(part))

        def block(body: list[ast.stmt], scope: dict[str, Binding], eligible: bool = False, validated: bool = False, guarded: bool = False, written: set[str] | None = None, conditional: bool = False) -> tuple[bool, bool]:
            written = set() if written is None else written
            for statement in body:
                if isinstance(statement, (ast.Import, ast.ImportFrom)):
                    scope.update(_imports(statement, module))
                    continue
                if isinstance(statement, ast.ClassDef):
                    block(statement.body, scope.copy(), eligible, validated, guarded, written.copy(), True)
                    continue
                if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    headers = statement.decorator_list + statement.args.defaults
                    headers += [value for value in statement.args.kw_defaults if value is not None]
                    for header in headers:
                        expression(header, scope, guarded, eligible, validated, written)
                    continue
                if isinstance(statement, (ast.With, ast.AsyncWith)):
                    for item in statement.items:
                        expression(item.context_expr, scope, guarded, eligible, validated, written)
                    block(statement.body, scope.copy(), eligible, validated, guarded, written.copy(), True)
                    continue
                if isinstance(statement, ast.If):
                    expression(statement.test, scope, guarded, eligible, validated, written)
                    positive = isinstance(statement.test, ast.Name) and statement.test.id == "apply"
                    negative = isinstance(statement.test, ast.UnaryOp) and isinstance(statement.test.op, ast.Not) and isinstance(statement.test.operand, ast.Name) and statement.test.operand.id == "apply"
                    block(statement.body, scope.copy(), eligible, validated, guarded or positive, written.copy(), True)
                    block(statement.orelse, scope.copy(), eligible, validated, guarded or negative, written.copy(), True)
                    if _bool_check(statement, scope):
                        validated = True
                    if (negative and _exits(statement.body)) or (positive and _exits(statement.orelse)):
                        guarded = True
                    continue
                if isinstance(statement, (ast.Assign, ast.AnnAssign)):
                    if statement.value is not None:
                        expression(statement.value, scope, guarded, eligible, validated, written)
                        if _validating_call(statement.value, scope, validators, apply_positions):
                            validated = True
                    targets = statement.targets if isinstance(statement, ast.Assign) else [statement.target]
                    for target in targets:
                        if isinstance(target, ast.Name):
                            if conditional and _value(statement.value, scope)[1] in DELETE_NAMES:
                                emit(statement, "UNSUPPORTED_CONDITIONAL_MUTATOR_ALIAS", "Conditional alias binding requires control-flow analysis: " + target.id)
                            scope[target.id] = _value(statement.value, scope)
                    continue
                if isinstance(statement, ast.Expr) and isinstance(statement.value, ast.Call):
                    call = statement.value
                    if _validating_call(call, scope, validators, apply_positions):
                        validated = True
                # Scan header expressions separately; recurse into statement suites.
                for child in ast.iter_child_nodes(statement):
                    if isinstance(child, ast.expr):
                        expression(child, scope, guarded, eligible, validated, written)
                    elif isinstance(child, ast.stmt):
                        block([child], scope, eligible, validated, guarded, written, True)
                    elif isinstance(child, ast.ExceptHandler):
                        block(child.body, scope, eligible, validated, guarded, written, True)
            return validated, guarded

        block(tree.body, env.copy())
        for fn in ast.walk(tree):
            if not isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            local = env.copy()
            imports = _imports(fn, module)
            local.update(imports)
            for name, value in imports.items():
                if value[0] == "ambiguous":
                    emit(fn, "AMBIGUOUS_IMPORT_BINDING", name)
            is_test = PurePosixPath(path).name.startswith("test_") and fn.name.startswith("test_") and not fn.decorator_list
            temporary_parameters = (fixtures | ({"tmp_path"} if tmp_unshadowed else set())) & _required_arguments(fn) if is_test else set()
            for arg in fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs:
                local[arg.arg] = ("temp", "") if arg.arg in temporary_parameters else (("path", "") if _value(arg.annotation, env)[1] in PATH_TYPES else UNKNOWN)
            local.update(_shadowed_builtins(fn))
            block(fn.body, local, _default_false(fn))
        for call in _module_level_text_writes(tree):
            emit(call, "MODULE_LEVEL_TEXT_WRITE", "module-level text write outside an apply branch: " + ast.unparse(call))
    executables: list[tuple[str, str]] = []
    unsupported: list[str] = []
    for path, source in sorted(sources.items()):
        suffix = PurePosixPath(path).suffix.lower()
        if suffix != ".py" and (suffix in {".sh", ".ps1", ".bat", ".cmd", ".js", ".ts", ".rb", ".pl", ".lua", ".exe"} or source.startswith("#!")):
            language = {".sh": "shell", ".ps1": "powershell"}.get(suffix, "unsupported")
            executables.append((path, language))
            if language == "unsupported":
                unsupported.append(path)
                findings.append(Finding(path, 0, "UNSUPPORTED_EXECUTABLE_LANGUAGE", "No analyser; inventory only"))
    return AuditReport(files, tuple(findings), tuple(operations), tuple(executables), tuple(unsupported))


def _read_source(repo_root: Path, relative: PurePosixPath) -> str:
    target = repo_root.absolute()
    components = [target] + [target.joinpath(*relative.parts[:index]) for index in range(1, len(relative.parts) + 1)]
    for component in components:
        info = component.lstat()
        if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise ValueError("Linked/reparse path component refused: " + str(component))
    if not stat.S_ISREG(info.st_mode):
        raise ValueError("Tracked source is not a regular file")
    if info.st_size > MAX_SOURCE_BYTES:
        raise ValueError("Tracked source exceeds 1 MiB")
    # Bounded even if the file grows after stat. This does not claim race-free IO.
    with components[-1].open("rb") as stream:
        raw = stream.read(MAX_SOURCE_BYTES + 1)
    if len(raw) > MAX_SOURCE_BYTES:
        raise ValueError("Tracked source exceeds 1 MiB")
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError("UTF-8 BOM refused")
    return raw.decode("utf-8")


def collect_estate(repo_root: Path, *, run: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run) -> AuditReport:
    """Read the actual Git-tracked estate; collection failures are never skips."""
    env = {key: value for key, value in os.environ.items() if not key.upper().startswith("GIT_")}
    env.update(GIT_OPTIONAL_LOCKS="0", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_SYSTEM=os.devnull, GIT_CONFIG_GLOBAL=os.devnull)
    try:
        result = run(["git", "-C", str(repo_root), "ls-files", "-z", "--", "scripts", "tools"], cwd=repo_root, env=env, capture_output=True, text=True, encoding="utf-8", check=False)
    except (OSError, UnicodeError) as error:
        return AuditReport((), (Finding("scripts/;tools/", 0, "GIT_INVENTORY_FAILURE", str(error)),), ())
    if result.returncode:
        return AuditReport((), (Finding("scripts/;tools/", 0, "GIT_INVENTORY_FAILURE", result.stderr.strip()),), ())
    sources: dict[str, str] = {}
    failures: list[Finding] = []
    for path in sorted(set(result.stdout.split("\0")) - {""}):
        relative = PurePosixPath(path)
        if relative.is_absolute() or ".." in relative.parts or not relative.parts or relative.parts[0] not in {"scripts", "tools"}:
            failures.append(Finding(path, 0, "INVALID_TRACKED_PATH", "Outside scripts/tools"))
            continue
        try:
            sources[path] = _read_source(repo_root, relative)
        except (OSError, UnicodeError, ValueError) as error:
            failures.append(Finding(path, 0, "SOURCE_READ_FAILURE", str(error)))
    report = audit_sources(sources)
    return AuditReport(report.python_files, tuple(failures) + report.findings, report.operations, report.non_python_executables, report.unsupported_executables)
