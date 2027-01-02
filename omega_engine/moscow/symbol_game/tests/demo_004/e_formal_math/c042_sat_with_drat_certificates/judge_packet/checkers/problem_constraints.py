# AuthorityEffect: None.
"""Direct certificate predicates, independent of CNF encoding and search.

Relocated unchanged from reference_solver.family_solvers; no search, model
decoding or second judge is shared here. The old module re-exports this API.
"""

from __future__ import annotations

from typing import Any, Dict, Set, Tuple


def check_coloring_solution(case: Dict[str, Any], solution: Dict[str, Any]) -> Tuple[bool, str]:
    """Problem-level check for graph colouring."""
    n = case["n"]
    k = case["k"]
    edges = case["edges"]
    colours = solution.get("colour")
    if not isinstance(colours, list) or len(colours) != n:
        return False, f"Expected colour list of length {n}, got {colours}"

    for u, c in enumerate(colours):
        if type(c) is not int:
            return False, f"Vertex {u} colour is not strict int: {type(c)}"
        if c < 0 or c >= k:
            return False, f"Vertex {u} colour {c} out of range [0, {k - 1}]"

    for u, v in edges:
        if colours[u] == colours[v]:
            return False, f"Edge ({u}, {v}) monochromatic with colour {colours[u]}"

    return True, "Valid graph colouring"


def check_php_solution(case: Dict[str, Any], solution: Dict[str, Any]) -> Tuple[bool, str]:
    p = case["pigeons"]
    h = case["holes"]
    blocked_set = {tuple(b) for b in case.get("blocked", [])}
    assignment = solution.get("assignment")
    if not isinstance(assignment, list) or len(assignment) != p:
        return False, f"Expected assignment list of length {p}, got {assignment}"

    seen_holes = set()
    for pigeon, hole in enumerate(assignment):
        if type(hole) is not int:
            return False, f"Pigeon {pigeon} hole is not strict int: {type(hole)}"
        if hole < 0 or hole >= h:
            return False, f"Pigeon {pigeon} hole {hole} out of range [0, {h - 1}]"
        if (pigeon, hole) in blocked_set:
            return False, f"Pigeon {pigeon} placed in blocked hole {hole}"
        if hole in seen_holes:
            return False, f"Two pigeons assigned to hole {hole}"
        seen_holes.add(hole)

    return True, "Valid PHP assignment"


def check_latin_square_solution(case: Dict[str, Any], solution: Dict[str, Any]) -> Tuple[bool, str]:
    order = case["order"]
    prefilled = case.get("prefilled", [])
    grid = solution.get("grid")
    if not isinstance(grid, list) or len(grid) != order:
        return False, f"Expected grid of {order} rows, got {grid}"

    for r in range(order):
        row = grid[r]
        if not isinstance(row, list) or len(row) != order:
            return False, f"Row {r} invalid"
        row_vals = set()
        for c, v in enumerate(row):
            if type(v) is not int:
                return False, f"Cell ({r}, {c}) is not strict int"
            if v < 0 or v >= order:
                return False, f"Cell ({r}, {c}) value {v} out of range [0, {order - 1}]"
            row_vals.add(v)
        if len(row_vals) != order:
            return False, f"Row {r} has duplicate values"

    for c in range(order):
        col_vals = {grid[r][c] for r in range(order)}
        if len(col_vals) != order:
            return False, f"Col {c} has duplicate values"

    for r, c, v in prefilled:
        if grid[r][c] != v:
            return False, f"Prefilled cell ({r}, {c}) expected {v}, got {grid[r][c]}"

    return True, "Valid Latin Square completion"


def check_tseitin_solution(case: Dict[str, Any], solution: Dict[str, Any]) -> Tuple[bool, str]:
    vertices = case["vertices"]
    edges = case["edges"]
    charges = case["charges"]
    vals = solution.get("edge_values")
    if not isinstance(vals, list) or len(vals) != len(edges):
        return False, f"Expected edge_values of length {len(edges)}, got {vals}"

    for idx, v in enumerate(vals):
        if type(v) is not int:
            return False, f"Edge {idx} value is not strict int"
        if v not in {0, 1}:
            return False, f"Edge {idx} value {v} not in {{0, 1}}"

    incident = {v: [] for v in range(vertices)}
    for e_idx, (u, v) in enumerate(edges):
        incident[u].append(e_idx)
        incident[v].append(e_idx)

    for v in range(vertices):
        parity_sum = sum(vals[e] for e in incident[v]) % 2
        if parity_sum != (charges[v] % 2):
            return (
                False,
                f"Vertex {v} parity check failed: got {parity_sum}, expected {charges[v] % 2}",
            )

    return True, "Valid Tseitin parity solution"


def check_tiling_solution(case: Dict[str, Any], solution: Dict[str, Any]) -> Tuple[bool, str]:
    rows = case["rows"]
    cols = case["cols"]
    tiles = case["tiles"]
    blocked_set = {tuple(b) for b in case.get("blocked", [])}
    selected = solution.get("selected_tiles")
    if not isinstance(selected, list):
        return False, "selected_tiles must be a list"

    covered: Set[Tuple[int, int]] = set()
    for t_idx in selected:
        if type(t_idx) is not int:
            return False, f"Tile index {t_idx} is not strict int"
        if t_idx < 0 or t_idx >= len(tiles):
            return False, f"Tile index {t_idx} out of range"
        for r, c in tiles[t_idx]:
            if (r, c) in blocked_set:
                return False, f"Tile {t_idx} covers blocked square ({r}, {c})"
            if (r, c) in covered:
                return False, f"Square ({r}, {c}) covered multiple times"
            covered.add((r, c))

    expected_cells = {(r, c) for r in range(rows) for c in range(cols) if (r, c) not in blocked_set}
    if covered != expected_cells:
        missing = expected_cells - covered
        return False, f"Tiling incomplete: {len(missing)} squares uncovered"

    return True, "Valid exact cover tiling"


def check_problem_solution(case: Dict[str, Any], solution: Dict[str, Any]) -> Tuple[bool, str]:
    """Unified problem-level checker dispatcher."""
    fam = case.get("family")
    if fam == "coloring":
        return check_coloring_solution(case, solution)
    elif fam == "php":
        return check_php_solution(case, solution)
    elif fam == "latin_square":
        return check_latin_square_solution(case, solution)
    elif fam == "tseitin":
        return check_tseitin_solution(case, solution)
    elif fam == "tiling":
        return check_tiling_solution(case, solution)
    else:
        return False, f"Unknown problem family: {fam}"
