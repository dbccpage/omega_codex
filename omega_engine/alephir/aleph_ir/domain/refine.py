"""Finite partition refinement (MUSE-IR-001 slice 4; spec section 3 step 6).

AuthorityEffect: None.  On a fixed finite carrier ``X`` closed under a finite
family of *total* transitions, start from the partition induced by the
protected readouts and repeatedly split blocks by the current classes of
successors until stable.

Guarantees, all checked before returning:

- The result refines the initial (readout) partition: protected readouts are
  constant on every final block.
- The result is stable: for every block and transition, all successors lie
  in a single block -- a decoder/operation on classes is well defined.
- It is the *coarsest* stable refinement of the initial partition: any
  stable refinement must refine each successive iterate (induction on
  passes: if it refines the current partition and is stable, elements it
  merges have successors it merges, hence successors in one current class,
  so it refines the next split), and the result is itself stable.
- Each strict pass adds at least one class and there are at most ``|X|``
  classes, so strict passes number at most ``|X| - b0`` where ``b0`` is the
  initial block count.  Asserted, with both counts recorded.
- Every split records a distinguishing operation sequence: a shortest word
  (BFS over element pairs) of transitions after which the two sides land in
  different *initial* blocks, i.e. a protected readout separates the
  successors.  Applying the word is the reproducible witness.

Missing transitions require an explicit policy (spec step 6): the default
``missing_policy="reject"`` refuses partial transitions; ``"self_loop"``
fills a missing image (absent key or ``None``) with the element itself and
records how many images were filled.  An image outside the carrier is
ill-typed under every policy and always rejected.
"""
from __future__ import annotations

import json
from collections import deque
from dataclasses import dataclass


def _jsonable(value):
    if isinstance(value, tuple):
        return [_jsonable(v) for v in value]
    if isinstance(value, (set, frozenset)):
        return [_jsonable(v) for v in sorted(value, key=repr)]
    if isinstance(value, dict):
        return {(k if isinstance(k, str) else repr(k)): _jsonable(v)
                for k, v in value.items()}
    if isinstance(value, list):
        return [_jsonable(v) for v in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    return repr(value)


def _carrier(X):
    X = list(X)
    seen = set()
    for x in X:
        try:
            hash(x)
        except TypeError:
            raise ValueError(f"carrier element not hashable: {x!r}") from None
        if x in seen:
            raise ValueError(f"duplicate carrier element: {x!r}")
        seen.add(x)
    return X


def _readout_table(X, fn, what):
    if hasattr(fn, "items"):
        table = dict(fn.items())
        missing = [x for x in X if x not in table]
        extra = [k for k in table if k not in set(X)]
        if missing:
            raise ValueError(f"{what} is partial; missing {missing!r}")
        if extra:
            raise ValueError(f"{what} has keys outside the carrier: {extra!r}")
    elif callable(fn):
        table = {x: fn(x) for x in X}
    else:
        raise ValueError(f"{what} must be a mapping or callable")
    for x, value in table.items():
        try:
            hash(value)
        except TypeError:
            raise ValueError(f"{what}({x!r}) not hashable: {value!r}") from None
    return table


def _transition_table(X, fn, name, missing_policy):
    """Total transition table, applying the missing-transition policy.

    Returns ``(table, filled_count)``.
    """
    X_set = set(X)
    raw = {}
    if hasattr(fn, "items"):
        extra = [k for k in fn if k not in X_set]
        if extra:
            raise ValueError(
                f"transition {name!r} has keys outside the carrier: {extra!r}")
        raw = {x: fn.get(x) for x in X}
    elif callable(fn):
        raw = {x: fn(x) for x in X}
    else:
        raise ValueError(f"transition {name!r} must be a mapping or callable")
    table, filled = {}, 0
    for x in X:
        value = raw[x]
        if value is None:
            if missing_policy == "reject":
                raise ValueError(
                    f"transition {name!r} is partial (no image for {x!r}); "
                    "supply a total transition or missing_policy='self_loop'")
            value = x
            filled += 1
        if value not in X_set:
            raise ValueError(
                f"transition {name!r}({x!r}) = {value!r} lies outside the "
                "carrier; the test set must be closed under transitions")
        table[x] = value
    return table, filled


def initial_partition_from_readouts(X, readouts):
    """Blocks of equal readout tuple, in carrier order."""
    tables = [_readout_table(X, fn, f"readout {name!r}")
              for name, fn in (readouts or {}).items()]
    blocks, index = [], {}
    for x in X:
        key = tuple(table[x] for table in tables)
        if key not in index:
            index[key] = len(blocks)
            blocks.append([])
        blocks[index[key]].append(x)
    return blocks


def _validate_partition(X, partition):
    blocks = [list(block) for block in partition]
    flat = [x for block in blocks for x in block]
    if any(not block for block in blocks):
        raise ValueError("initial partition has an empty block")
    if len(flat) != len(X) or set(flat) != set(X):
        raise ValueError("initial partition is not a partition of the carrier")
    order = {x: i for i, x in enumerate(X)}
    blocks = [sorted(block, key=order.__getitem__) for block in blocks]
    blocks.sort(key=lambda block: order[block[0]])
    return blocks


def block_index(partition):
    return {x: i for i, block in enumerate(partition) for x in block}


def is_stable(partition, transitions):
    """Every block's successors under every transition lie in one block.

    ``transitions`` maps names to total tables (dicts) on the carrier.
    """
    index = block_index(partition)
    for table in transitions.values():
        for block in partition:
            if len({index[table[x]] for x in block}) > 1:
                return False
    return True


def refines(finer, coarser):
    """True iff every block of ``finer`` is contained in a block of ``coarser``."""
    coarse_index = block_index(coarser)
    return all(len({coarse_index[x] for x in block}) == 1 for block in finer)


def distinguishing_word(a, b, transitions, initial_index):
    """Shortest transition word after which a, b land in different initial
    blocks (BFS over pairs), or ``None`` if no word separates them.

    Returns ``(word, a_successor, b_successor)``; the empty word means the
    initial readouts already separate ``a`` and ``b``.
    """
    if initial_index[a] != initial_index[b]:
        return [], a, b
    names = list(transitions)
    queue = deque([(a, b, [])])
    seen = {(a, b)}
    while queue:
        p, q, word = queue.popleft()
        for name in names:
            p_next, q_next = transitions[name][p], transitions[name][q]
            if initial_index[p_next] != initial_index[q_next]:
                return word + [name], p_next, q_next
            if (p_next, q_next) not in seen:
                seen.add((p_next, q_next))
                queue.append((p_next, q_next, word + [name]))
    return None


@dataclass
class RefinementResult:
    partition: list                # final blocks, carrier order
    initial_partition: list
    strict_passes: int
    total_passes: int              # strict passes + final confirming pass
    bound: int                     # |X| - b0
    splits: list                   # per-split distinguishing words
    missing_filled: dict           # transition name -> filled image count
    stable: bool = True

    @property
    def block_of(self):
        return block_index(self.partition)

    @property
    def injective(self):
        return all(len(block) == 1 for block in self.partition)

    def as_dict(self):
        return _jsonable({
            "partition": self.partition,
            "initial_partition": self.initial_partition,
            "block_count": len(self.partition),
            "initial_block_count": len(self.initial_partition),
            "strict_passes": self.strict_passes,
            "total_passes": self.total_passes,
            "strict_pass_bound": self.bound,
            "injective": self.injective,
            "stable": self.stable,
            "splits": self.splits,
            "missing_filled": self.missing_filled,
            "claim": ("coarsest stable refinement of the initial partition "
                      "on this finite carrier; every stable refinement "
                      "refines it"),
        })

    def to_json(self):
        return json.dumps(self.as_dict(), indent=2, ensure_ascii=False) + "\n"


def refine_partition(X, readouts=None, transitions=None, *,
                     initial_partition=None, missing_policy="reject"):
    """Coarsest stable refinement of the readout partition under transitions.

    Supply exactly one of ``readouts`` (``{name: fn}``; empty means one
    initial block) or an explicit ``initial_partition``.  ``transitions``
    is ``{name: mapping-or-callable}``, each total on ``X`` subject to
    ``missing_policy`` (``"reject"`` default, or ``"self_loop"``).
    """
    if missing_policy not in ("reject", "self_loop"):
        raise ValueError(f"unknown missing_policy: {missing_policy!r}")
    if readouts is not None and initial_partition is not None:
        raise ValueError("supply readouts or initial_partition, not both")
    X = _carrier(X)
    if initial_partition is not None:
        partition = _validate_partition(X, initial_partition)
    else:
        partition = initial_partition_from_readouts(X, readouts or {})
    initial = [list(block) for block in partition]
    initial_index = block_index(initial)
    b0 = len(initial)
    bound = len(X) - b0

    tables, missing_filled = {}, {}
    for name, fn in (transitions or {}).items():
        tables[name], filled = _transition_table(X, fn, name, missing_policy)
        if filled:
            missing_filled[name] = filled
    names = list(tables)

    splits = []
    strict_passes = 0
    word_cache = {}
    while True:
        index = block_index(partition)
        groups, order = {}, []
        for x in X:
            signature = (index[x],) + tuple(index[tables[name][x]]
                                             for name in names)
            if signature not in groups:
                groups[signature] = []
                order.append(signature)
            groups[signature].append(x)
        new_partition = [groups[sig] for sig in order]
        if len(new_partition) == len(partition):
            partition = new_partition
            break
        strict_passes += 1
        assert strict_passes <= bound, (
            f"strict passes {strict_passes} exceed |X|-b0 = {bound}")
        # Record each parent block that split, with a distinguishing word
        # between its first sub-block and every other sub-block.
        new_index = block_index(new_partition)
        for parent in partition:
            sub_blocks = []
            seen_blocks = set()
            for x in parent:
                if new_index[x] not in seen_blocks:
                    seen_blocks.add(new_index[x])
                    sub_blocks.append(new_partition[new_index[x]])
            if len(sub_blocks) < 2:
                continue
            distinguishing = []
            left_rep = sub_blocks[0][0]
            for sub in sub_blocks[1:]:
                right_rep = sub[0]
                key = (left_rep, right_rep)
                if key not in word_cache:
                    word_cache[key] = distinguishing_word(
                        left_rep, right_rep, tables, initial_index)
                found = word_cache[key]
                assert found is not None, (
                    f"split of {parent!r} has no distinguishing word for "
                    f"{left_rep!r} vs {right_rep!r}; refinement invariant "
                    "broken")
                word, left_succ, right_succ = found
                distinguishing.append({
                    "left_rep": left_rep, "right_rep": right_rep,
                    "word": word,
                    "left_successor": left_succ,
                    "right_successor": right_succ,
                    "left_initial_block": initial_index[left_succ],
                    "right_initial_block": initial_index[right_succ],
                })
            splits.append({
                "pass": strict_passes,
                "parent_block": list(parent),
                "sub_blocks": [list(s) for s in sub_blocks],
                "distinguishing": distinguishing,
            })
        partition = new_partition

    assert strict_passes <= bound
    assert refines(partition, initial), "result must refine the initial partition"
    stable = is_stable(partition, tables)
    assert stable, "result must be stable"
    return RefinementResult(
        partition=partition, initial_partition=initial,
        strict_passes=strict_passes, total_passes=strict_passes + 1,
        bound=bound, splits=splits, missing_filled=missing_filled,
        stable=stable)


def require_split(packet, left, right):
    """Raise when ``left`` and ``right`` share a final block.

    Callers use this after deleting a generator. A missing split is a
    failed descent check, not a coarser success.
    """
    index = block_index(packet["partition"])
    if left not in index or right not in index:
        raise ValueError(f"{left!r} or {right!r} is outside the carrier")
    if index[left] == index[right]:
        raise ValueError(f"{left!r} and {right!r} were not split")


def refine_endomorphisms(carrier, report, generators):
    """Refine one total report by a declared list of total endomorphisms.

    ``generators`` is a list of ``(name, mapping-or-callable)`` pairs in
    the order that enters each successor signature. ``refine_partition``
    groups by the old block id followed by those successor block ids.
    A partial table is refused. The returned projection evaluates the
    original report. The certificate records generator words between representative
    sub-blocks for every split and marks that finite check ``CHECKED``. The check
    quantifies only over the declared carrier.
    """
    if not isinstance(generators, list):
        raise TypeError("generators must be a list in explicit order")
    transitions = {}
    ordered = []
    for item in generators:
        if not isinstance(item, tuple) or len(item) != 2:
            raise ValueError("each generator is a (name, endomorphism) pair")
        name, fn = item
        if not isinstance(name, str) or name in transitions:
            raise ValueError(f"generator name must be a new string: {name!r}")
        transitions[name] = fn
        ordered.append(name)
    # Freeze the finite tables once. The partition, projection and replay
    # must use the same observations, even for stateful callables.
    elements = _carrier(carrier)
    report_of = _readout_table(elements, report, "report")
    tables = {}
    for name in ordered:
        tables[name], _filled = _transition_table(
            elements, transitions[name], name, "reject")
    result = refine_partition(elements, readouts={"report": report_of},
                              transitions=tables)
    index = result.block_of
    quotient = {}
    for name in ordered:
        edges = []
        for block_id, block in enumerate(result.partition):
            images = {index[tables[name][x]] for x in block}
            if len(images) != 1:
                raise AssertionError(
                    f"generator {name!r} is not constant on block {block_id}")
            edges.append({"block": block_id, "successor": images.pop()})
        quotient[name] = edges
    initial_index = block_index(result.initial_partition)
    words = []
    for split in result.splits:
        for item in split["distinguishing"]:
            left, right = item["left_rep"], item["right_rep"]
            for name in item["word"]:
                left = tables[name][left]
                right = tables[name][right]
            separates = initial_index[left] != initial_index[right]
            words.append({
                "word": list(item["word"]),
                "left": item["left_rep"],
                "right": item["right_rep"],
                "separates": separates,
                "status": "CHECKED" if separates else "BLOCKED",
            })
    if any(not item["separates"] for item in words):
        raise AssertionError("a recorded distinction did not separate")
    certificate = {
        "stable": bool(result.stable and is_stable(result.partition, tables)),
        "coarse": refines(result.partition, result.initial_partition),
        "block_ids": [
            {"id": i, "members": list(block)}
            for i, block in enumerate(result.partition)
        ],
        "order": ("carrier order; signature is old block id, then "
                  "successor block ids in generator order"),
        "words": words,
        "status": "CHECKED",
        "quantifier": "declared finite carrier only",
    }
    if not certificate["stable"] or not certificate["coarse"]:
        raise AssertionError("refinement certificate failed")
    return {
        "partition": result.partition,
        "projection": [
            {"element": element, "report": report_of[element]}
            for element in elements
        ],
        "quotient_transitions": quotient,
        "splits": result.splits,
        "certificate": certificate,
    }


def llr_append_refinement(labels=(7, 8), append_label=7):
    """LLR append refinement on the minimal closed test set.

    Carrier: the length-1 values ``[7]``, ``[8]`` plus their post-append
    states ``[7, 7]``, ``[8, 7]``.  The initial partition is by partition
    word (``[7]`` and ``[8]`` merge at ``[0]``); ``append_7`` agrees with
    appending on length-1 states and is absorbing on post-append states,
    which is what makes the finite test set closed.  Refinement splits
    ``{[7], [8]}`` with distinguishing word ``[append_7]`` and ends
    injective on this test set -- the finite shadow of the general
    injectivity requirement, not a reproof of it.
    """
    from ..domain.obstruction import partition_word

    pre = [(label,) for label in labels]
    post = [seq + (append_label,) for seq in pre]
    X = pre + [seq for seq in post if seq not in pre]
    transition = {}
    for seq in X:
        transition[seq] = seq + (append_label,) if len(seq) == 1 else seq
    result = refine_partition(
        X,
        readouts={"partition_word": {seq: partition_word(seq) for seq in X}},
        transitions={f"append_{append_label}": transition})
    return X, result


def refine_partition_result(*args, **kwargs):
    """ROP wrapper returning `Result[RefinementResult, DomainError]`."""
    from ..domain.rop import DomainError, Err, Ok

    try:
        return Ok(refine_partition(*args, **kwargs))
    except (TypeError, ValueError, KeyError) as exc:
        return Err(DomainError(code="invalid-refinement-input", detail=str(exc), failure_class="F09"))
