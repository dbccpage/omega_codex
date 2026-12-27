"""Component-boundary report for module paths.

AuthorityEffect: None.

``display`` joins component text with ``.`` and forgets quoting.
``parent`` drops the last component and fixes the empty path.
The five-path witness matches
``atlas/papers/000_anomalon_cosmos/ANA-667-ALEPH-IR/lean4/ComponentBoundary.lean``
and the production crate ``src/alephir``. This module does not replace
``canon_module``.
"""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, eq=False)
class Component:
    text: str
    quoted: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.text, self.quoted) == (other.text, other.quoted)

    def __hash__(self) -> int:
        return hash((type(self), self.text, self.quoted))

    @staticmethod
    def plain(text: str) -> "Component":
        return Component(text, False)

    @staticmethod
    def quoted_text(text: str) -> "Component":
        return Component(text, True)


def display(path: tuple[Component, ...]) -> str:
    return ".".join(component.text for component in path)


def parent(path: tuple[Component, ...]) -> tuple[Component, ...]:
    return path[:-1]


def stable(left: tuple[Component, ...], right: tuple[Component, ...]) -> bool:
    bound = max(len(left), len(right))
    current_left, current_right = left, right
    for _ in range(bound + 1):
        if display(current_left) != display(current_right):
            return False
        current_left = parent(current_left)
        current_right = parent(current_right)
    return True


def display_class_count(paths: tuple[tuple[Component, ...], ...]) -> int:
    return len({display(path) for path in paths})


def stable_class_count(paths: tuple[tuple[Component, ...], ...]) -> int:
    parent_of = list(range(len(paths)))

    def find(index: int) -> int:
        while parent_of[index] != index:
            parent_of[index] = parent_of[parent_of[index]]
            index = parent_of[index]
        return index

    for i in range(len(paths)):
        for j in range(i + 1, len(paths)):
            if stable(paths[i], paths[j]):
                parent_of[find(i)] = find(j)
    return len({find(i) for i in range(len(paths))})


def witness_paths() -> tuple[tuple[Component, ...], ...]:
    return (
        (),
        (Component.plain("A"),),
        (Component.plain("A"), Component.plain("B")),
        (Component.plain("A"), Component.plain("B"), Component.plain("C")),
        (Component.plain("A"), Component.quoted_text("B.C")),
    )
