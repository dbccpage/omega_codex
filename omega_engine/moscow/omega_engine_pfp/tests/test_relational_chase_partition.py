"""Partitions at the Anomalon public interface to the native relational chase."""

from omega_engine_pfp.domain.bounded_contexts.mathematics.normal_forms.relational import (
    FunctionalDependency,
    chase_join_dependency,
    chase_join_dependency_confluence,
)


def _cell_partition(tableau):
    cells_by_symbol = {}
    for row_index, row in enumerate(tableau):
        for attribute, symbol in row.items():
            cells_by_symbol.setdefault(symbol, set()).add((row_index, attribute))
    return frozenset(frozenset(cells) for cells in cells_by_symbol.values())


class TestNativeChaseFixpoint:
    def test_dependency_orders_reach_the_golden_fixpoint(self):
        heading = ("A", "B", "C")
        components = (("A", "B"), ("A", "C"), ("B", "C"))
        a_to_b = FunctionalDependency.from_str("A", "B")
        b_to_c = FunctionalDependency.from_str("B", "C")
        dependencies = (a_to_b, b_to_c)
        orders = ((0, 1), (1, 0))

        # A agrees on rows 0 and 1. A -> B joins row 1 to the B class {0,2}.
        # B -> C joins row 0 to the C class {1,2}. No dependency writes A.
        a_pair = frozenset({(0, "A"), (1, "A")})
        a_singleton = frozenset({(2, "A")})
        b_all = frozenset((row, "B") for row in range(3))
        c_all = frozenset((row, "C") for row in range(3))
        golden = frozenset({a_pair, a_singleton, b_all, c_all})
        for order in orders:
            ordered = [dependencies[i] for i in order]
            result = chase_join_dependency(heading, ordered, components, early_exit=False)
            assert result.is_implied is True
            assert result.steps[0].fd_applied == ordered[0]
            assert _cell_partition(result.final_tableau) == golden
        assert chase_join_dependency_confluence(heading, dependencies, components, permutations=orders) == (
            True, len(orders), [golden, golden]
        )

        # Without B -> C the original two C classes survive, even though row 1
        # becomes distinguished and yields the same implication decision.
        without_b_to_c = chase_join_dependency(heading, (a_to_b,), components, early_exit=False)
        assert without_b_to_c.is_implied is True
        assert _cell_partition(without_b_to_c.final_tableau) == frozenset(
            {a_pair, a_singleton, b_all, frozenset({(0, "C")}), frozenset({(1, "C"), (2, "C")})}
        )

    def test_initially_distinguished_row_still_reaches_the_full_fixpoint(self):
        heading = ("A", "B")
        components = (heading, ("A",))
        dependencies = (FunctionalDependency.from_str("A", "B"),)
        a_cells = frozenset({(0, "A"), (1, "A")})
        b_cells = frozenset({(0, "B"), (1, "B")})
        golden = frozenset({a_cells, b_cells})

        early = chase_join_dependency(heading, dependencies, components, early_exit=True)
        assert early.is_implied is True
        assert early.steps == ()
        assert _cell_partition(early.final_tableau) == frozenset(
            {a_cells, frozenset({(0, "B")}), frozenset({(1, "B")})}
        )
        full = chase_join_dependency(heading, dependencies, components, early_exit=False)
        assert full.is_implied is True
        assert _cell_partition(full.final_tableau) == golden
        assert chase_join_dependency_confluence(heading, dependencies, components, permutations=((0,),)) == (
            True, 1, [golden]
        )
