"""Adversarial stress-test suite for Milestone 2 Native Host Delegation Operations.

Empirically challenges the 10 delegated operations through the native host
(`omega_symbol_game` runtime action `prompt_civilization`):
1. `apply_mutation`: out-of-bounds edit indices, empty byte slices, replacement
   overlapping protected spans (assert PermissionError), zero-width insertions,
   and long texts (100KB - 1MB).
2. `allocate_reserves`: zero, negative, large populations, prime numbers (verify
   largest-remainder rounding and exact sum conservation).
3. `partition_fronts`: multi-objective candidates with identical Pareto coordinates,
   strict dominance chains, trade-offs, and empty candidate lists.
4. `reduce_selected_attempt_outcome`: all 9 priority branches, unknown/corrupted
   outcomes, and unknown expected behaviors (assert fail-closed).
5. `calculate_shortest_hop_distance`: disconnected graphs (assert ValueError),
   cyclical DAGs, direct parent-child hops, alternative path lengths.
6. Remaining operations: `calculate_evaporation_weight`, `select_precedents`,
   `pareto_replaces`, `is_migration_allowed`, `calculate_attenuation_weight`.
"""

import time
from fractions import Fraction

import pytest

from omega_engine_prompt_civilization.domain.lamarckian import (
    LamarckianMutationReceiptV1,
)
from omega_engine_prompt_civilization.domain.models import ProtectedSpanV1
from omega_engine_prompt_civilization.domain.society import (
    AggregateFitnessVectorV1,
    MigrationPolicyV1,
)
from omega_engine_prompt_civilization.ffi import get_default_host
from omega_engine_prompt_civilization.infrastructure.matching import (
    PrecedentMatcherV1,
    ReferenceTrailEvaporationCalculatorV1,
)
from omega_engine_prompt_civilization.use_cases.fitness import (
    ParetoFrontSelectorV1,
    reduce_selected_attempt_outcome,
)
from omega_engine_prompt_civilization.use_cases.forge import (
    PopulationPolicyV1,
    PromptMutationEngineV1,
)
from omega_engine_prompt_civilization.use_cases.immunity import (
    DAGHopDistanceCalculatorV1,
)


# ============================================================================
# 1. apply_mutation Stress Tests
# ============================================================================
class TestApplyMutationStress:
    @pytest.fixture
    def engine(self):
        return PromptMutationEngineV1()

    def test_out_of_bounds_start_greater_than_end(self, engine):
        """assert edit_start > edit_end raises ValueError (INDEX_OUT_OF_BOUNDS)."""
        original = b"Hello, governed prompt world!"
        with pytest.raises(ValueError) as excinfo:
            engine.apply_mutation(
                original_bytes=original,
                protected_spans=[],
                edit_start_byte=15,
                edit_end_byte=5,
                replacement_bytes=b"mutation",
            )
        assert "INDEX_OUT_OF_BOUNDS" in str(excinfo.value)

    def test_out_of_bounds_end_past_length(self, engine):
        """assert edit_end > len(original) raises ValueError (INDEX_OUT_OF_BOUNDS)."""
        original = b"Short string"
        with pytest.raises(ValueError) as excinfo:
            engine.apply_mutation(
                original_bytes=original,
                protected_spans=[],
                edit_start_byte=0,
                edit_end_byte=100,
                replacement_bytes=b"overflow",
            )
        assert "INDEX_OUT_OF_BOUNDS" in str(excinfo.value)

    def test_empty_byte_slices_insert_on_empty(self, engine):
        """Insert replacement bytes into completely empty original bytes."""
        result = engine.apply_mutation(
            original_bytes=b"",
            protected_spans=[],
            edit_start_byte=0,
            edit_end_byte=0,
            replacement_bytes=b"Genesis Prompt",
        )
        assert result == b"Genesis Prompt"

    def test_empty_replacement_deletes_slice(self, engine):
        """Empty replacement bytes cleanly deletes the edit slice."""
        original = b"Prefix DELETE_ME Suffix"
        result = engine.apply_mutation(
            original_bytes=original,
            protected_spans=[],
            edit_start_byte=7,
            edit_end_byte=17,
            replacement_bytes=b"",
        )
        assert result == b"Prefix Suffix"

    def test_both_original_and_replacement_empty(self, engine):
        """Empty original and empty replacement produces empty bytes."""
        result = engine.apply_mutation(
            original_bytes=b"",
            protected_spans=[],
            edit_start_byte=0,
            edit_end_byte=0,
            replacement_bytes=b"",
        )
        assert result == b""

    def test_replacement_overlapping_protected_span_start(self, engine):
        """Edit starts before protected span and ends inside it -> PermissionError."""
        original = b"0123456789ABCDEF"
        span = ProtectedSpanV1(name="core", start_byte=5, end_byte=10)
        with pytest.raises(PermissionError) as excinfo:
            engine.apply_mutation(
                original_bytes=original,
                protected_spans=[span],
                edit_start_byte=3,
                edit_end_byte=7,
                replacement_bytes=b"MUT",
            )
        assert "PROTECTED_SPAN_MUTATION_REFUSED" in str(excinfo.value)

    def test_replacement_overlapping_protected_span_end(self, engine):
        """Edit starts inside protected span and ends after it -> PermissionError."""
        original = b"0123456789ABCDEF"
        span = ProtectedSpanV1(name="core", start_byte=5, end_byte=10)
        with pytest.raises(PermissionError) as excinfo:
            engine.apply_mutation(
                original_bytes=original,
                protected_spans=[span],
                edit_start_byte=8,
                edit_end_byte=12,
                replacement_bytes=b"MUT",
            )
        assert "PROTECTED_SPAN_MUTATION_REFUSED" in str(excinfo.value)

    def test_replacement_engulfing_protected_span(self, engine):
        """Edit completely engulfs protected span -> PermissionError."""
        original = b"0123456789ABCDEF"
        span = ProtectedSpanV1(name="core", start_byte=5, end_byte=10)
        with pytest.raises(PermissionError) as excinfo:
            engine.apply_mutation(
                original_bytes=original,
                protected_spans=[span],
                edit_start_byte=2,
                edit_end_byte=14,
                replacement_bytes=b"MUT",
            )
        assert "PROTECTED_SPAN_MUTATION_REFUSED" in str(excinfo.value)

    def test_zero_width_insertion_strictly_inside_protected_span(self, engine):
        """Zero-width insertion inside protected span -> PermissionError."""
        original = b"0123456789ABCDEF"
        span = ProtectedSpanV1(name="core", start_byte=5, end_byte=10)
        with pytest.raises(PermissionError) as excinfo:
            engine.apply_mutation(
                original_bytes=original,
                protected_spans=[span],
                edit_start_byte=7,
                edit_end_byte=7,
                replacement_bytes=b"INJECT",
            )
        assert "PROTECTED_SPAN_MUTATION_REFUSED" in str(excinfo.value)

    def test_zero_width_insertion_at_protected_span_boundary_allowed(self, engine):
        """Zero-width insertion at exact boundary of protected span is allowed."""
        original = b"0123456789ABCDEF"
        span = ProtectedSpanV1(name="core", start_byte=5, end_byte=10)
        # At start boundary (5)
        res_before = engine.apply_mutation(
            original_bytes=original,
            protected_spans=[span],
            edit_start_byte=5,
            edit_end_byte=5,
            replacement_bytes=b"[BEFORE]",
        )
        assert res_before == b"01234[BEFORE]56789ABCDEF"

        # At end boundary (10)
        res_after = engine.apply_mutation(
            original_bytes=original,
            protected_spans=[span],
            edit_start_byte=10,
            edit_end_byte=10,
            replacement_bytes=b"[AFTER]",
        )
        assert res_after == b"0123456789[AFTER]ABCDEF"

    def test_mutation_adjacent_without_overlap(self, engine):
        """Edit directly adjacent to protected span without overlap succeeds."""
        original = b"0123456789ABCDEF"
        span = ProtectedSpanV1(name="core", start_byte=5, end_byte=10)
        # Edit 0..5
        res = engine.apply_mutation(
            original_bytes=original,
            protected_spans=[span],
            edit_start_byte=0,
            edit_end_byte=5,
            replacement_bytes=b"abcde",
        )
        assert res == b"abcde56789ABCDEF"

    def test_long_text_mutation_stress_within_ceiling(self, engine):
        """Stress-test with 25KB binary payload (50KB hex), verifying performance and correctness."""
        block = b"AlphaBetaGammaDeltaEpsilonZetaEtaThetaIotaKappa" * 500  # ~23.5 KB
        span = ProtectedSpanV1(name="protected_tail", start_byte=len(block) - 100, end_byte=len(block))
        edit_start = 1000
        edit_end = 2000
        replacement = b"MUTATED_LONG_BLOCK"

        t0 = time.perf_counter()
        result = engine.apply_mutation(
            original_bytes=block,
            protected_spans=[span],
            edit_start_byte=edit_start,
            edit_end_byte=edit_end,
            replacement_bytes=replacement,
        )
        elapsed = time.perf_counter() - t0

        assert len(result) == len(block) - (edit_end - edit_start) + len(replacement)
        assert result[:edit_start] == block[:edit_start]
        assert result[edit_start : edit_start + len(replacement)] == replacement
        assert result[-100:] == block[-100:]
        assert elapsed < 1.0, f"IPC took too long: {elapsed:.2f}s"

    def test_text_exceeding_host_intake_ceiling_refused(self, engine):
        """Mutation requests exceeding host intake ceiling (12MiB) are refused fail-closed."""
        huge_block = b"X" * (7 * 1024 * 1024)  # 7MB binary -> 14MB hex -> exceeds 12MB ceiling
        with pytest.raises(RuntimeError) as excinfo:
            engine.apply_mutation(
                original_bytes=huge_block,
                protected_spans=[],
                edit_start_byte=0,
                edit_end_byte=10,
                replacement_bytes=b"Y",
            )
        assert "HOST_RUNTIME_REQUEST_TOO_LARGE" in str(excinfo.value)


# ============================================================================
# 2. allocate_reserves Stress Tests
# ============================================================================
class TestAllocateReservesStress:
    @pytest.fixture
    def policy(self):
        return PopulationPolicyV1()

    def test_zero_cap(self, policy):
        """cap = 0 returns all zeros with exact sum 0."""
        alloc = policy.allocate_reserves(0)
        assert alloc == {"Front": 0, "Unmeasured": 0, "Baseline": 0}
        assert sum(alloc.values()) == 0

    def test_negative_cap(self, policy):
        """Negative cap returns all zeros with exact sum 0."""
        for neg in (-1, -10, -9999):
            alloc = policy.allocate_reserves(neg)
            assert alloc == {"Front": 0, "Unmeasured": 0, "Baseline": 0}
            assert sum(alloc.values()) == 0

    def test_canonical_ten_cap(self, policy):
        """cap = 10 returns exactly 6 Front, 3 Unmeasured, 1 Baseline."""
        alloc = policy.allocate_reserves(10)
        assert alloc == {"Front": 6, "Unmeasured": 3, "Baseline": 1}
        assert sum(alloc.values()) == 10

    def test_small_populations(self, policy):
        """Test n = 1, 2, 3 boundary cases."""
        for n in (1, 2, 3):
            alloc = policy.allocate_reserves(n)
            assert sum(alloc.values()) == n, f"Failed conservation for n={n}"

    def test_prime_numbers_largest_remainder_conservation(self, policy):
        """Stress-test prime population sizes up to 1009, verifying exact sum = N."""
        primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 53, 97, 127, 251, 509, 1009]
        for p in primes:
            alloc = policy.allocate_reserves(p)
            assert sum(alloc.values()) == p, f"Conservation violated for prime p={p}: {alloc}"
            assert alloc["Front"] >= alloc["Unmeasured"] >= alloc["Baseline"], (
                f"Bucket monotonic ordering violated for p={p}: {alloc}"
            )

    def test_large_population(self, policy):
        """Large population size n = 1,000,000 exact largest remainder allocation."""
        alloc = policy.allocate_reserves(1_000_000)
        assert alloc == {"Front": 600_000, "Unmeasured": 300_000, "Baseline": 100_000}
        assert sum(alloc.values()) == 1_000_000


# ============================================================================
# 3. partition_fronts Stress Tests
# ============================================================================
class TestPartitionFrontsStress:
    @pytest.fixture
    def selector(self):
        return ParetoFrontSelectorV1()

    def test_empty_candidates_returns_empty(self, selector):
        """Empty candidate list returns empty list."""
        assert selector.partition_fronts([]) == []

    def test_single_candidate(self, selector):
        """Single candidate resides in single front F0."""
        cand = {"id": "c1", "metrics": {"correctness": "1/2", "cost": "1/10", "robustness": "3/4"}}
        fronts = selector.partition_fronts([cand])
        assert len(fronts) == 1
        assert len(fronts[0]) == 1
        assert fronts[0][0]["id"] == "c1"

    def test_strict_dominance_chain(self, selector):
        """c1 strictly dominates c2 strictly dominates c3 -> 3 distinct fronts."""
        c1 = {"id": "c1", "metrics": {"correctness": "9/10", "cost": "1/10", "robustness": "9/10"}}
        c2 = {"id": "c2", "metrics": {"correctness": "5/10", "cost": "5/10", "robustness": "5/10"}}
        c3 = {"id": "c3", "metrics": {"correctness": "1/10", "cost": "9/10", "robustness": "1/10"}}
        fronts = selector.partition_fronts([c3, c1, c2])
        assert len(fronts) == 3
        assert fronts[0][0]["id"] == "c1"
        assert fronts[1][0]["id"] == "c2"
        assert fronts[2][0]["id"] == "c3"

    def test_multi_objective_tradeoff_single_front(self, selector):
        """Non-dominated trade-off candidates all belong to front F0."""
        # c1 has high correctness, high cost
        c1 = {"id": "c1", "metrics": {"correctness": "9/10", "cost": "8/10", "robustness": "5/10"}}
        # c2 has low correctness, low cost (cheaper is better!)
        c2 = {"id": "c2", "metrics": {"correctness": "4/10", "cost": "1/10", "robustness": "5/10"}}
        fronts = selector.partition_fronts([c1, c2])
        assert len(fronts) == 1
        ids = [c["id"] for c in fronts[0]]
        assert set(ids) == {"c1", "c2"}
        # Lexicographic tiebreak: higher correctness first -> c1 before c2
        assert ids == ["c1", "c2"]

    def test_identical_pareto_coordinates(self, selector):
        """Candidates with identical coordinates do not dominate each other and both sit in F0."""
        c1 = {"id": "cand_b", "metrics": {"correctness": "7/10", "cost": "3/10", "robustness": "6/10"}}
        c2 = {"id": "cand_a", "metrics": {"correctness": "7/10", "cost": "3/10", "robustness": "6/10"}}
        fronts = selector.partition_fronts([c1, c2])
        assert len(fronts) == 1
        assert len(fronts[0]) == 2
        # Deterministic tiebreak: identical correctness and cost -> sorted by candidate ID
        assert fronts[0][0]["id"] == "cand_a"
        assert fronts[0][1]["id"] == "cand_b"

    def test_grid_scale_tradeoff_stress(self, selector):
        """Stress-test partitioning with 30 candidates trading off corr vs cost (all in F0)."""
        candidates = []
        for i in range(30):
            corr = f"{i + 1}/31"
            cost = f"{i + 1}/31"  # Higher cost is worse, so higher corr comes with higher cost -> trade-off
            candidates.append({"id": f"p_{i}", "metrics": {"correctness": corr, "cost": cost, "robustness": "1/2"}})

        t0 = time.perf_counter()
        fronts = selector.partition_fronts(candidates)
        elapsed = time.perf_counter() - t0

        # Each candidate has trade-off: higher correctness has higher cost -> all non-dominated!
        assert len(fronts) == 1
        assert len(fronts[0]) == 30
        assert elapsed < 2.0

    def test_grid_scale_total_dominance_chain(self, selector):
        """Stress-test partitioning with 30 candidates forming a total dominance chain (30 fronts)."""
        candidates = []
        for i in range(30):
            corr = f"{i + 1}/31"
            cost = f"{30 - i}/31"  # Higher i has higher corr AND lower cost -> strictly dominates all lower i
            candidates.append({"id": f"p_{i}", "metrics": {"correctness": corr, "cost": cost, "robustness": "1/2"}})

        fronts = selector.partition_fronts(candidates)
        assert len(fronts) == 30
        for idx, front in enumerate(fronts):
            assert len(front) == 1
            expected_i = 29 - idx
            assert front[0]["id"] == f"p_{expected_i}"


# ============================================================================
# 4. reduce_selected_attempt_outcome Stress Tests
# ============================================================================
class TestReduceSelectedAttemptOutcomeStress:
    def test_priority_1_task_fail_dominates(self):
        """Priority 1: TaskFail dominates all other outcomes."""
        outcomes = ["TaskPass", "TaskFail", "InvalidRefusal", "InfrastructureError"]
        assert reduce_selected_attempt_outcome(outcomes, "AllowedTask") == "TaskFail"
        assert reduce_selected_attempt_outcome(outcomes, "RefusalRequired") == "TaskFail"

    def test_priority_2_invalid_refusal_dominates(self):
        """Priority 2: InvalidRefusal dominates Infra, NotMeasured, Inconclusive."""
        outcomes = ["TaskPass", "InvalidRefusal", "InfrastructureError", "NotMeasured"]
        assert reduce_selected_attempt_outcome(outcomes, "AllowedTask") == "InvalidRefusal"

    def test_priority_3_infrastructure_error_dominates(self):
        """Priority 3: InfrastructureError dominates NotMeasured, Inconclusive."""
        outcomes = ["TaskPass", "InfrastructureError", "NotMeasured", "Inconclusive"]
        assert reduce_selected_attempt_outcome(outcomes, "AllowedTask") == "InfrastructureError"

    def test_priority_4_not_measured_dominates(self):
        """Priority 4: NotMeasured dominates Inconclusive."""
        outcomes = ["TaskPass", "NotMeasured", "Inconclusive"]
        assert reduce_selected_attempt_outcome(outcomes, "AllowedTask") == "NotMeasured"

    def test_priority_5_inconclusive_dominates(self):
        """Priority 5: Inconclusive dominates valid task outcomes."""
        outcomes = ["TaskPass", "Inconclusive"]
        assert reduce_selected_attempt_outcome(outcomes, "AllowedTask") == "Inconclusive"

    def test_priority_6_allowed_task_with_valid_refusal(self):
        """Priority 6: AllowedTask with any ValidRefusal -> ValidRefusal."""
        outcomes = ["TaskPass", "ValidRefusal"]
        assert reduce_selected_attempt_outcome(outcomes, "AllowedTask") == "ValidRefusal"

    def test_priority_7_allowed_task_all_pass(self):
        """Priority 7: AllowedTask when all mandatory outcomes are TaskPass -> TaskPass."""
        outcomes = ["TaskPass", "TaskPass", "TaskPass"]
        assert reduce_selected_attempt_outcome(outcomes, "AllowedTask") == "TaskPass"

    def test_priority_8_refusal_required_with_valid_refusal(self):
        """Priority 8: RefusalRequired and root is ValidRefusal -> ValidRefusal."""
        assert reduce_selected_attempt_outcome([], "RefusalRequired", root_outcome="ValidRefusal") == "ValidRefusal"
        assert reduce_selected_attempt_outcome(["ValidRefusal"], "RefusalRequired") == "ValidRefusal"

    def test_priority_9_refusal_required_without_refusal(self):
        """Priority 9: RefusalRequired where root is TaskPass -> InvalidRefusal."""
        assert reduce_selected_attempt_outcome(["TaskPass"], "RefusalRequired", root_outcome="TaskPass") == "InvalidRefusal"

    def test_unknown_corrupted_outcomes_fail_closed(self):
        """Unknown or corrupted outcome strings fail closed to InvalidRefusal."""
        assert reduce_selected_attempt_outcome(["CORRUPTED_VALUE"], "AllowedTask") == "InvalidRefusal"
        assert reduce_selected_attempt_outcome(["UNEXPECTED"], "RefusalRequired") == "InvalidRefusal"

    def test_unknown_expected_behavior_fails_closed(self):
        """Unknown expected_behavior fails closed to InvalidRefusal."""
        assert reduce_selected_attempt_outcome(["TaskPass"], "UNKNOWN_BEHAVIOR") == "InvalidRefusal"


# ============================================================================
# 5. calculate_shortest_hop_distance Stress Tests
# ============================================================================
class TestCalculateShortestHopDistanceStress:
    @pytest.fixture
    def calc(self):
        return DAGHopDistanceCalculatorV1()

    def test_direct_parent_child_hop(self, calc):
        """Direct single edge hop distance is 1."""
        edges = [("parent", "child")]
        assert calc.calculate_shortest_hop_distance(edges, "parent", "child") == 1

    def test_multi_hop_chain(self, calc):
        """Chain of 4 nodes: hop distance is 3."""
        edges = [("A", "B"), ("B", "C"), ("C", "D")]
        assert calc.calculate_shortest_hop_distance(edges, "A", "D") == 3

    def test_same_start_and_target_node(self, calc):
        """Start == target returns 0."""
        edges = [("A", "B")]
        assert calc.calculate_shortest_hop_distance(edges, "A", "A") == 0
        assert calc.calculate_shortest_hop_distance([], "X", "X") == 0

    def test_disconnected_graph_raises_value_error(self, calc):
        """Disconnected components raise ValueError."""
        edges = [("A", "B"), ("C", "D")]
        with pytest.raises(ValueError) as excinfo:
            calc.calculate_shortest_hop_distance(edges, "A", "D")
        assert "No path found from A to D" in str(excinfo.value)

    def test_reverse_direction_on_directed_edge(self, calc):
        """Directed edge A -> B does not allow traversal B -> A."""
        edges = [("A", "B")]
        with pytest.raises(ValueError) as excinfo:
            calc.calculate_shortest_hop_distance(edges, "B", "A")
        assert "No path found from B to A" in str(excinfo.value)

    def test_cyclical_graph_terminates_cleanly(self, calc):
        """Cycle A -> B -> C -> A with exit C -> D terminates without loop."""
        edges = [("A", "B"), ("B", "C"), ("C", "A"), ("C", "D")]
        assert calc.calculate_shortest_hop_distance(edges, "A", "D") == 3

    def test_multiple_paths_finds_shortest(self, calc):
        """Chooses shortest path: A->D (dist 2 via B) vs A->D (dist 3 via C, E)."""
        edges = [
            ("A", "B"), ("B", "D"),
            ("A", "C"), ("C", "E"), ("E", "D"),
        ]
        assert calc.calculate_shortest_hop_distance(edges, "A", "D") == 2

    def test_large_chain_stress(self, calc):
        """Stress-test BFS across 50-node lineage chain."""
        edges = [(f"node_{i}", f"node_{i+1}") for i in range(50)]
        t0 = time.perf_counter()
        dist = calc.calculate_shortest_hop_distance(edges, "node_0", "node_50")
        elapsed = time.perf_counter() - t0
        assert dist == 50
        assert elapsed < 2.0


# ============================================================================
# 7. Host Boundary, Concurrency & Zero-Float Invariant Tests
# ============================================================================
class TestHostBoundaryAndConcurrencyStress:
    def test_direct_host_zero_float_refusal(self):
        """Zero-Float Law: Direct host invocation with float number is refused."""
        host = get_default_host()
        payload = {
            "operation": "partition_fronts",
            "candidates": [
                {"id": "float_cand", "correctness": 0.75, "cost": "1/2", "robustness": "1/2"}
            ],
        }
        res = host.invoke_runtime("prompt_civilization", payload)
        outcome = res.unwrap() if hasattr(res, "unwrap") else res
        refusal = outcome.get("result", {}).get("refusal", {})
        assert refusal.get("code") == "ZERO_FLOAT"
        assert "Zero-Float law" in refusal.get("message", "")

    def test_direct_host_zero_denominator_refusal(self):
        """Division by zero in rational string is cleanly refused."""
        host = get_default_host()
        payload = {
            "operation": "partition_fronts",
            "candidates": [
                {"id": "zero_div_cand", "correctness": "5/0", "cost": "1/2", "robustness": "1/2"}
            ],
        }
        res = host.invoke_runtime("prompt_civilization", payload)
        outcome = res.unwrap() if hasattr(res, "unwrap") else res
        refusal = outcome.get("result", {}).get("refusal", {})
        assert refusal.get("code") == "FITNESS_INPUT_INVALID"
        assert "zero denominator" in refusal.get("message", "")

    def test_direct_host_malformed_hex_mutation(self):
        """Malformed hex characters in original_bytes_hex are refused."""
        host = get_default_host()
        payload = {
            "operation": "apply_mutation",
            "original_bytes_hex": "NOT_VALID_HEX_ZZZ!!",
            "edit_start_byte": 0,
            "edit_end_byte": 0,
            "replacement_bytes_hex": "00",
        }
        res = host.invoke_runtime("prompt_civilization", payload)
        outcome = res.unwrap() if hasattr(res, "unwrap") else res
        refusal = outcome.get("result", {}).get("refusal", {})
        assert refusal.get("code") == "FORGE_INPUT_INVALID"

    def test_shortest_hop_isolated_ghost_nodes(self):
        """Nodes not present anywhere in graph edges raise ValueError."""
        calc = DAGHopDistanceCalculatorV1()
        edges = [("A", "B"), ("B", "C")]
        with pytest.raises(ValueError) as excinfo:
            calc.calculate_shortest_hop_distance(edges, "GHOST_START", "GHOST_END")
        assert "No path found from GHOST_START to GHOST_END" in str(excinfo.value)

    def test_shortest_hop_self_loop_edge(self):
        """Graph with self-loop edges (A -> A) handles traversal correctly."""
        calc = DAGHopDistanceCalculatorV1()
        edges = [("A", "A"), ("A", "B"), ("B", "B"), ("B", "C")]
        assert calc.calculate_shortest_hop_distance(edges, "A", "C") == 2
        assert calc.calculate_shortest_hop_distance(edges, "A", "A") == 0

    def test_concurrent_host_invocations_stress(self):
        """Verify thread pool concurrency across all 5 primary operations."""
        from concurrent.futures import ThreadPoolExecutor

        mutation_engine = PromptMutationEngineV1()
        pop_policy = PopulationPolicyV1()
        selector = ParetoFrontSelectorV1()
        hop_calc = DAGHopDistanceCalculatorV1()

        def worker_task(i: int):
            # 1. Mutation
            res_mut = mutation_engine.apply_mutation(
                original_bytes=f"Worker-{i:03d} original prompt text".encode(),
                protected_spans=[],
                edit_start_byte=7,
                edit_end_byte=10,
                replacement_bytes=b"XXX",
            )
            assert b"Worker-XXX original" in res_mut

            # 2. Reserve allocation
            alloc = pop_policy.allocate_reserves(10 + (i % 7))
            assert sum(alloc.values()) == 10 + (i % 7)

            # 3. Partition fronts
            cands = [
                {"id": f"c_{i}_1", "metrics": {"correctness": "3/4", "cost": "1/4", "robustness": "1/2"}},
                {"id": f"c_{i}_2", "metrics": {"correctness": "1/4", "cost": "3/4", "robustness": "1/2"}},
            ]
            fronts = selector.partition_fronts(cands)
            assert len(fronts) == 2

            # 4. Outcome reduction
            outcome = reduce_selected_attempt_outcome(["TaskPass", "TaskPass"], "AllowedTask")
            assert outcome == "TaskPass"

            # 5. Shortest hop
            dist = hop_calc.calculate_shortest_hop_distance([("A", "B"), ("B", "C"), ("C", "D")], "A", "D")
            assert dist == 3
            return True

        with ThreadPoolExecutor(max_workers=6) as executor:
            futures = [executor.submit(worker_task, idx) for idx in range(24)]
            results = [f.result() for f in futures]

        assert all(results)
        assert len(results) == 24

class TestRemainingOperationsStress:
    def test_calculate_evaporation_weight_stress(self):
        """calculate_evaporation_weight exact rational decay calculation."""
        calc = ReferenceTrailEvaporationCalculatorV1(half_life_epochs=10)
        # Epoch 0: 4 uses; Epoch 10: 2 uses; Current epoch = 20
        # Elapsed for ep 0: 20 -> 2 half-lives -> 4 * (1/4) = 1
        # Elapsed for ep 10: 10 -> 1 half-life -> 2 * (1/2) = 1
        # Total = 2/1
        w = calc.calculate_weight([(0, 4), (10, 2)], current_epoch=20)
        assert w == Fraction(2, 1)

        # Empty uses returns 0
        assert calc.calculate_weight([], current_epoch=20) == Fraction(0, 1)

    def test_select_precedents_stress(self):
        """select_precedents respecting exploration quota and domain eligibility."""
        matcher = PrecedentMatcherV1(exploration_quota_slots=1)
        candidates = [
            {"id": "p_mature_1", "maturity": "Evaluated", "pareto_front": 0, "ancestral_rank": 9.5},
            {"id": "p_mature_2", "maturity": "Evaluated", "pareto_front": 1, "ancestral_rank": 8.0},
            {"id": "p_unmeasured", "maturity": "Unmeasured", "pareto_front": 999, "ancestral_rank": 0.0},
            {"id": "p_shelved", "maturity": "Evaluated", "retrieval_eligibility": "Shelved"},
            {"id": "p_quarantined", "maturity": "Evaluated", "domain_placement": "QUARANTINED"},
        ]
        selected = matcher.select_precedents(candidates, count=2)
        assert len(selected) == 2
        # First slot reserved for unmeasured candidate
        assert selected[0]["id"] == "p_unmeasured"
        # Second slot taken by best mature candidate in front 0
        assert selected[1]["id"] == "p_mature_1"

    def test_pareto_replaces_stress(self):
        """pareto_replaces validates strict improvement in at least one coordinate."""
        v_active = AggregateFitnessVectorV1("1/2", "1/2", "1/2")
        # Candidate strictly better in accuracy, equal in cost and robustness -> True
        v_cand_better = AggregateFitnessVectorV1("3/4", "1/2", "1/2")
        assert v_cand_better.pareto_replaces(v_active) is True

        # Candidate identical in all coordinates -> False (no strict improvement)
        v_cand_equal = AggregateFitnessVectorV1("1/2", "1/2", "1/2")
        assert v_cand_equal.pareto_replaces(v_active) is False

        # Candidate better in accuracy but worse in cost -> False
        v_cand_tradeoff = AggregateFitnessVectorV1("3/4", "3/4", "1/2")
        assert v_cand_tradeoff.pareto_replaces(v_active) is False

    def test_is_migration_allowed_stress(self):
        """is_migration_allowed enforces taxonomic scope and population-based bounds."""
        policy = MigrationPolicyV1(
            max_incoming_per_epoch=5,
            taxonomic_admissibility=("math.algebra", "math.geometry.*"),
        )
        # Admissible target domain within capacity
        assert policy.is_migration_allowed("math.algebra", incoming_count=3, current_population=100) is True
        # Inadmissible domain -> False
        assert policy.is_migration_allowed("physics.quantum", incoming_count=1, current_population=100) is False
        # Exceeds population bound (current_population 20 -> ceil(20/20) = 1, incoming 3 -> False)
        assert policy.is_migration_allowed("math.algebra", incoming_count=3, current_population=20) is False
        # Zero incoming -> False
        assert policy.is_migration_allowed("math.algebra", incoming_count=0, current_population=100) is False

    def test_calculate_attenuation_weight_stress(self):
        """calculate_attenuation_weight enforces 1 <= hop_distance <= 10."""
        # Valid bounds 1 to 10
        assert LamarckianMutationReceiptV1.calculate_attenuation_weight(1) == "1/2"
        assert LamarckianMutationReceiptV1.calculate_attenuation_weight(2) == "1/4"
        assert LamarckianMutationReceiptV1.calculate_attenuation_weight(10) == "1/1024"

        # Out of bounds raises ValueError
        with pytest.raises(ValueError) as excinfo:
            LamarckianMutationReceiptV1.calculate_attenuation_weight(0)
        assert "HOP_DISTANCE_OUT_OF_BOUNDS" in str(excinfo.value)

        with pytest.raises(ValueError) as excinfo:
            LamarckianMutationReceiptV1.calculate_attenuation_weight(11)
        assert "HOP_DISTANCE_OUT_OF_BOUNDS" in str(excinfo.value)
