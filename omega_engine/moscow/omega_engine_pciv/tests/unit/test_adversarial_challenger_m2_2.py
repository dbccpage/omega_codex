"""Empirical adversarial stress-test suite for Milestone 2 delegations (Challenger M2-2).

Empirically challenges:
1. calculate_evaporation_weight:
   - half-life decay across 0 epochs, 100 epochs
   - fractional weights and exact rational calculations
   - multiple usages per epoch
   - large epoch counts (e.g. 100 half-lives without overflow)
   - invalid / negative half-life rejection
2. select_precedents:
   - empty candidate pool
   - moderate pool load (500 candidates)
   - large pool (>1000 candidates) intake ceiling defect reproduction
   - domain filtering (retrieval_eligibility, disposition, read_scope)
   - exploration quota allocation (Unmeasured vs Evaluated)
   - tie-breaking ordering (pareto_front ASC, ancestral_rank DESC, id ASC)
3. pareto_replaces:
   - equal fitness vectors (strictly_dominates_any is False -> False)
   - single-coordinate strictly better vs worse
   - exact rational comparisons (e.g., float precision traps 1/3 vs 0.3333333333333333)
   - boundary checks and validation refusals (negative, >1, zero denominator)
4. is_migration_allowed:
   - capacity fence min(M, ceil(N / 20)) at boundary values (N=0, 1, 19, 20, 21, 39, 40, 41, 100, 200)
   - incoming count boundaries (0, negative, M, M+1)
   - taxonomic admissibility checks (exact match, *, .*, stem matches, mismatches)
5. calculate_attenuation_weight:
   - hop distances 1 through 10 (exact powers of 2: 1/2 to 1/1024)
   - distance 0 (ValueError)
   - distance 11 (ValueError)
   - negative distance (ValueError)
   - large distance 100 (ValueError)
"""

from __future__ import annotations

import time
from fractions import Fraction

import pytest

from omega_engine_prompt_civilization.domain.lamarckian import (
    LamarckianMutationReceiptV1,
)
from omega_engine_prompt_civilization.domain.society import (
    AggregateFitnessVectorV1,
    MigrationPolicyV1,
)
from omega_engine_prompt_civilization.infrastructure.matching import (
    PrecedentMatcherV1,
    ReferenceTrailEvaporationCalculatorV1,
)


# ==============================================================================
# 1. OPERATION: calculate_evaporation_weight
# ==============================================================================
class TestCalculateEvaporationWeightStress:
    def test_evaporation_at_zero_elapsed_epochs(self):
        calc = ReferenceTrailEvaporationCalculatorV1(half_life_epochs=10)
        # Usage at epoch 0, query at current_epoch=0 -> elapsed=0 -> decay=1
        w = calc.calculate_weight([(0, 42)], current_epoch=0)
        assert w == Fraction(42, 1)

    def test_evaporation_at_100_epochs_decay(self):
        calc = ReferenceTrailEvaporationCalculatorV1(half_life_epochs=10)
        # 100 uses at epoch 0, evaluated at epoch 100 (10 half-lives) -> 100 / 1024 = 25 / 256
        w = calc.calculate_weight([(0, 100)], current_epoch=100)
        assert w == Fraction(25, 256)

    def test_evaporation_fractional_weights_and_exact_rationals(self):
        calc = ReferenceTrailEvaporationCalculatorV1(half_life_epochs=10)
        # Uses at epoch 0 (5), epoch 10 (3), epoch 20 (1), evaluated at epoch 30:
        # (0, 5)  -> elapsed=30, 3 half-lives -> 5 / 8
        # (10, 3) -> elapsed=20, 2 half-lives -> 3 / 4 = 6 / 8
        # (20, 1) -> elapsed=10, 1 half-life  -> 1 / 2 = 4 / 8
        # Total = (5 + 6 + 4) / 8 = 15 / 8
        uses = [(0, 5), (10, 3), (20, 1)]
        w = calc.calculate_weight(uses, current_epoch=30)
        assert w == Fraction(15, 8)

    def test_evaporation_multiple_usages_same_epoch(self):
        calc = ReferenceTrailEvaporationCalculatorV1(half_life_epochs=10)
        # Multiple records in epoch 0 and epoch 10, evaluated at epoch 10:
        # Epoch 0: count 5 + 15 = 20 -> elapsed=10 (1 half-life) -> 20 / 2 = 10
        # Epoch 10: count 2 + 8 = 10 -> elapsed=0 (0 half-lives) -> 10 / 1 = 10
        # Total = 20
        uses = [(0, 5), (0, 15), (10, 2), (10, 8)]
        w = calc.calculate_weight(uses, current_epoch=10)
        assert w == Fraction(20, 1)

    def test_evaporation_empty_uses_pool(self):
        calc = ReferenceTrailEvaporationCalculatorV1(half_life_epochs=10)
        w = calc.calculate_weight([], current_epoch=50)
        assert w == Fraction(0, 1)

    def test_evaporation_future_epoch_handling(self):
        calc = ReferenceTrailEvaporationCalculatorV1(half_life_epochs=10)
        # If recorded epoch (50) is greater than current_epoch (20), elapsed is 0 -> decay is 1
        w = calc.calculate_weight([(50, 7)], current_epoch=20)
        assert w == Fraction(7, 1)

    def test_evaporation_large_epoch_bignum(self):
        calc = ReferenceTrailEvaporationCalculatorV1(half_life_epochs=10)
        # 1000 epochs elapsed with half_life=10 -> 100 half-lives -> denominator 2^100
        w = calc.calculate_weight([(0, 1)], current_epoch=1000)
        expected = Fraction(1, 2**100)
        assert w == expected

    def test_evaporation_invalid_half_life(self):
        with pytest.raises(ValueError):
            ReferenceTrailEvaporationCalculatorV1(half_life_epochs=0)
        with pytest.raises(ValueError):
            ReferenceTrailEvaporationCalculatorV1(half_life_epochs=-5)


# ==============================================================================
# 2. OPERATION: select_precedents
# ==============================================================================
class TestSelectPrecedentsStress:
    def test_select_precedents_empty_candidate_pool(self):
        matcher = PrecedentMatcherV1(exploration_quota_slots=1)
        res = matcher.select_precedents([], count=5)
        assert res == []

    def test_select_precedents_moderate_pool_load(self):
        matcher = PrecedentMatcherV1(exploration_quota_slots=2)
        # Generate 250 candidates (~50KiB, within the 64KiB intake ceiling)
        candidates = []
        for i in range(250):
            candidates.append({
                "id": f"prompt_{i:04d}",
                "pareto_front": (i % 10),
                "ancestral_rank": i * 0.1,
                "maturity": "Unmeasured" if (i % 20 == 0) else "Evaluated",
                "retrieval_eligibility": "Active",
                "domain_placement": "ADMITTED_LOCAL",
                "read_scope": ["omega.core"],
            })

        t0 = time.perf_counter()
        selected = matcher.select_precedents(candidates, count=5, query_domain="omega.core")
        t1 = time.perf_counter()
        elapsed_ms = (t1 - t0) * 1000

        assert len(selected) == 5
        # Exploration quota 2 -> first 2 should be Unmeasured
        assert selected[0]["maturity"] == "Unmeasured"
        assert selected[1]["maturity"] == "Unmeasured"
        # Remaining 3 should be mature, sorted by pareto_front ASC, ancestral_rank DESC
        for s in selected[2:]:
            assert s["maturity"] == "Evaluated"
            assert s["pareto_front"] == 0  # Best pareto front

        # Performance: IPC roundtrip for 250 items should complete in under 500 ms
        assert elapsed_ms < 500, f"IPC took too long: {elapsed_ms:.2f} ms"

    def test_select_precedents_large_pool_over_1000_intake_ceiling_defect(self):
        """EMPIRICAL REMEDIATION VERIFICATION:

        Previously, when a pool of >1000 candidates was passed to select_precedents,
        the serialized payload exceeded 65,536 bytes (RUNTIME_MAX_REQUEST_BYTES),
        causing a HOST_RUNTIME_REQUEST_TOO_LARGE refusal.

        With prompt_civilization granted the expanded intake ceiling (12 MiB),
        a pool of 1200 candidates (~238 KiB) is successfully admitted, processed
        by the native host binary, and returns the expected precedents.
        """
        matcher = PrecedentMatcherV1(exploration_quota_slots=2)
        candidates = [
            {
                "id": f"prompt_{i:04d}",
                "pareto_front": (i % 10),
                "ancestral_rank": i * 0.1,
                "maturity": "Unmeasured" if (i % 20 == 0) else "Evaluated",
                "retrieval_eligibility": "Active",
                "domain_placement": "ADMITTED_LOCAL",
                "read_scope": ["omega.core"],
            }
            for i in range(1200)
        ]

        selected = matcher.select_precedents(candidates, count=5, query_domain="omega.core")
        assert len(selected) == 5
        # Exploration quota 2 -> first 2 should be Unmeasured
        assert selected[0]["maturity"] == "Unmeasured"
        assert selected[1]["maturity"] == "Unmeasured"
        # Remaining 3 should be mature, sorted by pareto_front ASC, ancestral_rank DESC
        for s in selected[2:]:
            assert s["maturity"] == "Evaluated"
            assert s["pareto_front"] == 0

    def test_select_precedents_domain_and_retrieval_filtering(self):
        matcher = PrecedentMatcherV1(exploration_quota_slots=0)
        candidates = [
            # Ineligible: Shelved
            {"id": "c_shelved", "retrieval_eligibility": "Shelved", "domain_placement": "ADMITTED_LOCAL", "pareto_front": 0},
            # Ineligible: Dormant
            {"id": "c_dormant", "retrieval_eligibility": "Dormant", "domain_placement": "ADMITTED_LOCAL", "pareto_front": 0},
            # Ineligible: PROPOSED
            {"id": "c_proposed", "retrieval_eligibility": "Active", "domain_placement": "PROPOSED", "pareto_front": 0},
            # Ineligible: INDEXED_UNREAD
            {"id": "c_indexed", "retrieval_eligibility": "Active", "domain_placement": "INDEXED_UNREAD", "pareto_front": 0},
            # Ineligible: QUARANTINED
            {"id": "c_quarantined", "retrieval_eligibility": "Active", "domain_placement": "QUARANTINED", "pareto_front": 0},
            # Ineligible: query_domain not in read_scope
            {"id": "c_wrong_domain", "retrieval_eligibility": "Active", "domain_placement": "ADMITTED_LOCAL", "read_scope": ["omega.math"], "pareto_front": 0},
            # Eligible: matches query_domain
            {"id": "c_eligible_1", "retrieval_eligibility": "Active", "domain_placement": "ADMITTED_LOCAL", "read_scope": ["omega.physics"], "pareto_front": 1},
            # Eligible: unrestricted scope
            {"id": "c_eligible_2", "retrieval_eligibility": "Active", "domain_placement": "ADMITTED_LOCAL", "read_scope": [], "pareto_front": 0},
        ]
        selected = matcher.select_precedents(candidates, count=5, query_domain="omega.physics")
        selected_ids = [c["id"] for c in selected]
        assert selected_ids == ["c_eligible_2", "c_eligible_1"]

    def test_select_precedents_exploration_quota_allocation(self):
        matcher = PrecedentMatcherV1(exploration_quota_slots=2)
        candidates = [
            {"id": "unm_1", "maturity": "Unmeasured", "retrieval_eligibility": "Active"},
            {"id": "unm_2", "maturity": "Unmeasured", "retrieval_eligibility": "Active"},
            {"id": "unm_3", "maturity": "Unmeasured", "retrieval_eligibility": "Active"},
            {"id": "mat_1", "maturity": "Evaluated", "pareto_front": 0, "ancestral_rank": 10.0, "retrieval_eligibility": "Active"},
            {"id": "mat_2", "maturity": "Evaluated", "pareto_front": 0, "ancestral_rank": 5.0, "retrieval_eligibility": "Active"},
        ]
        # Request count=3 with quota=2 -> 2 unmeasured, 1 mature (mat_1 with higher rank)
        selected = matcher.select_precedents(candidates, count=3)
        assert [c["id"] for c in selected] == ["unm_1", "unm_2", "mat_1"]

        # Request count=1 with quota=2 -> quota capped at count=1 -> 1 unmeasured, 0 mature
        selected_1 = matcher.select_precedents(candidates, count=1)
        assert [c["id"] for c in selected_1] == ["unm_1"]

    def test_select_precedents_tie_breaking_order(self):
        matcher = PrecedentMatcherV1(exploration_quota_slots=0)
        candidates = [
            # Same front (0), different rank
            {"id": "p_low_rank", "pareto_front": 0, "ancestral_rank": 1.0, "retrieval_eligibility": "Active"},
            {"id": "p_high_rank", "pareto_front": 0, "ancestral_rank": 9.0, "retrieval_eligibility": "Active"},
            # Same front (0), same rank (9.0), tie broken by id
            {"id": "p_a_tie", "pareto_front": 0, "ancestral_rank": 9.0, "retrieval_eligibility": "Active"},
            # Worse front (1)
            {"id": "p_worse_front", "pareto_front": 1, "ancestral_rank": 99.0, "retrieval_eligibility": "Active"},
        ]
        selected = matcher.select_precedents(candidates, count=4)
        assert [c["id"] for c in selected] == ["p_a_tie", "p_high_rank", "p_low_rank", "p_worse_front"]


# ==============================================================================
# 3. OPERATION: pareto_replaces
# ==============================================================================
class TestParetoReplacesStress:
    def test_pareto_replaces_equal_vectors(self):
        active = AggregateFitnessVectorV1(
            accuracy_rational="4/5",
            cost_rational="10/1",
            robustness_rational="7/10",
        )
        cand_equal = AggregateFitnessVectorV1(
            accuracy_rational="4/5",
            cost_rational="10/1",
            robustness_rational="7/10",
        )
        # Equal vectors do NOT strictly dominate on any coordinate -> False
        assert not cand_equal.pareto_replaces(active)

    def test_pareto_replaces_single_coordinate_strictly_better(self):
        active = AggregateFitnessVectorV1(
            accuracy_rational="4/5",
            cost_rational="10/1",
            robustness_rational="7/10",
        )
        # 1. Strictly better accuracy
        cand_acc = AggregateFitnessVectorV1(
            accuracy_rational="9/10", cost_rational="10/1", robustness_rational="7/10"
        )
        assert cand_acc.pareto_replaces(active)

        # 2. Strictly better cost (lower is better!)
        cand_cost = AggregateFitnessVectorV1(
            accuracy_rational="4/5", cost_rational="9/1", robustness_rational="7/10"
        )
        assert cand_cost.pareto_replaces(active)

        # 3. Strictly better robustness
        cand_rob = AggregateFitnessVectorV1(
            accuracy_rational="4/5", cost_rational="10/1", robustness_rational="8/10"
        )
        assert cand_rob.pareto_replaces(active)

    def test_pareto_replaces_single_coordinate_strictly_worse(self):
        active = AggregateFitnessVectorV1(
            accuracy_rational="4/5",
            cost_rational="10/1",
            robustness_rational="7/10",
        )
        # 1. Worse accuracy even with better cost & robustness
        cand_worse_acc = AggregateFitnessVectorV1(
            accuracy_rational="3/5", cost_rational="1/1", robustness_rational="1/1"
        )
        assert not cand_worse_acc.pareto_replaces(active)

        # 2. Worse cost (higher) even with better accuracy & robustness
        cand_worse_cost = AggregateFitnessVectorV1(
            accuracy_rational="1/1", cost_rational="11/1", robustness_rational="1/1"
        )
        assert not cand_worse_cost.pareto_replaces(active)

        # 3. Worse robustness even with better accuracy & cost
        cand_worse_rob = AggregateFitnessVectorV1(
            accuracy_rational="1/1", cost_rational="1/1", robustness_rational="6/10"
        )
        assert not cand_worse_rob.pareto_replaces(active)

    def test_pareto_replaces_exact_rational_precision_traps(self):
        # 1/3 is strictly greater than 333333333333333333/1000000000000000000
        # In float64, both are 0.3333333333333333, leading to false equality.
        # Zero-Float rational math must distinguish them.
        active = AggregateFitnessVectorV1(
            accuracy_rational="333333333333333333/1000000000000000000",
            cost_rational="1/1",
            robustness_rational="1/2",
        )
        cand = AggregateFitnessVectorV1(
            accuracy_rational="1/3",
            cost_rational="1/1",
            robustness_rational="1/2",
        )
        assert cand.pareto_replaces(active)
        assert not active.pareto_replaces(cand)

    def test_pareto_replaces_unreduced_fractions(self):
        # 2/4 is exactly equal to 1/2
        active = AggregateFitnessVectorV1(
            accuracy_rational="1/2",
            cost_rational="2/1",
            robustness_rational="1/2",
        )
        cand = AggregateFitnessVectorV1(
            accuracy_rational="2/4",
            cost_rational="4/2",
            robustness_rational="3/6",
        )
        assert not cand.pareto_replaces(active)

    def test_pareto_replaces_boundary_validations(self):
        # Out of bounds accuracy
        with pytest.raises(ValueError):
            AggregateFitnessVectorV1(accuracy_rational="11/10", cost_rational="1/1", robustness_rational="1/2")
        with pytest.raises(ValueError):
            AggregateFitnessVectorV1(accuracy_rational="-1/10", cost_rational="1/1", robustness_rational="1/2")
        # Negative cost
        with pytest.raises(ValueError):
            AggregateFitnessVectorV1(accuracy_rational="1/2", cost_rational="-1/1", robustness_rational="1/2")
        # Out of bounds robustness
        with pytest.raises(ValueError):
            AggregateFitnessVectorV1(accuracy_rational="1/2", cost_rational="1/1", robustness_rational="2/1")
        # Zero denominator
        with pytest.raises(ValueError):
            AggregateFitnessVectorV1(accuracy_rational="1/0", cost_rational="1/1", robustness_rational="1/2")


# ==============================================================================
# 4. OPERATION: is_migration_allowed
# ==============================================================================
class TestIsMigrationAllowedStress:
    def test_migration_capacity_fence_boundaries(self):
        # Capacity fence: min(M, ceil(N / 20))
        # Let M = 5.
        policy = MigrationPolicyV1(max_incoming_per_epoch=5, taxonomic_admissibility=("omega.physics.*",))

        # N = 0 -> pop_cap = 1, min(5, 1) = 1
        assert policy.is_migration_allowed("omega.physics", 1, 0) is True
        assert policy.is_migration_allowed("omega.physics", 2, 0) is False

        # N = 1 -> ceil(1/20) = 1 -> effective_cap = 1
        assert policy.is_migration_allowed("omega.physics", 1, 1) is True
        assert policy.is_migration_allowed("omega.physics", 2, 1) is False

        # N = 19 -> ceil(19/20) = 1 -> effective_cap = 1
        assert policy.is_migration_allowed("omega.physics", 1, 19) is True
        assert policy.is_migration_allowed("omega.physics", 2, 19) is False

        # N = 20 -> ceil(20/20) = 1 -> effective_cap = 1
        assert policy.is_migration_allowed("omega.physics", 1, 20) is True
        assert policy.is_migration_allowed("omega.physics", 2, 20) is False

        # N = 21 -> ceil(21/20) = 2 -> effective_cap = 2
        assert policy.is_migration_allowed("omega.physics", 1, 21) is True
        assert policy.is_migration_allowed("omega.physics", 2, 21) is True
        assert policy.is_migration_allowed("omega.physics", 3, 21) is False

        # N = 39 -> ceil(39/20) = 2 -> effective_cap = 2
        assert policy.is_migration_allowed("omega.physics", 2, 39) is True
        assert policy.is_migration_allowed("omega.physics", 3, 39) is False

        # N = 40 -> ceil(40/20) = 2 -> effective_cap = 2
        assert policy.is_migration_allowed("omega.physics", 2, 40) is True
        assert policy.is_migration_allowed("omega.physics", 3, 40) is False

        # N = 41 -> ceil(41/20) = 3 -> effective_cap = 3
        assert policy.is_migration_allowed("omega.physics", 3, 41) is True
        assert policy.is_migration_allowed("omega.physics", 4, 41) is False

        # N = 100 -> ceil(100/20) = 5 -> effective_cap = min(5, 5) = 5
        assert policy.is_migration_allowed("omega.physics", 5, 100) is True
        assert policy.is_migration_allowed("omega.physics", 6, 100) is False

        # N = 200 -> ceil(200/20) = 10, but capped by M = 5 -> effective_cap = 5
        assert policy.is_migration_allowed("omega.physics", 5, 200) is True
        assert policy.is_migration_allowed("omega.physics", 6, 200) is False

    def test_migration_incoming_boundaries(self):
        policy = MigrationPolicyV1(max_incoming_per_epoch=5, taxonomic_admissibility=("*",))
        # incoming_count <= 0 must be False
        assert policy.is_migration_allowed("any.domain", 0, 100) is False
        assert policy.is_migration_allowed("any.domain", -1, 100) is False

    def test_migration_taxonomic_admissibility_patterns(self):
        policy = MigrationPolicyV1(
            max_incoming_per_epoch=5,
            taxonomic_admissibility=("omega.math", "omega.physics.*", "omega.biology"),
        )
        # Exact matches
        assert policy.is_migration_allowed("omega.math", 1, 100) is True
        assert policy.is_migration_allowed("omega.biology", 1, 100) is True

        # Wildcard prefix matches
        assert policy.is_migration_allowed("omega.physics", 1, 100) is True
        assert policy.is_migration_allowed("omega.physics.quantum", 1, 100) is True
        assert policy.is_migration_allowed("omega.physics.quantum.optics", 1, 100) is True

        # Inadmissible domains
        assert policy.is_migration_allowed("omega.math.algebra", 1, 100) is False
        assert policy.is_migration_allowed("omega.chemistry", 1, 100) is False
        assert policy.is_migration_allowed("omega.physics_alt", 1, 100) is False


# ==============================================================================
# 5. OPERATION: calculate_attenuation_weight
# ==============================================================================
class TestCalculateAttenuationWeightStress:
    def test_attenuation_weights_hop_1_through_10(self):
        expected_weights = {
            1: "1/2",
            2: "1/4",
            3: "1/8",
            4: "1/16",
            5: "1/32",
            6: "1/64",
            7: "1/128",
            8: "1/256",
            9: "1/512",
            10: "1/1024",
        }
        for hop, expected in expected_weights.items():
            w = LamarckianMutationReceiptV1.calculate_attenuation_weight(hop)
            assert w == expected, f"Failed at hop {hop}: expected {expected}, got {w}"
            # Also verify exact Fraction arithmetic
            parts = w.split("/")
            frac = Fraction(int(parts[0]), int(parts[1]))
            assert frac == Fraction(1, 2**hop)

    def test_attenuation_weight_out_of_bounds_rejection(self):
        # Distance 0: must raise ValueError
        with pytest.raises(ValueError):
            LamarckianMutationReceiptV1.calculate_attenuation_weight(0)

        # Distance 11: must raise ValueError
        with pytest.raises(ValueError):
            LamarckianMutationReceiptV1.calculate_attenuation_weight(11)

        # Negative distance: must raise ValueError
        with pytest.raises(ValueError):
            LamarckianMutationReceiptV1.calculate_attenuation_weight(-1)

        # Large distance: must raise ValueError
        with pytest.raises(ValueError):
            LamarckianMutationReceiptV1.calculate_attenuation_weight(100)
