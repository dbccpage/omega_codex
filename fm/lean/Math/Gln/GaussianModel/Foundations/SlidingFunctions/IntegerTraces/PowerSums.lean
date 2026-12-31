import Gln.GaussianModel.Foundations.Motives.Arithmetic.Angles

namespace GaussianFoundations.SlidingFunctions.Traces
open Polynomial Filter Topology Finset
variable {K : Type*} {B : ℝ}

theorem norm_le_of_sums [NormedField K] [CharZero K] {s : Multiset K} (b : 0 < B) (h : ∃ C, ∀ k, ‖(s.map (· ^ k)).sum‖ ≤ C * B ^ k) {z : K}
    (m : z ∈ s) : ‖z‖ ≤ B := by
  classical
  have key (t : Finset K) : ∃ C, ∀ k, ‖(s.map fun w => (∏ u ∈ t, (w - u)) * w ^ k).sum‖ ≤ C * B ^ k := by
    induction t using Finset.induction with
    | empty => simpa using h
    | insert u t n ih =>
      obtain ⟨C, ih⟩ := ih
      refine ⟨C * B + ‖u‖ * C, fun k => ?_⟩
      have := norm_sub_le_of_le (ih (k + 1)) (norm_mul_le_of_le (le_refl ‖u‖) (ih k))
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub] at this
      convert this using 1
      · congr 3; ext w; rw [prod_insert n]; ring
      · ring
  obtain ⟨C, c⟩ := key (s.toFinset.erase z)
  set a := s.count z * ∏ u ∈ s.toFinset.erase z, (z - u)
  have a0 : a ≠ 0 := mul_ne_zero (by simpa) (prod_ne_zero_iff.2 fun u h => sub_ne_zero.2 (ne_of_mem_erase h).symm)
  by_contra! l
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖a‖) ((one_lt_div b).2 l)
  have := c k
  rw [Multiset.sum_map_eq_nsmul_single z fun w n m => by rw [prod_eq_zero (i := w) (by simp [n, m]) (sub_self _), zero_mul], nsmul_eq_mul,
    ← mul_assoc, norm_mul, norm_pow] at this
  rw [div_pow, div_lt_div_iff₀ (norm_pos_iff.2 a0) (by positivity)] at hk
  linarith

theorem norm_le_of_sums' [NormedField K] [CharZero K] {s : Multiset K} (b : 0 < B)
    (h : ∀ c > 1, ∃ C, ∀ k, ‖(s.map (· ^ k)).sum‖ ≤ C * (c * B) ^ k) {z : K} (m : z ∈ s) : ‖z‖ ≤ B :=
  le_of_forall_gt_imp_ge_of_dense fun c l => norm_le_of_sums (b.trans l) (by simpa [b.ne'] using h _ ((one_lt_div b).2 l)) m

theorem esymm_mem [Field K] [CharZero K] {F : Subfield K} {s : Multiset K} (h : ∀ k, (s.map (· ^ k)).sum ∈ F) (k : ℕ) : s.esymm k ∈ F := by
  classical
  induction k using Nat.strong_induction_on with | _ k ih
  rcases eq_or_ne k 0 with rfl | n
  · simp [Multiset.esymm]
  have e := congrArg (MvPolynomial.aeval fun x : s => (x : K)) (MvPolynomial.mul_esymm_eq_sum s ℤ k)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, MvPolynomial.aeval_esymm_eq_multiset_esymm, Multiset.map_univ_coe,
    MvPolynomial.psum, MvPolynomial.aeval_X] at e
  rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n) (s.esymm k), e]
  have o (j : ℕ) : (-1) ^ j ∈ F := pow_mem (neg_mem F.one_mem) j
  refine mul_mem (inv_mem (natCast_mem ..)) (mul_mem (o _) (sum_mem fun a m => mul_mem (mul_mem (o _) (ih _ (mem_filter.1 m).2)) ?_))
  simpa only [sum_eq_multiset_sum, Multiset.map_univ s (· ^ a.2)] using h a.2

theorem coeff_mem [Field K] [IsAlgClosed K] {F : Subring K} {Q : K[X]} (m : Q.Monic) (h : ∀ k, Q.roots.esymm k ∈ F) (i : ℕ) : Q.coeff i ∈ F := by
  rcases le_or_gt i Q.natDegree with l | l
  · rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits Q) l, m]
    exact mul_mem (mul_mem F.one_mem (pow_mem (neg_mem F.one_mem) _)) (h _)
  · simp [coeff_eq_zero_of_natDegree_lt l]

theorem one_le_abs_mul_norm (p : ℕ) [hp : Fact p.Prime] {m : ℤ} (h : m ≠ 0) : 1 ≤ |(m : ℝ)| * ‖(m : ℚ_[p])‖ := by
  have := hp.1.pos
  rw [Padic.norm_eq_zpow_neg_valuation (by simpa), Padic.valuation_intCast, zpow_neg, zpow_natCast, le_mul_inv_iff₀ (by positivity), one_mul]
  exact_mod_cast Int.le_of_dvd (abs_pos.2 h) ((dvd_abs ..).2 (padicValInt_dvd (p := p) m))

theorem den_eq_one {x : ℚ} (h : ∀ (p : ℕ) [Fact p.Prime], ‖(x : ℚ_[p])‖ ≤ 1) : x.den = 1 := by
  refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp d => ?_
  have := Fact.mk hp
  have u := PadicInt.isUnit_iff.1 (PadicInt.isUnit_den x (h p))
  exact (PadicInt.norm_natCast_lt_one_iff.2 d).ne u

def Fractions [Field K] (a : ℕ → K) (B : ℝ) : Prop :=
  ∀ c > 1, ∃ C : ℝ, ∀ k, ∃ (q : ℕ) (q' : ℤ), 0 < q ∧ q ≤ C * c ^ k ∧ |(q' : ℝ)| ≤ C * (c * B) ^ k ∧ a k = q' / q

theorem Fractions.of_int [Field K] {a : ℕ → K} {C : ℝ} (b : 0 < B) (h : ∀ k, ∃ m : ℤ, a k = m ∧ |(m : ℝ)| ≤ C * B ^ k) : Fractions a B := by
  refine fun c l => ⟨max C 1, fun k => ?_⟩
  obtain ⟨m, e, h⟩ := h k
  refine ⟨1, m, one_pos, ?_, h.trans ?_, by simpa⟩
  · simpa using one_le_mul_of_one_le_of_one_le (le_max_right C 1) (one_le_pow₀ l.le)
  · gcongr; exacts [le_max_left .., le_mul_of_one_le_left b.le l.le]

theorem Fractions.charpoly [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} (b : 0 < B)
    (h : Fractions (fun k => (A ^ k).trace) B) : ∃ Q : ℤ[X], A.charpoly = Q.map (Int.castRingHom _) ∧ ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ B := by
  obtain ⟨P, e⟩ : ∃ P : ℚ[X], P.map (algebraMap ℚ K) = A.charpoly := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
    obtain ⟨C, h⟩ := h 2 one_lt_two
    obtain ⟨x, e⟩ := coeff_mem (F := (Rat.castHom (AlgebraicClosure K)).fieldRange.toSubring) (A.charpoly_monic.map (algebraMap K _))
      (esymm_mem (F := (Rat.castHom (AlgebraicClosure K)).fieldRange) fun k => by
        obtain ⟨q, q', -, -, -, e⟩ := h k
        exact ⟨q' / q, .trans (by simp [show (A ^ k).trace = _ from e]) (Motives.Arithmetic.trace_pow _ A k)⟩) i
    exact ⟨x, (algebraMap K (AlgebraicClosure K)).injective (by simpa using e)⟩
  have m : P.Monic := monic_map_iff.1 (e ▸ A.charpoly_monic)
  obtain ⟨d, A', rfl⟩ : ∃ (d : ℕ) (A' : Matrix (Fin d) (Fin d) ℚ), A'.charpoly = P :=
    ⟨_, _, (charpoly_leftMulMatrix (AdjoinRoot.powerBasis m.ne_zero)).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic m)⟩
  have t {k} {q : ℕ} {q' : ℤ} (h : (A ^ k).trace = q' / q) : (A' ^ k).trace = q' / q := by
    apply (algebraMap ℚ (AlgebraicClosure K)).injective
    rw [Motives.Arithmetic.trace_pow, ← aroots_map _ K, e, ← Motives.Arithmetic.trace_pow, h]; simp
  obtain ⟨Q, f⟩ : ∃ Q : ℤ[X], Q.map (algebraMap ℤ ℚ) = A'.charpoly := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨_, Rat.coe_int_num_of_den_eq_one (den_eq_one fun p _ => ?_)⟩)
    have r {z} : z ∈ A'.charpoly.aroots (PadicAlgCl p) → ‖z‖ ≤ 1 := norm_le_of_sums' one_pos fun c l => (h c l).imp fun C h k => by
      obtain ⟨q, q', o, l, -, e⟩ := h k
      rw [← Motives.Arithmetic.trace_pow, t e, IsScalarTower.algebraMap_apply ℚ ℚ_[p], norm_algebraMap', mul_one]
      have := (Padic.norm_int_le_one (p := p) q').trans (one_le_abs_mul_norm p (Int.natCast_ne_zero.2 o.ne'))
      exact le_trans (by simpa using div_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg _) this) l
    have v (z : PadicAlgCl p) : z ∈ (NormedField.valuation (K := PadicAlgCl p)).integer ↔ ‖z‖ ≤ 1 := .rfl
    have := (v _).1 (coeff_mem (m.map (algebraMap ℚ _)) (fun k => multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun s h =>
      multiset_prod_mem _ fun z m => (v z).2 (r (Multiset.mem_of_le (Multiset.mem_powersetCard.1 h).1 m)))) i)
    rwa [coeff_map, IsScalarTower.algebraMap_apply ℚ ℚ_[p], norm_algebraMap'] at this
  refine ⟨Q, by rw [← e, ← f, Polynomial.map_map]; congr 1; exact RingHom.ext_int .., fun z r => ?_⟩
  rw [← aroots_map _ ℚ, f] at r
  refine norm_le_of_sums' b (fun c l => (h c l).imp fun C h k => ?_) r
  obtain ⟨q, q', o, -, l, e⟩ := h k
  rw [← Motives.Arithmetic.trace_pow, t e]
  exact le_trans (by simpa using div_le_self (abs_nonneg (q' : ℝ)) (Nat.one_le_cast.2 o)) l

end GaussianFoundations.SlidingFunctions.Traces
