import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Cast

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology Maass

variable [Datum] {σ : Scale} {m : σ → ℕ} {A B : Addr → ℝ}

theorem jetsOf_subset (h : ∀ u, A u ≤ max (B u) 0) (m N : ℕ) : jetsOf m N A ⊆ jetsOf m N B := fun p ⟨a, b⟩ => by
  have q : 0 < A (addr p.1) := pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt b) N.cast_nonneg
  exact ⟨a, b.trans_le (by gcongr; exact (le_max_iff.1 (h _)).resolve_right q.not_ge)⟩

theorem jetsOf_max (A B : Addr → ℝ) (m N : ℕ) : jetsOf m N (A ⊔ B) = jetsOf m N A ∪ jetsOf m N B := by
  ext p; simp [jetsOf, max_mul_of_nonneg, and_or_left]

private def monomials (k : ℕ) : Finset (Fin 3 →₀ ℕ) := (Finset.range k).biUnion Finset.univ.finsuppAntidiag

private theorem mem_monomials {k n} : n ∈ monomials k ↔ n.degree < k := by simp [monomials, Finsupp.degree_eq_sum]

private theorem card_monomials (k : ℕ) : ((monomials k).card : ℝ) = k * (k + 1) * (k + 2) / 6 := by
  rw [monomials, Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 (by simp +contextual [n])]
  induction k with
  | zero => simp
  | succ k h =>
    rw [Finset.sum_range_succ, Nat.cast_add, h, Finset.card_finsuppAntidiag_nat_eq_choose, show (Finset.univ : Finset (Fin 3)).card + k - 1 = k + 2 by simp; omega,
      Nat.choose_symm_add, Nat.cast_choose_two]
    push_cast; ring

private theorem abs_card_monomials {x c : ℝ} {N : ℕ} (p : 0 ≤ x) (l : x ≤ c) (n : 1 ≤ N) :
    |(monomials ⌈x * N⌉₊).card / (N : ℝ) ^ 3 - x ^ 3 / 6| ≤ 2 * (c + 3) ^ 2 / N := by
  have n : (1 : ℝ) ≤ N := mod_cast n
  have a := Nat.le_ceil (x * N)
  have b := (Nat.ceil_lt_add_one (a := x * N) (by positivity)).le
  rw [card_monomials, abs_of_nonneg]
  · calc _ ≤ (x * N + 3) * (x * N + 3) * (x * N + 3) / 6 / (N : ℝ) ^ 3 - x ^ 3 / 6 := by gcongr ?_ * ?_ * ?_ / 6 / _ - _ <;> linarith
      _ = (3 * x ^ 2 + 9 * x / N + 9 / N ^ 2) / 2 / N := by field_simp; ring
      _ ≤ (3 * x ^ 2 + 9 * x / 1 + 9 / 1 ^ 2) / 2 / N := by gcongr
      _ ≤ _ := by gcongr ?_ / _; nlinarith
  · rw [sub_nonneg]
    calc _ = x * N * (x * N) * (x * N) / 6 / (N : ℝ) ^ 3 := by field_simp
      _ ≤ _ := by gcongr ?_ * ?_ * ?_ / 6 / _ <;> linarith

private theorem jetsOf_eq {C} (k : IsCompact C) (z : ∀ u ∉ C, A u ≤ 0) (m N : ℕ) :
    jetsOf m N A = ((finite_sites k m).toFinset.sigma fun a => monomials ⌈max (A (addr a)) 0 * N⌉₊).map (Equiv.sigmaEquivProd _ _).toEmbedding := by
  ext p
  simp only [Finset.mem_coe, Finset.mem_map_equiv, Equiv.sigmaEquivProd_symm_apply, Finset.mem_sigma, Set.Finite.mem_toFinset, mem_monomials, Nat.lt_ceil,
    max_mul_of_nonneg _ _ (N.cast_nonneg (α := ℝ)), zero_mul, lt_max_iff, (Nat.cast_nonneg (α := ℝ) _).not_gt, or_false]
  exact ⟨fun h => ⟨⟨h.1, by_contra fun n => h.2.not_ge ((mul_nonpos_of_nonpos_of_nonneg (z _ n) N.cast_nonneg).trans (Nat.cast_nonneg _))⟩, h.2⟩, .imp_left And.left⟩

theorem IsThickness.finite_jets (hA : IsThickness A) (m N : ℕ) : (jetsOf m N A).Finite :=
  let ⟨_, k, z⟩ := hA.compact; jetsOf_eq k z m N ▸ Finset.finite_toSet _

theorem IsThickness.eventually_ncard_jets (hA : IsThickness A) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∀ m ≥ n, ∀ N ≥ n, ∀ v,
    |(jetsOf m N fun u => A (u + v)).ncard / (N * (ℓ : ℝ) ^ (3 * m)) ^ 3 - mass A| ≤ ε := by
  obtain ⟨C, k, z⟩ := hA.compact
  obtain ⟨c, hc, l⟩ := hA.exists_le
  obtain ⟨g, hg, sg, p, one⟩ := Sums.exists_bump k
  have z' u (n : u ∉ tsupport g) : A u ≤ 0 := z u fun m => n (subset_tsupport g (by simp [one u m]))
  obtain ⟨n, h⟩ := eventually_atTop.1 <| ((eventually_sum_sites hA.continuous_cube hA.hasCompactSupport_cube (half_pos hε)).and (eventually_sum_sites hg sg one_pos)).and <|
    (eventually_ge_atTop 1).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * (c + 3) ^ 2 * (1 + density * ∫ u, g u))).eventually_le_const (half_pos hε))
  refine ⟨n, fun m hm N hN v => ?_⟩
  obtain ⟨n1, small⟩ := (h N hN).2
  have a := (h m hm).1.1 0 v
  have b := sub_le_iff_le_add.1 (le_of_abs_le ((h m hm).1.2 0 v))
  have k' := (Homeomorph.addRight v).isCompact_preimage.2 sg
  have e (f : Addr → ℝ) (h : ∀ u ∉ tsupport g, f u = 0) :
      ∑ᶠ (a : D) (_ : matL a - 0 ∈ matricesWithRowsInSubgroup m), f (addr a + v) = ∑ a ∈ (finite_sites k' m).toFinset, f (addr a + v) :=
    finsum_cond_eq_sum_of_cond_iff _ fun n => by simp [not_imp_comm.1 (h _) n]
  rw [e (fun u => max (A u) 0 ^ 3 / 6) fun u n => by simp [z' u n]] at a
  rw [e g fun _ => image_eq_zero_of_notMem_tsupport] at b
  rw [jetsOf_eq k' (fun u => z' (u + v)), Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma, ← add_halves ε]
  refine (abs_sub_le ..).trans (add_le_add (le_trans ?_ small) a)
  have q := pow_pos (one_pos.trans Sums.one_lt) (9 * m)
  rw [show (N * (ℓ : ℝ) ^ (3 * m)) ^ 3 = N ^ 3 * ℓ ^ (9 * m) by ring, ← div_div, ← sub_div, abs_div, abs_of_pos q, Nat.cast_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib, mul_div_right_comm]
  grw [← b, Finset.abs_sum_le_sum_abs]
  rw [← mul_div_assoc, Finset.mul_sum]
  gcongr with a
  by_cases i : addr a + v ∈ C
  · rw [one _ i, mul_one]; exact abs_card_monomials (le_max_right ..) (max_le (l _) hc.le) n1
  · exact le_trans (by simp [z _ i, card_monomials]) (mul_nonneg (by positivity) (p _))

theorem IsThickness.tendsto_ncard_jets (hA : IsThickness A) (hm : IsLevel m) :
    Tendsto (fun i => (jetsOf (m i) (σ.N i) A).ncard / (unitDeg m i : ℝ) ^ 3) σ.𝒰 (𝓝 (mass A)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨n, h⟩ := hA.eventually_ncard_jets p
  filter_upwards [hm.tendsto.eventually_ge_atTop n, σ.tendsto_N.eventually_ge_atTop n] with i a b
  simpa [unitDeg, Real.dist_eq] using h _ a _ b 0

theorem IsThickness.poly_ncard_jets (hA : IsThickness A) (hm : σ.Poly fun i => ℓ ^ m i) : σ.Poly fun i => (jetsOf (m i) (σ.N i) A).ncard := by
  obtain ⟨n, h⟩ := hA.eventually_ncard_jets one_pos
  obtain ⟨c, l⟩ := exists_nat_ge (1 + mass A)
  refine ((Scale.Poly.const c).mul ((Scale.Poly.N.mul ((hm.mul (.const (ℓ ^ n))).pow 3)).pow 3)).mono ?_
  filter_upwards [σ.tendsto_N.eventually_ge_atTop n] with i b
  have s : jetsOf (m i) (σ.N i) A ⊆ jetsOf (m i + n) (σ.N i) A := fun p h => ⟨fun j => le_trans (h.1 j) (pow_le_pow_right₀ Sums.one_lt.le le_self_add), h.2⟩
  refine (Set.ncard_le_ncard s (hA.finite_jets _ _)).trans ?_
  have := (sub_le_iff_le_add.1 (le_of_abs_le (h (m i + n) le_add_self _ b 0))).trans l
  have p := one_pos.trans Sums.one_lt
  have q := σ.N_pos i
  rw [div_le_iff₀ (by positivity), pow_mul', pow_add] at this
  simp only [add_zero] at this; exact_mod_cast this

end SteinbergRankThree.Coordinates
