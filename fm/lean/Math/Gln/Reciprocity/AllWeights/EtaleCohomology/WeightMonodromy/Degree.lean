import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Semisimple

open Polynomial

section

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_add_lt {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

omit [IsUltrametricDist K] in
theorem norm_mul_lt {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha hb

omit [IsUltrametricDist K] in
theorem norm_pow_le_one {a : K} (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg a) ha

theorem norm_pow_sub_pow_lt {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + (a - b) * b ^ n by ring]
    exact norm_add_lt (norm_mul_lt ih ha) (norm_mul_lt h (norm_pow_le_one hb n))

theorem norm_le_one_of_isIntegral {a : K} (h : IsIntegral ℤ a) : ‖a‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := K))).mem_of_integral h.tower_top

end

variable {p : ℕ} [Fact p.Prime]

theorem exists_monic {z : PadicAlgCl p} (hz : ‖z‖ ≤ 1) : ∃ P : ℤ[X], P.Monic ∧ ‖aeval z P‖ < 1 := by
  have monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  have coeff := (spectralValue_le_one_iff monic).1 hz
  have near (i : ℕ) : ∃ n : ℤ, ‖(n : ℚ_[p]) - (minpoly ℚ_[p] z).coeff i‖ < 1 := by
    obtain ⟨n, hn⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, coeff i⟩ : ℤ_[p]) one_pos
    have hn : dist ((minpoly ℚ_[p] z).coeff i) (n : ℚ_[p]) < 1 := hn
    rw [dist_comm, dist_eq_norm] at hn
    exact ⟨n, hn⟩
  choose n hn using near
  refine ⟨X ^ (minpoly ℚ_[p] z).natDegree + ∑ i ∈ Finset.range (minpoly ℚ_[p] z).natDegree, C (n i) * X ^ i, monic_X_pow_add ?_, ?_⟩
  · rw [Finset.sum_range]
    exact degree_sum_fin_lt fun i : Fin _ => n i
  · have zero := minpoly.aeval ℚ_[p] z
    rw [monic.as_sum] at zero
    simp only [map_add, map_sum, map_mul, aeval_X_pow, aeval_C] at zero ⊢
    rw [eq_neg_of_add_eq_zero_left zero, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (fun a : PadicAlgCl p => ‖a‖ < 1) (fun _ _ => norm_add_lt) (by simp) fun i _ => ?_
    rw [← sub_mul]
    refine norm_mul_lt ?_ (norm_pow_le_one hz i)
    rw [eq_intCast, ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_sub]
    exact (PadicAlgCl.norm_extends p _).trans_lt (hn i)

theorem exists_near {Q : Type} [Field Q] [IsAlgClosed Q] (ε : Q →+* PadicAlgCl p) {z : PadicAlgCl p} (hz : ‖z‖ ≤ 1) :
    ∃ x : 𝓞 Q, ‖z - ε x‖ < 1 := by
  obtain ⟨P, monic, small⟩ := exists_monic hz
  by_contra! far
  refine small.not_ge ?_
  have e : aeval z P = eval₂RingHom ε z (P.map (algebraMap ℤ Q)) := by
    rw [coe_eval₂RingHom, eval₂_map, aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  rw [e, (IsAlgClosed.splits (P.map (algebraMap ℤ Q))).eq_prod_roots_of_monic (monic.map _), map_multiset_prod, Multiset.map_map]
  refine Multiset.prod_induction (fun a : PadicAlgCl p => 1 ≤ ‖a‖) _ (fun a b ha hb => ?_) (by simp) fun a ha => ?_
  · rw [norm_mul]
    exact one_le_mul_of_one_le_of_one_le ha hb
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    have root : eval₂ (algebraMap ℤ Q) x P = 0 := by
      rw [eval₂_eq_eval_map]
      exact isRoot_of_mem_roots hx
    have : 1 ≤ ‖z - ε x‖ := far ⟨x, P, monic, root⟩
    simpa using this

theorem norm_apply {F : IntermediateField ℚ_[p] (PadicAlgCl p)} (g : Gal(PadicAlgCl p/F)) (z : PadicAlgCl p) : ‖g z‖ = ‖z‖ :=
  (spectralNorm_eq_of_equiv (g.restrictScalars ℚ_[p]) z).symm

theorem exists_pow_sub_pow {a b : ℕ} (lt : a < b) : ∃ z : PadicAlgCl p, ‖z‖ ≤ 1 ∧ z ^ b - z ^ a = 1 := by
  have deg : (X ^ a + 1 : ℤ[X]).degree < b :=
    (degree_add_le _ _).trans_lt (max_lt (by rw [degree_X_pow]; exact_mod_cast lt) (by rw [degree_one]; exact_mod_cast Nat.zero_lt_of_lt lt))
  have monic := monic_X_pow_sub deg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl p) (X ^ b - (X ^ a + 1) : ℤ[X]) (by
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact_mod_cast (Nat.zero_lt_of_lt lt).ne')
  refine ⟨z, norm_le_one_of_isIntegral ⟨_, monic, hz⟩, ?_⟩
  simp only [map_sub, map_add, aeval_X_pow, map_one] at hz
  linear_combination hz

end Semisimple

variable {p : ℕ} [Fact p.Prime]


variable {F : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem hasDegree_iff {Q : Type} [Field Q] [IsAlgClosed Q] (ε : Q →+* PadicAlgCl p) {j : ℕ} {g : Gal(PadicAlgCl p/F)} :
    HasDegree F j g ↔ ∀ x : 𝓞 Q, ‖g⁻¹ (ε x) - ε x ^ p ^ j‖ < 1 := by
  have int (x : 𝓞 Q) : ‖ε x‖ ≤ 1 := Semisimple.norm_le_one_of_isIntegral (map_isIntegral_int ε x.isIntegral_coe)
  refine ⟨fun h x => h _ (int x), fun h z hz => ?_⟩
  obtain ⟨x, hx⟩ := Semisimple.exists_near ε hz
  rw [show g⁻¹ z - z ^ p ^ j = g⁻¹ (z - ε x) + (g⁻¹ (ε x) - ε x ^ p ^ j) + (ε x ^ p ^ j - z ^ p ^ j) by rw [map_sub]; ring]
  exact Semisimple.norm_add_lt (Semisimple.norm_add_lt ((Semisimple.norm_apply _ _).trans_lt hx) (h x))
    (Semisimple.norm_pow_sub_pow_lt (int x) hz (by rwa [norm_sub_rev]) _)

theorem HasDegree.unique {i j : ℕ} {g : Gal(PadicAlgCl p/F)} (hi : HasDegree F i g) (hj : HasDegree F j g) : i = j := by
  wlog le : i ≤ j generalizing i j
  · exact (this hj hi (le_of_not_ge le)).symm
  refine le.eq_of_not_lt fun lt => ?_
  obtain ⟨z, hz, e⟩ := Semisimple.exists_pow_sub_pow (p := p) (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt lt)
  have := Semisimple.norm_add_lt (hi z hz) ((norm_sub_rev _ _).trans_lt (hj z hz))
  rw [sub_add_sub_cancel', e, norm_one] at this
  exact this.false

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
