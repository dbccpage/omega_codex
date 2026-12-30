import Mathlib

noncomputable section

namespace DeRhamLocal.PurityAux

open Polynomial IntermediateField

variable {E : Type} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

theorem norm_eq_spectralValue (K : Subfield E) (hK : IsClosed (K : Set E)) (nt : ∃ x ∈ K, 1 < ‖x‖)
    {b : E} (hb : IsIntegral K b) : ‖b‖ = spectralValue (minpoly K b) := by
  let : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := by
        obtain ⟨x, hx, h⟩ := nt
        exact ⟨⟨x, hx⟩, h⟩ }
  have : CompleteSpace K := hK.completeSpace_coe
  have : IsUltrametricDist K := ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : E) y z⟩
  have : FiniteDimensional K K⟮b⟯ := adjoin.finiteDimensional hb
  let f : AbsoluteValue K⟮b⟯ ℝ :=
    { toFun := fun x => ‖(x : E)‖
      map_mul' := fun x y => by simp
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by simp
      add_le' := fun x y => by simpa using norm_add_le (x : E) y }
  have := spectralNorm_unique_field_norm_ext (K := K) (f := f) (fun x => rfl) (AdjoinSimple.gen K b)
  rw [spectralNorm, minpoly_gen] at this
  exact this

theorem norm_aeval_minpoly [IsAlgClosed E] (K : Subfield E) (hK : IsClosed (K : Set E))
    (nt : ∃ x ∈ K, 1 < ‖x‖) {b : E} (hb : IsIntegral K b) (z : K) :
    ‖aeval (z : E) (minpoly K b)‖ = ‖b - z‖ ^ (minpoly K b).natDegree := by
  have hs : ((minpoly K b).map (algebraMap K E)).Splits := IsAlgClosed.splits _
  have hm := (minpoly.monic hb).map (algebraMap K E)
  rw [← eval_map_algebraMap, hs.eval_eq_prod_roots_of_monic hm,
    ← natDegree_map (algebraMap K E), hs.natDegree_eq_card_roots]
  have key : ∀ r ∈ ((minpoly K b).map (algebraMap K E)).roots, ‖(z : E) - r‖ = ‖b - z‖ := by
    intro r hr
    have h1 : IsConjRoot K b r := (isConjRoot_iff_mem_minpoly_aroots hb).2 hr
    have h2 := h1.sub_algebraMap z
    have hb' : IsIntegral K (b - algebraMap K E z) := hb.sub isIntegral_algebraMap
    have e1 := norm_eq_spectralValue K hK nt hb'
    have e2 := norm_eq_spectralValue K hK nt (h2.isIntegral hb')
    rw [norm_sub_rev]
    change ‖r - algebraMap K E z‖ = ‖b - algebraMap K E z‖
    rw [e1, e2, isConjRoot_def.1 h2]
  generalize ((minpoly K b).map (algebraMap K E)).roots = s at key
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ',
      key r (Multiset.mem_cons_self ..), ih fun r hr => key r (Multiset.mem_cons_of_mem hr)]

theorem mem_of_approx_roots [IsAlgClosed E] (K : Subfield E) (hK : IsClosed (K : Set E))
    (nt : ∃ x ∈ K, 1 < ‖x‖) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hval : ∀ c : E, ‖c‖ ≤ 1 → ∃ x ∈ K, ‖x‖ = ‖c‖)
    (hroot : ∀ Q : K[X], Q.Monic → 0 < Q.natDegree → (∀ n, ‖Q.coeff n‖ ≤ 1) →
      ∃ z : K, ‖aeval (z : E) Q‖ ≤ ρ)
    {a : E} (ha : IsIntegral K a) (le : ‖a‖ ≤ 1) : a ∈ K := by
  have : FiniteDimensional K K⟮a⟯ := adjoin.finiteDimensional ha
  set D := Module.finrank K K⟮a⟯ with hD
  have Dpos : D ≠ 0 := Module.finrank_pos.ne'
  have step : ∀ x ∈ K, ‖a - x‖ ≤ 1 → ∃ y ∈ K, ‖a - y‖ ^ D ≤ ‖a - x‖ ^ D * ρ := by
    intro x hx hle
    by_cases hax : a - x = 0
    · exact ⟨x, hx, by simp [hax, Dpos]⟩
    obtain ⟨c, hc, e⟩ := hval _ hle
    have c0 : c ≠ 0 := by
      rintro rfl
      exact hax (by simpa using e.symm)
    have hmem : (a - x) / c ∈ K⟮a⟯ :=
      div_mem (sub_mem (mem_adjoin_simple_self K a) (K⟮a⟯.algebraMap_mem ⟨x, hx⟩))
        (K⟮a⟯.algebraMap_mem ⟨c, hc⟩)
    have hb : IsIntegral K ((a - x) / c) :=
      (Algebra.IsIntegral.isIntegral (R := K) (⟨_, hmem⟩ : K⟮a⟯)).map K⟮a⟯.val
    have hdeg : (minpoly K ((a - x) / c)).natDegree ≤ D := by
      have := minpoly.natDegree_le (A := K) (⟨_, hmem⟩ : K⟮a⟯)
      rwa [minpoly_eq] at this
    have hn : ‖(a - x) / c‖ ≤ 1 := by
      rw [norm_div, ← e, div_self (norm_ne_zero_iff.2 c0)]
    rw [norm_eq_spectralValue K hK nt hb, spectralValue_le_one_iff (minpoly.monic hb)] at hn
    obtain ⟨z, hz⟩ := hroot _ (minpoly.monic hb) (minpoly.natDegree_pos hb) hn
    rw [norm_aeval_minpoly K hK nt hb] at hz
    have hz1 : ‖(a - x) / c - z‖ ≤ 1 :=
      (pow_le_one_iff_of_nonneg (norm_nonneg _) (minpoly.natDegree_pos hb).ne').1 (hz.trans h1.le)
    refine ⟨x + c * z, add_mem hx (mul_mem hc z.2), ?_⟩
    have : a - (x + c * z) = c * ((a - x) / c - z) := by field_simp; ring
    rw [this, norm_mul, mul_pow, e]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one (norm_nonneg _) hz1 hdeg).trans hz) (by positivity)
  have iter : ∀ n : ℕ, ∃ y ∈ K, ‖a - y‖ ^ D ≤ ρ ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, zero_mem _, by simpa using pow_le_one₀ (norm_nonneg _) le⟩
    | succ n ih =>
      obtain ⟨x, hx, h⟩ := ih
      obtain ⟨y, hy, h'⟩ := step x hx
        ((pow_le_one_iff_of_nonneg (norm_nonneg _) Dpos).1 (h.trans (pow_le_one₀ h0 h1.le)))
      exact ⟨y, hy, h'.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h h0)⟩
  have : a ∈ closure (K : Set E) := by
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos hη D) h1
    obtain ⟨y, hy, h⟩ := iter n
    exact ⟨y, hy, by
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ D hη.le (h.trans_lt hn)⟩
  rwa [hK.closure_eq] at this

omit [IsUltrametricDist E] [CompleteSpace E] in
theorem inv_one_sub_mem (S : Subring E) (hS : IsClosed (S : Set E)) {s : E} (hs : s ∈ S)
    (lt : ‖s‖ < 1) : (1 - s)⁻¹ ∈ S :=
  hS.mem_of_tendsto (hasSum_geometric_of_norm_lt_one lt).tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ => sum_mem fun i _ => pow_mem hs i)

end DeRhamLocal.PurityAux
