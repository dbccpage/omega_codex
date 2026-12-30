import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.IntegralInnerProduct
import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.QuadraticCharacters

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped ComplexConjugate

namespace ReciprocityAllWeights.Setting.Laws

variable {S : Setting} (L : S.Laws) {F : Type} [Field F] [NumberField F] {bad : Finset ℕ} {Y Z : System F}

theorem norm_sub_sq_eq (x y : ℂ) : ‖x - y‖ ^ 2 = (x * conj x).re + (y * conj y).re + -2 * (x * conj y).re := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

include L

theorem induced_baseChange_eq (hY : S.HasInducedChanges bad Y) (hZ : S.HasInducedChanges bad Z) (oneY : S.Inner (traces Y) (traces Y) 1)
    (oneZ : S.Inner (traces Z) (traces Z) 1) {m : ℝ} (inner : S.Inner (traces Y) (traces Z) m) (le : 1 ≤ m)
    (K : Type) [Field K] [NumberField K] [Algebra F K] {u : Place ℚ} (good : S.char u ∉ bad ∪ ramifiedPrimes K) :
    induced (baseChange K Y) u = induced (baseChange K Z) u := by
  obtain ⟨a, ha⟩ := (L.field ℚ).exists_inner (hY K) (hY K)
  obtain ⟨b, hb⟩ := (L.field ℚ).exists_inner (hZ K) (hZ K)
  obtain ⟨c, hc⟩ := (L.field ℚ).exists_inner (hY K) (hZ K)
  refine (L.field ℚ).apply_eq (hY K) (hZ K) ha hb hc ?_ good
  rw [L.inner_induced_iff] at ha hb hc
  have compare := L.means.le (L.means.add (L.means.add ha hb) (L.means.const_mul hc (-2)))
    (L.means.const_mul (L.means.add (L.means.add oneY oneZ) (L.means.const_mul inner (-2))) (Module.finrank ℚ F * Module.finrank F K ^ 2))
    (.of_forall fun p _ => ?_)
  · have : (Module.finrank ℚ F * Module.finrank F K ^ 2 : ℝ) * (1 + 1 + -2 * m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  rw [← norm_sub_sq_eq, L.inducedTrace_baseChange, L.inducedTrace_baseChange, inducedTrace, inducedTrace, ← Finset.sum_sub_distrib, Complex.re_sum,
    Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  refine mul_le_mul (Nat.cast_le.2 ((L.field F).card_le p)) (Finset.sum_le_sum fun v _ => ?_) (by positivity) (by positivity)
  rw [← norm_sub_sq_eq, ← sub_mul, norm_mul, mul_pow, mul_comm, Complex.norm_natCast]
  gcongr
  exact splitCount_le K v

theorem eq_of_induced_baseChange_eq {v : Place F} (unramified : S.char v ∉ ramifiedPrimes F) (hY : 0 ∉ Y v) (hZ : 0 ∉ Z v)
    (h : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], S.char v ∉ ramifiedPrimes K →
      induced (baseChange K Y) (v.under (𝓞 ℚ)) = induced (baseChange K Z) (v.under (𝓞 ℚ))) : Y v = Z v := by
  refine multiset_eq_of_pos hY hZ fun n pos => ?_
  have fpos := residueDegree_pos v
  obtain ⟨K, _, _, _, -, type⟩ := exists_field F (residueDegree v * n + 2) (by omega) (S.above F (S.char v)) (· = v)
  have below (w : Place K) (e : S.char w = S.char v) := type _ ((L.field F).mem_above.2 ((L.char_under w).trans e))
  obtain ⟨w₁, w₂, -, both, one, large⟩ := (type v ((L.field F).mem_above.2 rfl)).2.2 rfl
  have under : w₁.under (𝓞 F) = v := (both w₁).2 (.inl rfl)
  have value (X : System F) : ((induced (baseChange K X) (v.under (𝓞 ℚ))).map (· ^ (residueDegree v * n))).sum =
      residueDegree v * ((X v).map (· ^ n)).sum := by
    rw [(L.field K).sum_induced, L.char_under, Finset.sum_eq_single_of_mem w₁ ((L.field K).mem_above.2 (by rw [← under, L.char_under]))]
    · rw [residueDegree_tower (F := F), under, one, mul_one, powerSum, if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ fpos]
      simp [baseChange, under, one]
    intro w mem ne
    have big : residueDegree v * n < w.asIdeal.inertiaDeg (𝓞 F) := by
      by_cases e : w.under (𝓞 F) = v
      · rw [((both w).1 e).resolve_left ne, large]; omega
      · rw [(below w ((L.field K).mem_above.1 mem)).2.1 e w rfl]; omega
    rw [powerSum, if_neg, mul_zero]
    refine fun dvd => (Nat.le_of_dvd (Nat.mul_pos fpos pos) dvd).not_gt (big.trans_le ?_)
    rw [residueDegree_tower (F := F)]
    exact Nat.le_mul_of_pos_left _ (residueDegree_pos _)
  have := (value Y).symm.trans ((congrArg _ (congrArg _ (h K (L.notMem_ramifiedPrimes unramified fun w e => (below w e).1 w rfl)))).trans (value Z))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 fpos.ne') this

theorem hasInducedChanges (h : S.Automorphic bad Y) : S.HasInducedChanges bad Y := fun K _ _ _ =>
  (L.field K).induce ((L.field K).mono ((L.field F).change K h) Finset.subset_union_left) Finset.subset_union_right

theorem exists_inner (hY : S.HasInducedChanges bad Y) (hZ : S.HasInducedChanges bad Z) (hY' : S.Automorphic bad (induced Y))
    (hZ' : S.Automorphic bad (induced Z)) (boundY : ∃ C, ∀ v, ‖traces Y v‖ ≤ C) (boundZ : ∃ C, ∀ v, ‖traces Z v‖ ≤ C) :
    ∃ m : ℤ, S.Inner (traces Y) (traces Z) m := by
  obtain ⟨Q, independent⟩ := L.exists_independent (F := F)
  refine L.exists_int_inner boundY boundZ (e := fun k => (Q k).sign)
    (fun k => (L.tendsto_char.eventually (ramifiedPrimes (Q k).K).eventually_cofinite_notMem).mono fun v => L.sign_eq (Q k)) independent fun k => ?_
  obtain ⟨a, ha⟩ := (L.field ℚ).exists_inner (hY (Q k).K) (hZ (Q k).K)
  obtain ⟨b, hb⟩ := (L.field ℚ).exists_inner (hY (Q k).K) hZ'
  obtain ⟨c, hc⟩ := (L.field ℚ).exists_inner hY' (hZ (Q k).K)
  obtain ⟨d, hd⟩ := (L.field ℚ).exists_inner hY' hZ'
  rw [L.inner_induced_iff] at ha hb hc hd
  have twist (X : System F) (p) : S.inducedTrace (fun v => traces X v * (Q k).sign v) p =
      S.inducedTrace (traces (baseChange (Q k).K X)) p - S.inducedTrace (traces X) p := by
    rw [L.inducedTrace_baseChange, inducedTrace, inducedTrace, inducedTrace, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp [Quadratic.sign, mul_sub]
  refine ⟨a + d + -1 * (b + c), ?_⟩
  push_cast
  refine L.means.congr (L.means.add (L.means.add ha hd) (L.means.const_mul (L.means.add hb hc) (-1))) (.of_forall fun p _ => ?_)
  simp only [twist, map_sub, mul_sub, sub_mul, Complex.sub_re]
  ring

theorem exists_cuspidal (changes : S.HasInducedChanges bad Z) (induction : S.Automorphic bad (induced Z)) (ramified : ramifiedPrimes F ⊆ bad)
    (bound : ∃ C, ∀ v, ‖traces Z v‖ ≤ C) (one : S.Inner (traces Z) (traces Z) 1) :
    ∃ Y : System F, S.Cuspidal bad Y ∧ ∀ v, S.char v ∉ bad → 0 ∉ Z v → Z v = Y v := by
  obtain ⟨ι, _, Y, part, sum⟩ := (L.field F).parts ((L.field F).restrict induction)
  have own (i) := L.hasInducedChanges (part i).2.1
  choose m inner using fun i => L.exists_inner changes (own i) induction ((L.field F).induce (part i).2.1 ramified) bound ((L.field F).bound (part i).2.1)
  have total := (L.field ℚ).one_le induction <| (L.field F).reciprocity.1 <| L.inner_sum inner <|
    (L.tendsto_char.eventually bad.eventually_cofinite_notMem).mono fun v good => by simp only [traces, sum v good, Multiset.sum_sum]
  obtain ⟨i, pos⟩ : ∃ i, 1 ≤ m i := by
    by_contra! no
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => (Int.cast_nonpos (R := ℝ)).2 (show m i ≤ 0 by linarith [no i, Int.lt_iff_add_one_le.1 (no i)])
    linarith
  refine ⟨Y i, (part i).1, fun v good nonzero => L.eq_of_induced_baseChange_eq (mt (@ramified _) good) nonzero
    (fun k => by simpa using ((L.field F).unit (part i).2.1 v good).2 0 k) fun K _ _ _ smooth => ?_⟩
  exact L.induced_baseChange_eq changes (own i) one (part i).2.2 (inner i) (mod_cast pos) K
    (by rw [L.char_under]; exact Finset.notMem_union.2 ⟨good, smooth⟩)

end ReciprocityAllWeights.Setting.Laws
