import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.IntegralInnerProduct
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.QuadraticCharacters
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.QuadraticTowers

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped ComplexConjugate

namespace ReciprocityAllWeights.Setting.Within

variable {S : Setting} {𝒜 : ∀ (K : Type) [Field K] [NumberField K], Prop} (L : S.Within 𝒜) {F : Type} [Field F] [NumberField F] {bad : Finset ℕ} {Y Z : System F}

theorem norm_sub_sq_eq (x y : ℂ) : ‖x - y‖ ^ 2 = (x * conj x).re + (y * conj y).re + -2 * (x * conj y).re := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

include L

theorem induced_baseChange_eq (hY : S.HasChangesWithin 𝒜 bad Y) (hZ : S.HasChangesWithin 𝒜 bad Z) (oneY : S.Inner (traces Y) (traces Y) 1)
    (oneZ : S.Inner (traces Z) (traces Z) 1) {m : ℝ} (inner : S.Inner (traces Y) (traces Z) m) (le : 1 ≤ m)
    (K : Type) [Field K] [NumberField K] [Algebra F K] (hK : 𝒜 K) {u : Place ℚ} (good : S.char u ∉ bad ∪ ramifiedPrimes K) :
    induced (baseChange K Y) u = induced (baseChange K Z) u := by
  obtain ⟨a, ha⟩ := (L.field ℚ).exists_inner (hY K hK) (hY K hK)
  obtain ⟨b, hb⟩ := (L.field ℚ).exists_inner (hZ K hK) (hZ K hK)
  obtain ⟨c, hc⟩ := (L.field ℚ).exists_inner (hY K hK) (hZ K hK)
  refine (L.field ℚ).apply_eq (hY K hK) (hZ K hK) ha hb hc ?_ good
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

theorem hasInducedChanges (hF : 𝒜 F) (h : S.Automorphic bad Y) : S.HasChangesWithin 𝒜 bad Y := fun K _ _ _ hK =>
  L.induce hK ((L.field K).mono (L.change K hF hK h) Finset.subset_union_left) Finset.subset_union_right

theorem exists_inner (hF : 𝒜 F) (hY : S.HasChangesWithin 𝒜 bad Y) (hZ : S.HasChangesWithin 𝒜 bad Z) (hY' : S.Automorphic bad (induced Y))
    (hZ' : S.Automorphic bad (induced Z)) (boundY : ∃ C, ∀ v, ‖traces Y v‖ ≤ C) (boundZ : ∃ C, ∀ v, ‖traces Z v‖ ≤ C) :
    ∃ m : ℤ, S.Inner (traces Y) (traces Z) m := by
  obtain ⟨Q, independent⟩ := L.exists_independent hF
  refine L.exists_int_inner boundY boundZ (e := fun k => (Q k).sign)
    (fun k => (L.tendsto_char.eventually (ramifiedPrimes (Q k).K).eventually_cofinite_notMem).mono fun v => L.sign_eq (Q k)) independent fun k => ?_
  obtain ⟨a, ha⟩ := (L.field ℚ).exists_inner (hY (Q k).K (L.quadratic hF (Q k).two)) (hZ (Q k).K (L.quadratic hF (Q k).two))
  obtain ⟨b, hb⟩ := (L.field ℚ).exists_inner (hY (Q k).K (L.quadratic hF (Q k).two)) hZ'
  obtain ⟨c, hc⟩ := (L.field ℚ).exists_inner hY' (hZ (Q k).K (L.quadratic hF (Q k).two))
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

theorem exists_cuspidal (hF : 𝒜 F) (changes : S.HasChangesWithin 𝒜 bad Z) (induction : S.Automorphic bad (induced Z)) (ramified : ramifiedPrimes F ⊆ bad)
    (bound : ∃ C, ∀ v, ‖traces Z v‖ ≤ C) (one : S.Inner (traces Z) (traces Z) 1) :
    ∃ Y : System F, S.Cuspidal bad Y ∧ ∀ v, S.char v ∉ bad → 0 ∉ Z v → Z v = Y v := by
  obtain ⟨ι, _, Y, part, sum⟩ := (L.field F).parts (L.restrict hF induction)
  have own (i) := L.hasInducedChanges hF (part i).2.1
  choose m inner using fun i => L.exists_inner hF changes (own i) induction (L.induce hF (part i).2.1 ramified) bound ((L.field F).bound (part i).2.1)
  have total := (L.field ℚ).one_le induction <| (L.field F).reciprocity.1 <| L.inner_sum inner <|
    (L.tendsto_char.eventually bad.eventually_cofinite_notMem).mono fun v good => by simp only [traces, sum v good, Multiset.sum_sum]
  obtain ⟨i, pos⟩ : ∃ i, 1 ≤ m i := by
    by_contra! no
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => (Int.cast_nonpos (R := ℝ)).2 (show m i ≤ 0 by linarith [no i, Int.lt_iff_add_one_le.1 (no i)])
    linarith
  refine ⟨Y i, (part i).1, fun v good nonzero => L.eq_of_induced_baseChange_eq hF (mt (@ramified _) good) nonzero
    (fun k => by simpa using ((L.field F).unit (part i).2.1 v good).2 0 k) fun K _ _ _ hK smooth => ?_⟩
  exact L.induced_baseChange_eq changes (own i) one (part i).2.2 (inner i) (mod_cast pos) K hK
    (by rw [L.char_under]; exact Finset.notMem_union.2 ⟨good, smooth⟩)

end ReciprocityAllWeights.Setting.Within
