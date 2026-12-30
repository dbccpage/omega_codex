import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.IndependentCurves
import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.InnerProductLimit

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

variable {F : Type} [Field F] [NumberField F] {bad : Finset ℕ} {Y Z : Completion.System F} {W : WeierstrassCurve (𝓞 F)}

def HasInducedTwists (bad : Finset ℕ) (Z : Completion.System F) : Prop :=
  ∀ W : WeierstrassCurve (𝓞 F), W.Δ ≠ 0 → IsAutomorphic (bad ∪ badPrimes W) (inducedAt (product Z (curveSystem W)))

theorem traces_twist (Z : Completion.System F) (W : WeierstrassCurve (𝓞 F)) :
    traces (product Z (curveSystem W)) = fun v => traces Z v * curveTrace W v := by
  ext v
  rw [traces_product, Pi.mul_apply, traces_curveSystem]

theorem norm_sub_sq_eq (x y : ℂ) : ‖x - y‖ ^ 2 = (x * conj x).re + (y * conj y).re + -2 * (x * conj y).re := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem card_degreeOne_le (p : ℕ) : {v ∈ primesAbove F {p} | residueDegree v = 1}.card ≤ Module.finrank ℚ F := by
  by_cases hp : p.Prime
  · have h : IsBounded 1 (fun _ : Place F => ({1} : Multiset ℂ)) := ⟨by simp, by simp⟩
    have := h.sumsLE p hp 1
    simpa [fieldSums_one] using this
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun (v : Place F) (mem : v ∈ primesAbove F {p}) _ =>
      hp (mem_primesAbove_singleton.1 mem ▸ v.residueChar_prime))]
    exact Nat.zero_le _

theorem inducedAt_twist_eq (hY : HasInducedTwists bad Y) (hZ : HasInducedTwists bad Z) (oneY : HasInner (traces Y) (traces Y) 1)
    (oneZ : HasInner (traces Z) (traces Z) 1) {m : ℝ} (inner : HasInner (traces Y) (traces Z) m) (le : 1 ≤ m) (ne : W.Δ ≠ 0) {u : Place ℚ}
    (good : u.residueChar ∉ bad ∪ badPrimes W) : inducedAt (product Y (curveSystem W)) u = inducedAt (product Z (curveSystem W)) u := by
  obtain ⟨a, ha⟩ := (hY W ne).exists_inner (hY W ne)
  obtain ⟨b, hb⟩ := (hZ W ne).exists_inner (hZ W ne)
  obtain ⟨c, hc⟩ := (hY W ne).exists_inner (hZ W ne)
  refine (hY W ne).apply_eq (hZ W ne) ha hb hc ?_ good
  rw [hasInner_inducedAt_iff] at ha hb hc
  have compare := ((ha.add hb).add (hc.const_mul (-2))).le
    (((PrimeMean.add oneY oneZ).add (PrimeMean.const_mul inner (-2))).const_mul (Module.finrank ℚ F * 4))
    ((eventually_above (eventually_abs_curveTrace_le ne)).mono fun p bound _ => ?_)
  · nlinarith [(Module.finrank ℚ F).cast_nonneg (α := ℝ)]
  rw [← norm_sub_sq_eq, traces_twist, traces_twist, inducedTrace, inducedTrace, ← Finset.sum_sub_distrib, Complex.re_sum, Complex.re_sum,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  refine mul_le_mul (Nat.cast_le.2 (card_degreeOne_le p)) (Finset.sum_le_sum fun v mem => ?_) (by positivity) (by positivity)
  rw [← norm_sub_sq_eq, ← sub_mul, norm_mul, mul_pow, mul_comm, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (bound v (mem_primesAbove_singleton.1 (Finset.mem_filter.1 mem).1)) 2).trans
    (by norm_num)) (by positivity)

theorem multiset_eq_of_pos {A B : Multiset ℂ} (hA : 0 ∉ A) (hB : 0 ∉ B) (h : ∀ n > 0, (A.map (· ^ n)).sum = (B.map (· ^ n)).sum) : A = B := by
  have padded : A + .replicate B.card 0 = B + .replicate A.card 0 := Poles.multiset_eq_of_sums fun n => by
    obtain rfl | pos := n.eq_zero_or_pos
    · simp [add_comm]
    · simp [h n pos, pos.ne']
  ext z
  obtain rfl | ne := eq_or_ne z 0
  · simp [hA, hB]
  · simpa [Multiset.count_replicate, ne.symm] using congrArg (Multiset.count z) padded

theorem eq_of_inducedAt_twist_eq {v : Place F} (odd : v.residueChar ≠ 2) (hY : 0 ∉ Y v) (hZ : 0 ∉ Z v)
    (h : ∀ W : WeierstrassCurve (𝓞 F), W.Δ ≠ 0 → v.residueChar ∉ badPrimes W →
      inducedAt (product Y (curveSystem W)) (v.under (𝓞 ℚ)) = inducedAt (product Z (curveSystem W)) (v.under (𝓞 ℚ))) : Y v = Z v := by
  classical
  refine multiset_eq_of_pos hY hZ fun n pos => ?_
  let term (u : Place F) (V : WeierstrassCurve (𝓞 F ⧸ u.asIdeal)) : ℂ := residueDegree u *
    (powerSum (residueDegree u) (Y u) (residueDegree v * n) - powerSum (residueDegree u) (Z u) (residueDegree v * n)) *
      powerSum (residueDegree u) (parameters V) (residueDegree v * n)
  have zero (V : ∀ u : Place F, WeierstrassCurve (𝓞 F ⧸ u.asIdeal)) (smooth : ∀ u : Place F, u.residueChar = v.residueChar → (V u).Δ ≠ 0) :
      ∑ u ∈ primesAbove F {v.residueChar}, term u (V u) = 0 := by
    obtain ⟨W, ne, eq⟩ := exists_reduction_eq (primesAbove F {v.residueChar}) V
    have := congrArg (fun A : Multiset ℂ => (A.map (· ^ (residueDegree v * n))).sum)
      (h W ne ((notMem_badPrimes ne).2 fun u e => eq u (mem_primesAbove_singleton.2 e) ▸ smooth u e))
    simp only [OtherFields.sum_inducedAt, ← under_eq_iff.1 (rfl : v.under (𝓞 ℚ) = _), powerSum_product] at this
    rw [← sub_eq_zero.2 this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u mem => ?_
    simp only [term, curveSystem, eq u mem]
    ring
  have (u : Place F) : Nonempty (WeierstrassCurve (𝓞 F ⧸ u.asIdeal)) := ⟨⟨0, 0, 0, 0, 0⟩⟩
  choose! V smooth _ using fun (u : Place F) (e : u.residueChar = v.residueChar) => exists_reduction_ne u (e ▸ odd) pos 0
  obtain ⟨V', smooth', ne⟩ := exists_reduction_ne v odd pos ((parameters (V v)).map (· ^ n)).sum
  have both := (zero (Function.update V v V') fun u e => by obtain rfl | k := eq_or_ne u v <;> simp [*]).trans (zero V smooth).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem v (mem_primesAbove_singleton.2 rfl) fun u _ k => by simp [k]] at both
  simpa [term, powerSum_mul (residueDegree_pos v), sub_eq_zero, ne, (residueDegree_pos v).ne'] using both

variable (induction : RamanujanSelberg.C1 ℚ F) (change : RamanujanSelberg.BaseChangeExists ℚ F) (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (modular : EllipticCurvesAreModular F)
include induction tensor modular

theorem IsAutomorphic.hasInducedTwists (h : IsAutomorphic bad Y) (ramified : ramifiedPrimes F ⊆ bad) : HasInducedTwists bad Y := fun _ ne =>
  ((h.mono Finset.subset_union_left).mul tensor ((isAutomorphic_curveSystem modular ne).mono Finset.subset_union_right)).induce induction
    (ramified.trans Finset.subset_union_left)

include change

theorem HasInducedTwists.exists_inner (hY : HasInducedTwists bad Y) (hZ : HasInducedTwists bad Z) (boundY : ∃ C, ∀ v, ‖traces Y v‖ ≤ C)
    (boundZ : ∃ C, ∀ v, ‖traces Z v‖ ≤ C) : ∃ m : ℕ, HasInner (traces Y) (traces Z) m := by
  obtain ⟨W, ne, independent⟩ := exists_independent induction change tensor modular
  refine exists_nat_hasInner boundY boundZ (e := fun k => curveTrace (W k)) (fun k => eventually_abs_curveTrace_le (ne k)) (fun k => ?_) independent
    fun k => ?_
  · have h := isAutomorphic_curveSystem modular (ne k)
    obtain ⟨m, hm⟩ := h.exists_inner h
    exact ⟨m, h.one_le hm, PrimeMean.congr hm (.of_forall fun p _ => by simp [inducedTrace, traces_curveSystem, sq])⟩
  · simpa only [hasInner_inducedAt_iff, traces_twist] using (hY _ (ne k)).exists_inner (hZ _ (ne k))

theorem exists_form (twists : HasInducedTwists bad Z) (induced : IsAutomorphic bad (inducedAt Z)) (ramified : ramifiedPrimes F ⊆ bad)
    (bound : ∃ C, ∀ v, ‖traces Z v‖ ≤ C) (one : HasInner (traces Z) (traces Z) 1) :
    ∃ f : RamanujanSelberg.Form F, ∀ v : Place F, v.residueChar ∉ bad → v.residueChar ≠ 2 → 0 ∉ Z v → RamanujanSelberg.Sat v f.φ (Z v) := by
  obtain ⟨ι, _, _, f, hf⟩ := induced.restrict change
  have almost : ∀ᶠ v : Place F in cofinite, v.residueChar ∉ bad := tendsto_residueChar.eventually bad.eventually_cofinite_notMem
  have unit (i v) (good : v.residueChar ∉ bad) : ∀ z ∈ satake (f i) v, ‖z‖ = 1 := fun z hz =>
    (hf v good).2.2 z ((hf v good).2.1 ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hz⟩)
  have part (i) : IsAutomorphic bad (satake (f i)) :=
    ⟨Unit, inferInstance, inferInstance, fun _ => f i, fun v good => ⟨fun _ => (hf v good).1 i, by simp, unit i v good⟩⟩
  have own (i) := (part i).hasInducedTwists induction tensor modular ramified
  choose m inner using fun i => twists.exists_inner induction change tensor modular (own i) bound (part i).exists_bound
  have total := induced.one_le <| hasInner_restriction_iff.1 <| (HasInner.sum inner).congr <| almost.mono fun v good _ => by
    simp only [traces, (hf v good).2.1, Multiset.sum_sum]
  obtain ⟨i, -, pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (zero_lt_one.trans_le total).ne'
  refine ⟨f i, fun v good odd nonzero => ?_⟩
  rw [eq_of_inducedAt_twist_eq (Y := Z) (Z := satake (f i)) odd nonzero (fun k => by simpa using unit i v good 0 k) fun W ne smooth =>
    inducedAt_twist_eq twists (own i) one (hasInner_self (almost.mono fun v good => ⟨_, (hf v good).1 i, unit i v good⟩)) (inner i)
      (Nat.one_le_cast_iff_ne_zero.2 (Nat.cast_ne_zero.1 pos)) ne
      (under_eq_iff.1 (rfl : v.under (𝓞 ℚ) = _) ▸ Finset.notMem_union.2 ⟨good, smooth⟩)]
  exact (hf v good).1 i

end FontaineMazurTheory.Automorphy.EllipticTwists
