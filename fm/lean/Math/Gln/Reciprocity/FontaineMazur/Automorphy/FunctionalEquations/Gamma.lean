import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Phase
import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.Gamma

open MeasureTheory Complex Filter Topology
open scoped Real

namespace FontaineMazurTheory.Automorphy.Completion.Equations

open BaseChangeAndInduction.SupportCharacterSeparation (Ent)
open Weil.Zeta

structure IsSlow (f : ℂ → ℂ) : Prop where
  ent : Ent f
  slow : ∃ θ ∈ slow, ∀ᵐ t, phase f t = θ t

variable {f g : ℂ → ℂ} {z : ℂ}

namespace IsSlow

theorem const {c : ℂ} (hc : c ≠ 0) : IsSlow fun _ => c :=
  ⟨⟨differentiable_const c, fun e => hc (congrFun e 0)⟩, 0, zero_mem _, by simp [phase]⟩

theorem mul (hf : IsSlow f) (hg : IsSlow g) : IsSlow fun s => f s * g s := by
  obtain ⟨θ, mem, eq⟩ := hf.2
  obtain ⟨θ', mem', eq'⟩ := hg.2
  exact ⟨hf.1.mul hg.1, _, add_mem mem mem', ((phase_mul hf.1 hg.1).and (eq.and eq')).mono fun t k => by simp [k]⟩

theorem prod {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} (h : ∀ i, IsSlow (f i)) : IsSlow fun s => ∏ i, f i s :=
  Finset.prod_fn _ f ▸ Finset.prod_induction f IsSlow (fun _ _ => mul) (const one_ne_zero) fun i _ => h i

theorem one_sub (hf : IsSlow f) : IsSlow fun s => f (1 - s) := by
  obtain ⟨θ, mem, eq⟩ := hf.2
  refine ⟨hf.1.refl 1, -fun t => θ (-t), neg_mem fun h => ((mem (-h)).comp (Homeomorph.neg ℝ).map_cocompact.le).congr fun t => ?_,
    ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae eq).mono fun t e => by simp [phase_one_sub, e]⟩
  simp [add_comm]

theorem linear (z : ℂ) : IsSlow (· + z) := by
  have far : Tendsto (fun t : ℝ => t * I) (cocompact ℝ) (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 ((tendsto_norm_cocompact_atTop (E := ℝ)).congr (by simp))
  have lim : Tendsto (phase (· + z)) (cocompact ℝ) (𝓝 0) :=
    ((continuous_re.tendsto 0).comp (tendsto_inv₀_cobounded.comp ((tendsto_add_const_cobounded z).comp
      ((tendsto_const_add_cobounded (1 / 2)).comp far)))).congr fun t => by simp [phase, logDeriv_apply]
  exact ⟨⟨by fun_prop, fun e => by simpa using congrFun e (1 - z)⟩, _,
    fun h => by simpa using (lim.comp (Homeomorph.addRight h).map_cocompact.le).sub lim, .of_forall fun _ => rfl⟩

private theorem gamma_aux (hz : 1 ≤ z.re) : IsSlow fun s => (Gammaℝ (s + z))⁻¹ := by
  have le (t : ℝ) : 1 ≤ (1 / 2 + t * I + z).re := by simp; linarith
  refine ⟨Ent.shift ⟨differentiable_Gammaℝ_inv, fun e => by simpa [Gammaℝ_one] using congrFun e 1⟩ z,
    fun t => (-gammaTerm (1 / 2 + t * I + z)).re, fun h => ?_, .of_forall fun t => ?_⟩
  · refine ((continuous_re.tendsto 0).comp ((Real.tendsto_integral_exp_smul_cocompact ((Set.Ioi 0).indicator fun v =>
      gaussKernel (1 / 2 + h * I + z) v - gaussKernel (1 / 2 + z) v)).comp
        (tendsto_cocompact_mul_left₀ (inv_ne_zero Real.two_pi_pos.ne')))).congr fun t => ?_
    simp only [Function.comp_apply, ← sub_re, gammaTerm, neg_sub, sub_sub_sub_cancel_right]
    rw [← integral_sub (integrableOn_gaussKernel (le _)) (integrableOn_gaussKernel (le _)), ← integral_indicator measurableSet_Ioi]
    congr 2; ext v
    by_cases hv : v ∈ Set.Ioi 0
    · simp only [Set.indicator_of_mem hv, gaussKernel, ← sub_div, sub_sub_sub_cancel_right, Circle.smul_def, Real.fourierChar_apply,
        smul_eq_mul, ← mul_div_assoc, mul_sub, ← exp_add, show 2 * π * -(v * ((2 * π)⁻¹ * t)) = -(v * t) by field_simp]
      push_cast; ring_nf
    · simp only [Set.indicator_of_notMem hv, smul_zero]
  · have ne := Gammaℝ_ne_zero_of_re_pos (one_pos.trans_le (le t))
    rw [phase, logDeriv_apply, (((hasDerivAt_Gammaℝ (le t)).comp_add_const _ z).fun_inv ne).deriv]
    generalize Gammaℝ _ = G at ne
    congr 1; field_simp

theorem gammaℝ (z : ℂ) : IsSlow fun s => (Gammaℝ (s + z))⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 - z.re)
  induction n generalizing z with
  | zero => exact gamma_aux (by simpa using hn)
  | succ n ih =>
    convert ((const (c := (2 * π)⁻¹) (by simp)).mul (linear z)).mul (ih (z + 2) (by simp at hn ⊢; linarith)) using 2 with s
    rw [← add_assoc]
    rcases eq_or_ne (s + z) 0 with e | ne
    · simp [e, Gammaℝ_def]
    · rw [Gammaℝ_add_two ne]; field_simp

theorem iR (e : ℕ) (z : ℂ) : IsSlow fun s => RankinSelbergTheory.iR e (s + z) := by
  simp only [RankinSelbergTheory.iR, add_assoc]; exact gammaℝ _

theorem iC (l : ℤ) (z : ℂ) : IsSlow fun s => RankinSelbergTheory.iC l (s + z) := by
  simp only [RankinSelbergTheory.iC, ← Gammaℝ_mul_Gammaℝ_add_one, mul_inv, add_assoc]; exact (gammaℝ _).mul (gammaℝ _)

end IsSlow

end FontaineMazurTheory.Automorphy.Completion.Equations
