import Gln.GaussianModel.RankTwo.Automorphic.Shimura.UnipotentDerivatives
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.BorelDensity

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {ι : Type} {g : GA F}
open scoped ENNReal

section
variable (s : Finset ι) (c : ι → ℂ) (X Y : ι → Tensor F)

def form (g : GA F) : ℂ := ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * (X i).density (Y j) g

@[fun_prop] theorem continuous_form : Continuous (form s c X Y) := by unfold form; fun_prop

theorem modular_form : IsModular (form s c X Y) := fun γ d g => by simp only [form, Tensor.modular_density _ _ γ d]

theorem form_borel (x t) : form s c X Y (borelGL x t) = inorm t * ((∑ i ∈ s, c i * ((X i).act x t).value) * conj (∑ i ∈ s, c i * ((Y i).act x t).value)) := by
  rw [map_sum, Finset.sum_mul_sum]
  simp only [form, Tensor.density_borel, Finset.mul_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem norm_form_self (d : g.det = 1) : ‖form s c X X g‖ = form s c X X g := by
  refine borel_induction (P := fun g => ‖form s c X X g‖ = form s c X X g) (isClosed_eq (by fun_prop) (by fun_prop)) (fun γ d x t => ?_) d
  rw [modular_form s c X X γ d, form_borel, Complex.mul_conj']
  simp [(inorm_pos t).le]

theorem norm_form_le (d : g.det = 1) : ‖form s c X Y g‖ ≤ ‖form s c X X g‖ + ‖form s c Y Y g‖ := by
  refine borel_induction (P := fun g => ‖form s c X Y g‖ ≤ ‖form s c X X g‖ + ‖form s c Y Y g‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun γ d x t => ?_) d
  simp only [modular_form s c _ _ γ d, form_borel, norm_mul, Complex.norm_conj, ← mul_add]
  have (a b : ℝ) : a * b ≤ a * a + b * b := by nlinarith [sq_nonneg (a - b)]
  exact mul_le_mul_of_nonneg_left (this ..) (norm_nonneg _)

end

theorem Tensor.norm_pair_le (X Y : Tensor F) : ‖X.pair Y‖ ≤ ‖X.pair X‖ + ‖Y.pair Y‖ := by
  have a := X.integrable_density X
  have b := Y.integrable_density Y
  grw [← norm_add_le, ← RCLike.re_le_norm (_ + _)]
  rw [pair, pair, pair, ← integral_add' a b, ← integral_re (a.add b)]
  refine norm_integral_le_of_norm_le (a.add b).re (ae_det_slLaw.mono fun g d => ?_)
  have (X : Tensor F) : ‖X.density X g‖ = (X.density X g).re := by simpa [form] using congrArg Complex.re (norm_form_self {()} 1 (fun _ => X) d)
  simpa [form, this] using norm_form_le {()} 1 (fun _ => X) (fun _ => Y) d

theorem sobolev_line {u w : ℝ → ℂ} (d : ∀ t, HasDerivAt u (w t) t) (c : Continuous w) : ‖u 0‖ₑ ≤ ∫⁻ t in .Ioc 0 1, ‖u t‖ₑ + ‖w t‖ₑ := by
  have : Continuous u := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  have : u 0 = ∫ t in (0 : ℝ)..1, (t - 1) • w t + (1 : ℝ) • u t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ((hasDerivAt_id' t).sub_const 1).smul (d t)) (Continuous.intervalIntegrable (by fun_prop) ..)]
    simp
  grw [this, intervalIntegral.integral_of_le zero_le_one, enorm_integral_le_lintegral_enorm]
  refine setLIntegral_mono' measurableSet_Ioc fun t m => ?_
  grw [enorm_add_le, one_smul, enorm_smul, show ‖t - 1‖ₑ ≤ 1 by rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_one]; grind, one_mul, add_comm]

theorem sobolev {M : Set (ι → GA F → ℝ≥0∞)} (m : ∀ f ∈ M, ∀ i, Measurable (f i))
    (h : ∀ f ∈ M, ∀ e, ∃ P ∈ M, ∀ i g, g.det = 1 → f i g ≤ ∫⁻ t : ℝ in .Ioc 0 1, P i (g * lower (t • e))) {f} (k : f ∈ M) :
    ∃ P ∈ M, ∃ (C : NNReal) (R : ℝ), ∀ i g, g.det = 1 → f i g ≤ C * ∫⁻ u in Metric.closedBall 0 R, P i (g * lower u) := by
  let e := (Module.finBasis ℝ (mixedSpace F)).equivFunL.symm
  have (s : Finset _) : ∃ P ∈ M, ∀ i g, g.det = 1 → f i g ≤ (∫⋯∫⁻_s, fun t => P i (g * lower (e t)) ∂fun _ => volume.restrict (.Ioc 0 1)) 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨f, k, by simp⟩
    | insert j s n ih =>
      obtain ⟨Q, k, a⟩ := ih
      obtain ⟨P, k, b⟩ := h Q k (e (Pi.single j 1))
      refine ⟨P, k, fun i g d => (a i g d).trans ?_⟩
      rw [lmarginal_insert' _ ((m P k i).fun_comp (by fun_prop)) n]
      refine lintegral_mono fun y => (b i _ (by simp [d])).trans_eq (lintegral_congr fun t => ?_)
      rw [mul_assoc, ← lower_add, ← map_smul, ← map_add]
      congr 4 with l
      by_cases q : l = j <;> simp [q, n, Function.updateFinset]
  obtain ⟨P, k, l⟩ := this .univ
  obtain ⟨R, s⟩ := ((isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).image e.continuous).isBounded.subset_closedBall 0
  refine ⟨P, k, (volume.map e).addHaarScalarFactor volume, R, fun i g d => (l i g d).trans ?_⟩
  rw [← smul_eq_mul, ← ENNReal.smul_def, ← setLIntegral_smul_measure, ← Measure.isAddLeftInvariant_eq_smul, lmarginal_univ, ← Measure.restrict_pi_pi,
    setLIntegral_map measurableSet_closedBall ((m P k i).fun_comp (by fun_prop)) e.continuous.measurable]
  exact lintegral_mono_set fun t m => s ⟨t, fun j i => Set.Ioc_subset_Icc_self (m j i), rfl⟩

end Automorphic.Shimura
