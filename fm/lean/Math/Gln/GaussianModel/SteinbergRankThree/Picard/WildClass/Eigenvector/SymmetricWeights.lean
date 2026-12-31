import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus

namespace SteinbergRankThree.Picard.Wild

open Filter Topology MeasureTheory
open scoped Pointwise

variable [Datum] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : G → ℝ}

structure IsEven (w : G → ℝ) : Prop where
  measurable : Measurable w
  bounded : ∃ C, ∀ u, ‖w u‖ ≤ C
  compact : HasCompactSupport w
  symm (u) : w u⁻¹ = w u

namespace IsEven

variable (h : IsEven w)
include h

theorem integrable : Integrable w := h.bounded.elim fun C l =>
  memLp_one_iff_integrable.1 (h.compact.memLp_of_bound h.measurable.aestronglyMeasurable C (.of_forall l))

theorem tendsto : Tendsto (fun k => ∫ u, ‖w (k * u) - w u‖) (𝓝 1) (𝓝 0) := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  refine (tendsto_iff_norm_sub_tendsto_zero.1 (Continuous.tendsto' (f := fun k : G => DomMulAct.mk k • h.integrable.toL1)
    (DomMulAct.continuous_mk.smul continuous_const) 1 _ (one_smul ..))).congr fun k => ?_
  exact L1.norm_of_fun_eq_integral_norm ((h.integrable.comp_mul_left k).sub h.integrable)

theorem eventually_near (g : G) (C) {ε} (p : 0 < ε) : ∀ᶠ k in 𝓝 g, ∀ F : G → E, StronglyMeasurable F → (∀ u, ‖F u‖ ≤ C) →
    dist (∫ u, w u • F (k * u)) (∫ u, w u • F (g * u)) < ε := by
  filter_upwards [((h.tendsto.comp (Continuous.tendsto' (f := (·⁻¹ * g)) (by fun_prop) g 1 (by simp))).mul_const C).eventually_lt_const
    ((zero_mul C).trans_lt p)] with k near F m l
  have i := h.integrable.comp_mul_left (k⁻¹ * g)
  have j {w : G → ℝ} (i : Integrable w) : Integrable fun u => w u • F (g * u) :=
    i.smul_bdd (f := fun u => F (g * u)) C (m.comp_measurable (measurable_const_mul g)).aestronglyMeasurable (.of_forall fun _ => l _)
  rw [dist_eq_norm, ← integral_mul_left_eq_self _ (k⁻¹ * g)]
  simp only [show ∀ u, k * (k⁻¹ * g * u) = g * u by simp [mul_assoc]]
  rw [← integral_sub (j i) (j h.integrable)]
  refine (norm_integral_le_of_norm_le ((i.sub h.integrable).norm.mul_const C) (.of_forall fun u => ?_)).trans_lt ((integral_mul_const ..).trans_lt near)
  grw [← sub_smul, norm_smul, l]; rfl

theorem exists_square [CompleteSpace E] {v : G → E} {C μ : ℝ} (c : Continuous v) (l : ∀ u, ‖v u‖ ≤ C) (e : ∀ g, ∫ u, w u • v (u * g) = μ • v g) :
    ∃ ψ : G → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ u, ψ u⁻¹ = ψ u) ∧ ∫ u, ψ u • v u = μ ^ 2 • v 1 := by
  obtain ⟨B, b⟩ := h.bounded
  refine ⟨fun u => ∫ b, w b * w (u * b), Metric.continuous_iff'.2 fun g _ p => (h.eventually_near g B p).mono fun _ k => k w h.measurable.stronglyMeasurable b,
    .intro (h.compact.isCompact.mul h.compact.isCompact.inv) fun u n => integral_eq_zero_of_ae (.of_forall fun b => by_contra fun z => n ?_), fun u => ?_, ?_⟩
  · exact ⟨_, subset_tsupport w (right_ne_zero_of_mul z), _, Set.inv_mem_inv.2 (subset_tsupport w (left_ne_zero_of_mul z)), mul_inv_cancel_right ..⟩
  · exact (integral_mul_left_eq_self _ u).symm.trans (by simp only [inv_mul_cancel_left, mul_comm])
  have k (b) : ∫ u, (w b * w (u * b)) • v u = μ • w b • v b⁻¹ := by
    rw [← integral_mul_right_eq_self _ b⁻¹, smul_comm]; simp only [inv_mul_cancel_right, mul_smul, integral_smul, e]
  simp only [← integral_smul_const]
  rw [integral_integral_swap, funext k, ← integral_inv_eq_self]
  · simpa only [h.symm, inv_inv, integral_smul, mul_one, sq, mul_smul] using congr(μ • $(e 1))
  refine Integrable.smul_bdd (φ := fun x : G × G => w x.2 * w (x.1 * x.2)) ?_ C c.fst'.aestronglyMeasurable (.of_forall fun _ => l _)
  exact ((measurePreserving_mul_prod volume volume).integrable_comp_of_integrable (h.integrable.mul_prod h.integrable)).congr (.of_forall fun _ => mul_comm ..)

end IsEven

end SteinbergRankThree.Picard.Wild
