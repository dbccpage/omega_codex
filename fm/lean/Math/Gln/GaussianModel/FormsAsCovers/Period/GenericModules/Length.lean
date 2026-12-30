import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Split
import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Uniqueness
import Mathlib.MeasureTheory.VectorMeasure.AddContent

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}

theorem ext_real {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ E, MeasurableSet E → μ.real E = ν.real E) : μ = ν :=
  Measure.ext fun E m => (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 (h E m)

namespace Box
open Classical in
variable (B) in
def length (P' P : Ω.Sub Unit) : Measure Z :=
  if h : ∃ μ : Measure Z, IsFiniteMeasure μ ∧ ∀ E, MeasurableSet E → μ.real E = B.len (P' ⊓ B.part E) (P ⊓ B.part E) then h.choose else 0

instance : IsFiniteMeasure (B.length P' P) := by
  unfold length; split
  · next h => exact h.choose_spec.1
  · infer_instance

theorem IsMod.part (h : B.IsMod P' P) (m : MeasurableSet E) : B.IsMod (P' ⊓ B.part E) (P ⊓ B.part E) :=
  ⟨h.1.inf (isSub_part m), h.2.inf (isSub_part m), inf_le_inf_right _ h.le⟩

theorem len_part_le (m : MeasurableSet E) : B.len (P' ⊓ B.part E) (P ⊓ B.part E) ≤ (weighted B.ψ).real E :=
  rk_part (B := B) m ▸ mul_le_mul_of_nonneg_left ((sub_le_self _ (rk_nonneg _)).trans (rk_mono inf_le_right)) B.pos.le

theorem IsSub.rk_union (h : B.IsSub P) (m : MeasurableSet E) (m' : MeasurableSet E') (d : Disjoint E E') :
    rk (P ⊓ B.part (E ∪ E')) = rk (P ⊓ B.part E) + rk (P ⊓ B.part E') := by
  rw [← (h.inf (isSub_part (m.union m'))).split m, inf_assoc, inf_assoc, ← part_inter (m.union m') m, ← part_inter (m.union m') m.compl]
  congr 4 <;> grind

theorem IsMod.real_length (h : B.IsMod P' P) (m : MeasurableSet E) : (B.length P' P).real E = B.len (P' ⊓ B.part E) (P ⊓ B.part E) := by
  classical
  suffices k : ∃ μ : Measure Z, IsFiniteMeasure μ ∧ ∀ E, MeasurableSet E → μ.real E = B.len (P' ⊓ B.part E) (P ⊓ B.part E) by
    simpa only [length, k, dite_true] using k.choose_spec.2 E m
  have := finite_weighted B.profile
  let v : SignedMeasure Z := VectorMeasure.of_additive_of_le_measure (μ := weighted B.ψ)
    (fun E => if MeasurableSet E then B.len (P' ⊓ B.part E) (P ⊓ B.part E) else 0)
    (fun E => by
      split
      · next m => rw [Real.enorm_of_nonneg (h.part m).len_nonneg]; exact ENNReal.ofReal_le_of_le_toReal (len_part_le m)
      · simp)
    (fun E E' m m' d => by simp only [m, m', m.union m', ite_true, len, h.1.rk_union m m' d, h.2.rk_union m m' d]; ring) fun E n => by simp [n]
  have e {E} (m : MeasurableSet E) : v E = B.len (P' ⊓ B.part E) (P ⊓ B.part E) := by change ite _ _ _ = _; simp [m]
  have n : 0 ≤[Set.univ] v := VectorMeasure.restrict_le_restrict_of_subset_le _ _ fun E m _ => e m ▸ (h.part m).len_nonneg
  exact ⟨v.toMeasureOfZeroLE _ .univ n, inferInstance, fun E m => by rw [v.toMeasureOfZeroLE_real_apply n .univ m, Set.univ_inter, e m]⟩

theorem IsMod.length_univ (h : B.IsMod P' P) : (B.length P' P).real .univ = B.len P' P := by simp [h.real_length, Box.part, ← Pi.zero_def]

theorem IsMod.length_add (h : B.IsMod P'' P') (k : B.IsMod P' P) : B.length P'' P = B.length P'' P' + B.length P' P := ext_real fun E m => by
  rw [measureReal_add_apply, h.real_length m, k.real_length m, IsMod.real_length ⟨h.1, k.2, h.le.trans k.le⟩ m]; simp only [len]; ring

theorem IsSub.length_iso (h : B.IsSub P) (k : B.IsSub N) : B.length (P ⊓ N) P = B.length N (P ⊔ N) := ext_real fun E m => by
  rw [IsMod.real_length ⟨h.inf k, h, inf_le_left⟩ m, IsMod.real_length ⟨k, h.sup k, le_sup_right⟩ m, len, len]
  congr 1; linarith [h.rk_sup_inf_part k m]

theorem isMod_standard (w : B.IsSpace W) (p : IsProfile φ) (l : φ ≤ B.ψ) : B.IsMod (W ⊓ B.K φ) W :=
  ⟨.inf (.of_space w) (isSub_K p l), .of_space w, inf_le_left⟩

theorem length_standard (w : B.IsSpace W) (p : IsProfile φ) (l : φ ≤ B.ψ) : B.length (W ⊓ B.K φ) W = (rk W).toNNReal • weighted φ := by
  have := finite_weighted p
  refine ext_real fun E m => ?_
  have u := profile_indicator p m; have v := profile_indicator B.profile m.compl
  have := B.rk_K (u.add v) fun σ => by by_cases h : σ ∈ E <;> simp [h, l σ]
  rw [Rules.mass_add u v] at this
  rw [(isMod_standard w p l).real_length m, len, inf_assoc, K_inf_part p l m, Box.part, rk_inf_K w, rk_inf_K w, measureReal_nnreal_smul_apply,
    real_weighted p m, Real.coe_toNNReal _ (rk_nonneg _)]
  linear_combination rk W * (B.rk_K v (B.indicator_le _) - this)

theorem IsMod.ae_length (h : B.IsMod P' P) (p : IsProfile φ) (q : IsProfile χ) (lp : φ ≤ B.ψ) (lq : χ ≤ B.ψ) (bot : B.K χ ≤ P') (top : P ≤ B.K φ)
    (m : MeasurableSet E) (k : ∀ σ, φ σ ≠ χ σ → σ ∈ E) : ∀ᵐ σ ∂B.length P' P, σ ∈ E := by
  have e : B.K φ ⊓ B.part Eᶜ = B.K χ ⊓ B.part Eᶜ := by
    rw [K_inf_part p lp m.compl, K_inf_part q lq m.compl, Set.indicator_congr (s := Eᶜ) fun σ n => not_not.1 (mt (k σ) n)]
  refine (measureReal_eq_zero_iff (s := Eᶜ)).1 ?_
  rw [h.real_length m.compl, (h.part m.compl).le.antisymm (by grw [top, e, bot]), len]; simp

theorem IsMod.integrable (h : B.IsMod P' P) (c : Continuous f) : Integrable f (B.length P' P) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (h.ae_length Rules.IsOpenProfile.zero.profile B.profile B.profile.1 le_rfl (by simp) (by simp)
    (isClosed_tsupport B.ψ).measurableSet fun σ n => subset_tsupport _ n.symm)]
  exact c.continuousOn.integrableOn_compact B.profile.3

theorem IsMod.integral_near (h : B.IsMod P' P) (p : IsProfile φ) (q : IsProfile χ) (lp : φ ≤ B.ψ) (lq : χ ≤ B.ψ) (bot : B.K χ ≤ P') (top : P ≤ B.K φ)
    (c : Continuous f) {r : ℝ} (k : ∀ σ, φ σ ≠ χ σ → |f σ - r| ≤ ε) : |∫ σ, f σ ∂B.length P' P - r * B.len P' P| ≤ ε * B.len P' P := by
  have := norm_integral_le_of_norm_le_const (f := fun σ => f σ - r) (C := ε)
    (h.ae_length (E := {σ | |f σ - r| ≤ ε}) p q lp lq bot top (isClosed_le (by fun_prop) continuous_const).measurableSet k)
  rwa [integral_sub (h.integrable c) (integrable_const _), integral_const, h.length_univ, smul_eq_mul, mul_comm] at this

variable (B) in
def mean (f : Z → ℝ) (P' P : Ω.Sub Unit) : ℝ := ∫ σ, f σ ∂B.length P' P

theorem isAdditive_mean (c : Continuous f) : B.IsAdditive (B.mean f) :=
  ⟨fun h k => by rw [mean, h.length_add k, integral_add_measure (h.integrable c) (k.integrable c)]; rfl, fun h k => by rw [mean, h.length_iso k]; rfl⟩

theorem hasDensity_mean : B.HasDensity (B.mean f) f := fun W φ w p c l => by
  rw [mean, length_standard w p l, integral_smul_nnreal_measure, weighted, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [NNReal.smul_def, p.1 _]

end Box
end FormsAsCovers.Period.Pieces
