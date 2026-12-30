import Mathlib

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Whole

open MeasureTheory Measure Filter Topology

@[to_additive]
theorem exists_mul_split {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [T2Space A] [MeasurableSpace A] [BorelSpace A] (μ : Measure G) (m : Measure A) [IsHaarMeasure μ] [IsHaarMeasure m] (π : G →* A) (j : A →* G)
    (a : Continuous π) (b : Continuous j) (s : ∀ x, π (j x) = x) (c : ∀ x k, π k = 1 → k * j x = j x * k) :
    ∃ ν : Measure π.ker, IsHaarMeasure ν ∧ ∀ (f : G → ℂ) (u : A → ℂ) (w : π.ker → ℂ), (∀ x (k : π.ker), f (j x * k) = u x * w k) →
      ∫ g, f g ∂μ = (∫ x, u x ∂m) * ∫ k, w k ∂ν := by
  have : LocallyCompactSpace π.ker := (isClosed_eq a continuous_const).locallyCompactSpace
  have : SecondCountableTopology π.ker := IsEmbedding.subtypeVal.secondCountableTopology
  have z (k : π.ker) : π k = 1 := k.2
  let e : A × π.ker ≃ₜ* G :=
    { toFun x := j x.1 * x.2
      invFun g := (π g, ⟨(j (π g))⁻¹ * g, by simp [s]⟩)
      left_inv x := by simp [s, z]
      right_inv g := by simp
      map_mul' x y := by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]; exact Commute.mul_mul_mul_comm (c _ _ (z _)).symm _ _
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : IsHaarMeasure (μ.map e.symm) := e.symm.isHaarMeasure_map μ
  let r := haarScalarFactor (μ.map e.symm) (m.prod haar)
  refine ⟨(r : ENNReal) • haar, .smul _ (by simpa using (haarScalarFactor_pos_of_isHaarMeasure _ _).ne') (by simp), fun f u w h => ?_⟩
  have q : μ.map e.symm = (r : ENNReal) • m.prod haar := isMulLeftInvariant_eq_smul _ _
  rw [← integral_prod_mul, prod_smul_right, ← q]
  refine ((e.symm.toHomeomorph.measurableEmbedding.integral_map _).trans ?_).symm
  simp only [← h]
  exact integral_congr_ae (.of_forall fun g => congrArg f (e.apply_symm_apply g))

theorem eventually_periodic {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] {f : A → ℂ} (l : IsLocallyConstant f)
    (c : HasCompactSupport f) : ∀ᶠ z in 𝓝 0, ∀ x, f (x + z) = f x := by
  have h : ∀ᶠ z in 𝓝 0, ∀ x ∈ tsupport f, f (x + z) = f x := c.isCompact.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(l.comp_continuous (continuous_snd.add continuous_fst)).eventually_eq (0, x),
      (l.comp_continuous continuous_snd).eventually_eq ((0 : A), x)] with y a b
    simp_all
  filter_upwards [h, (continuous_neg.tendsto' 0 0 neg_zero).eventually h] with z a b x
  by_contra n
  have p := image_eq_zero_of_notMem_tsupport fun m => n (a x m)
  exact n (by simpa using (b (x + z) (subset_closure fun h => n (h.trans p.symm))).symm)

theorem differentiable_mellin {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] {u l : X → ℂ} (a : Continuous u) (b : Continuous l) (c : HasCompactSupport u) :
    Differentiable ℂ fun s => ∫ x, u x * (l x * s).exp ∂μ := fun s => by
  have i {g : X → ℂ} (h : Continuous g) : Integrable (fun x => u x * g x) μ := (a.mul h).integrable_of_hasCompactSupport c.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s x => u x * ((l x * s).exp * l x))
    (bound := fun x => ‖u x‖ * ((‖l x‖ * (‖s‖ + 1)).exp * ‖l x‖)) (Metric.closedBall_mem_nhds s one_pos)
    (.of_forall fun s => (i (by fun_prop)).1) (i (by fun_prop)) (i (by fun_prop)).1 (.of_forall fun x z m => ?_)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) c.norm.mul_right)
    (.of_forall fun x z _ => by simpa using ((hasDerivAt_id' z).const_mul (l x)).cexp.const_mul (u x))).2.differentiableAt
  grw [norm_mul, norm_mul, Complex.norm_exp_le_exp_norm, norm_mul, norm_le_of_mem_closedBall m]

end SteinbergRankThree.Analysis.Standard.Whole
