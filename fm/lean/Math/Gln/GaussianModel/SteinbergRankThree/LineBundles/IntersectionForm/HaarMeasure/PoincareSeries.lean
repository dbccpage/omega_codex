import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.StrongApproximation

noncomputable section
namespace SteinbergRankThree.Γ
open Set Filter MeasureTheory Function Topology
open scoped Pointwise MatrixGroups

variable [Datum] {ψ F : AllPlacesGroup₂ → ℝ}

def poincareSeries₅ (ψ : AllPlacesGroup₂ → ℝ) (x : AllPlacesGroup₂) : ℝ := ∑ᶠ γ, ψ (diag γ * x)

theorem periodic_poincareSeries₅ : Periodic (poincareSeries₅ ψ) := fun γ x => by
  simpa only [poincareSeries₅, Equiv.coe_mulRight, map_mul, mul_assoc] using finsum_comp_equiv (.mulRight γ) (f := fun γ => ψ (diag γ * x))

theorem locallyFinite_diag (s : HasCompactSupport ψ) : LocallyFinite fun γ => support fun x => ψ (diag γ * x) := fun x => by
  obtain ⟨K, c, n⟩ := exists_compact_mem_nhds x
  have k := IsCompact.mul s c.inv
  refine ⟨K, n, (finite (k.image continuous_fst) (k.image continuous_snd)).subset fun γ ⟨y, a, b⟩ => ?_⟩
  have : diag γ ∈ tsupport ψ * K⁻¹ := ⟨_, subset_tsupport ψ a, y⁻¹, inv_mem_inv.2 b, mul_inv_cancel_right ..⟩
  exact ⟨⟨_, this, rfl⟩, _, this, rfl⟩

theorem continuous_poincareSeries₅ (c : Continuous ψ) (s : HasCompactSupport ψ) : Continuous (poincareSeries₅ ψ) :=
  continuous_finsum (fun _ => c.comp (continuous_const_mul _)) (locallyFinite_diag s)

theorem integral_poincareSeries₅ (c : Continuous ψ) (s : HasCompactSupport ψ) : ∫ x, poincareSeries₅ ψ x ∂prob = (volume domain)⁻¹.toReal * ∫ x, ψ x := by
  have i : Injective diag := fun a b e => Subtype.ext (Units.ext (matL.injective (congrArg (·.2.1) e)))
  have n : Integrable ψ := c.integrable_of_hasCompactSupport s
  have e (x) : poincareSeries₅ ψ x = ∑' γ, ψ (diag γ * x) := (tsum_eq_finsum ((locallyFinite_diag s).point_finite x)).symm
  simp only [e]
  rw [prob, integral_smul_measure, isFundamentalDomain.integral_eq_tsum'' _ n, ← (MonoidHom.ofInjective i).toEquiv.tsum_eq,
    integral_tsum (f := fun γ x => ψ (diag γ * x)) fun γ => (c.comp (continuous_const_mul _)).aestronglyMeasurable]
  · rfl
  · have := n.2.ne
    rwa [isFundamentalDomain.lintegral_eq_tsum'', ← (MonoidHom.ofInjective i).toEquiv.tsum_eq] at this

variable {I : Subgroup SL(3, ℚ_[ℓ])} (o : IsOpen (I : Set SL(3, ℚ_[ℓ]))) (k : IsCompact (I : Set SL(3, ℚ_[ℓ]))) {f : G → ℝ}

variable (I) in
def onLevel (f : G → ℝ) (x : AllPlacesGroup₂) : ℝ := f x.1 * (I : Set _).indicator 1 x.2

include o in
theorem continuous_onLevel (c : Continuous f) : Continuous (onLevel I f) :=
  c.fst'.mul (IsClopen.continuous_indicator ⟨I.isClosed_of_isOpen o, o⟩ continuous_one).snd'

include k

theorem hasCompactSupport_onLevel (s : HasCompactSupport f) : HasCompactSupport (onLevel I f) :=
  .of_support_subset_isCompact (IsCompact.prod s k) fun _ n => ⟨subset_tsupport f (left_ne_zero_of_mul n), mem_of_indicator_ne_zero (right_ne_zero_of_mul n)⟩

include o

theorem exists_integral_onLevel : ∃ a, ∀ f, Continuous f → HasCompactSupport f → ∫ x, poincareSeries₅ (onLevel I f) x ∂prob = a * ∫ g, f g :=
  ⟨(volume domain)⁻¹.toReal * ∫ s, (I : Set SL(3, ℚ_[ℓ])).indicator 1 s, fun f c s => by
    rw [integral_poincareSeries₅ (continuous_onLevel o c) (hasCompactSupport_onLevel k s), show ∫ x, onLevel I f x = _ from integral_prod_mul f _]; ring⟩

theorem exists_poincareSeries₅ (c : Continuous F) (p : Periodic F) (r : ∀ g, ∀ s ∈ I, F (g, s) = F (g, 1)) :
    ∃ f, Continuous f ∧ HasCompactSupport f ∧ poincareSeries₅ (onLevel I f) = F := by
  obtain ⟨C, d, h⟩ := exists_compact_G (o.mem_nhds I.one_mem)
  obtain ⟨ρ, e, -, s, l⟩ := exists_continuous_one_zero_of_isCompact d isClosed_empty (disjoint_empty _)
  have t := hasCompactSupport_onLevel k s
  set N := poincareSeries₅ (onLevel I ρ)
  have n (x) : N x ≠ 0 := by
    obtain ⟨γ, a, b⟩ := h x.1 x.2
    refine (lt_of_lt_of_le ?_ (single_le_finsum γ ((locallyFinite_diag t).point_finite x) fun _ => mul_nonneg (l _).1 (indicator_nonneg (by simp) _))).ne'
    simp [onLevel, b, e a]
  refine ⟨fun g => ρ g * (F (g, 1) / N (g, 1)), ρ.2.mul ((c.div (continuous_poincareSeries₅ (continuous_onLevel o ρ.2) t) n).comp (.prodMk_left _)),
    s.mul_right, funext fun x => ?_⟩
  rw [← mul_div_cancel₀ (F x) (n x)]
  refine (finsum_congr fun γ => ?_).trans (finsum_mul ..).symm
  rw [← p γ x, ← show N _ = N x from periodic_poincareSeries₅ γ x]
  obtain ⟨g, u⟩ := diag γ * x
  by_cases m : u ∈ I
  · have : N (g, u) = N (g, 1) := finsum_congr fun _ => by classical simp [onLevel, indicator_apply, mul_mem_cancel_right m]
    simp [onLevel, m, r g u m, this]
  · simp [onLevel, m]

end SteinbergRankThree.Γ
