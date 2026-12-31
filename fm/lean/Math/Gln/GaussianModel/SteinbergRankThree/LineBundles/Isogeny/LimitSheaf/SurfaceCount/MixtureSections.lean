import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.TensorFunctions
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.MixtureChain
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.RiemannRoch
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Planes
open Module Submodule Matrix
open scoped UpperHalfPlane
variable {R H I X : Type} [Ring R] [Algebra ℂ R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H]
  (θ : I → X → ℂ) (E : I → Submodule ℂ (X → ℂ))

variable (R H) in
def mixture : Submodule R (X → I → H) := (pi .univ fun a => tensor R H (E a)).map
  (.pi fun x => .pi fun a => (θ a x)⁻¹ • (.proj x ∘ₗ (.proj a : (I → X → H) →ₗ[R] X → H)))

variable [Fintype I]

theorem span_eq_mixture : span R {φ | ∃ (g : I → X → ℂ) (v : H), (∀ a, g a ∈ E a) ∧ φ = fun y a => (g a y / θ a y) • v} = mixture R H θ E := by
  classical
  refine le_antisymm (span_le.2 ?_) ?_
  · rintro _ ⟨g, v, m, rfl⟩
    exact ⟨fun a y => g a y • v, fun a _ => smul_mem_tensor (m a) v, by ext; simp [smul_smul, div_eq_inv_mul]⟩
  rw [mixture, ← iSup_map_single, Submodule.map_iSup]
  refine iSup_le fun a => map_le_iff_le_comap.2 (map_le_iff_le_comap.2 (tensor_le.2 fun g m v => subset_span ⟨Pi.single a g, v, fun b => ?_, ?_⟩))
  · by_cases e : b = a <;> simp [e, m]
  · ext y b; by_cases e : b = a <;> simp [e, smul_smul, div_eq_inv_mul]

variable [HasDim R] [∀ a, FiniteDimensional ℂ (E a)]

instance [FinMod R H] : FinDim (mixture R H θ E) := by unfold mixture; infer_instance

theorem realDim_mixture [FinMod R H] (h : ∀ a x, θ a x ≠ 0) : realDim (mixture R H θ E) = ∑ a, finrank ℂ (E a) * realDim (⊤ : Submodule R H) := by
  rw [mixture, realDim_map_eq, realDim_pi]
  · simp only [realDim_tensor]
  intro Φ _ z; ext a x; simpa [h] using congrFun₂ z x a

variable {τ : Bool → ℍ} {ι : Type} [Fintype ι] {Q : Submodule ℚ ℂ} {N : Numbers ι} (S : Stage R H τ N Q)

include S in
theorem finMod : FinMod R H := ⟨⟨by simp [S.dim_eq]⟩⟩

theorem finDim {x} (h : Over Q x) (i f s d c) : FinDim ((S.U i).Γ f x s d c) :=
  have := finMod S
  .of_le ((S.mono f s d c h i.le_last).trans ((S.last f s d c h).trans (span_eq_mixture ..)).le)
