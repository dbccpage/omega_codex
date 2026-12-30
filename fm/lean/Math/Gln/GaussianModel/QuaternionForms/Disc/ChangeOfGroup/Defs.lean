import Gln.GaussianModel.QuaternionForms.Disc.Scaling
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Defs

noncomputable section
namespace QuaternionForms.Scaling
open GaussianFoundations.Laurent Set Function
open scoped ENNReal

variable {F F' D D' : Type} [VField F] [VField F'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']

@[simps] def comp (S : Scaling F D) (π : ScaledHom D' D) (h : Injective π) : Scaling F D' where
  toFun σ := S (π σ)
  one_apply := by simp
  mul_apply := by simp [S.mul_apply]
  const σ := S.const _
  v_apply := by simp [S.v_apply]
  continuous a σ s := (S.continuous a (π σ) s).comp (π.continuous.tendsto σ)
  faithful σ e := h (by simpa using S.faithful _ e)

variable (S' : Scaling F' D') (S : Scaling F D) (φ : 𝒪 F →ᵣ 𝒪 F') (π : ScaledHom D' D)

structure Above : Prop where
  depth_ne_zero : φ.depth ≠ 0
  depth_ne_top : φ.depth ≠ ∞
  const (a : Const F) : (φ (𝒪.ofConst F a) : F') ∈ consts F'
  surjective : Surjective π
  comm (σ : D') (a : 𝒪 F) : S'.int σ (φ a) = φ (S.int (π σ) a)

structure IsQuot : Prop extends S'.Above S φ π where
  fixed {a : 𝒪 F'} : (∀ σ, π σ = 1 → S'.int σ a = a) → a ∈ range φ

structure NearQuot : Prop extends S'.Above S φ π where
  dense (L : ConstSubfield F') {a : 𝒪 F'} : (∀ b, (φ b : F') ∈ L) →
    (∀ (b : ℕ → F') b', (∀ n, b n ∈ L) → TendstoM b .atTop b' → b' ∈ L) → (∀ σ, π σ = 1 → S'.int σ a = a) → (a : F') ∈ L

end QuaternionForms.Scaling
