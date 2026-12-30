import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.SystemModule
import Gln.GaussianModel.RankTwo.MainComponent.Frames.FarSurface
import Gln.GaussianModel.RankTwo.SignComparison.Twist.NearLegPoints

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights.Complete ValuedField Filter Topology Real
open scoped RealInnerProductSpace

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Component.Surface K P} (𝓕 : Frames 𝓢) (τ : Kind) (T : Set Site) (Γ : K.Sub Unit)
  (B : P → K.Sub Unit) (η d : ℝ)

abbrev solutions (X : Frame K P) (l : ℝ) : P → K.Mod Unit := vanish (lat Γ * X.lat) (fun z => B z ⊔ X.kernel z) fun _ => l

structure Solves : Prop where
  hull {θ Λ ε : ℝ} : 0 < θ → 0 < Λ → 0 < ε → ∀ᶠ y in 𝓕.complete τ, Off T y →
    𝓢.g.lenHull (Λ * y.1.κ) (lat Γ * y.2) (solutions Γ B y.1 (τ.k + θ)) ≤ θ * (𝓕.dim τ θ * rk Γ - d + Λ * η + ε) * (y.1.κ * y.1.rank)

end

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}
  {Y : Coordinate W} {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K}

def HasTwists (good : F.IsGood R f) (𝓕 : Frames F.surface) : Prop := ∀ φ, IsType φ → ∃ C, ∀ᶠ c in 𝓝[>] (0 : ℝ),
  ∀ 𝒦 : Congruence.Kinds fun Λ => -c * φ Λ, (∀ k, 1 - c ^ 2 ≤ 𝒦.n k) → ∀ᶠ k in atTop, ∀ ξ : LogLeg, exp ξ.1 = 𝒦.r k ^ 2 → ∀ η, NearAt φ (huge good ξ) η →
    ∀ (E : Coeff S) (e : E.Hom (huge good ξ).coeff) a ν (K : Knife E (fun _ => a, ν)) B, (∀ z, On K.sites (B z)) →
      ((F.sample R f).leg (.exp ξ)).Values F.surface.g (fnOver S (legEmb S f (.exp ξ)) K.A) B →
        Solves 𝓕 (𝒦.kind k) K.sites (e.emb K.Γ) B K.η (K.σ * exp ξ.1 * ((1 - a) ^ 2 - ‖ν‖ ^ 2 + 2 * c * ⟪e.prim ν, η⟫ - C * c ^ 2))

end RankTwoForms.Same.Twist
