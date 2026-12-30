import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.Defs

namespace RankTwoForms.Heights.Complete.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Component Points Filter

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓕 : Frames 𝓢)

def Blocks : Prop := ∀ ⦃a b A⦄, 0 < a → 0 < b → 0 < A → ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (X V κ : _),
  𝓢.IsFrame 𝒰 X κ a b ∧ 𝓢.Rect 𝒰 V A 0 ∧ 𝓢.IsFrame 𝒰 (X * V) κ (a + A) b ∧ Tendsto (fun i => (X i, κ i)) 𝒰 (𝓕.late a b) ∧
    Tendsto (fun i => (X i * V i, κ i)) 𝒰 (𝓕.late (a + A) b) ∧
    ∀ a' > 0, ∀ b' > 0, Tendsto (fun p => (V p.1 * p.2.1, p.2.2)) (Filter.curry 𝒰 (𝓕.late a' b')) (𝓕.late (a' + A) b')

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}

def AbsorbsBoth (Q : Sample S f) {𝓢 : Surface K Q.P} (𝓕 : Frames 𝓢) : Prop := ∀ ⦃a b Λ ε : ℝ⦄ ⦃Z : Sys Ω⦄ ⦃Y⦄, 0 < a → 0 < b → 0 < Λ → 0 < ε → Z.Over S.const ⊤ →
  Q.Evaluates (𝓢.w + 𝓢.g) (sysOver S f Z) Y →
    ∀ᶠ X in 𝓕.frames a b, (X.toSample₂ * Y).hull (𝓢.w + 𝓢.g) (Λ * X.κ) ≤ (S.hull Z ![b, a] (2 * Λ) + ε) * (X.κ * (X.rank * Z.rank))

end RankTwoForms.Heights.Complete.Frames
