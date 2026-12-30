import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Defs

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois ValuedField Component Filter Topology Heights.Complete

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝓢 : Surface K P)

structure Raw where
  late (a b : ℝ) : Filter (Samp K P × ℝ)
  isFrame {a b} : 0 < a → 0 < b → ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (X κ : _),
    Tendsto (fun i => (X i, κ i)) 𝒰 (late a b) ∧ 𝓢.IsFrame 𝒰 X κ a b
  closed {a b} : 0 < a → 0 < b → (𝓝[>] 0).bind (fun ζ => late (a + ζ) (b + ζ)) ≤ late a b
  mul {a b a' b'} : 0 < a → 0 < b → 0 < a' → 0 < b' →
    Tendsto (fun p => (p.1.1 * p.2.1, p.2.2)) ((late a b).curry (late a' b')) (late (a + a') (b + b'))
  hull_le {a b Λ ε} : 0 < a → 0 < b → 0 < Λ → 0 < ε → ∀ᶠ X in late a b, X.1.hull (𝓢.w + 𝓢.g) (Λ * X.2) ≤ (a * b + ε) * (X.2 * 𝓢.w X.1.rank)
  le_hull {a b θ ε} : 0 < a → 0 < b → 0 < θ → 0 < ε → ∀ᶠ X in late a b, (a * b - ε) * (X.2 * 𝓢.w X.1.rank) ≤ X.1.hullAt 𝓢.w θ (a * b * X.2)

namespace Raw
variable {𝓢} (𝓡 : Raw 𝓢)

def Pad (V : Samp K P) : Prop := ∀ ξ > 0, ∃ C, ∀ a ≥ C, ∀ b ≥ C, ∀ᶠ X in 𝓡.late a b,
  (V * X.1).hull (𝓢.w + 𝓢.g) (a * b / ξ * X.2) ≤ (1 + ξ) * (a * b) * (X.2 * 𝓢.w (V * X.1).rank)

def HasUnits : Prop := ∀ ⦃a b H ε⦄, 0 < a → 0 < b → 0 < H → 0 < ε → ∀ᶠ ζ in 𝓝[>] 0, ∃ 𝒳 ∈ copies (𝓡.late a b), ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, Disjoint X.sites X'.sites →
  ∀ U : Set Site, U.Countable → ∃ (B : Space K P) (g g' : _), B.Valid ∧ Disjoint B.sites (U ∪ (X.sites ∪ X'.sites)) ∧
    (B • X).IsUnit 𝓢 (B.sites ∪ X.sites) H ε g ∧ (B • X').IsUnit 𝓢 (B.sites ∪ X'.sites) H ε g' ∧
    ∀ᶠ T in copies (𝓡.late ζ ζ), Disjoint (B.sites ∪ (X.sites ∪ X'.sites)) T.sites →
      let N := (B * X.toSpace * X'.toSpace) • T
      ∃ R ≤ N.lat, N.lat ≲ R ∧ N.defect 𝓢 H H R ≤ ε ∧ N.len (lat g * (X'.lat * T.lat)) (lat g' * (X.lat * T.lat) ⊔ R) ≤ ε ∧
        N.len (lat g' * (X.lat * T.lat)) (lat g * (X'.lat * T.lat) ⊔ R) ≤ ε

end RankTwoForms.Heights.ExactFrameFilter.Raw
