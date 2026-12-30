import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.Defs

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology MeasureTheory Set

variable {Ω E K : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] [Tensor K] [ValuedField K] {S : GenericSurface Ω}
  {j : SitedFieldEmbedding S.const.lin E} (𝒮 : Sizes S j) (emb : Posn → SitedFieldEmbedding E K) {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) {𝓢 : Surface K Q.P} (𝓕 : Frames 𝓢)

def HasPresentations : Prop := ∀ φ, Descent.IsType φ → ∀ (𝔭 : Pads S) (m : ℕ), ∀ ε > 0, ∃ ε' > 0, ∀ d ∈ Ioc (0 : ℝ) (1 / 2), ∃ η > 0, ∀ θ ∈ Ioc (0 : ℝ) (1 / 4), ∀ e > 0,
  ∃ ℓ ∈ Ioc 0 (volOf 2⁻¹), ∃ B, ∀ᶠ C in atTop, ∀ n ∈ Icc (1 / 2 : ℝ) 1, ∀ᶠ r : ℝ in atTop, ∀ μ ∈ Icc (1 / 4 : ℝ) 2, ∀ (Λ : Fin m → ℝ) (V : Fin m → Space K Q.P) (𝒴 : Kind → Set _),
    (∀ i : Fin m, Λ i ∈ Icc (𝔭.price i) (2 * 𝔭.price i)) → (∀ i : Fin m, 𝔭.At Q 𝓢 (r ^ 2) i (V i)) → (∀ τ, 𝒴 τ ∈ 𝓕.complete τ) →
    ∃ (Φ : Fin m → E.Sub (Unit ⊕ Unit)) (ξ : Posn) (O : Set Posn), (∀ i, 𝒮.BothSizesLeCost (r ^ (2 + ε)) (Φ i)) ∧ |ξ.1| ≤ 1 ∧ MeasurableSet O ∧
      (1 - ε) * ℓ < volume.real (O ∩ boxAt ξ ℓ) ∧ ∀ u ∈ O, ∃ C' ∈ Icc (C / 2) (2 * C), ∃ φ' : Level, (∀ x, |φ' x| ≤ B) ∧ ∫ x, φ' x = 0 ∧
        ∫ x, (φ' x - φ x) ^ 2 ≤ e ∧ ∃ y ∈ 𝒴 (.far r C' n φ'), Disjoint 𝔭.sites y.1.sites ∧ Lies y.1.sites y.2 ∧
          letI l := C' * r + θ
          letI R := y.1.rel 𝓢 l (4 * r ^ 2) y.2
          letI J (t : ℝ) (i : Fin m) := (V i • y.1).rel 𝓢 l (t * Λ i * r ^ 2) ((V i).lat * y.2)
          (∀ t ∈ [0, -(2 * θ)], |𝓕.dim ((Kind.far r C' n φ').raise t) θ - μ * r ^ 2| ≤ η * r ^ 2) → (μ - η) * r ^ 2 * θ ≤ y.1.hull 𝓢 l (3 * r ^ 2) y.2 →
          (∀ i, (V i • y.1).len (J (1 - d) i) (J (1 + d) i) ≤ ε' * θ * r ^ 2) →
            FinModule.Alike 𝔭.sites (ε * θ * r ^ 2) ⟨y.2, fun i : Option (Fin m) => i.elim R (J 1 · ⊔ R), y.1.κ * y.1.rank⟩
              (.presented θ (μ * r ^ 2) fun i => i.elim ⊥ (emb u <| Φ ·))

end RankTwoForms.Heights.Complete
