import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

theorem isGysin_iff (duality : St_duality) {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {X Z : Scheme.{0}} {f : X ⟶ Spec (.of CharactersWithLocalConditions.Qb)} (hf : IsVariety d f)
    (b : Z ⟶ X) (i : ℕ) (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i) : IsGysin d f b G ↔ G = gysin ℓ d f b i := by
  have h := (duality ℓ d X f hf).2.2.1 Z b i
  have one : IsGysin d f b (gysin ℓ d f b i) := Classical.epsilon_spec h.exists
  exact ⟨fun e => h.unique e one, fun e => e ▸ one⟩

theorem gysin_id (duality : St_duality) {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of CharactersWithLocalConditions.Qb)} (hf : IsVariety d f) {b : X ⟶ X} (hb : b = 𝟙 X)
    (i : ℕ) (u : H ℓ X i →ₗ[ℚ_[ℓ]] H ℓ X i) : gysin ℓ d f b i ∘ₗ u = u := by
  subst hb
  rw [← (isGysin_iff duality hf (𝟙 X) i LinearMap.id).1 fun j h x y => by rw [Category.id_comp, EtaleCohomologyTheory.W_pull_id]; rfl, LinearMap.id_comp]

theorem act_graph (duality : St_duality) {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {d : ℕ} (hf : IsVariety d f) (e : End (Over.mk f)) (h : IsPure d f)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Correspondence.act ℓ i ⟨X, f, e.left, 𝟙 X, Over.w e, Category.id_comp f, h⟩ = Projector.pullBack ℓ i e := by
  have id : UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) (𝟙 X) (Category.id_comp f) = 𝟙 _ :=
    Limits.pullback.hom_ext (by rw [EtaleCohomologyTheory.Van.bcMap_fst, Category.comp_id, Category.id_comp]) (by rw [EtaleCohomologyTheory.Van.bcMap_snd, Category.id_comp])
  unfold Correspondence.act Projector.pullBack
  exact gysin_id duality (hf.baseChange (IsPullback.of_hasPullback f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb)))) id i _

end MainClauses.ArithmeticGeometry.Chow
