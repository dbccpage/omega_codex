import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtalePropertiesLemmas

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory.Limits Function

namespace MainClauses.ArithmeticGeometry.Mixed

theorem PD.bijective {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module.Finite K V] [Module.Finite K W]
    {β : V →ₗ[K] W →ₗ[K] K} {β' : W →ₗ[K] V →ₗ[K] K} (h : Injective β) (h' : Injective β') : Bijective β := by
  have a := LinearMap.finrank_le_finrank_of_injective (M' := Module.Dual K W) h
  have b := LinearMap.finrank_le_finrank_of_injective (M' := Module.Dual K V) h'
  rw [Subspace.dual_finrank_eq] at b
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V₂ := Module.Dual K W)
    (a.antisymm (Subspace.dual_finrank_eq.trans_le b))).1 h⟩

theorem PD.act {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module.Finite K V]
    {β : V →ₗ[K] W →ₗ[K] K} (h : Injective β) {c : K} {u : Module.End K V} {v : Module.End K W} (e : ∀ x y, c * β (u x) (v y) = β x y) :
    Bijective u := by
  have inj : Injective u := (injective_iff_map_eq_zero u).2 fun x hx => (injective_iff_map_eq_zero β).1 h x <| LinearMap.ext fun y => by
    rw [← e, hx, map_zero, LinearMap.zero_apply, mul_zero, LinearMap.zero_apply]
  exact ⟨inj, LinearMap.injective_iff_surjective.1 inj⟩

theorem PD.geometric {ℓ d i j : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp CharactersWithLocalConditions.Qb} (hf : UnitarySimilitudeShimura.SP d f) (h : i + j = 2 * d) (V : UnitarySimilitudeShimura.Coh ℓ) (hV : V = EtaleCohomologyTheory.W ℓ) :
    Module.Finite ℚ_[ℓ] (V.H X i) ∧ ∃ β : V.H X i →ₗ[ℚ_[ℓ]] V.H X j →ₗ[ℚ_[ℓ]] ℚ_[ℓ], (∀ x, (∀ y, β x y = 0) → x = 0) ∧
      ∀ (g : CharactersWithLocalConditions.G) (γ : X ⟶ X), CategoryTheory.IsPullback γ f f (UnitarySimilitudeShimura.spectrumMap₂ (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) → ∀ x y,
        ((cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ d * β (V.pull γ i x) (V.pull γ j y) = β x y := by
  have a := (EtaleCohomologyTheory.W_fin (l := ℓ) f d hf).1 i
  have b := EtaleCohomologyTheory.exists_pairing_pull_equivariant (l := ℓ) hf h
  rw [← hV] at a b
  obtain ⟨β, inj, e⟩ := b
  refine ⟨a, β, inj, fun g γ sq x y => (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective ?_⟩
  rw [map_mul, map_pow]
  exact e g γ sq x y

theorem PD.galois (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] (Y : Variety k) (i j : ℕ) (h : i + j = 2 * Y.d) (V : UnitarySimilitudeShimura.Coh ℓ) (hV : V = EtaleCohomologyTheory.W ℓ) :
    Module.Finite ℚ_[ℓ] (V.H (fibre Y.g) i) ∧ (∀ g, Bijective (V.pull (gal Y.g g) i)) ∧
      ∃ β : V.H (fibre Y.g) i →ₗ[ℚ_[ℓ]] V.H (fibre Y.g) j →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Bijective β ∧
        ∀ g x y, cyclotomic k ℓ g ^ Y.d * β (V.pull (gal Y.g g) i x) (V.pull (gal Y.g g) j y) = β x y := by
  have hf := EtaleCohomologyTheory.sp_pullback_snd_spm Y.variety.sp (algebraMap k CharactersWithLocalConditions.Qb)
  obtain ⟨fin, β, nd, e⟩ := PD.geometric hf h V hV
  obtain ⟨fin', β', nd', -⟩ := PD.geometric hf ((add_comm j i).trans h) V hV
  have inj : Injective β := (injective_iff_map_eq_zero _).2 fun x hx => nd x fun y => LinearMap.congr_fun hx y
  have inj' : Injective β' := (injective_iff_map_eq_zero _).2 fun x hx => nd' x fun y => LinearMap.congr_fun hx y
  have e' (g : Gal(CharactersWithLocalConditions.Qb/k)) := e (g.restrictScalars ℚ) (gal Y.g g) (by
    have fix : (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap k CharactersWithLocalConditions.Qb) = algebraMap k CharactersWithLocalConditions.Qb := RingHom.ext g.commutes
    rw [show gal Y.g g = _ from ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along fix]
    exact ReciprocityAllWeights.EtaleCohomologyOfVarieties.isPullback_along fix)
  exact ⟨fin, fun g => PD.act inj (e' g), β, PD.bijective inj inj', e'⟩

theorem pd : PoincareDualityWithGaloisAction := fun k ℓ _ Y i j h => PD.galois k ℓ Y i j h _ rfl

end MainClauses.ArithmeticGeometry.Mixed
