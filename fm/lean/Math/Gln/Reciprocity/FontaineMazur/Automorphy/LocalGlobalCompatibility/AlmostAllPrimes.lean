import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.Defs
import Gln.Reciprocity.FontaineMazur.Local.Parameters.PolynomialHypotheses

open Filter FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.PureRepresentationsAreAutomorphic

variable (h : PureRepresentationsAreAutomorphic ℚ RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces) {ℓ r w : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ)
include h

theorem exists_form (𝔔 : ∀ p, PrimeAbove (AlgebraicClosure ℚ) p) {ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)}
    (ar : IsIrreducibleArithmetic ρ w) :
    ∃ f : RamanujanSelberg.Form ℚ, f.IsTemperedAtAlmostAllPlaces ∧ ∀ P : Parameter 𝔔, P.IsOf f → P.MatchesAlmostEverywhere σ ρ w := by
  have : @IsGalois ℚ _ (AlgebraicClosure ℚ) _ DivisionRing.toRatAlgebra :=
    (fun (F : Type) [Field F] [CharZero F] => (inferInstance : IsGalois F (AlgebraicClosure F))) ℚ
  obtain ⟨E, _, _, j, S, Q, poly, int, norm, traces⟩ := ar.exists_polynomials 𝔔
  obtain ⟨⟨n, f, x⟩, unitary, tempered, sat, one⟩ := h E ℓ j (σ.comp j) w r ρ S Q ar.continuous poly int norm
  obtain rfl : n = 1 := one.2 ⟨ar.pos, ar.irreducible⟩
  refine ⟨f 0, tempered 0, fun P k => ?_⟩
  filter_upwards [k, traces, (show Function.Injective place from Equiv.injective _).tendsto_cofinite.eventually sat]
    with p k traces ⟨b, sat, eq⟩ i φ deg
  refine (k.2 _ (sat 0) i φ deg).trans (.trans ?_ (traces σ i φ deg))
  rw [eq]
  simp [show x 0 = 0 from unitary 0]

theorem matchesAll {𝔔 : ∀ p, PrimeAbove (AlgebraicClosure ℚ) p} {𝒮 : Set (Parameter 𝔔)} (k : IsLocalLanglands 𝒮) : MatchesAll σ 𝒮 :=
  fun _ _ _ ar =>
    have ⟨f, tempered, all⟩ := h.exists_form σ 𝔔 ar
    (k.exists_isOf f tempered).imp fun P => And.imp_right (all P)

end FontaineMazurTheory.PureRepresentationsAreAutomorphic
