import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.ChevalleySemisimplicity
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Uniqueness
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Kronecker Filter Polynomial

namespace MainClauses.ArithmeticGeometry.System

theorem exists_isTensor {G E : Type} [Group G] [Field E] {r r' : ℕ} (ρ : G →* GL (Fin r) E) (ρ' : G →* GL (Fin r') E) :
    ∃ τ, IsTensor ρ ρ' τ := by
  let f : G →* Matrix (Fin (r * r')) (Fin (r * r')) E :=
    { toFun := fun g => reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (ρ' g).val)
      map_one' := by simp only [map_one, Units.val_one, one_kronecker_one, reindex_apply, submatrix_one_equiv]
      map_mul' := fun g h => by simp only [map_mul, Units.val_mul, mul_kronecker_mul, reindex_apply, submatrix_mul_equiv] }
  exact ⟨f.toHomUnits, fun _ => rfl⟩

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r r' : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r') (PadicAlgCl ℓ)} {τ : Gal(AlgebraicClosure F/F) →* GL (Fin (r * r')) (PadicAlgCl ℓ)}

theorem tensor_eventually_hecke (Y : AutomorphicTensorProduct.Isob F) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ π ∈ Y, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α :=
  (eventually_all_finite Y.finite_toSet).2 fun π _ => (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π.f).mono fun _ h => ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM h

theorem isGeometric_tensor (h : IsTensor ρ ρ' τ) (a : IsGeometric ρ) (b : IsGeometric ρ') : IsGeometric τ := by
  have cont : Continuous fun g => (τ g).val := by
    rw [funext h]
    exact continuous_matrix fun i j =>
      ((Units.continuous_val.comp a.continuous).matrix_elem _ _).mul ((Units.continuous_val.comp b.continuous).matrix_elem _ _)
  refine ⟨Units.continuous_iff.2 ⟨cont, ?_⟩, (a.ramified.union b.ramified).subset ?_, fun e => ?_⟩
  · simp only [← map_inv]
    exact cont.comp continuous_inv
  · rintro 𝔭 ⟨𝔓, max, lies, g, mem, ne⟩
    by_contra no
    refine ne (Units.ext ?_)
    have one : ρ g = 1 := by
      by_contra k
      exact no (.inl ⟨𝔓, max, lies, g, mem, k⟩)
    have one' : ρ' g = 1 := by
      by_contra k
      exact no (.inr ⟨𝔓, max, lies, g, mem, k⟩)
    rw [h g, one, one']
    simp only [Units.val_one, one_kronecker_one, reindex_apply, submatrix_one_equiv]
  · obtain ⟨μ, hμ⟩ := exists_bilinear ℚ_[ℓ] (PadicAlgCl ℓ) (FontaineMazurTheory.DeRhamPeriods ℓ) r r'
    refine span_bilinear hμ (a.deRham e) (b.deRham e) fun d hd d' hd' g s φ k lift => ?_
    rw [h s]
    exact (map_bilinear hμ φ _ _ d d').trans (congrArg₂ (fun x y => μ x y) (hd g s φ k lift) (hd' g s φ k lift))

theorem roots_tensor (σ : PadicAlgCl ℓ ≃+* ℂ) (h : IsTensor ρ ρ' τ) (g : Gal(AlgebraicClosure F/F)) :
    ((τ g).val.charpoly.map σ.toRingHom).roots =
      AutomorphicTensorProduct.tens ((ρ g).val.charpoly.map σ.toRingHom).roots ((ρ' g).val.charpoly.map σ.toRingHom).roots := by
  rw [h g, charpoly_reindex, ← charpoly_map, ← charpoly_map, ← charpoly_map, DeRhamReciprocity.WeightFamilyOverP.KroneckerCharpolyDeterminant.kron_map, roots_kronecker]

theorem tensorProducts : MainClauses.ArithmeticGeometry.TensorProducts := by
  intro F _ ℓ _ σ r r' ρ ρ' a s b s'
  refine ⟨exists_isTensor ρ ρ', fun τ h => ⟨isGeometric_tensor h a b, isSemisimple_tensor h s s', fun A B hA hB Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩⟩
  · filter_upwards [hA, hB, hY, ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := F) (AlgebraicClosure F)] with v ⟨_, eA⟩ ⟨_, eB⟩ ⟨_, eY⟩
      ⟨g, 𝔓, max, lies, acts⟩
    rw [← eA 𝔓 max lies g acts, ← eB 𝔓 max lies g acts, ← eY 𝔓 max lies g acts, roots_tensor σ h]
  · filter_upwards [hA, hB, hY, tensor_eventually_hecke Y] with v ⟨_, eA⟩ ⟨_, eB⟩ eY u
    refine ⟨u, fun 𝔓 max lies g acts => ?_⟩
    rw [roots_tensor σ h, eA 𝔓 max lies g acts, eB 𝔓 max lies g acts, eY]

end MainClauses.ArithmeticGeometry.System
