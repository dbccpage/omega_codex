import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.IwahoriLevel
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.TotalComplex
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicKilling
def StandardParabolicAnnihilation : Prop := ∀ m q D : ℕ, ∃ N : ℕ, ForallGLData fun L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => m' = m → q' = q →
  Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ D → ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m' (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ k ≥ k₀, ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) → ∀ (Ac : (WeightedShifting.hyperspecialAwayLevel l m' (Sn n)).Act (WeightedShifting.HeckeRingGLAwayS l m' (Sn n))), WeightedShifting.IsSphG l Ac →
    ∀ t : MvPolynomial (WeightedShifting.IxG m' (Sn n)) (OE E), (∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') → ∀ j ≤ D,
      t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m' (Sn n)) (WeightedShifting.HeckeCohomologyGL l Ac (WeightedShifting.cong m' (Sn n) mm ⊓ AutomorphicCohomology.standardParabolic L m' s) k j)) →
    ∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') →
    ∀ j, IntegralDuality.Kills (Ideal.span {(C (algebraMap (𝒬.T J n) (𝒬.R J n) (eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A)))
        (fun x => X (e n x)) t ^ N)) : MvPolynomial σ (𝒬.R J n))})
      (groupCohomology (Rep.res (AutomorphicCohomology.standardParabolic L m' s).subtype (indRep P (Pk.ℰ.F n) a)) j)
end ParabolicKilling
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ShiftRestrictionEmbedding
def ShiftK : Prop := ∀ (k G : Type) [CommRing k] [Group G] (c : k) (D : ℕ) (𝒦 : Rep.{0} k G → Prop),
  (∀ M, 𝒦 M → ∃ (V C : Rep.{0} k G) (f : M ⟶ V) (g : V ⟶ C) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact ∧ 𝒦 C ∧
    (∀ j ≤ D, ∀ x : groupCohomology V j, c • x = 0) ∧ ∀ j, D < j → ∀ x : groupCohomology V j, x = 0) →
  ∀ j M, 𝒦 M → ∀ x : groupCohomology M j, c ^ (D + 1) • x = 0
def CohomologyRestrictScalars₃ : Prop := ∀ (k₀ k G : Type) [CommRing k₀] [CommRing k] [Group G] (f : k₀ →+* k) (M₀ : Rep.{0} k₀ G) (M : Rep.{0} k G)
  (e : M₀.V ≃+ M.V), (∀ g v, e (M₀.ρ g v) = M.ρ g (e v)) → (∀ r v, e (r • v) = f r • e v) →
  ∀ j, ∃ E : groupCohomology M₀ j ≃+ groupCohomology M j, ∀ r x, E (r • x) = f r • E x
def ParabolicInducedEmbedding : Prop := ∀ m q D : ℕ, ∃ N₀ : ℕ, ForallGLData fun L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => m' = m → q' = q →
  Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ D → ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m' (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ k ≥ k₀, ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) → ∀ (Ac : (WeightedShifting.hyperspecialAwayLevel l m' (Sn n)).Act (WeightedShifting.HeckeRingGLAwayS l m' (Sn n))), WeightedShifting.IsSphG l Ac →
    ∀ t : MvPolynomial (WeightedShifting.IxG m' (Sn n)) (OE E), (∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') → ∀ j ≤ D,
      t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m' (Sn n)) (WeightedShifting.HeckeCohomologyGL l Ac (WeightedShifting.cong m' (Sn n) mm ⊓ AutomorphicCohomology.standardParabolic L m' s) k j)) →
    ∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') →
    ∃ (k' : Type) (_ : CommRing k') (f : k' →+* MvPolynomial σ (𝒬.R J n)) (c₀ : k') (𝒦 : Rep.{0} k' (AutomorphicCohomology.standardParabolic L m' s) → Prop),
      f c₀ = C (algebraMap (𝒬.T J n) (𝒬.R J n) (eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A)))
        (fun x => X (e n x)) t ^ N₀)) ∧
      (∃ (M₀ : Rep.{0} k' (AutomorphicCohomology.standardParabolic L m' s)) (ε : M₀.V ≃+ (Rep.res (AutomorphicCohomology.standardParabolic L m' s).subtype (indRep P (Pk.ℰ.F n) a)).V),
        (∀ g v, ε (M₀.ρ g v) = (Rep.res (AutomorphicCohomology.standardParabolic L m' s).subtype (indRep P (Pk.ℰ.F n) a)).ρ g (ε v)) ∧
        (∀ r v, ε (r • v) = f r • ε v) ∧ 𝒦 M₀) ∧
      ∀ M, 𝒦 M → ∃ (V C : Rep.{0} k' (AutomorphicCohomology.standardParabolic L m' s)) (φ : M ⟶ V) (ψ : V ⟶ C) (w : φ ≫ ψ = 0),
        (ShortComplex.mk φ ψ w).ShortExact ∧ 𝒦 C ∧
        (∀ j ≤ D, ∀ x : groupCohomology V j, c₀ • x = 0) ∧ ∀ j, D < j → ∀ x : groupCohomology V j, x = 0
end ShiftRestrictionEmbedding
end AutomorphicCohomology
end
end
section

open CategoryTheory groupCohomology

noncomputable section
namespace AutomorphicCohomology
namespace CohomologyRestrictScalars

variable {k₀ k G : Type} [CommRing k₀] [CommRing k] [Group G] (f : k₀ →+* k) (M₀ : Rep.{0} k₀ G) (M : Rep.{0} k G)
  (e : M₀.V ≃+ M.V) (hρ : ∀ g v, e (M₀.ρ g v) = M.ρ g (e v)) (hs : ∀ r v, e (r • v) = f r • e v)

def cE (n : ℕ) : ((Fin n → G) → M₀) ≃ₗ[k₀] (ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of k ((Fin n → G) → M)) where
  toFun φ := (fun g => e (φ g) : (Fin n → G) → M)
  invFun ψ := fun g => e.symm ((ψ : (Fin n → G) → M) g)
  map_add' φ ψ := funext fun g => e.map_add _ _
  map_smul' r φ := funext fun g => hs r (φ g)
  left_inv φ := funext fun g => e.symm_apply_apply _
  right_inv ψ := funext fun g => e.apply_symm_apply (ψ g)

def cIso : inhomogeneousCochains M₀ ≅ ((ModuleCat.restrictScalars.{0} f).mapHomologicalComplex _).obj (inhomogeneousCochains M) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (cE f M₀ M e hs n).toModuleIso) (by
    rintro i _ rfl
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; funext g
    simp only [Functor.mapHomologicalComplex_obj_d, CochainComplex.of_d]
    show inhomogeneousCochains.d M i (fun g => e (φ g)) g = e (inhomogeneousCochains.d M₀ i φ g)
    simp [inhomogeneousCochains.d_hom_apply, map_sum, hρ, hs, map_pow, map_neg, map_one])

end CohomologyRestrictScalars

theorem CohomologyRestrictScalars.cohomologyRestrictScalars_holds : ShiftRestrictionEmbedding.CohomologyRestrictScalars₃ := by
  intro k₀ k G _ _ _ f M₀ M e hρ hs j
  let I : groupCohomology M₀ j ≅ (ModuleCat.restrictScalars.{0} f).obj (groupCohomology M j) :=
    HomologicalComplex.homologyMapIso (CohomologyRestrictScalars.cIso f M₀ M e hρ hs) j ≪≫
      ((inhomogeneousCochains M).sc j).mapHomologyIso (ModuleCat.restrictScalars.{0} f)
  exact ⟨I.toLinearEquiv.toAddEquiv, fun r x => I.toLinearEquiv.map_smul r x⟩

end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ClassKillingTop
def ParabolicRestrictionClass : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  ∀ (n : ℕ) (a : FiniteCoefficientModule A P.Δ), (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ s : Finset ℕ,
  ∃ 𝒦 : Rep.{0} (MvPolynomial σ (𝒬.R J n)) (AutomorphicCohomology.standardParabolic L m s) → Prop,
    𝒦 (Rep.res (AutomorphicCohomology.standardParabolic L m s).subtype (indRep P (Pk.ℰ.F n) a)) ∧
    ∀ M, 𝒦 M → ∃ (V C : Rep.{0} (MvPolynomial σ (𝒬.R J n)) (AutomorphicCohomology.standardParabolic L m s)) (φ : M ⟶ V) (ψ : V ⟶ C) (w : φ ≫ ψ = 0),
      (ShortComplex.mk φ ψ w).ShortExact ∧ 𝒦 C ∧
      ∃ (g : ℕ) (p : Fin g → (V ⟶ Rep.res (AutomorphicCohomology.standardParabolic L m s).subtype (indRep P (Pk.𝒞.F n) a))),
        Function.Bijective fun x i => (p i).hom x
def HeckePowerAnnihilatesCohomology : Prop := ∀ m q D : ℕ, ∃ N₀ : ℕ, ForallGLData fun L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => m' = m → q' = q →
  Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ D → ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m' (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ k ≥ k₀, ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) → ∀ (Ac : (WeightedShifting.hyperspecialAwayLevel l m' (Sn n)).Act (WeightedShifting.HeckeRingGLAwayS l m' (Sn n))), WeightedShifting.IsSphG l Ac →
    ∀ t : MvPolynomial (WeightedShifting.IxG m' (Sn n)) (OE E), (∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') → ∀ j ≤ D,
      t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m' (Sn n)) (WeightedShifting.HeckeCohomologyGL l Ac (WeightedShifting.cong m' (Sn n) mm ⊓ AutomorphicCohomology.standardParabolic L m' s) k j)) →
    ∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') → ∀ j ≤ D,
      ∀ x : groupCohomology (Rep.res (AutomorphicCohomology.standardParabolic L m' s).subtype (indRep P (Pk.𝒞.F n) a)) j,
        (C (algebraMap (𝒬.T J n) (𝒬.R J n) (eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A)))
          (fun x => X (e n x)) t ^ N₀)) : MvPolynomial σ (𝒬.R J n)) • x = 0
def ParabolicCohomologyVanishingAbove : Prop := ∀ D : ℕ, ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ D → ∀ (n : ℕ) (a : FiniteCoefficientModule A P.Δ), (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ →
  ∀ (s : Finset ℕ) (j : ℕ), D < j → ∀ x : groupCohomology (Rep.res (AutomorphicCohomology.standardParabolic L m s).subtype (indRep P (Pk.𝒞.F n) a)) j, x = 0
end ClassKillingTop
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace EmbeddingFromClass
set_option maxHeartbeats 2000000 in
theorem parabolicInducedEmbedding_of_class (hI : CohIso) (hC : ClassKillingTop.ParabolicRestrictionClass) (hK : ClassKillingTop.HeckePowerAnnihilatesCohomology) (hT : ClassKillingTop.ParabolicCohomologyVanishingAbove) : ShiftRestrictionEmbedding.ParabolicInducedEmbedding := by
  intro m q D
  obtain ⟨N₀, hN⟩ := hK m q D
  refine ⟨N₀, ?_⟩
  intro L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp h1 h2 h3 h4 h5 h6 hm hq hD E _ Sn e hE hix hSn a
  obtain ⟨k₀, mm₀, hk⟩ := hN L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp h1 h2 h3 h4 h5 h6 hm hq hD E Sn e hE hix hSn a
  refine ⟨k₀, mm₀, fun n hJ k hk0 mm hmm hmm1 Ac hAc t ht s hs hs' => ?_⟩
  have hkill := hk n hJ k hk0 mm hmm hmm1 Ac hAc t ht s hs hs'
  obtain ⟨𝒦, h0, hcl⟩ := hC L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp h1 h2 h3 h4 h5 h6 n a hJ s
  have htop := hT D L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp h1 h2 h3 h4 h5 h6 (hm ▸ hD) n a hJ s
  refine ⟨MvPolynomial σ (𝒬.R J n), inferInstance, RingHom.id _, _, 𝒦, rfl,
    ⟨_, AddEquiv.refl _, fun g v => rfl, fun r v => rfl, h0⟩, ?_⟩
  intro M hM
  obtain ⟨V, C', φ, ψ, w, hse, hC', g, p, hp⟩ := hcl M hM
  refine ⟨V, C', φ, ψ, w, hse, hC', fun j hj x => ?_, fun j hj x => ?_⟩
  · obtain ⟨Φ⟩ := hI.2.2 _ _ (Fin g) V _ p hp j
    apply Φ.injective
    rw [map_smul, map_zero]
    funext i
    exact hkill j hj (Φ x i)
  · obtain ⟨Φ⟩ := hI.2.2 _ _ (Fin g) V _ p hp j
    have h7 := htop j hj
    have hz : ∀ i, Φ x i = Φ 0 i := fun i => (h7 (Φ x i)).trans (h7 (Φ 0 i)).symm
    exact Φ.injective (funext hz)
end EmbeddingFromClass
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
theorem parabolicRestrictionClass_holds : ClassKillingTop.ParabolicRestrictionClass := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp h1 h2 h3 h4 h5 h6 n a hJ s
  rw [Pk.hE.F n]
  exact InducedCoresolutionClass.exists_shortExact_into_power_indRep P (Pk.𝒞.F n) a (𝒬.δ J n) (𝒬.P J η c n) (l ^ n) (AutomorphicCohomology.standardParabolic L m s) (Pk.hE.ct n)
namespace EmbeddingExistence
theorem parabolicInducedEmbedding_of_annihilation_of_vanishing (hK : ClassKillingTop.HeckePowerAnnihilatesCohomology) (hT : ClassKillingTop.ParabolicCohomologyVanishingAbove) : ShiftRestrictionEmbedding.ParabolicInducedEmbedding :=
  EmbeddingFromClass.parabolicInducedEmbedding_of_class cohIso_holds parabolicRestrictionClass_holds hK hT
end EmbeddingExistence
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicKillingReduction
theorem standardParabolicAnnihilation_of_shift (hS : ShiftRestrictionEmbedding.ShiftK) (hR : ShiftRestrictionEmbedding.CohomologyRestrictScalars₃) (hE : ShiftRestrictionEmbedding.ParabolicInducedEmbedding) : ParabolicKilling.StandardParabolicAnnihilation := by
  intro m q D
  obtain ⟨N₀, hN⟩ := hE m q D
  refine ⟨N₀ * (D + 1), ?_⟩
  intro L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp h0 hG hJ hA hη hl hm hq hD E _ Sn e hE' hix hS' a
  obtain ⟨k₀, mm₀, hk⟩ := hN L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp h0 hG hJ hA hη hl hm hq hD E Sn e hE' hix hS' a
  refine ⟨k₀, mm₀, fun n hn k hk0 mm hmm hmw Ac hAc t ht s hne hs j => ?_⟩
  obtain ⟨k', _, f, c₀, 𝒦, hf, ⟨M₀, ε, hερ, hεs, hM₀⟩, hcl⟩ := hk n hn k hk0 mm hmm hmw Ac hAc t ht s hne hs
  obtain ⟨Ei, hEi⟩ := hR k' _ _ f M₀ _ ε hερ hεs j
  intro r hr y
  obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.1 hr
  have key : f (c₀ ^ (D + 1)) • y = 0 := by
    have h1 := hEi (c₀ ^ (D + 1)) (Ei.symm y)
    rw [hS k' _ c₀ D 𝒦 hcl j M₀ hM₀ _, map_zero, AddEquiv.apply_symm_apply] at h1
    exact h1.symm
  simp only [map_pow] at hf key ⊢
  rw [hf] at key
  rw [pow_mul, mul_smul, key, smul_zero]
end ParabolicKillingReduction
end AutomorphicCohomology
end
end
section

open CategoryTheory

noncomputable section
namespace AutomorphicCohomology
namespace DimensionShiftKilling

theorem step {k G : Type} [CommRing k] [Group G] (c : k) (D : ℕ) (𝒦 : Rep.{0} k G → Prop)
    (h : ∀ M, 𝒦 M → ∃ (V C : Rep.{0} k G) (f : M ⟶ V) (g : V ⟶ C) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact ∧ 𝒦 C ∧
      (∀ j ≤ D, ∀ x : groupCohomology V j, c • x = 0) ∧ ∀ j, D < j → ∀ x : groupCohomology V j, x = 0) :
    ∀ j M, 𝒦 M → ∀ x : groupCohomology M j, c ^ (min j D + 1) • x = 0 := by
  intro j
  induction j with
  | zero =>
    intro M hM x
    obtain ⟨V, C, f, g, w, hX, hC, hlo, hhi⟩ := h M hM
    haveI : Mono f := hX.mono_f
    have hinj : Function.Injective (groupCohomology.map (MonoidHom.id G) f 0).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [map_smul, map_zero, Nat.zero_min, zero_add, pow_one]
    exact hlo 0 (Nat.zero_le _) _
  | succ j ih =>
    intro M hM x
    obtain ⟨V, C, f, g, w, hX, hC, hlo, hhi⟩ := h M hM
    have hE := (groupCohomology.mapShortComplex₁_exact hX (i := j) (j := j + 1) rfl)
    rw [ShortComplex.moduleCat_exact_iff] at hE
    let F : groupCohomology C j →ₗ[k] groupCohomology M (j + 1) := (groupCohomology.mapShortComplex₁ hX (i := j) (j := j + 1) rfl).f.hom
    let Gm : groupCohomology M (j + 1) →ₗ[k] groupCohomology V (j + 1) :=
      (groupCohomology.mapShortComplex₁ hX (i := j) (j := j + 1) rfl).g.hom
    have hE' : ∀ y, Gm y = 0 → ∃ z, F z = y := hE
    by_cases hj : j + 1 ≤ D
    · have h0 : Gm (c • x) = 0 := by rw [map_smul]; exact hlo (j + 1) hj _
      obtain ⟨z, hz⟩ := hE' _ h0
      have hmin : min (j + 1) D + 1 = (min j D + 1) + 1 := by omega
      rw [hmin, pow_succ, mul_smul, ← hz, ← map_smul, ih C hC z, map_zero]
    · have h0 : Gm x = 0 := hhi (j + 1) (by omega) _
      obtain ⟨z, hz⟩ := hE' _ h0
      have hmin : min (j + 1) D = min j D := by omega
      rw [hmin, ← hz, ← map_smul, ih C hC z, map_zero]

theorem shiftK : ShiftRestrictionEmbedding.ShiftK := by
  intro k G _ _ c D 𝒦 h j M hM x
  have hx := step c D 𝒦 h j M hM x
  have : c ^ (D + 1) = c ^ (D - min j D) * c ^ (min j D + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this, mul_smul, hx, smul_zero]

end DimensionShiftKilling
end AutomorphicCohomology
end
end
section

namespace AutomorphicCohomology
namespace ParabolicKillingOfEmbedding
theorem standardParabolicAnnihilation_of_embedding (hE : ShiftRestrictionEmbedding.ParabolicInducedEmbedding) : ParabolicKilling.StandardParabolicAnnihilation := ParabolicKillingReduction.standardParabolicAnnihilation_of_shift DimensionShiftKilling.shiftK CohomologyRestrictScalars.cohomologyRestrictScalars_holds hE
end ParabolicKillingOfEmbedding
end AutomorphicCohomology
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open Classicality Classicality.T
open scoped Classical
open scoped Matrix

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FlagKillingConjugation

def conjIso {G : Type} [Group G] (H P : Subgroup G) (g : G) (h1 : ∀ x : H, g⁻¹ * x.1 * g ∈ P)
    (h2 : ∀ y : P, g * y.1 * g⁻¹ ∈ H) : H ≃* P where
  toFun x := ⟨g⁻¹ * x.1 * g, h1 x⟩
  invFun y := ⟨g * y.1 * g⁻¹, h2 y⟩
  left_inv x := Subtype.ext (by simp only; group)
  right_inv y := Subtype.ext (by simp only; group)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

def inverseActionEquiv {k G : Type} [CommRing k] [Group G] (V : Rep.{0} k G) (g : G) : V.V ≃ₗ[k] V.V :=
  LinearEquiv.ofLinear (V.ρ g⁻¹) (V.ρ g)
    (LinearMap.ext fun v => by
      show V.ρ g⁻¹ (V.ρ g v) = v; rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
    (LinearMap.ext fun v => by
      show V.ρ g (V.ρ g⁻¹ v) = v; rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)

theorem kills_conj {k G : Type} [CommRing k] [Group G] (V : Rep.{0} k G) (H P : Subgroup G) (g : G)
    (h1 : ∀ x : H, g⁻¹ * x.1 * g ∈ P) (h2 : ∀ y : P, g * y.1 * g⁻¹ ∈ H) (I : Ideal k) (j : ℕ)
    (hP : IntegralDuality.Kills I (groupCohomology (Rep.res P.subtype V) j)) : IntegralDuality.Kills I (groupCohomology (Rep.res H.subtype V) j) := by
  have L := (groupCohomology.mapIso (A := Rep.res P.subtype V) (B := Rep.res H.subtype V) (conjIso H P g h1 h2) (inverseActionEquiv V g)
    (fun x => LinearMap.ext fun v => by
      show V.ρ g⁻¹ (V.ρ x.1 v) = V.ρ (g⁻¹ * x.1 * g) (V.ρ g⁻¹ v)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; congr 2; group) j).toLinearEquiv
  intro t ht x
  exact L.injective (by rw [L.map_smul, hP t ht (L x), L.map_zero])

end FlagKillingConjugation
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace FlagKillingConjugation
theorem flagK_of_standardParabolicAnnihilation (hP : ParabolicKilling.StandardParabolicAnnihilation) : HypercohomologyNormStatements.FlagStabiliserAnnihilation := by
  intro m q D
  obtain ⟨N, hN⟩ := hP m q D
  refine ⟨N, ?_⟩
  intro L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp h0 hG hJ hA hη hl hm hq hD E _ Sn e hE hix hS a
  obtain ⟨k₀, mm₀, hk⟩ := hN L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp h0 hG hJ hA hη hl hm hq hD E Sn e hE hix hS a
  refine ⟨k₀, mm₀, fun n hn k hk0 mm hmm hmw Ac hAc t ht F hne hprop hch j => ?_⟩
  have hs := hk n hn k hk0 mm hmm hmw Ac hAc t ht
  obtain ⟨g, -, hgW⟩ := WeightedShifting.FlagAnnihilatorTransport.flag_g WeightedShifting.flagSt0_holds L m' ∅ F hch
  set s := F.image (fun W : Submodule L (Fin m' → L) => Module.finrank L W) with hsd
  have hsp : ∀ j ∈ s, 0 < j ∧ j < m' := fun j hj => by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hj
    refine ⟨Nat.pos_of_ne_zero fun h => (hprop W hW).2 (Submodule.finrank_eq_zero.1 h), ?_⟩
    have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 (hprop W hW).1)
    rwa [finrank_top, Module.finrank_fin_fun] at this
  have hstab : ∀ x : GL (Fin m') L, (∀ W ∈ F, ∀ v, x.val *ᵥ v ∈ W ↔ v ∈ W) ↔ g⁻¹ * x * g ∈ AutomorphicCohomology.standardParabolic L m' s := by
    intro x
    simp only [hsd, AutomorphicCohomology.standardParabolic, Subgroup.mem_iInf, Finset.mem_image, forall_exists_index, and_imp]
    constructor
    · rintro hx j W hW rfl
      refine (WeightedShifting.SubspaceStabiliserConj.mem_parabolic_iff_mulVec_mem_stdSub _ _).2 ((WeightedShifting.SubspaceStabiliserConj.stab_conj _ g x).1 ?_)
      rw [← hgW W hW]; exact hx W hW
    · intro hx W hW v
      have := (WeightedShifting.SubspaceStabiliserConj.stab_conj _ g x).2 ((WeightedShifting.SubspaceStabiliserConj.mem_parabolic_iff_mulVec_mem_stdSub _ _).1 (hx _ W hW rfl))
      rw [← hgW W hW] at this; exact this v
  exact kills_conj _ (IntegralDuality.subspaceFamilyStabilizer (IntegralDuality.stdRep L (Fin m')) ↑F) (AutomorphicCohomology.standardParabolic L m' s) g (fun x => (hstab _).1 fun W hW v => x.2 W hW v)
    (fun y W hW v => (hstab (g * y.1 * g⁻¹)).2 (by rw [show g⁻¹ * (g * y.1 * g⁻¹) * g = y.1 by group]; exact y.2) W hW v)
    _ j (hs s (hne.image _) hsp j)
end FlagKillingConjugation
end AutomorphicCohomology
end
end
