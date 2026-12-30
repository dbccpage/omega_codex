import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.GenericElement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CupInjective
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.InteriorDegreeStatements
def IntLo (n : ℕ) : Prop := ∀ d : ℕ, ∃ N₁ : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad →
  MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∃ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (m' : Pl F → ℕ), Γ ≤ cong n S m ∧ (Γ.subgroupOf (cong n S m)).Normal ∧ cong n S m' ≤ Γ ∧
    (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧
    ∀ (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p a → ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S),
      ∀ q < n ^ 2 * d, ∀ Q ∈ galoisPointVanishingIdeal p ι x, ∀ y ∈ intG a Γ k q,
        siegelSatake p n S 0 (2 * gen p (2 * n) S ℓ ^ (2 * N₁ + 1) * Q) • y = 0
def IntHi (n : ℕ) : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (d k q : ℕ)
  (m m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), 0 < n → Fintype.card (AutomorphicRepresentationsGL.CP F) = d →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  Γ ≤ cong n S m → cong n S m' ≤ Γ → IsSphG p a → n ^ 2 * d ≤ q → ∀ y ∈ intG a Γ k q, y = 0
def TwoDvd : Prop := ∀ (p : ℕ) [Fact p.Prime], (2 : Ol p) ∣ (p : Ol p) ^ 2
def DeepLevelGeometricModel (n : ℕ) : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (d k : ℕ)
  (m m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)), 0 < n → 0 < k → Fintype.card (AutomorphicRepresentationsGL.CP F) = d →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → Γ ≤ cong n S m → cong n S m' ≤ Γ →
  IntegralDuality.HasGeo ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) (hyperspecialAwayLevel p n S).K (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily (n ^ 2 * d - 1)
def ZeroCoefficientCohomologyVanishing (n : ℕ) : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (q : ℕ) (y : HeckeCohomologyGL p a Γ 0 q), y = 0
def IntLoG : Prop := ∀ [IwahoriModel.Rank] (d : ℕ), ∃ N₁ : ℕ, ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime]
  (S : Finset (Pl E)) (J₀ : AutomorphicCohomology.LocalLevelFamily E), Fintype.card (AutomorphicRepresentationsGL.CP E) = d → MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo E → UnitaryTraceFormula.IsLargeCMField E (2 * IwahoriModel.Rank.r) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → ∀ (S₀ : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E), AutomorphicCohomology.LevelShape p S₀ S J →
  (∀ w ∉ UnitaryTraceFormula.ovP E p, J w = J₀ w) → ∀ (k : ℕ) (w₀ : Pl E) (m : Pl E → ℕ) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * IwahoriModel.Rank.r)) (Fin (2 * IwahoriModel.Rank.r)) (Fv E w₀)))
  (lam' : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J →* Multiplicative (ZMod (p ^ k))) (ρ : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))),
  0 < k → w₀ ∈ UnitaryTraceFormula.ovP E p → AutomorphicCohomology.IsCuspidalType (w := w₀) (n := IwahoriModel.Rank.r) p k (m w₀) (J w₀) lam X →
  J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * IwahoriModel.Rank.r)) → m (cP w₀) ≤ m w₀ →
  (∀ w ∈ S₀, w ≠ w₀ → w ≠ cP w₀ → J w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * IwahoriModel.Rank.r) (m w)) → (∀ w ∉ UnitaryTraceFormula.ovP E p, m (cP w) = m w) → (∀ w ∈ UnitaryTraceFormula.ovP E p, k * Module.finrank ℚ E ≤ m w) →
  (∀ γ h, lam' γ = lam ⟨IwahoriModel.VH.unitaryLocalComponent w₀ (IwahoriModel.VH.rationalToAdelicUnitary₂ E γ.1), h⟩) → IsARep p k lam' ρ →
  ∃ (ΓM : Subgroup (ArithmeticGroupCohomology.GLq E IwahoriModel.Rank.r)) (m' : Pl E → ℕ), ΓM ≤ cong IwahoriModel.Rank.r S₀ m ∧ (ΓM.subgroupOf (cong IwahoriModel.Rank.r S₀ m)).Normal ∧
    cong IwahoriModel.Rank.r S₀ m' ≤ ΓM ∧ (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP E p, m' w = m w) ∧
    ∀ (T : Type) [CommRing T] [Algebra (Ol p) T] (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (o : T → MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
      (pr : (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) →* ArithmeticGroupCohomology.GLa E IwahoriModel.Rank.r) (aM : (Level.triv (Ol p) (((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype).map pr)).Act T) (g Q : T), IsSiegelProjection pr → AutomorphicCohomology.IsGen a ℓ g →
      (∀ t, a.op t - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype (o t) ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal) →
      (∀ t, aM.op t - MonoidAlgebra.mapDomain pr (o t) ∈ (Level.triv (Ol p) (((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype).map pr)).ideal) →
      (∀ Y : AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E), Q • Y ∈ IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) (AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E))) →
      ∀ q < AutomorphicCohomology.middleDegree E, ∀ x ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep E (Fin IwahoriModel.Rank.r)).comp ΓM.subtype)).spanDownwardFamily
        (AutomorphicCohomology.coefficientModule aM (1 : Representation (Ol p) ΓM (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E IwahoriModel.Rank.r).comp ΓM.subtype)) q,
        ((2 : T) * g ^ (2 * N₁) * Q) • x = 0
def IntLoOf : Prop := IntLoG → GlobalSatakeSiegel → (∀ [IwahoriModel.Rank], AutomorphicCohomology.CharacteristicZeroLift) → ActExU → SiegelProjectionExists → ∀ n, 0 < n → IntLo n
end WeightedShifting.InteriorDegreeStatements
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.InteriorAnnihilatorPower
theorem killPow {T U M Fn : Type} [CommRing T] [CommRing U] [AddCommGroup M] [Module U M] [FunLike Fn T U]
    [RingHomClass Fn T U] (f : Fn) (g c : T) (V : Ideal T) (N : ℕ) (hN : 1 ≤ N) (hc : c ∣ g ^ N)
    (P : Submodule U M) (h : ∀ Q ∈ V, ∀ y ∈ P, f (c * Q) • y = 0) :
    ∀ t ∈ ((Ideal.span {g} * V) ^ N).map f, ∀ y ∈ P, t • y = 0 := by
  intro t ht y hy
  have hle : ((Ideal.span {g} * V) ^ N).map f ≤ P.annihilator := by
    rw [Ideal.map_le_iff_le_comap]
    have h1 : (Ideal.span {g} * V) ^ N ≤ Ideal.span {c} * V := by
      rw [mul_pow, Ideal.span_singleton_pow]
      refine Ideal.mul_mono ?_ (Ideal.pow_le_self (by omega))
      rw [Ideal.span_singleton_le_span_singleton]
      exact hc
    refine h1.trans (Ideal.mul_le.mpr ?_)
    intro r hr s hs
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    rw [Ideal.mem_comap, mul_assoc, map_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [Submodule.mem_annihilator]
    intro z hz
    exact h s hs z hz
  exact (Submodule.mem_annihilator.mp (hle ht)) y hy
theorem dvdGen {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N N₁ : ℕ) (S : Finset (Pl F)) (ℓ : ℕ)
    (h2 : (2 : Ol p) ∣ (p : Ol p) ^ 2) :
    (2 * gen p N S ℓ ^ (2 * N₁ + 1)) ∣ ((p : HeckeRingUnitaryAwayS p N S) * gen p N S ℓ) ^ (2 * N₁ + 2) := by
  obtain ⟨e, he⟩ := h2
  have hp : ((p : HeckeRingUnitaryAwayS p N S)) ^ 2 = 2 * C e := by
    rw [← map_natCast (C : Ol p →+* HeckeRingUnitaryAwayS p N S) p, ← map_pow, he, map_mul, map_ofNat]
  refine ⟨C e * (p : HeckeRingUnitaryAwayS p N S) ^ (2 * N₁) * gen p N S ℓ, ?_⟩
  have h3 : ((p : HeckeRingUnitaryAwayS p N S) * gen p N S ℓ) ^ (2 * N₁ + 2) =
      (p : HeckeRingUnitaryAwayS p N S) ^ 2 * (p : HeckeRingUnitaryAwayS p N S) ^ (2 * N₁) * (gen p N S ℓ ^ (2 * N₁ + 1) * gen p N S ℓ) := by ring
  rw [h3, hp]
  ring
end WeightedShifting.InteriorAnnihilatorPower
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.TwoFactorDivisibility
theorem twoDvd : InteriorDegreeStatements.TwoDvd := by
  intro p hp
  by_cases h2 : p = 2
  · subst h2
    exact ⟨2, by push_cast; ring⟩
  · have hn : ‖(2 : ℚ_[p])‖ = 1 := by
      have h := Padic.norm_natCast_eq_one_iff (p := p) (n := 2) |>.mpr
        ((Nat.coprime_primes hp.out Nat.prime_two).mpr h2)
      simpa using h
    have hn2 : ‖(2 : PadicAlgCl p)‖ = 1 := by
      have e : (2 : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) 2 := (map_ofNat _ 2).symm
      rw [e, PadicAlgCl.norm_extends, hn]
    have hnn : ‖(2 : PadicAlgCl p)‖₊ = 1 := by
      ext
      simpa using hn2
    have hmem : (2 : PadicAlgCl p)⁻¹ ∈ Ol p := by
      show Valued.v ((2 : PadicAlgCl p)⁻¹) ≤ 1
      rw [PadicAlgCl.valuation_def, nnnorm_inv, hnn, inv_one]
    have h1 : (2 : Ol p) * ⟨(2 : PadicAlgCl p)⁻¹, hmem⟩ = 1 := by
      apply Subtype.ext
      show (2 : PadicAlgCl p) * (2 : PadicAlgCl p)⁻¹ = 1
      exact mul_inv_cancel₀ two_ne_zero
    exact ⟨⟨(2 : PadicAlgCl p)⁻¹, hmem⟩ * (p : Ol p) ^ 2, by rw [← mul_assoc, h1, one_mul]⟩
end WeightedShifting.TwoFactorDivisibility
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.InteriorHighDegree
theorem cardPos (F : Fld) [NumberField F] [IsCMField F] : 0 < Fintype.card (AutomorphicRepresentationsGL.CP F) := by
  have : IsTotallyComplex F := IsCMField.to_isTotallyComplex
  have v : InfinitePlace F := Classical.arbitrary _
  exact Fintype.card_pos_iff.mpr ⟨⟨v, IsTotallyComplex.isComplex v⟩⟩
theorem intHi (n : ℕ) (hF : IntegralDuality.FinTop) (hG : InteriorDegreeStatements.DeepLevelGeometricModel n) (hZ : InteriorDegreeStatements.ZeroCoefficientCohomologyVanishing n) : InteriorDegreeStatements.IntHi n := by
  intro F _ _ p _ S d k q m m' Γ a hn hd hS hp hk hΓ hΓ' ha hq y hy
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact hZ F p S Γ a q y
  have hgeo := hG F p S d k m m' Γ hn hk0 hd hS hp hk hΓ hΓ'
  have hfin : (hyperspecialAwayLevel p n S).χ = 1 := rfl
  have hd1 := cardPos F
  have hn2 : 0 < n ^ 2 * d := Nat.mul_pos (pow_pos hn 2) (hd ▸ hd1)
  have h := ((hF _ _ _ _ _ _ (hyperspecialAwayLevel p n S) a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) _
    (n ^ 2 * d - 1) hgeo hfin q).1 (by omega)).1
  exact Subsingleton.elim _ _
end WeightedShifting.InteriorHighDegree
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.ExponentZeroCase
open CategoryTheory
theorem kZero (n : ℕ) : InteriorDegreeStatements.ZeroCoefficientCohomologyVanishing n := by
  intro F _ _ p _ S Γ a q y
  have h0 : Subsingleton (Ok p 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
  have h1 : Subsingleton (ArithmeticGroupCohomology.Fn a (Ok p 0)) := by
    unfold ArithmeticGroupCohomology.Fn
    infer_instance
  have h2 : Subsingleton ((Fin q → Γ) → ArithmeticGroupCohomology.Fn a (Ok p 0)) := inferInstance
  have hZ : Limits.IsZero ((groupCohomology.inhomogeneousCochains
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p 0)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))).X q) :=
    ModuleCat.isZero_of_subsingleton _
  have hH := ShortComplex.isZero_homology_of_isZero_X₂ (HomologicalComplex.sc (groupCohomology.inhomogeneousCochains
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p 0)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) q) hZ
  exact (ModuleCat.subsingleton_of_isZero hH).elim y 0
end WeightedShifting.ExponentZeroCase
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
theorem interiorTorsionGalois_holds (hF : IntegralDuality.FinTop) (hG : ∀ n, 0 < n → InteriorDegreeStatements.DeepLevelGeometricModel n) (hLo : ∀ n, 0 < n → InteriorDegreeStatements.IntLo n) :
    ∀ n, 0 < n → InteriorTorsionGalois n := by
  intro n hn d B
  obtain ⟨N₁, h⟩ := hLo n hn d
  refine ⟨2 * N₁ + 2, ?_⟩
  intro F _ _ p _ ι E₀ S hd hb hB hS hp m₀ hm₀
  obtain ⟨bad, h⟩ := h F p ι E₀ S hd hb hB hS hp m₀ hm₀
  refine ⟨bad, ?_⟩
  intro ℓ hℓ hbad hsp k m hm hk
  obtain ⟨Γ, m', h1, h2, h3, h4, h5, h⟩ := h ℓ hℓ hbad hsp k m hm hk
  refine ⟨Γ, m', h1, h2, h3, h4, h5, ?_⟩
  intro a ha
  obtain ⟨J, hJ, x, hx⟩ := h a ha
  refine ⟨J, hJ, x, ?_⟩
  intro q hq t ht y hy
  by_cases hqd : q < n ^ 2 * d
  · exact InteriorAnnihilatorPower.killPow (siegelSatake p n S 0) _ _ (galoisPointVanishingIdeal p ι x) (2 * N₁ + 2) (by omega)
      (InteriorAnnihilatorPower.dvdGen p (2 * n) N₁ S ℓ (TwoFactorDivisibility.twoDvd p)) (intG a Γ k q) (hx q hqd) t ht y hy
  · rw [InteriorHighDegree.intHi n hF (hG n hn) (ExponentZeroCase.kZero n) F p S d k q m m' Γ a hn hd hS hp hk h1 h3 ha (by omega) y hy, smul_zero]
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.GenericHeckeElement
theorem mapDomain_dbl {Λ 𝒢 H : Type} [CommRing Λ] [Group 𝒢] [Group H] (j : H →* 𝒢) (K : Subgroup H) (δ : H) :
    MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl Λ (MonoidHom.id H) K δ) = ArithmeticGroupCohomology.dbl Λ j K δ := by
  unfold ArithmeticGroupCohomology.dbl
  by_cases hs : (MulAction.orbit K (δ : H ⧸ K)).Finite
  · have hm : ∀ x : MonoidAlgebra Λ H, MonoidAlgebra.mapDomain j x =
        (MonoidAlgebra.mapDomainRingHom (R := Λ) j).toAddMonoidHom x := fun _ => rfl
    rw [hm, AddMonoidHom.map_finsum_mem _ _ hs]
    exact finsum_mem_congr rfl fun h _ => by simp [MonoidAlgebra.mapDomain_single]
  · rcases subsingleton_or_nontrivial Λ with hΛ | hΛ
    · exact Subsingleton.elim _ _
    · have e1 : ∀ {G' : Type} [Group G'] (g : H →* G'), ∑ᶠ h ∈ MulAction.orbit K (δ : H ⧸ K), MonoidAlgebra.single (g h.out) (1 : Λ) = 0 :=
        fun g => finsum_mem_eq_zero_of_infinite (by
          rwa [Set.inter_eq_left.2 fun h _ => by simp [Function.mem_support]])
      rw [e1 (MonoidHom.id H), e1 j]; simp [MonoidAlgebra.mapDomain]
theorem locOp_X [Rank] {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
    {a : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S)} (ha : IsSphU p a) (x : UnitaryTraceFormula.Ix (2 * Rank.r) S) :
    AutomorphicCohomology.LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2))
      (X x) := by
  obtain ⟨j, hj, h⟩ := ha x
  exact ⟨x.1.2.2, j, hj, by rwa [mapDomain_dbl]⟩
theorem prime_eq {F : Fld} [NumberField F] (w : Pl F) {l l' : ℕ} (h : l.Prime) (h' : l'.Prime)
    (hw : (l : 𝓞 F) ∈ w.asIdeal) (hw' : (l' : 𝓞 F) ∈ w.asIdeal) : l = l' := by
  by_contra hne
  have hc : Nat.Coprime l l' := (Nat.coprime_primes h h').2 hne
  have e := Nat.gcd_eq_gcd_ab l l'
  rw [hc.gcd_eq_one] at e
  have e' := congrArg (Int.cast : ℤ → 𝓞 F) e
  push_cast at e'
  have h1 : (1 : 𝓞 F) ∈ w.asIdeal := by
    rw [e']
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw) (w.asIdeal.mul_mem_right _ hw')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
def primesBelowPlaces₂ {F : Fld} [NumberField F] (S : Finset (Pl F)) : Finset ℕ := by
  classical
  exact S.biUnion fun w => if h : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 F) ∈ w.asIdeal then {h.choose} else ∅
theorem not_mem_asIdeal_of_not_mem_primesBelowPlaces {F : Fld} [NumberField F] {S : Finset (Pl F)} {l : ℕ} (hl : l.Prime) (hb : l ∉ primesBelowPlaces₂ S) :
    ∀ w ∈ S, (l : 𝓞 F) ∉ w.asIdeal := by
  classical
  intro w hw hlw
  have hx : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 F) ∈ w.asIdeal := ⟨l, hl, hlw⟩
  apply hb
  unfold primesBelowPlaces₂
  refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
  rw [dif_pos hx, Finset.mem_singleton]
  exact prime_eq w hl hx.choose_spec.1 hlw hx.choose_spec.2
theorem isGen_gen [Rank] {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
    {a : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S)} (ha : IsSphU p a) {l : ℕ} (hl : l.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn F l)
    (hS : ∀ w ∈ S, (l : 𝓞 F) ∉ w.asIdeal) : AutomorphicCohomology.IsGen a l (gen p (2 * Rank.r) S l) := by
  refine ⟨tu p (2 * Rank.r) S, rfl, fun w hw => ⟨by simp [tu], fun i h1 h2 => ?_⟩⟩
  have hwS : w ∉ S := fun h => hS w h hw
  have hc : cP w ≠ w := AutomorphicCohomology.splitC_ne F l hl hs w hw
  have e : tu p (2 * Rank.r) S w i = X (⟨w, hwS, hc⟩, ⟨i, by omega⟩) := by
    unfold tu
    rw [if_neg (by omega), dif_pos ⟨hwS, hc, h2⟩]
  rw [e]
  exact locOp_X ha (⟨w, hwS, hc⟩, ⟨i, by omega⟩)
end WeightedShifting.GenericHeckeElement
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.NeatInteriorStatements
def DeepAtPLevelNeat : Prop := ∀ [IwahoriModel.Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (J : AutomorphicCohomology.LocalLevelFamily F)
  (m : Pl F → ℕ), 0 < k → (∀ w ∈ UnitaryTraceFormula.ovP F p, cP w ≠ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, J w ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * IwahoriModel.Rank.r) (m w) ∨ J (cP w) ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (cP w) (2 * IwahoriModel.Rank.r) (m (cP w))) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (IwahoriModel.VH.rationalToAdelicUnitary₂ F) (IwahoriModel.VH.unitaryProductLevel₂ J)
def InteriorAnnihilationCongruence : Prop := ∀ (S T T' 𝒢 Γ Y N : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T']
  [Group 𝒢] [Group Γ] [MulAction Γ Y] [AddCommGroup N] [Module S N] (L : ArithmeticGroupCohomology.Level S 𝒢) (a : L.Act T) (a' : L.Act T')
  (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (𝒜 : IntegralDuality.InvariantDownwardFamily Γ Y) (q : ℕ) (t : T) (t' : T'), a.op t - a'.op t' ∈ L.ideal →
  (∀ x ∈ IntegralDuality.InteriorCohomology 𝒜 (AutomorphicCohomology.coefficientModule a' ρ ι) q, t' • x = 0) → ∀ x ∈ IntegralDuality.InteriorCohomology 𝒜 (AutomorphicCohomology.coefficientModule a ρ ι) q, t • x = 0
def IntLoOfR : Prop := InteriorDegreeStatements.IntLoG → GlobalSatakeSiegel → (∀ [IwahoriModel.Rank], AutomorphicCohomology.CharacteristicZeroLift) → ActExU → SiegelProjectionExists → DeepAtPLevelNeat → InteriorAnnihilationCongruence →
  ∀ n, 0 < n → InteriorDegreeStatements.ZeroCoefficientCohomologyVanishing n → InteriorDegreeStatements.IntLo n
end WeightedShifting.NeatInteriorStatements
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.InteriorLevelShape
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def principalCongruenceLevel₃ (S : Finset (Pl F)) (m : Pl F → ℕ) : AutomorphicCohomology.LocalLevelFamily F := fun w =>
  if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (m w) else SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
def lev (S : Finset (Pl F)) (m : Pl F → ℕ) (w₀ : Pl F) (J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)) : AutomorphicCohomology.LocalLevelFamily F :=
  Function.update (fun w => if w = cP w₀ then SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) else principalCongruenceLevel₃ S m w) w₀ J₀
variable {S : Finset (Pl F)} {m : Pl F → ℕ} {w₀ : Pl F} {J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)}
theorem lev_w0 : lev S m w₀ J₀ w₀ = J₀ := by simp [lev]
theorem lev_ne {w : Pl F} (h : w ≠ w₀) : lev S m w₀ J₀ w = if w = cP w₀ then SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) else principalCongruenceLevel₃ S m w := by
  simp [lev, h]
theorem lev_c (hc : cP w₀ ≠ w₀) : lev S m w₀ J₀ (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) := by
  rw [lev_ne hc, if_pos rfl]
theorem lev_other {w : Pl F} (h : w ≠ w₀) (h' : w ≠ cP w₀) : lev S m w₀ J₀ w = principalCongruenceLevel₃ S m w := by
  rw [lev_ne h, if_neg h']
theorem cc (w : Pl F) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem lev_off (hw₀S : w₀ ∈ S) {w : Pl F} (hw : w ∉ S) : lev S m w₀ J₀ w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  have h : w ≠ w₀ := fun e => hw (e ▸ hw₀S)
  rw [lev_ne h]
  split_ifs with h'
  · rfl
  · simp [principalCongruenceLevel₃, hw]
theorem lev_loc (hw₀S : w₀ ∈ S) (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)))
    (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) (w : Pl F) :
    IsOpen (lev S m w₀ J₀ w : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w)) ∧ lev S m w₀ J₀ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  by_cases h : w = w₀
  · subst h
    rw [lev_w0]
    exact ⟨hJ₀o, hJ₀.trans (UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _)⟩
  · rw [lev_ne h]
    split_ifs with h'
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
    · unfold principalCongruenceLevel₃
      split_ifs with h''
      · exact ⟨UnitaryTraceFormula.LocalRepresentationTraces.isOpen_principalCongruenceSubgroup₃ UnitaryTraceFormula.os0 _, UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _⟩
      · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
theorem shp {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 0 < k) (hN : NeatInteriorStatements.DeepAtPLevelNeat) (hsp : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hov : UnitaryTraceFormula.ovP F p ⊆ S) (hw₀ : w₀ ∈ UnitaryTraceFormula.ovP F p) (hdeep : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w)
    (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀))) (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) :
    AutomorphicCohomology.LevelShape p S S (lev S m w₀ J₀) := by
  have hw₀S : w₀ ∈ S := hov hw₀
  refine ⟨⟨lev_loc hw₀S hJ₀o hJ₀, S.finite_toSet.subset fun w hw => ?_⟩, fun w hw => lev_off hw₀S hw, hsp,
    subset_rfl, fun w => ⟨fun h => ?_, fun h => (hsp w h).2⟩, hov, ?_⟩
  · by_contra hS
    exact hw (lev_off hw₀S hS)
  · have := (hsp _ h).2
    rwa [cc] at this
  · refine hN F p k _ m hk (fun w hw => (hsp w (hov hw)).1) hdeep fun w hw => ?_
    have hc : cP w₀ ≠ w₀ := (hsp w₀ hw₀S).1
    by_cases h : w = w₀
    · subst h
      left
      rw [lev_w0]
      exact hJ₀
    · by_cases h' : w = cP w₀
      · subst h'
        right
        rw [cc, lev_w0]
        exact hJ₀
      · left
        rw [lev_other h h']
        unfold principalCongruenceLevel₃
        rw [if_pos (show w ∈ S from hov hw)]
end WeightedShifting.InteriorLevelShape
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.InteriorLevelAction
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem unitaryLevel_eq_of_hyperspecial_outside {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F}
    (h : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) : AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J = hyperspecialUnitaryLevel p S := by
  unfold AutomorphicCohomology.unitaryLevelAwayFrom hyperspecialUnitaryLevel
  congr 2
  funext w
  split_ifs with hw
  · rfl
  · exact h w hw
theorem cuspidalType_congr {w : Pl F} {p k r₀ : ℕ} {J₁ J₂ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w)} (h : J₁ = J₂)
    {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w))}
    (hx : ∃ lam, AutomorphicCohomology.IsCuspidalType (w := w) (n := Rank.r) p k r₀ J₂ lam X) : ∃ lam, AutomorphicCohomology.IsCuspidalType (w := w) (n := Rank.r) p k r₀ J₁ lam X := by
  subst h
  exact hx
def cmpHom {S : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} {w₀ : Pl F} (hw : w₀ ∈ S) : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J →* J w₀ :=
  MonoidHom.codRestrict (((IwahoriModel.VH.unitaryLocalComponent w₀).comp (IwahoriModel.VH.rationalToAdelicUnitary₂ F)).comp (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J).subtype) (J w₀) fun γ => by
    have h := γ.2
    simp only [AutomorphicCohomology.unitaryCongruenceSubgroup₂, Subgroup.mem_iInf] at h
    exact h w₀ hw
theorem hasImagQuadraticSplitAtTwo_of_base₃ {E₀ : Fld} (h : UnitarySimilitudeShimura.Base F E₀) : MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo F := by
  obtain ⟨d, δ, hd, hδ, e⟩ := h.two
  refine ⟨d, ⟨δ, h.le hδ⟩, hd, ?_⟩
  apply Subtype.ext
  simpa using e
theorem conjPlace_mem_placesOver₅ {p : ℕ} {w : Pl F} (h : w ∈ UnitaryTraceFormula.ovP F p) : cP w ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 h
theorem exists_w0 {p : ℕ} (hp : p.Prime) {S : Finset (Pl F)} (hov : UnitaryTraceFormula.ovP F p ⊆ S) (m : Pl F → ℕ) :
    ∃ w₀ ∈ UnitaryTraceFormula.ovP F p, ∀ w ∈ UnitaryTraceFormula.ovP F p, m w ≤ m w₀ := by
  obtain ⟨v, hv⟩ := DedekindConjecture.deg1.exists_place (F := F) hp
  have hne : (S.filter (· ∈ UnitaryTraceFormula.ovP F p)).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hov hv, hv⟩⟩
  obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image _ m hne
  exact ⟨w₀, (Finset.mem_filter.1 hw₀).2, fun w hw => hmax w (Finset.mem_filter.2 ⟨hov hw, hw⟩)⟩
def satakeActionOfUnitaryHecke {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} (a : (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingGLAwayS p Rank.r S)) :
    (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S) where
  op t := a.op (siegelSatake p Rank.r S 0 t)
  mem t := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s
theorem exists_act_of_level_eq₂ {Λ 𝒢 T : Type} [CommRing Λ] [Group 𝒢] [CommRing T] [Algebra Λ T] {L L' : ArithmeticGroupCohomology.Level Λ 𝒢} (h : L = L')
    (P : (M : ArithmeticGroupCohomology.Level Λ 𝒢) → M.Act T → Prop) (a : L'.Act T) (ha : P L' a) : ∃ a' : L.Act T, P L a' := by
  subst h
  exact ⟨a, ha⟩
end WeightedShifting.InteriorLevelAction
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting
theorem intLoOf_holds : NeatInteriorStatements.IntLoOfR := by
  intro hG hSat hLift hAct hPr hyp226 hRes n hn hK0 d
  letI : IwahoriModel.Rank := ⟨n, hn⟩
  obtain ⟨N₁, hN₁⟩ := hG d
  obtain ⟨N₂, hN₂⟩ := hLift d
  refine ⟨N₁, fun F _ _ p _ ι E₀ S hd hB hBs hsp hov m₀ hm₀c => ?_⟩
  have hIQ := InteriorLevelAction.hasImagQuadraticSplitAtTwo_of_base₃ hB
  obtain ⟨bad1, hbad1⟩ := hN₁ F p S (InteriorLevelShape.principalCongruenceLevel₃ S m₀) hd hIQ hBs
  obtain ⟨bad2, hbad2⟩ := hN₂ F p S (InteriorLevelShape.principalCongruenceLevel₃ S m₀) hd hIQ hBs
  refine ⟨bad1 ∪ bad2 ∪ GenericHeckeElement.primesBelowPlaces₂ S, fun ℓ hℓ hℓb hspl k m hm₀ hdeep => ?_⟩
  simp only [Finset.mem_union, not_or] at hℓb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨cong n S m, m, le_rfl, ?_, le_rfl, fun _ => le_rfl, hm₀, fun a _ => ⟨PEmpty, inferInstance, PEmpty.elim,
      fun q _ Q _ y _ => by rw [hK0 F p S _ a q y]; exact smul_zero _⟩⟩
    rw [Subgroup.subgroupOf_self]
    infer_instance
  obtain ⟨w₀, hw₀, hmax⟩ := InteriorLevelAction.exists_w0 (Fact.out : p.Prime) hov m
  have hw₀S : w₀ ∈ S := hov hw₀
  have hc : cP w₀ ≠ w₀ := (hsp w₀ hw₀S).1
  obtain ⟨J₁, lam, X, hFS⟩ := AutomorphicCohomology.fSEx_holds F w₀ n p k (m w₀) Fact.out hw₀ hn
  have hShp := InteriorLevelShape.shp (J₀ := J₁) k hk hyp226 hsp hov hw₀ hdeep hFS.opn hFS.le
  obtain ⟨lam₁, hFS₁⟩ := InteriorLevelAction.cuspidalType_congr (InteriorLevelShape.lev_w0 (S := S) (m := m)) ⟨lam, hFS⟩
  have hoff : ∀ w ∉ UnitaryTraceFormula.ovP F p, InteriorLevelShape.lev S m w₀ J₁ w = InteriorLevelShape.principalCongruenceLevel₃ S m₀ w := fun w hw => by
    have h1 : w ≠ w₀ := fun e => hw (e ▸ hw₀)
    have h2 : w ≠ cP w₀ := fun e => hw (e ▸ InteriorLevelAction.conjPlace_mem_placesOver₅ hw₀)
    rw [InteriorLevelShape.lev_other h1 h2]
    simp [InteriorLevelShape.principalCongruenceLevel₃, hm₀ w hw]
  obtain ⟨ρ, hρ⟩ := aRepEx_holds (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S (InteriorLevelShape.lev S m w₀ J₁)) p k (lam₁.comp (InteriorLevelAction.cmpHom hw₀S))
    (Fact.out : p.Prime).pos
  have hKc : InteriorLevelShape.lev S m w₀ J₁ (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * IwahoriModel.Rank.r)) := InteriorLevelShape.lev_c hc
  have hrest : ∀ w ∈ S, w ≠ w₀ → w ≠ cP w₀ → InteriorLevelShape.lev S m w₀ J₁ w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * IwahoriModel.Rank.r) (m w) :=
    fun w hw h1 h2 => by rw [InteriorLevelShape.lev_other h1 h2]; simp [InteriorLevelShape.principalCongruenceLevel₃, hw]
  have hmc : ∀ w ∉ UnitaryTraceFormula.ovP F p, m (cP w) = m w := fun w hw => by
    have hcw : cP w ∉ UnitaryTraceFormula.ovP F p := fun h => hw (by have := InteriorLevelAction.conjPlace_mem_placesOver₅ h; rwa [InteriorLevelShape.cc] at this)
    rw [hm₀ _ hcw, hm₀ w hw, hm₀c]
  obtain ⟨ΓM, m', h1, h2, h3, h4, h5, hkill⟩ := hbad1 ℓ hℓ hℓb.1.1 hspl S _ hShp hoff k w₀ m lam₁ X
    (lam₁.comp (InteriorLevelAction.cmpHom hw₀S)) ρ hk hw₀ hFS₁ hKc (hmax _ (InteriorLevelAction.conjPlace_mem_placesOver₅ hw₀)) hrest hmc hdeep (fun γ h => rfl) hρ
  refine ⟨ΓM, m', h1, h2, h3, h4, fun w hw => (h5 w hw).trans (hm₀ w hw), fun a ha => ?_⟩
  obtain ⟨aU, haU⟩ := hAct F p S (fun w hw => (hsp w hw).2)
  obtain ⟨pr, hpr⟩ := hPr (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  obtain ⟨hKeq, o, ho1, ho2⟩ := hSat F p S aU a pr hBs.1.1 hsp hov haU ha hpr
  have hlev := InteriorLevelAction.unitaryLevel_eq_of_hyperspecial_outside (p := p) hShp.off
  have hgen := GenericHeckeElement.isGen_gen haU hℓ hspl (GenericHeckeElement.not_mem_asIdeal_of_not_mem_primesBelowPlaces hℓ hℓb.2)
  obtain ⟨aU', hgen', ho1', hloc'⟩ := InteriorLevelAction.exists_act_of_level_eq₂ hlev (fun L b => AutomorphicCohomology.IsGen b ℓ (gen p (2 * n) S ℓ) ∧
      (∀ t, b.op t - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (o t) ∈ L.ideal) ∧
      ∀ x : UnitaryTraceFormula.Ix (2 * n) S, AutomorphicCohomology.LocOp b x.1.1
        (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * n))) (UnitaryTraceFormula.tk x.1.1 (2 * n) x.2)) (MvPolynomial.X x))
    aU ⟨hgen, ho1, fun x => GenericHeckeElement.locOp_X haU x⟩
  obtain ⟨mm, x, hx1, -, -⟩ := hbad2 ℓ hℓ hℓb.1.2 hspl S _ hShp hoff rfl ι E₀ k (m w₀) w₀ lam₁ X
    (lam₁.comp (InteriorLevelAction.cmpHom hw₀S)) ρ aU' hw₀ hFS₁ (fun x hx j hj => by
      rw [hKc]
      apply AutomorphicCohomology.ComponentCommutation.comp_int
      rw [hj.self]
      exact UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _ (hFS₁.le hx)) (fun γ h => rfl) hρ hloc'
  refine ⟨Fin mm, inferInstance, x, fun q hq Q hQ y hy => ?_⟩
  have hK' : ((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (InteriorLevelShape.lev S m w₀ J₁)).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr =
      (hyperspecialAwayLevel p n S).K :=
    (congrArg (fun L : ArithmeticGroupCohomology.Level (Ol p) (IwahoriModel.VH.UUa F) => (L.K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr) hlev).trans hKeq
  have hlev2 : ArithmeticGroupCohomology.Level.triv (Ol p) (((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (InteriorLevelShape.lev S m w₀ J₁)).K.comap
      (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr) = hyperspecialAwayLevel p n S := congrArg (ArithmeticGroupCohomology.Level.triv (Ol p)) hK'
  obtain ⟨aM, ho2', hT⟩ := InteriorLevelAction.exists_act_of_level_eq₂ hlev2 (fun L b => (∀ t, b.op t - MonoidAlgebra.mapDomain pr (o t) ∈ L.ideal) ∧
      ∀ t' : HeckeRingUnitaryAwayS p (2 * n) S, (∀ z ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp ΓM.subtype)).spanDownwardFamily
        (AutomorphicCohomology.coefficientModule b (1 : Representation (Ol p) ΓM (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp ΓM.subtype)) q, t' • z = 0) →
        ∀ z ∈ intG a ΓM k q, siegelSatake p n S 0 t' • z = 0)
    (InteriorLevelAction.satakeActionOfUnitaryHecke a) ⟨ho2, fun t' ht z hz => hRes _ _ _ _ _ _ _ (hyperspecialAwayLevel p n S) a (InteriorLevelAction.satakeActionOfUnitaryHecke a) _ _ _ q _ t'
      (by show a.op (siegelSatake p n S 0 t') - a.op (siegelSatake p n S 0 t') ∈ _; rw [sub_self]; exact zero_mem _) ht z hz⟩
  have hq' : q < AutomorphicCohomology.middleDegree F := by rw [AutomorphicCohomology.middleDegree, hd]; exact hq
  have hk2 := hkill (HeckeRingUnitaryAwayS p (2 * n) S) aU' o pr aM (gen p (2 * n) S ℓ) (gen p (2 * n) S ℓ * Q) hpr hgen' ho1' ho2'
    (hx1 Q hQ) q hq'
  rw [show (2 : HeckeRingUnitaryAwayS p (2 * n) S) * gen p (2 * n) S ℓ ^ (2 * N₁ + 1) * Q =
    2 * gen p (2 * n) S ℓ ^ (2 * N₁) * (gen p (2 * n) S ℓ * Q) by ring]
  exact hT _ hk2 y hy
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.SiegelDatumStatements
variable [IwahoriModel.Rank]
abbrev siegelParabolicArithmeticSubgroup {E : Fld} [NumberField E] [IsCMField E] (S₀ : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E) : Subgroup (IwahoriModel.VH.UUq E) :=
  AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J ⊓ IwahoriModel.VH.siegel E
abbrev siegelArithmeticInclusion {E : Fld} [NumberField E] [IsCMField E] (S₀ : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E) : siegelParabolicArithmeticSubgroup S₀ J →* AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J :=
  Subgroup.inclusion inf_le_left
end WeightedShifting.SiegelDatumStatements
namespace WeightedShifting.SiegelDatumStatements
def SiegelLevelDatum : Prop := ∀ [IwahoriModel.Rank] (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (k : ℕ) (S₀ S : Finset (Pl E))
  (J : AutomorphicCohomology.LocalLevelFamily E) (w₀ : Pl E) (m : Pl E → ℕ) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * IwahoriModel.Rank.r)) (Fin (2 * IwahoriModel.Rank.r)) (Fv E w₀))),
  0 < k → MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo E → UnitaryTraceFormula.IsLargeCMField E (2 * IwahoriModel.Rank.r) → AutomorphicCohomology.LevelShape p S₀ S J → w₀ ∈ UnitaryTraceFormula.ovP E p →
  AutomorphicCohomology.IsCuspidalType (w := w₀) (n := IwahoriModel.Rank.r) p k (m w₀) (J w₀) lam X → J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * IwahoriModel.Rank.r)) →
  m (cP w₀) ≤ m w₀ → (∀ w ∈ S₀, w ≠ w₀ → w ≠ cP w₀ → J w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * IwahoriModel.Rank.r) (m w)) →
  (∀ w ∉ UnitaryTraceFormula.ovP E p, m (cP w) = m w) → (∀ w ∈ UnitaryTraceFormula.ovP E p, k * Module.finrank ℚ E ≤ m w) →
  ∃ (ΓM : Subgroup (ArithmeticGroupCohomology.GLq E IwahoriModel.Rank.r)) (m' : Pl E → ℕ) (π : siegelParabolicArithmeticSubgroup S₀ J →* ΓM) (prq : IwahoriModel.VH.siegel E →* ArithmeticGroupCohomology.GLq E IwahoriModel.Rank.r),
    IsSiegelProjection prq ∧ (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) ∧ ΓM ≤ cong IwahoriModel.Rank.r S₀ m ∧
    (ΓM.subgroupOf (cong IwahoriModel.Rank.r S₀ m)).Normal ∧ cong IwahoriModel.Rank.r S₀ m' ≤ ΓM ∧ (∀ w, m w ≤ m' w) ∧
    (∀ w ∉ UnitaryTraceFormula.ovP E p, m' w = m w) ∧
    ∀ pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* ArithmeticGroupCohomology.GLa E IwahoriModel.Rank.r, IsSiegelProjection pr →
    ∃ (ιP : siegelParabolicArithmeticSubgroup S₀ J →* IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (y : siegelParabolicArithmeticSubgroup S₀ J → Fin (AutomorphicCohomology.middleDegree E) → ZMod (p ^ k)) (hR : 0 < AutomorphicCohomology.middleDegree E),
      (∀ γ, (ιP γ).1 = IwahoriModel.VH.rationalToAdelicUnitary₂ E γ.1) ∧ (∀ g h, y (g * h) = y g + y h) ∧
      (∀ γ, ∃ h : IwahoriModel.VH.unitaryLocalComponent w₀ (IwahoriModel.VH.rationalToAdelicUnitary₂ E γ.1) ∈ J w₀, y γ ⟨0, hR⟩ = Multiplicative.toAdd (lam ⟨_, h⟩)) ∧
      ParabolicLeviDatum ιP ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E IwahoriModel.Rank.r).comp ΓM.subtype) π pr
        ((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype) p y
def HsG : Prop := ∀ [IwahoriModel.Rank] (E : Fld) [NumberField E] [IsCMField E] (S₀ : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E)
  (ΓM : Subgroup (ArithmeticGroupCohomology.GLq E IwahoriModel.Rank.r)) (π : siegelParabolicArithmeticSubgroup S₀ J →* ΓM) (prq : IwahoriModel.VH.siegel E →* ArithmeticGroupCohomology.GLq E IwahoriModel.Rank.r),
  IsSiegelProjection prq → (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) →
  ∃ (YP : Type) (_ : MulAction (siegelParabolicArithmeticSubgroup S₀ J) YP) (AP : IntegralDuality.InvariantDownwardFamily (siegelParabolicArithmeticSubgroup S₀ J) YP)
    (mo : IntegralDuality.Mor AP IntegralDuality.InvariantDownwardFamily.emp (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep E (Fin IwahoriModel.Rank.r)).comp ΓM.subtype)).spanDownwardFamily IntegralDuality.InvariantDownwardFamily.emp), mo.φ = π ∧
    ∀ (Λ T N : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [AddCommGroup N] [Module Λ N] (a : (AutomorphicCohomology.unitaryLevelAwayFrom Λ S₀ J).Act T)
      (ρ : Representation Λ (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) N) (t : T),
      (∀ x : IntegralDuality.Hcs (IntegralDuality.unitaryIsotropicSubspaces E (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily (AutomorphicCohomology.coefficientModule a ρ (AutomorphicCohomology.ιU S₀ J)) (AutomorphicCohomology.middleDegree E + 1), t • x = 0) →
      ∀ z ∈ IntegralDuality.InteriorCohomology AP (Rep.res (siegelArithmeticInclusion S₀ J) (AutomorphicCohomology.coefficientModule a ρ (AutomorphicCohomology.ιU S₀ J))) (AutomorphicCohomology.middleDegree E),
        ∃ Y : AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E), t • z = groupCohomology.map (siegelArithmeticInclusion S₀ J) (𝟙 _) (AutomorphicCohomology.middleDegree E) Y
def CoefficientPadicContinuity : Prop := ∀ [IwahoriModel.Rank] (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (k : ℕ) (S₀ : Finset (Pl E))
  (J : AutomorphicCohomology.LocalLevelFamily E) (w₀ : Pl E) (r₀ : ℕ) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * IwahoriModel.Rank.r)) (Fin (2 * IwahoriModel.Rank.r)) (Fv E w₀)))
  (lam' : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J →* Multiplicative (ZMod (p ^ k))) (ρ : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))),
  0 < k → w₀ ∈ UnitaryTraceFormula.ovP E p → UnitaryTraceFormula.ovP E p ⊆ S₀ → AutomorphicCohomology.IsCuspidalType (w := w₀) (n := IwahoriModel.Rank.r) p k r₀ (J w₀) lam X →
  (∀ γ h, lam' γ = lam ⟨IwahoriModel.VH.unitaryLocalComponent w₀ (IwahoriModel.VH.rationalToAdelicUnitary₂ E γ.1), h⟩) → IsARep p k lam' ρ → AutomorphicCohomology.IsPadicallyContinuous p ρ
end WeightedShifting.SiegelDatumStatements
end
end
section
open Polynomial
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.CoefficientRingFreeFinite
theorem geometricSumRing_free (p k : ℕ) [Fact p.Prime] : Module.Free (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (monic_geom_sum_X (R := Ol p) (pow_ne_zero k (Fact.out : p.Prime).ne_zero))).basis
theorem geometricSumRing_finite (p k : ℕ) [Fact p.Prime] : Module.Finite (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) :=
  (AdjoinRoot.powerBasis' (monic_geom_sum_X (R := Ol p) (pow_ne_zero k (Fact.out : p.Prime).ne_zero))).finite
theorem natCast_prime_ne_zero_integers (p : ℕ) [Fact p.Prime] : ((p : ℕ) : Ol p) ≠ 0 := by
  intro h
  have h1 : (((p : ℕ) : Ol p) : Ql p) = 0 := by rw [h]; rfl
  have h2 : ((p : ℕ) : Ql p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  exact h2 (by exact_mod_cast h1)
end WeightedShifting.CoefficientRingFreeFinite
end
end
section
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.InteriorLowDegree
set_option maxHeartbeats 1000000 in
theorem intLoG_holds (hV : ∀ [IwahoriModel.Rank], AutomorphicCohomology.LatticeCoefficientVanishingStatement) (hSD : SiegelDatumStatements.SiegelLevelDatum) (hHs : SiegelDatumStatements.HsG) (hPA : SiegelDatumStatements.CoefficientPadicContinuity) :
    InteriorDegreeStatements.IntLoG := by
  intro _ d
  obtain ⟨N₁, hN⟩ := hV d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hd hIQ hBs
  obtain ⟨bad, hbad⟩ := hN E p S J₀ hd hIQ hBs
  refine ⟨bad, ?_⟩
  intro ℓ hℓ hnb hsp S₀ J hShp hJ k w₀ m lam X lam' ρ hk hw₀ hFS hJc hmc hJS hsym hkm hlam hA
  have hVan := hbad ℓ hℓ hnb hsp S₀ J hShp hJ
  obtain ⟨ΓM, m', π, prq, hprq, hπ, hle, hnorm, hcong, hmm, hmp, hrest⟩ :=
    hSD E p k S₀ S J w₀ m lam X hk hIQ hBs hShp hw₀ hFS hJc hmc hJS hsym hkm
  have hH := hHs E S₀ J ΓM π prq hprq (fun γ => hπ γ)
  obtain ⟨YP, hH⟩ := hH
  obtain ⟨iYP, hH⟩ := hH
  obtain ⟨AP, hH⟩ := hH
  obtain ⟨mo, hH⟩ := hH
  have hmo := hH.1
  have hext := hH.2
  refine ⟨ΓM, m', hle, hnorm, hcong, hmm, hmp, ?_⟩
  intro T _ _ a o pr aM g Q hpr hgen ho haM hQ q hq x hx
  have hr := hrest pr hpr
  obtain ⟨ιP, hr⟩ := hr
  obtain ⟨y, hr⟩ := hr
  obtain ⟨hR, hr⟩ := hr
  have hιP := hr.1
  have hy := hr.2.1
  have hly := hr.2.2.1
  have hPar := hr.2.2.2
  have hPad : AutomorphicCohomology.IsPadicallyContinuous p ρ := hPA E p k S₀ J w₀ (m w₀) lam X lam' ρ hk hw₀ hShp.ov hFS (fun γ h => hlam γ h) hA
  have hv := hVan T (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) a ρ g hgen hPad (CoefficientRingFreeFinite.geometricSumRing_free p k)
    (CoefficientRingFreeFinite.geometricSumRing_finite p k)
  have h2 := hv.2.1
  have h3 := hv.2.2
  have hS : ∀ z ∈ IntegralDuality.InteriorCohomology AP (Rep.res (SiegelDatumStatements.siegelArithmeticInclusion S₀ J) (AutomorphicCohomology.coefficientModule a ρ (AutomorphicCohomology.ιU S₀ J))) (AutomorphicCohomology.middleDegree E),
      ∃ Y : AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E),
        g ^ N₁ • z = groupCohomology.map (SiegelDatumStatements.siegelArithmeticInclusion S₀ J) (𝟙 _) (AutomorphicCohomology.middleDegree E) Y :=
    hext (Ol p) T _ a ρ (g ^ N₁) (fun x => h3 _ (Nat.lt_succ_self _) x)
  have hL : ∀ Y : AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E), (g ^ N₁ * Q) • Y = 0 := fun Y => by
    rw [mul_smul]; exact h2 _ (hQ Y)
  have hjι : ∀ γ, (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype (ιP γ) = AutomorphicCohomology.ιU S₀ J (SiegelDatumStatements.siegelArithmeticInclusion S₀ J γ) := fun γ => hιP γ
  have hl0 : ∀ γ, Multiplicative.toAdd (lam' (SiegelDatumStatements.siegelArithmeticInclusion S₀ J γ)) = y γ ⟨0, hR⟩ := by
    intro γ
    obtain ⟨h, e⟩ := hly γ
    rw [e, hlam (SiegelDatumStatements.siegelArithmeticInclusion S₀ J γ) h]
    rfl
  have key := WeightedShifting.interiorDegreeShifting_proved (Ol p) T (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (SiegelDatumStatements.siegelParabolicArithmeticSubgroup S₀ J) ΓM (IwahoriModel.VH.UUa E) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (ArithmeticGroupCohomology.GLa E IwahoriModel.Rank.r) YP _ (SiegelDatumStatements.siegelArithmeticInclusion S₀ J) π (AutomorphicCohomology.ιU S₀ J) ιP ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E IwahoriModel.Rank.r).comp ΓM.subtype)
    (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype pr (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K a o aM p k (AutomorphicCohomology.middleDegree E) (AutomorphicCohomology.middleDegree E) y lam' ρ AP _ mo
    (g ^ N₁) (g ^ N₁) Q Fact.out hk (CoefficientRingFreeFinite.natCast_prime_ne_zero_integers p) (Subgroup.inclusion_injective _) Subtype.val_injective hjι ho haM
    hy hPar hR hl0 hA hmo hS hL q (AutomorphicCohomology.middleDegree E - q) (by omega) (by omega) (by omega) x hx
  have e2 : (2 : T) * g ^ (2 * N₁) * Q = 2 * g ^ N₁ * g ^ N₁ * Q := by ring
  rw [e2]
  exact key
end WeightedShifting.InteriorLowDegree
end
end
section
open CategoryTheory CategoryTheory.Limits
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.ZeroCoefficientCohomology
theorem fn_subsingleton {S T 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] {L : ArithmeticGroupCohomology.Level S 𝒢}
    (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] [Subsingleton N] : Subsingleton (ArithmeticGroupCohomology.Fn a N) :=
  ⟨fun f f' => ArithmeticGroupCohomology.Fn.ext fun g => Subsingleton.elim _ _⟩
theorem cohomology_eq_zero_of_subsingleton {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {L : ArithmeticGroupCohomology.Level S 𝒢}
    {N : Type} [AddCommGroup N] [Module S N] [Subsingleton N] (a : L.Act T) (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (q : ℕ)
    (y : AutomorphicCohomology.coefficientCohomology a ρ ι q) : y = 0 := by
  have := fn_subsingleton a N
  have hA : IsZero (AutomorphicCohomology.coefficientModule a ρ ι) := by
    rw [IsZero.iff_id_eq_zero]
    ext x
    exact Subsingleton.elim _ _
  have hH : IsZero (AutomorphicCohomology.coefficientCohomology a ρ ι q) := (groupCohomology.functor T Γ q).map_isZero hA
  have := ModuleCat.isZero_iff_subsingleton.1 hH
  exact Subsingleton.elim _ _
theorem subsingleton_Ok_zero (p : ℕ) [Fact p.Prime] : Subsingleton (Ok p 0) := by
  rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
end WeightedShifting.ZeroCoefficientCohomology
namespace WeightedShifting
theorem ExponentZeroProof.kZero_holds (n : ℕ) : WeightedShifting.InteriorDegreeStatements.ZeroCoefficientCohomologyVanishing n := by
  intro F _ _ p _ S Γ a q y
  have := WeightedShifting.ZeroCoefficientCohomology.subsingleton_Ok_zero p
  exact WeightedShifting.ZeroCoefficientCohomology.cohomology_eq_zero_of_subsingleton _ _ _ q y
end WeightedShifting
end
end
