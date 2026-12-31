import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.IwahoriInteriorStatements
def genI (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (ℓ : ℕ) :
    IwahoriUnitaryHeckeRing p n S v := rename Sum.inl (gen p (2 * n) (sPlus S v) ℓ)
def interiorClassesIwahoriLevel {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} {v : Pl F}
    (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k q : ℕ) : Submodule (TIw p n S v) (HIw p a Γ k q) :=
  IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) q
def IntLoI (n : ℕ) : Prop := ∀ d : ℕ, ∃ N₁ : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (v : Pl F), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP F p → UnitarySimilitudeShimura.SplitE E₀ v →
  ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad →
  MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∃ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (m' : Pl F → ℕ), Γ ≤ cong n S m ∧ (Γ.subgroupOf (cong n S m)).Normal ∧ cong n S m' ≤ Γ ∧
    (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧
    ∀ (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)), IsIwahoriOperatorAction p a → ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v),
      ∀ q < n ^ 2 * d, ∀ Q ∈ iwahoriFamilyVanishingIdeal p ι x, ∀ y ∈ interiorClassesIwahoriLevel a Γ k q,
        twistedIwahoriSiegelSatake p n S v 0 (2 * genI p n S v ℓ ^ (2 * N₁ + 1) * Q) • y = 0
def GeometricDatumIwahoriLevel (n : ℕ) : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (v : Pl F)
  (d k : ℕ) (m m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)), 0 < n → 0 < k → Fintype.card (AutomorphicRepresentationsGL.CP F) = d →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → Γ ≤ cong n S m →
  cong n S m' ≤ Γ →
  IntegralDuality.HasGeo ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) (iwahoriPairLevel p n S v).K (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily (n ^ 2 * d - 1)
end WeightedShifting.IwahoriInteriorStatements
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.UnitaryIwahoriStatements
section defs
variable [IwahoriModel.Rank] {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
def unitaryIwahoriLevel (v : Pl F) : AutomorphicCohomology.LocalLevelFamily F := fun w =>
  if w = v ∨ w = cP v then AutomorphicRepresentationsGL.Iw w (2 * IwahoriModel.Rank.r) else SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * IwahoriModel.Rank.r))
def IsHeckeActionUnitaryIwahori {S₀ : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} (S : Finset (Pl F)) (v : Pl F)
    (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v)) : Prop :=
  (∀ x : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) (sPlus S v), AutomorphicCohomology.LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * IwahoriModel.Rank.r))) (UnitaryTraceFormula.tk x.1.1 (2 * IwahoriModel.Rank.r) x.2)) (X (Sum.inl x))) ∧
  ∀ k : Fin (IwahoriModel.Rank.r + 1), AutomorphicCohomology.LocOp a v (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v (2 * IwahoriModel.Rank.r))
    (UnitaryTraceFormula.tk v (2 * IwahoriModel.Rank.r) k)) (X (Sum.inr k))
end defs
def UnitaryIwahoriActionExists : Prop := ∀ [IwahoriModel.Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (v : Pl F),
  (∀ w ∈ S, cP w ∈ S) → v ∉ S → cP v ≠ v → ∃ a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (unitaryIwahoriLevel v)).Act (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v), IsHeckeActionUnitaryIwahori p S v a
def IwahoriSiegelSatakeCompatibility : Prop := ∀ [IwahoriModel.Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (v : Pl F)
  (A : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (unitaryIwahoriLevel v)).Act (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v)) (B : (iwahoriPairLevel p IwahoriModel.Rank.r S v).Act (TIw p IwahoriModel.Rank.r S v))
  (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* ArithmeticGroupCohomology.GLa F IwahoriModel.Rank.r),
  UnitaryLift.Unr F → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP F p →
  IsHeckeActionUnitaryIwahori p S v A → IsIwahoriOperatorAction p B → IsSiegelProjection pr →
  ((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (unitaryIwahoriLevel v)).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr = (iwahoriPairLevel p IwahoriModel.Rank.r S v).K ∧
  ∃ o : IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v → MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
    (∀ t, A.op t - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (o t) ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (unitaryIwahoriLevel v)).ideal) ∧
    ∀ t, B.op (twistedIwahoriSiegelSatake p IwahoriModel.Rank.r S v 0 t) - MonoidAlgebra.mapDomain pr (o t) ∈ (iwahoriPairLevel p IwahoriModel.Rank.r S v).ideal
def IwahoriGaloisPointLift [IwahoriModel.Rank] : Prop := AutomorphicCohomology.ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => S₀ = S → ∀ (v : Pl E), v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP E p →
  (∀ w ∉ S, J w = unitaryIwahoriLevel v w) → ∀ (ι : Ql p ≃+* ℂ) (E₀ : Fld) (k r₀ : ℕ) (w₀ : Pl E)
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) X (lam' : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J →* Multiplicative (ZMod (p ^ k)))
  (ρ : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v)),
  UnitarySimilitudeShimura.Base E E₀ → UnitarySimilitudeShimura.SplitE E₀ v → w₀ ∈ UnitaryTraceFormula.ovP E p → AutomorphicCohomology.IsCuspidalType p k r₀ (J w₀) lam X →
  (∀ x ∈ J w₀, ∀ j, IwahoriModel.VH.IsLocalUnitaryEmbedding w₀ j → IwahoriModel.VH.unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)) →
  (∀ γ h, lam' γ = lam ⟨IwahoriModel.VH.unitaryLocalComponent w₀ (IwahoriModel.VH.rationalToAdelicUnitary₂ E γ.1), h⟩) → IsARep p k lam' ρ → IsHeckeActionUnitaryIwahori p S v a →
  ∃ (m : ℕ) (x : Fin m → IwahoriRefinedGaloisPoint p ι E₀ IwahoriModel.Rank.r S v),
    (∀ Q ∈ iwahoriFamilyVanishingIdeal p ι x, ∀ y : AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E),
      (IwahoriInteriorStatements.genI p IwahoriModel.Rank.r S v ℓ * Q) • y ∈ IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v) p) (AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E))) ∧
    ∀ y ∈ IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v) p) (AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E)),
      IwahoriInteriorStatements.genI p IwahoriModel.Rank.r S v ℓ ^ N₁ • y = 0
def IwahoriLowDegreeReduction : Prop := InteriorDegreeStatements.IntLoG → IwahoriSiegelSatakeCompatibility → (∀ [IwahoriModel.Rank], IwahoriGaloisPointLift) → UnitaryIwahoriActionExists → SiegelProjectionExists → NeatInteriorStatements.DeepAtPLevelNeat →
  NeatInteriorStatements.InteriorAnnihilationCongruence → ∀ n, 0 < n → IwahoriInteriorStatements.IntLoI n
end WeightedShifting.UnitaryIwahoriStatements
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.IwahoriGeneratorDivisibility
theorem dvdGenA (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Ol p) R] (g : R) (N₁ : ℕ)
    (h2 : (2 : Ol p) ∣ (p : Ol p) ^ 2) : (2 * g ^ (2 * N₁ + 1)) ∣ ((p : R) * g) ^ (2 * N₁ + 2) := by
  obtain ⟨e, he⟩ := h2
  have hp : ((p : R)) ^ 2 = 2 * algebraMap (Ol p) R e := by
    rw [← map_natCast (algebraMap (Ol p) R) p, ← map_pow, he, map_mul, map_ofNat]
  refine ⟨algebraMap (Ol p) R e * (p : R) ^ (2 * N₁) * g, ?_⟩
  have h3 : ((p : R) * g) ^ (2 * N₁ + 2) = (p : R) ^ 2 * (p : R) ^ (2 * N₁) * (g ^ (2 * N₁ + 1) * g) := by ring
  rw [h3, hp]
  ring
end WeightedShifting.IwahoriGeneratorDivisibility
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.IwahoriInteriorHighDegreeVanishing
open CategoryTheory
theorem kZeroI {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (v : Pl F)
    (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (q : ℕ) (y : HIw p a Γ 0 q) : y = 0 := by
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
theorem intHiI (n : ℕ) (hF : IntegralDuality.FinTop) (hG : IwahoriInteriorStatements.GeometricDatumIwahoriLevel n) {F : Fld} [NumberField F] [IsCMField F] (p : ℕ)
    [Fact p.Prime] (S : Finset (Pl F)) (v : Pl F) (d k q : ℕ) (m m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n))
    (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (hn : 0 < n) (hd : Fintype.card (AutomorphicRepresentationsGL.CP F) = d)
    (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hk : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w)
    (hΓ : Γ ≤ cong n S m) (hΓ' : cong n S m' ≤ Γ) (hq : n ^ 2 * d ≤ q) : ∀ y ∈ IwahoriInteriorStatements.interiorClassesIwahoriLevel a Γ k q, y = 0 := by
  intro y hy
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact kZeroI p n S v Γ a q y
  have hgeo := hG F p S v d k m m' Γ hn hk0 hd hS hp hk hΓ hΓ'
  have hfin : (iwahoriPairLevel p n S v).χ = 1 := rfl
  have hd1 := InteriorHighDegree.cardPos F
  have hn2 : 0 < n ^ 2 * d := Nat.mul_pos (pow_pos hn 2) (hd ▸ hd1)
  have h := ((hF _ _ _ _ _ _ (iwahoriPairLevel p n S v) a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) _
    (n ^ 2 * d - 1) hgeo hfin q).1 (by omega)).1
  exact Subsingleton.elim _ _
end WeightedShifting.IwahoriInteriorHighDegreeVanishing
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriFaceStatements
abbrev iwahoriInteriorClasses {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} {v : Pl F}
    (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k q : ℕ) : Submodule (TIw p n S v) (HIw p a Γ k q) :=
  IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) q
def TGp (n : ℕ) (P : Finset ℕ → Prop) : Prop := ∀ d B : ℕ, ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ)
  [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (v : Pl F), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ →
  UnitaryTraceFormula.IsLargeCMField F (2 * n) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP F p →
  UnitarySimilitudeShimura.SplitE E₀ v → ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ,
  ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → ∀ (σ : Finset ℕ), P σ → ∀ (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)),
  IsIwahoriOperatorAction p a → ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v), ∀ q ≤ B,
    Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ N).map (twistedIwahoriSiegelSatake p n S v 0)) (HIw p a (cong n S m ⊓ AutomorphicCohomology.standardParabolic F n σ) k q)
def MeetsOpenInterval (n : ℕ) (σ : Finset ℕ) : Prop := ∃ j ∈ σ, 0 < j ∧ j < n
def ProperFacesFromSmallerRanks : Prop := UnitaryCusps.Face.ParKillI → FamProdI → IwahoriTwistAnnihilation → UnitaryCusps.Face.IwahoriOperatorsAct → ∀ n, 0 < n → (∀ a, 0 < a → a < n → IwahoriTorsionGaloisFamily a) →
  TGp n (MeetsOpenInterval n)
def WholeFromInteriorAndFaces : Prop := (∀ n, 0 < n → InteriorIwahoriGaloisFamily n) → FlagStdI → IntegralDuality.BdK → HochschildSerreIdealPower → ∀ n, 0 < n → TGp n (MeetsOpenInterval n) →
  TGp n (fun σ => σ = ∅)
end IwahoriFaceStatements
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriFaceReduction
theorem maximalParabolic_eq_top (R : Type) [CommRing R] (N j : ℕ) (h : ¬ (0 < j ∧ j < N)) : AutomorphicCohomology.parJ R N j = ⊤ := by
  have hb : ∀ M : Matrix (Fin N) (Fin N) R, M.BlockTriangular (fun x : Fin N => decide (j ≤ x.val)) := by
    intro M u v huv
    exfalso
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at huv
    · have h1 := u.isLt
      have h2 := v.isLt
      simp [show ¬ j ≤ u.val by omega, show ¬ j ≤ v.val by omega] at huv
  refine eq_top_iff.2 fun g _ => ?_
  exact ⟨hb _, hb _⟩
theorem standardParabolic_eq_filter (R : Type) [CommRing R] (N : ℕ) (σ : Finset ℕ) :
    AutomorphicCohomology.standardParabolic R N σ = AutomorphicCohomology.standardParabolic R N (σ.filter fun j => 0 < j ∧ j < N) := by
  unfold AutomorphicCohomology.standardParabolic
  apply le_antisymm
  · exact le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_filter.1 hj).1
  · refine le_iInf₂ fun j hj => ?_
    by_cases h : 0 < j ∧ j < N
    · exact iInf₂_le j (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [maximalParabolic_eq_top R N j h]; exact le_top
theorem kills_mono {T : Type} [CommRing T] {I J : Ideal T} {M : Type} [AddCommGroup M] [Module T M]
    (h : Kills I M) (hJ : J ≤ I) : Kills J M := fun t ht x => h t (hJ ht) x
theorem powmap_le {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) {N N' : ℕ} (h : N ≤ N') :
    (I ^ N').map f ≤ (I ^ N).map f := Ideal.map_mono (Ideal.pow_le_pow_right h)
theorem iwahoriTorsionGaloisFamily_of_faces (n : ℕ) (h₁ : IwahoriFaceStatements.TGp n (IwahoriFaceStatements.MeetsOpenInterval n)) (h₀ : IwahoriFaceStatements.TGp n fun σ => σ = ∅) : IwahoriTorsionGaloisFamily n := by
  intro d B
  obtain ⟨N₁, h₁⟩ := h₁ d B
  obtain ⟨N₀, h₀⟩ := h₀ d B
  refine ⟨max N₁ N₀, ?_⟩
  intro F _ _ p _ ι E₀ S v hd hb hB hS hp hv hcv hvp hsE m₀ hsym
  obtain ⟨b₁, hb₁⟩ := h₁ F p ι E₀ S v hd hb hB hS hp hv hcv hvp hsE m₀ hsym
  obtain ⟨b₀, hb₀⟩ := h₀ F p ι E₀ S v hd hb hB hS hp hv hcv hvp hsE m₀ hsym
  refine ⟨b₁ ∪ b₀, fun ℓ hℓ hn hsp k m hm hk σ a ha => ?_⟩
  rw [standardParabolic_eq_filter F n σ]
  by_cases he : σ.filter (fun j => 0 < j ∧ j < n) = ∅
  · obtain ⟨J, hJ, x, hx⟩ := hb₀ ℓ hℓ (fun h => hn (Finset.mem_union_right _ h)) hsp k m hm hk _ he a ha
    exact ⟨J, hJ, x, fun q hq => kills_mono (hx q hq) (powmap_le _ _ (le_max_right _ _))⟩
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hI : IwahoriFaceStatements.MeetsOpenInterval n (σ.filter fun j => 0 < j ∧ j < n) := ⟨j, hj, (Finset.mem_filter.1 hj).2⟩
    obtain ⟨J, hJ, x, hx⟩ := hb₁ ℓ hℓ (fun h => hn (Finset.mem_union_left _ h)) hsp k m hm hk _ hI a ha
    exact ⟨J, hJ, x, fun q hq => kills_mono (hx q hq) (powmap_le _ _ (le_max_left _ _))⟩
end IwahoriFaceReduction
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriSatakeTwist
theorem map_map_alg {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    [Algebra R C] (f : A →ₐ[R] B) (g : B →ₐ[R] C) (I : Ideal A) : (I.map f).map g = I.map (g.comp f) :=
  Ideal.map_map (f : A →+* B) (g : B →+* C)
theorem tw_zero (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) :
    tw p n S 0 = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext; intro i; simp [tw]
theorem twist_comp_unitarySatake_zero (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) (j : ℤ) :
    (tw p n S j).comp (siegelSatake p n S 0) = siegelSatake p n S j := by
  simp only [siegelSatake, tw_zero, AlgHom.id_comp]
theorem standardParabolic_empty (F : Fld) (n : ℕ) : AutomorphicCohomology.standardParabolic F n ∅ = ⊤ := by simp [AutomorphicCohomology.standardParabolic]
theorem iwahoriTwist_comp_rename (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F))
    (v : Pl F) (j : ℤ) :
    (twI p n S v j).comp (rename Sum.inl) = (rename Sum.inl).comp (tw p n (sPlus S v) j) := by
  apply MvPolynomial.algHom_ext; intro i
  simp [twI]
theorem twistedIwahoriSiegelSatake_tw (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F))
    (v : Pl F) (j : ℤ) : (twI p n S v j).comp (twistedIwahoriSiegelSatake p n S v 0) = twistedIwahoriSiegelSatake p n S v j := by
  apply MvPolynomial.algHom_ext
  rintro (x | k)
  · have h := congrArg (fun f => f (siegelSatake p n (sPlus S v) 0 (X x))) (iwahoriTwist_comp_rename p n S v j)
    have h2 := congrArg (fun f => f (X x)) (twist_comp_unitarySatake_zero p n (sPlus S v) j)
    simp only [AlgHom.comp_apply] at h h2
    simp only [AlgHom.comp_apply, twistedIwahoriSiegelSatake, aeval_X, Sum.elim_inl, h, h2]
  · have hk : (k : ℕ) < n + 1 := k.isLt
    simp only [AlgHom.comp_apply, twistedIwahoriSiegelSatake, twI, aeval_X, Sum.elim_inr, uVar, hk, dif_pos, map_mul, algHom_C,
      algebraMap_eq, Fin.eta]
    rw [← mul_assoc, ← C_mul, ← Units.val_mul, ← zpow_add]
    congr 4
    push_cast; ring
end IwahoriSatakeTwist
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriSingleFace
theorem face_one {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
    (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (m : Pl F → ℕ) (k B : ℕ) (σ : Finset ℕ) (hPK : UnitaryCusps.Face.ParKillI)
    (hTw : IwahoriTwistAnnihilation) (ha : 0 < a) (hb : 0 < b) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hv : v ∉ S)
    (hcv : cP v ≠ v) (hk : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w)
    (A : (iwahoriPairLevel p (a + b) S v).Act (TIw p (a + b) S v)) (A₁ : (iwahoriPairLevel p a S v).Act (TIw p a S v))
    (A₂ : (iwahoriPairLevel p b S v).Act (TIw p b S v)) (hA : IsIwahoriOperatorAction p A) (hA₁ : IsIwahoriOperatorAction p A₁) (hA₂ : IsIwahoriOperatorAction p A₂) {J₁ J₂ J : Type}
    (x₁ : J₁ → IwahoriRefinedGaloisPoint p ι E₀ a S v) (x₂ : J₂ → IwahoriRefinedGaloisPoint p ι E₀ b S v) (x : J → IwahoriRefinedGaloisPoint p ι E₀ (a + b) S v)
    (j₁ j₂ : ℤ) (ℓ Na Nb : ℕ)
    (hx : ∀ c : Finset (Fin (a + b)), c.card = a →
      ((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)).map (twistedIwahoriSiegelSatake p (a + b) S v 0)).map (satI p a b S v c) ≤
        ((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₁)).map (twistedIwahoriSiegelSatake p a S v j₁)).map (rename Sum.inl) ⊔
          ((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₂)).map (twistedIwahoriSiegelSatake p b S v j₂)).map (rename Sum.inr))
    (h₁ : ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₁)) ^ Na).map (twistedIwahoriSiegelSatake p a S v 0))
      (HIw p A₁ (cong a S m ⊓ AutomorphicCohomology.standardParabolic F a ∅) k q))
    (h₂ : ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₂)) ^ Nb).map (twistedIwahoriSiegelSatake p b S v 0))
      (HIw p A₂ (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) k q)) :
    ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ ((Na + Nb) * ((2 * B + 2) * (B + 1) * 4 ^ (a + b)))).map
      (twistedIwahoriSiegelSatake p (a + b) S v 0)) (HIw p A (cong (a + b) S m ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))) k q) := by
  intro q hq
  rw [IwahoriSatakeTwist.standardParabolic_empty, inf_top_eq] at h₁
  have k₁ : ∀ j ≤ q, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₁)).map (twistedIwahoriSiegelSatake p a S v j₁)) ^ Na) (HIw p A₁ (cong a S m) k j) := by
    intro j hj
    have := hTw F p a S v m (cong a S m) A₁ k j j₁ _ hp hv hk le_rfl hA₁ (h₁ j (hj.trans hq))
    rwa [IwahoriSatakeTwist.map_map_alg, IwahoriSatakeTwist.twistedIwahoriSiegelSatake_tw, Ideal.map_pow] at this
  have k₂ : ∀ j ≤ q, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₂)).map (twistedIwahoriSiegelSatake p b S v j₂)) ^ Nb)
      (HIw p A₂ (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) k j) := by
    intro j hj
    have := hTw F p b S v m _ A₂ k j j₂ _ hp hv hk inf_le_left hA₂ (h₂ j (hj.trans hq))
    rwa [IwahoriSatakeTwist.map_map_alg, IwahoriSatakeTwist.twistedIwahoriSiegelSatake_tw, Ideal.map_pow] at this
  have hP := hPK F p a b S v m σ A A₁ A₂ k q _ _ ha hb hS hp hv hcv hk hA hA₁ hA₂ k₁ k₂
  refine IwahoriFaceReduction.kills_mono hP ?_
  rw [Ideal.map_pow, pow_mul]
  refine le_trans (Ideal.pow_right_mono ?_ _)
    (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))))
  refine le_iInf fun c => ?_
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_pow, Ideal.map_pow]
  exact le_trans (Ideal.pow_right_mono (hx c.1 c.2) _) Ideal.sup_pow_add_le_pow_sup_pow
theorem face_at (hPK : UnitaryCusps.Face.ParKillI) (hFP : FamProdI) (hTw : IwahoriTwistAnnihilation) (hAct : UnitaryCusps.Face.IwahoriOperatorsAct) {F : Fld} [NumberField F]
    [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (v : Pl F)
    (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hv : v ∉ S) (hcv : cP v ≠ v) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) (σ : Finset ℕ) (m : Pl F → ℕ) (k B ℓ : ℕ) (hℓ : ℓ.Prime) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn F ℓ)
    (hk : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) (Na Nb : ℕ)
    (ha1 : ∀ A₁ : (iwahoriPairLevel p a S v).Act (TIw p a S v), IsIwahoriOperatorAction p A₁ → ∃ (J : Type) (_ : Fintype J)
      (x : J → IwahoriRefinedGaloisPoint p ι E₀ a S v), ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ Na).map (twistedIwahoriSiegelSatake p a S v 0))
        (HIw p A₁ (cong a S m ⊓ AutomorphicCohomology.standardParabolic F a ∅) k q))
    (hb1 : ∀ A₂ : (iwahoriPairLevel p b S v).Act (TIw p b S v), IsIwahoriOperatorAction p A₂ → ∃ (J : Type) (_ : Fintype J)
      (x : J → IwahoriRefinedGaloisPoint p ι E₀ b S v), ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ Nb).map (twistedIwahoriSiegelSatake p b S v 0))
        (HIw p A₂ (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) k q))
    (A : (iwahoriPairLevel p (a + b) S v).Act (TIw p (a + b) S v)) (hA : IsIwahoriOperatorAction p A) :
    ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ (a + b) S v), ∀ q ≤ B,
      Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ ((Na + Nb) * ((2 * B + 2) * (B + 1) * 4 ^ (a + b)))).map
        (twistedIwahoriSiegelSatake p (a + b) S v 0)) (HIw p A (cong (a + b) S m ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))) k q) := by
  obtain ⟨A₁, hA₁⟩ := hAct F p a S v hv hcv
  obtain ⟨A₂, hA₂⟩ := hAct F p b S v hv hcv
  obtain ⟨J₁, hJ₁, x₁, h₁⟩ := ha1 A₁ hA₁
  obtain ⟨J₂, hJ₂, x₂, h₂⟩ := hb1 A₂ hA₂
  obtain ⟨j₁, j₂, hj⟩ := hFP F p ι E₀ a b S v ha hb hS hp hv hcv
  obtain ⟨J, hJ, x, hx⟩ := hj ℓ J₁ J₂ x₁ x₂ hℓ hsp
  exact ⟨J, hJ, x, face_one p ι E₀ a b S v m k B σ hPK hTw ha hb hS hp hv hcv hk A A₁ A₂ hA hA₁ hA₂ x₁ x₂ x j₁ j₂ ℓ
    Na Nb hx h₁ h₂⟩
end IwahoriSingleFace
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriFaceDecomposition
theorem unitaryCondition_mono_rank (F : Fld) [NumberField F] [IsCMField F] {a n : ℕ} (h : a ≤ n) (hB : UnitaryTraceFormula.IsLargeCMField F (2 * n)) : UnitaryTraceFormula.IsLargeCMField F (2 * a) := by
  unfold UnitaryTraceFormula.IsLargeCMField UnitaryTraceFormula.Big at *
  obtain ⟨⟨hu, hq⟩, h2, h3⟩ := hB
  refine ⟨⟨hu, fun w hw => le_trans ?_ (hq w hw)⟩, le_trans ?_ h2, h3⟩
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * a ≤ 2 * n)) 2
  · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
theorem decomp (σ₀ : Finset ℕ) (hne : σ₀.Nonempty) :
    insert (σ₀.min' hne) (((σ₀.erase (σ₀.min' hne)).image (· - σ₀.min' hne)).image (σ₀.min' hne + ·)) = σ₀ := by
  rw [Finset.image_image]
  have e : (σ₀.erase (σ₀.min' hne)).image ((σ₀.min' hne + ·) ∘ (· - σ₀.min' hne)) = σ₀.erase (σ₀.min' hne) := by
    conv_rhs => rw [← Finset.image_id (s := σ₀.erase (σ₀.min' hne))]
    apply Finset.image_congr
    intro j hj
    have := Finset.min'_le σ₀ j (Finset.mem_of_mem_erase hj)
    simp only [Function.comp_apply, id]
    omega
  rw [e, Finset.insert_erase (Finset.min'_mem _ _)]
theorem face_gen (hPK : UnitaryCusps.Face.ParKillI) (hFP : FamProdI) (hTw : IwahoriTwistAnnihilation) (hAct : UnitaryCusps.Face.IwahoriOperatorsAct) {F : Fld} [NumberField F] [IsCMField F]
    (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (v : Pl F) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hv : v ∉ S) (hcv : cP v ≠ v) (n a : ℕ) (ha : 0 < a) (han : a < n) (σ : Finset ℕ) (m : Pl F → ℕ) (k B ℓ : ℕ)
    (hℓ : ℓ.Prime) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn F ℓ) (hk : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) (Na Nb : ℕ)
    (ha1 : ∀ A₁ : (iwahoriPairLevel p a S v).Act (TIw p a S v), IsIwahoriOperatorAction p A₁ → ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ a S v),
      ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ Na).map (twistedIwahoriSiegelSatake p a S v 0)) (HIw p A₁ (cong a S m ⊓ AutomorphicCohomology.standardParabolic F a ∅) k q))
    (hb1 : ∀ A₂ : (iwahoriPairLevel p (n - a) S v).Act (TIw p (n - a) S v), IsIwahoriOperatorAction p A₂ → ∃ (J : Type) (_ : Fintype J)
      (x : J → IwahoriRefinedGaloisPoint p ι E₀ (n - a) S v), ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ Nb).map (twistedIwahoriSiegelSatake p (n - a) S v 0))
        (HIw p A₂ (cong (n - a) S m ⊓ AutomorphicCohomology.standardParabolic F (n - a) σ) k q))
    (A : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (hA : IsIwahoriOperatorAction p A) :
    ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v), ∀ q ≤ B,
      Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ ((Na + Nb) * ((2 * B + 2) * (B + 1) * 4 ^ n))).map (twistedIwahoriSiegelSatake p n S v 0))
        (HIw p A (cong n S m ⊓ AutomorphicCohomology.standardParabolic F n (insert a (σ.image (a + ·)))) k q) := by
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  rw [Nat.add_sub_cancel_left] at hb1
  exact IwahoriSingleFace.face_at hPK hFP hTw hAct p ι E₀ S v hS hp hv hcv a b ha (by omega) σ m k B ℓ hℓ hsp hk Na Nb ha1 hb1 A hA
theorem properFacesFromSmallerRanks_holds : IwahoriFaceStatements.ProperFacesFromSmallerRanks := by
  intro hPK hFP hTw hAct n hn hT d B
  obtain ⟨Nf, hNf⟩ : ∃ Nf : ℕ → ℕ, ∀ c (hc : 0 < c ∧ c < n), Nf c = Classical.choose (hT c hc.1 hc.2 d B) :=
    ⟨fun c => if h : 0 < c ∧ c < n then Classical.choose (hT c h.1 h.2 d B) else 0, fun c hc => dif_pos hc⟩
  refine ⟨(∑ c ∈ Finset.range n, Nf c + ∑ c ∈ Finset.range n, Nf c) * ((2 * B + 2) * (B + 1) * 4 ^ n), ?_⟩
  intro F _ _ p _ ι E₀ S v hd hbase hBs hS hp hv hcv hvp hsE m₀ hsym
  obtain ⟨badf, hbadf⟩ : ∃ badf : ℕ → Finset ℕ, ∀ c (hc : 0 < c ∧ c < n), badf c = Classical.choose
      (Classical.choose_spec (hT c hc.1 hc.2 d B) F p ι E₀ S v hd hbase (unitaryCondition_mono_rank F hc.2.le hBs) hS hp hv hcv hvp hsE m₀ hsym) :=
    ⟨fun c => if h : 0 < c ∧ c < n then Classical.choose (Classical.choose_spec (hT c h.1 h.2 d B) F p ι E₀ S v hd hbase
      (unitaryCondition_mono_rank F h.2.le hBs) hS hp hv hcv hvp hsE m₀ hsym) else ∅, fun c hc => dif_pos hc⟩
  refine ⟨(Finset.range n).biUnion badf, fun ℓ hℓ hnb hsp k m hm hk σ hσ A hA => ?_⟩
  have key : ∀ c (hc : 0 < c ∧ c < n) (σ' : Finset ℕ) (A₁ : (iwahoriPairLevel p c S v).Act (TIw p c S v)), IsIwahoriOperatorAction p A₁ →
      ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ c S v), ∀ q ≤ B,
        Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ Nf c).map (twistedIwahoriSiegelSatake p c S v 0)) (HIw p A₁ (cong c S m ⊓ AutomorphicCohomology.standardParabolic F c σ') k q) := by
    intro c hc σ' A₁ hA₁
    have hbad : ℓ ∉ badf c := fun h => hnb (Finset.mem_biUnion.2 ⟨c, Finset.mem_range.2 hc.2, h⟩)
    rw [hbadf c hc] at hbad
    rw [hNf c hc]
    exact Classical.choose_spec (Classical.choose_spec (hT c hc.1 hc.2 d B) F p ι E₀ S v hd hbase
      (unitaryCondition_mono_rank F hc.2.le hBs) hS hp hv hcv hvp hsE m₀ hsym) ℓ hℓ hbad hsp k m hm hk σ' A₁ hA₁
  rw [IwahoriFaceReduction.standardParabolic_eq_filter F n σ]
  have hne : (σ.filter fun j => 0 < j ∧ j < n).Nonempty := by
    obtain ⟨j, hj, h⟩ := hσ; exact ⟨j, Finset.mem_filter.2 ⟨hj, h⟩⟩
  have ha := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  rw [← decomp _ hne]
  obtain ⟨J, hJ, x, hx⟩ := face_gen hPK hFP hTw hAct p ι E₀ S v hS hp hv hcv n _ ha.1 ha.2 _ m k B ℓ hℓ hsp hk _ _
    (key _ ha ∅) (key _ ⟨by omega, by omega⟩ _) A hA
  refine ⟨J, hJ, x, fun q hq => IwahoriFaceReduction.kills_mono (hx q hq) (IwahoriFaceReduction.powmap_le _ _ (Nat.mul_le_mul_right _ ?_))⟩
  have h1 := Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ha.2)
  have h2 := Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show n - (σ.filter fun j => 0 < j ∧ j < n).min' hne < n by omega))
  omega
end IwahoriFaceDecomposition
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriIdealMonotonicity
theorem principalCongruence_antitone₄ {E : Type} [Field E] [NumberField E] (w : Pl E) (N : ℕ) {u v : ℕ} (h : u ≤ v) :
    UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N v ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N u := by
  apply Subgroup.closure_mono
  rintro g ⟨hg, hb⟩
  exact ⟨hg, fun i j => (hb i j).trans (pow_le_pow_of_le_one (by have := SymplecticTransfer.residueCard_pos₃ w; positivity)
    (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) h)⟩
theorem cong_anti {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) {m m' : Pl F → ℕ}
    (h : ∀ w, m w ≤ m' w) : cong n S m' ≤ cong n S m :=
  iInf₂_mono fun w _ => Subgroup.comap_mono (principalCongruence_antitone₄ w n (h w))
theorem kills_iso {T : Type} [CommRing T] {M N : ModuleCat.{0} T} (e : M ≅ N) (I : Ideal T) (h : Kills I M) :
    Kills I N := by
  intro t ht x
  obtain ⟨y, rfl⟩ : ∃ y, e.hom.hom y = x := ⟨e.inv.hom x, by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]⟩
  rw [← map_smul, h t ht, map_zero]
theorem kills_sub {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} {v : Pl F}
    (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (Γ C : Subgroup (ArithmeticGroupCohomology.GLq F n)) (h : Γ ≤ C) (k b : ℕ) (I : Ideal (TIw p n S v))
    (hk : Kills I (HIw p a Γ k b)) : Kills I (groupCohomology (Rep.res (Γ.subgroupOf C).subtype
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) C (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp C.subtype))) b) :=
  kills_iso (groupCohomology.mapIso (Subgroup.subgroupOfEquivOfLe h) (LinearEquiv.refl _ _) (fun g => rfl) b).symm I hk
theorem kills_mul {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (P : Submodule T M) (J K : Ideal T)
    (hJ : ∀ t ∈ J, ∀ y ∈ P, t • y = 0) (hK : Kills K (M ⧸ P)) : Kills (J * K) M := by
  intro t ht x
  refine Submodule.mul_induction_on ht ?_ ?_
  · intro s hs u hu
    have : u • x ∈ P := (Submodule.Quotient.mk_eq_zero P).1 (by rw [Submodule.Quotient.mk_smul]; exact hK u hu _)
    rw [mul_smul, hJ s hs _ this]
  · intro u v hu hv; rw [add_smul, hu, hv, add_zero]
theorem iwahoriVanishingIdeal_le_comp (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) {F : Fld} [NumberField F] [IsCMField F] {E₀ : Fld} {N : ℕ}
    {S : Finset (Pl F)} {v : Pl F} {J J' : Type} (x : J → IwahoriRefinedGaloisPoint p ι E₀ N S v) (g : J' → J) : iwahoriFamilyVanishingIdeal p ι x ≤ iwahoriFamilyVanishingIdeal p ι (x ∘ g) :=
  le_iInf fun j => iInf_le _ (g j)
theorem gII_mono (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] {N : ℕ} {S : Finset (Pl F)} {v : Pl F} (ℓ : ℕ)
    {I I' : Ideal (IwahoriUnitaryHeckeRing p N S v)} (h : I ≤ I') : gII p ℓ I ≤ gII p ℓ I' := Ideal.mul_mono_right h
end IwahoriIdealMonotonicity
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriInteriorCohomology
theorem int_gam (hFl : FlagStdI) (hBd : IntegralDuality.BdK) {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ)
    (S : Finset (Pl F)) (v : Pl F) (m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (k : ℕ)
    (hsph : IsIwahoriOperatorAction p a) (hc : cong n S m' ≤ Γ) (hΓ0 : Γ ≤ cong n S (fun _ => 0)) (I₀ : Ideal (TIw p n S v)) (Ni Nf B : ℕ)
    (hint : ∀ q ≤ B, ∀ t ∈ I₀ ^ Ni, ∀ y ∈ IwahoriFaceStatements.iwahoriInteriorClasses a Γ k q, t • y = 0)
    (hface : ∀ σ : Finset ℕ, σ.Nonempty → (∀ j ∈ σ, 0 < j ∧ j < n) → ∀ q ≤ B,
      Kills (I₀ ^ Nf) (HIw p a (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ) k q)) :
    ∀ q ≤ B, Kills (I₀ ^ (Ni + Nf * (B + 1) * 2 ^ n)) (HIw p a Γ k q) := by
  intro q hq
  have hflag : ∀ Fl : Finset (Submodule F (Fin n → F)), Fl.Nonempty →
      (∀ W ∈ Fl, (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).mem W ∧ W ≠ ⊥) →
      (∀ W ∈ Fl, ∀ W' ∈ Fl, W ≤ W' ∨ W' ≤ W) → ∀ j ≤ q, Kills ((I₀ ^ Nf) ^ (B + 1))
        (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
          (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) j) := by
    intro Fl hne hW hch j hj
    obtain ⟨σ, hσne, hσ, hk⟩ := hFl F p n S v m' Γ a k j Fl hsph hc hΓ0 hne (fun W h => hW W h) hch
    exact IwahoriFaceReduction.kills_mono (hk (I₀ ^ Nf) fun j' hj' => hface σ hσne hσ j' (by omega))
      (Ideal.pow_le_pow_right (by omega))
  have hr : ∀ W, (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).mem W → Module.finrank F W ≤ n :=
    fun W _ => (Submodule.finrank_le W).trans (by simp)
  obtain ⟨-, hq2⟩ := hBd _ _ _ _ ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) (IntegralDuality.InvariantSubspaceFamily.prop _)
    (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) _ n q hr hflag
  have hm := IwahoriIdealMonotonicity.kills_mul _ (I₀ ^ Ni) _ (fun t ht y hy => hint q hq t ht y hy) hq2
  refine IwahoriFaceReduction.kills_mono hm (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc]
theorem wholeFromInteriorAndFaces_holds : IwahoriFaceStatements.WholeFromInteriorAndFaces := by
  intro hInt hFl hBd hNil n hn hFace d B
  obtain ⟨Ni, hI⟩ := hInt n hn d B
  obtain ⟨Nf, hF⟩ := hFace d B
  refine ⟨(Ni + Nf * (B + 1) * 2 ^ n) * (B + 1), ?_⟩
  intro F _ _ p _ ι E₀ S v hd hbase hBs hS hp hv hcv hvp hsE m₀ hsym
  obtain ⟨b1, hb1⟩ := hI F p ι E₀ S v hd hbase hBs hS hp hv hcv hvp hsE m₀ hsym
  obtain ⟨b2, hb2⟩ := hF F p ι E₀ S v hd hbase hBs hS hp hv hcv hvp hsE m₀ hsym
  refine ⟨b1 ∪ b2, fun ℓ hℓ hnb hsp k m hm hk σ hσ a ha => ?_⟩
  subst hσ
  obtain ⟨Γ, m', hΓ, hnorm, hc, hmm, hm', hx⟩ := hb1 ℓ hℓ (fun h => hnb (Finset.mem_union_left _ h)) hsp k m hm hk
  obtain ⟨J₀, hJ₀, x₀, hx₀⟩ := hx a ha
  have hk' : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w := fun w hw => (hk w hw).trans (hmm w)
  have hfam : ∀ σ : ↥((Finset.range n).powerset.filter (IwahoriFaceStatements.MeetsOpenInterval n)), ∃ (J : Type) (_ : Fintype J)
      (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v), ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ Nf).map (twistedIwahoriSiegelSatake p n S v 0))
        (HIw p a (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ.1) k q) := fun σ =>
    hb2 ℓ hℓ (fun h => hnb (Finset.mem_union_right _ h)) hsp k m' hm' hk' σ.1 (Finset.mem_filter.1 σ.2).2 a ha
  choose Jf hJf xf hxf using hfam
  haveI : ∀ σ, Fintype (Jf σ) := hJf
  let X : J₀ ⊕ (Σ σ, Jf σ) → IwahoriRefinedGaloisPoint p ι E₀ n S v := Sum.elim x₀ fun s => xf s.1 s.2
  refine ⟨J₀ ⊕ (Σ σ, Jf σ), inferInstance, X, fun q hq => ?_⟩
  have hint : ∀ q ≤ B, ∀ t ∈ ((gII p ℓ (iwahoriFamilyVanishingIdeal p ι X)).map (twistedIwahoriSiegelSatake p n S v 0)) ^ Ni, ∀ y ∈ IwahoriFaceStatements.iwahoriInteriorClasses a Γ k q, t • y = 0 := by
    intro q hq t ht y hy
    refine hx₀ q hq t ?_ y hy
    rw [← Ideal.map_pow] at ht
    exact Ideal.map_mono (Ideal.pow_right_mono (IwahoriIdealMonotonicity.gII_mono p ℓ (IwahoriIdealMonotonicity.iwahoriVanishingIdeal_le_comp p ι X Sum.inl)) _) ht
  have hface : ∀ σ : Finset ℕ, σ.Nonempty → (∀ j ∈ σ, 0 < j ∧ j < n) → ∀ q ≤ B,
      Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι X)).map (twistedIwahoriSiegelSatake p n S v 0)) ^ Nf) (HIw p a (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ) k q) := by
    intro σ hne hσ q hq
    have hmem : σ ∈ (Finset.range n).powerset.filter (IwahoriFaceStatements.MeetsOpenInterval n) := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 fun j hj => Finset.mem_range.2 (hσ j hj).2, let ⟨j, hj⟩ := hne; ⟨j, hj, hσ j hj⟩⟩
    refine IwahoriFaceReduction.kills_mono (hxf ⟨σ, hmem⟩ q hq) ?_
    rw [← Ideal.map_pow]
    exact Ideal.map_mono (Ideal.pow_right_mono (IwahoriIdealMonotonicity.gII_mono p ℓ
      (IwahoriIdealMonotonicity.iwahoriVanishingIdeal_le_comp p ι X (fun j => Sum.inr ⟨⟨σ, hmem⟩, j⟩))) _)
  have hΓ0 : Γ ≤ cong n S (fun _ => 0) := hΓ.trans (IwahoriIdealMonotonicity.cong_anti n S fun w => Nat.zero_le _)
  have hG := int_gam hFl hBd p n S v m' Γ a k ha hc hΓ0 _ Ni Nf B hint hface
  haveI := hnorm
  have hN := hNil _ _ (Γ.subgroupOf (cong n S m)) _ _ q
    (fun b hb => IwahoriIdealMonotonicity.kills_sub p a Γ (cong n S m) hΓ k b _ (hG b (hb.trans hq)))
  rw [IwahoriSatakeTwist.standardParabolic_empty, inf_top_eq]
  refine IwahoriFaceReduction.kills_mono hN ?_
  rw [Ideal.map_pow, ← pow_mul]
  exact Ideal.pow_le_pow_right (Nat.mul_le_mul_left _ (by omega))
end IwahoriInteriorCohomology
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
theorem iwahoriGaloisFamilyInduction_holds : IwahoriGaloisFamilyInduction := by
  have hF := IwahoriFaceDecomposition.properFacesFromSmallerRanks_holds
  have hI := IwahoriInteriorCohomology.wholeFromInteriorAndFaces_holds
  intro hInt hFl hPK hBd hNil hFP hTw hAct n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h₁ := hF hPK hFP hTw hAct n hn fun a ha hlt => ih a hlt ha
    exact IwahoriFaceReduction.iwahoriTorsionGaloisFamily_of_faces n h₁ (hI hInt hFl hBd hNil n hn h₁)
end WeightedShifting
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriTranslationEquiv
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (AdelicSymplecticBasics.Pl F)}
  {v : AdelicSymplecticBasics.Pl F}

def iwahoriLeftTranslation (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (k : ℕ) (x : GLa F n) :
    ArithmeticGroupCohomology.Fn a (Ok p k) →ₗ[TIw p n S v] ArithmeticGroupCohomology.Fn a (Ok p k) :=
  ArithmeticGroupCohomology.Fn.rho a (Ok p k) (MonoidHom.id (GLa F n)) x

theorem iwahoriLeftTranslation_val (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (k : ℕ) (x y : GLa F n) (f : ArithmeticGroupCohomology.Fn a (Ok p k)) :
    (iwahoriLeftTranslation a k x f).val y = f.val (x⁻¹ * y) := rfl

def ltE (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (k : ℕ) (G : GLa F n) :
    ArithmeticGroupCohomology.Fn a (Ok p k) ≃ₗ[TIw p n S v] ArithmeticGroupCohomology.Fn a (Ok p k) :=
  LinearEquiv.ofLinear (iwahoriLeftTranslation a k G⁻¹) (iwahoriLeftTranslation a k G)
    (LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun y => by simp only [LinearMap.comp_apply, iwahoriLeftTranslation_val, LinearMap.id_apply]; simp [mul_assoc])
    (LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun y => by simp only [LinearMap.comp_apply, iwahoriLeftTranslation_val, LinearMap.id_apply]; simp [mul_assoc])

theorem main (h0 : FlagSt0) (hN : HochschildSerreIdealPower) : FlagStdI := by
  intro F _ _ p _ n S v m' Γ a k q Fl hsph hle hle0 hne hprop hch
  classical
  obtain ⟨g, hg, hgW⟩ := FlagAnnihilatorTransport.flag_g h0 F n S Fl hch
  refine ⟨Fl.image (fun W : Submodule F (Fin n → F) => Module.finrank F W), hne.image _, fun j hj => ?_, fun I hI => ?_⟩
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hj
    refine ⟨Nat.pos_of_ne_zero fun h => (hprop W hW).2 (Submodule.finrank_eq_zero.1 h), ?_⟩
    have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 (hprop W hW).1)
    rwa [finrank_top, Module.finrank_fin_fun] at this
  set σ := Fl.image (fun W : Submodule F (Fin n → F) => Module.finrank F W) with hσ
  set Γ' := IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl with hΓ'
  set N : Subgroup Γ' := (cong n S m').comap (Γ.subtype.comp Γ'.subtype) with hNdef
  set P := cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ with hP
  haveI hNn : N.Normal := ⟨fun x hx γ => SubspaceStabiliserConj.cong_conj (hle0 γ.1.2) hx⟩
  have hstab : ∀ x : GL (Fin n) F, (∀ W ∈ Fl, ∀ v, x.val *ᵥ v ∈ W ↔ v ∈ W) ↔ g⁻¹ * x * g ∈ AutomorphicCohomology.standardParabolic F n σ := by
    intro x
    simp only [hσ, AutomorphicCohomology.standardParabolic, Subgroup.mem_iInf, Finset.mem_image, forall_exists_index, and_imp]
    constructor
    · rintro h j W hW rfl
      refine (SubspaceStabiliserConj.mem_parabolic_iff_mulVec_mem_stdSub _ _).2 ((SubspaceStabiliserConj.stab_conj _ g x).1 ?_)
      rw [← hgW W hW]; exact h W hW
    · intro h W hW v
      have := (SubspaceStabiliserConj.stab_conj _ g x).2 ((SubspaceStabiliserConj.mem_parabolic_iff_mulVec_mem_stdSub _ _).1 (h _ W hW rfl))
      rw [← hgW W hW] at this; exact this v
  have h1 : ∀ x : N, g⁻¹ * x.1.1.1 * g ∈ P := fun x => by
    refine ⟨?_, (hstab _).1 fun W hW v => x.1.2 W hW v⟩
    have := SubspaceStabiliserConj.cong_conj (inv_mem hg) x.2
    rwa [inv_inv] at this
  have h2a : ∀ y : P, g * y.1 * g⁻¹ ∈ Γ := fun y => hle (SubspaceStabiliserConj.cong_conj hg y.2.1)
  have h2b : ∀ y : P, (⟨_, h2a y⟩ : Γ) ∈ Γ' := fun y W hW v => by
    have := (hstab (g * y.1 * g⁻¹)).2 (by rw [show g⁻¹ * (g * y.1 * g⁻¹) * g = y.1 by group]; exact y.2.2)
    exact this W hW v
  have h2c : ∀ y : P, (⟨⟨_, h2a y⟩, h2b y⟩ : Γ') ∈ N := fun y => SubspaceStabiliserConj.cong_conj hg y.2.1
  refine hN (TIw p n S v) Γ' N _ I q (fun b hb => ?_)
  refine FlagAnnihilatorTransport.kills_of_equiv (groupCohomology.mapIso
    (A := AutomorphicCohomology.coefficientModule a (1 : Representation (AutomorphyLiftingStatement.Ol p) P (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp P.subtype))
    (FlagAnnihilatorTransport.nestedSubgroupConjEquiv N P g h1 h2a h2b h2c) (ltE a k (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g)) ?_ b).toLinearEquiv (hI b hb)
  intro γ
  refine LinearMap.ext fun (f : ArithmeticGroupCohomology.Fn a (Ok p k)) => ArithmeticGroupCohomology.Fn.ext (T := TIw p n S v) (a := a) (N := Ok p k) fun y => ?_
  show (1 : Representation (AutomorphyLiftingStatement.Ol p) Γ (Ok p k)) γ.1.1 (f.val ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ.1.1.1)⁻¹ * (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g * y))) =
    (1 : Representation (AutomorphyLiftingStatement.Ol p) P (Ok p k)) (FlagAnnihilatorTransport.nestedSubgroupConjEquiv N P g h1 h2a h2b h2c γ)
      (f.val (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g * ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n (g⁻¹ * γ.1.1.1 * g))⁻¹ * y)))
  simp only [MonoidHom.one_apply, Module.End.one_apply, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel_left]

end IwahoriTranslationEquiv

theorem flagStdI_holds : FlagStdI := IwahoriTranslationEquiv.main flagSt0_holds nilI_holds

end WeightedShifting
end
end
