import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs Kills powerTorsionSubmodule unitaryIsotropicSubspaces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
section defs
variable {E : Fld} [NumberField E] [IsCMField E]
abbrev LocalLevelFamily (E : Fld) [NumberField E] : Type := ∀ w : Pl E, Subgroup (GLv (Fin (2 * Rank.r)) w)
def unitaryCongruenceSubgroup₂ (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) : Subgroup (UUq E) := ⨅ w ∈ S₀, (J w).comap ((unitaryLocalComponent w).comp (rationalToAdelicUnitary₂ E))
def unitaryLevelAwayFrom (Λ : Type) [CommRing Λ] (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) : Level Λ (UUa E) :=
  Level.triv Λ (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w)
abbrev ιU (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) : unitaryCongruenceSubgroup₂ S₀ J →* UUa E := (rationalToAdelicUnitary₂ E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype
variable {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] {L : Level Λ (UUa E)} (a : L.Act T)
def LocOp (w : Pl E) (z : MonoidAlgebra Λ (GLv (Fin (2 * Rank.r)) w)) (t : T) : Prop := cP w ≠ w ∧ ∃ j, IsLocalUnitaryEmbedding w j ∧
  a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal
def IsGen (ℓ : ℕ) (g : T) : Prop := ∃ t : Pl E → ℕ → T, g = ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w) ∧
  ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → t w 0 = 1 ∧ ∀ i, 1 ≤ i → i ≤ 2 * Rank.r →
    LocOp a w (ArithmeticGroupCohomology.dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (t w i)
def IsSupportedAwayFrom (S₀ : Finset (Pl E)) : Prop := ∀ t, ∃ x : MonoidAlgebra Λ (UUa E), a.op t - x ∈ L.ideal ∧
  ∀ g ∈ x.coeff.support, ∀ w ∈ S₀, unitaryLocalComponent w g = 1
structure LevelShape (p : ℕ) (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) : Prop where
  lev : IsLev J
  off : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
  split : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S
  sub : S₀ ⊆ S
  cj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀
  ov : UnitaryTraceFormula.ovP E p ⊆ S₀
  neat : IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J)
def IsPadicallyContinuous (p : ℕ) {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} {N : Type} [AddCommGroup N] [Module Λ N] (ρ : Representation Λ (unitaryCongruenceSubgroup₂ S₀ J) N) : Prop :=
  ∀ s : ℕ, ∃ m : ℕ, ∀ γ : unitaryCongruenceSubgroup₂ S₀ J, (∀ w ∈ UnitaryTraceFormula.ovP E p, unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → ∀ v, ∃ v', ρ γ v - v = p ^ s • v'
end defs
def ForAllAdmissibleData (P : ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ), Prop) :
    Prop := ∀ d : ℕ, ∃ N₁ : ℕ, ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (J₀ : LocalLevelFamily E),
  Fintype.card (AutomorphicRepresentationsGL.CP E) = d → MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo E → UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ →
    ∀ (S₀ : Finset (Pl E)) (J : LocalLevelFamily E), LevelShape p S₀ S J → (∀ w ∉ UnitaryTraceFormula.ovP E p, J w = J₀ w) → P N₁ E p S₀ S J ℓ
abbrev middleDegree (E : Fld) [NumberField E] : ℕ := Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)
def TorsionCoefficientVanishingStatement : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (Λ T N : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [AddCommGroup N] [Module Λ N]
  (a : (unitaryLevelAwayFrom Λ S₀ J).Act T) (ρ : Representation Λ (unitaryCongruenceSubgroup₂ S₀ J) N) (g : T) (s : ℕ), IsGen a ℓ g → IsPadicallyContinuous p ρ → (∀ v : N, p ^ s • v = 0) →
  (∀ b < middleDegree E, ∀ x : coefficientCohomology a ρ (ιU S₀ J) b, g ^ N₁ • x = 0) ∧
  ∀ b, middleDegree E < b → ∀ x : Hcs (unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily (coefficientModule a ρ (ιU S₀ J)) b, g ^ N₁ • x = 0
def LatticeCoefficientVanishingStatement : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (T N : Type) [CommRing T] [Algebra (Ol p) T] [AddCommGroup N] [Module (Ol p) N]
  (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (g : T), IsGen a ℓ g → IsPadicallyContinuous p ρ →
  Module.Free (Ol p) N → Module.Finite (Ol p) N →
  (∀ b < middleDegree E, ∀ x : coefficientCohomology a ρ (ιU S₀ J) b, g ^ N₁ • x = 0) ∧
  (∀ x ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E)), g ^ N₁ • x = 0) ∧
  ∀ b, middleDegree E < b → ∀ x : Hcs (unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily (coefficientModule a ρ (ιU S₀ J)) b, g ^ N₁ • x = 0
section dec
variable {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
def toC : Ol p →+* ℂ := ι.toRingHom.comp (algebraMap (Ol p) (Ql p))
structure SupercuspidalTypeDecomposition {S₀ : Finset (Pl E)} (S : Finset (Pl E)) {J : LocalLevelFamily E} {N : Type} [AddCommGroup N] [Module (Ol p) N]
    (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (I : Type) [Fintype I] (l : I → UnitaryWeight E) (L : I → Level ℂ (UUa E))
    (u : ∀ i, N →ₛₗ[toC ι] ((∀ c, Fin ((l i).d c)) → ℂ)) : Prop where
  K : ∀ i, (L i).K = unitaryProductLevel₂ J
  lev : ∀ i, UnitaryProductLevel (L i) S ∧ ∃ w ∈ S, TypeAt (L i) w
  off : ∀ i (k : (L i).K), (∀ w ∈ S₀, unitaryLocalComponent w k.1 = 1) → (L i).χ k = 1
  eqv : ∀ i (γ : unitaryCongruenceSubgroup₂ S₀ J) (k : (L i).K), (∀ w ∈ S₀, unitaryLocalComponent w k.1 = unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ)) → ∀ v,
    u i (ρ γ v) = (((L i).χ k)⁻¹ : ℂˣ) • ((l i).ρ γ.1 *ᵥ u i v)
  bc : ∀ (m : ℕ) (b : Module.Basis (Fin m) (Ol p) N), LinearIndependent ℂ (fun j i => u i (b j)) ∧
    Submodule.span ℂ (Set.range fun j i => u i (b j)) = ⊤
def zC {G : Type} (z : MonoidAlgebra (Ol p) G) : MonoidAlgebra ℂ G := ∑ g ∈ z.coeff.support, MonoidAlgebra.single g (toC ι (z.coeff g))
end dec
def LiftG : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (ι : Ql p ≃+* ℂ) (T N : Type) [CommRing T] [Algebra (Ol p) T] [AddCommGroup N]
  [Module (Ol p) N] (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (g : T) (I : Type) [Fintype I]
  (l : I → UnitaryWeight E) L u, IsGen a ℓ g → IsSupportedAwayFrom a S₀ → IsPadicallyContinuous p ρ → Module.Free (Ol p) N → Module.Finite (Ol p) N → SupercuspidalTypeDecomposition ι S ρ I l L u →
  ∃ (m : ℕ) (i : Fin m → I) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh (l (i j)).a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc w) y) ∧
    ∀ (X : Type) (s : X → T) (pl : X → Pl E) (z : ∀ x, MonoidAlgebra (Ol p) (GLv (Fin (2 * Rank.r)) (pl x))) (c : Fin m → X → ℂ)
      (Q : MvPolynomial X (Ol p)), (∀ x, pl x ∉ S₀ ∧ LocOp a (pl x) (z x) (s x)) →
      (∀ j x e y, IsLocalUnitaryEmbedding (pl x) e → IsoAt (L (i j)) e ((Pi j).loc (pl x)) y →
        ((Pi j).loc (pl x)).π.asAlgebraHom (zC ι (z x)) y = c j x • y) →
      (∀ j, MvPolynomial.eval₂ (toC ι) (c j) Q = 0) →
      ∀ y : coefficientCohomology a ρ (ιU S₀ J) (middleDegree E), (g * MvPolynomial.aeval s Q) • y ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E))
def CharacteristicZeroLift : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => S₀ = S → ∀ (ι : Ql p ≃+* ℂ) (E₀ : Fld) (k r₀ : ℕ) (w₀ : Pl E)
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) X (lam' : unitaryCongruenceSubgroup₂ S₀ J →* Multiplicative (ZMod (p ^ k)))
  (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S)),
  w₀ ∈ UnitaryTraceFormula.ovP E p → IsCuspidalType p k r₀ (J w₀) lam X → (∀ x ∈ J w₀, ∀ j, IsLocalUnitaryEmbedding w₀ j → unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)) →
  (∀ γ h, lam' γ = lam ⟨unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ E γ.1), h⟩) → WeightedShifting.IsARep p k lam' ρ →
  (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r)))
    (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)) (MvPolynomial.X x)) →
  ∃ (m : ℕ) (x : Fin m → WeightedShifting.GPt p ι E₀ (2 * Rank.r) S),
    (∀ Q ∈ WeightedShifting.galoisPointVanishingIdeal p ι x, ∀ y : coefficientCohomology a ρ (ιU S₀ J) (middleDegree E),
      (WeightedShifting.gen p (2 * Rank.r) S ℓ * Q) • y ∈ powerTorsionSubmodule (algebraMap (Ol p) (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S) p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E))) ∧
    (∀ y ∈ powerTorsionSubmodule (algebraMap (Ol p) (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S) p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E)), WeightedShifting.gen p (2 * Rank.r) S ℓ ^ N₁ • y = 0) ∧
    ∀ b, middleDegree E < b → ∀ y : Hcs (unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily (coefficientModule a ρ (ιU S₀ J)) b, WeightedShifting.gen p (2 * Rank.r) S ℓ ^ N₁ • y = 0
def VanTOf : Prop := UnitaryVanishing.Van → IntegralDuality.TorsionCoefficientVanishing₂ → IntegralDuality.CompactSupportVanishingAboveMiddle → IntegralDuality.ShP → IntegralDuality.UnitarySPartExists → IntegralDuality.UnitaryGeometricData → IntegralDuality.GeometricDatumSLevel → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → TorsionCoefficientVanishingStatement
def VanOOf : Prop := TorsionCoefficientVanishingStatement → IntegralDuality.TorsionFreeCoefficientVanishing → IntegralDuality.CohomologySeparatedness → IntegralDuality.ValuationNoetherianCoherent → IntegralDuality.ValuationAdicallyClosedSubmodules → IntegralDuality.UnitarySPartExists → IntegralDuality.UnitaryGeometricData → IntegralDuality.GeometricDatumSLevel → LatticeCoefficientVanishingStatement
def LiftGOf : Prop := LatticeCoefficientVanishingStatement → UnitaryCohomologyFiniteSpanning → IntegralDuality.BaseCh → IntegralDuality.ShP → IntegralDuality.UnitarySPartExists → IntegralDuality.UnitaryGeometricData → IntegralDuality.GeometricDatumSLevel → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → CohIso → LiftG
def LiftCOf : Prop := LatticeCoefficientVanishingStatement → LiftG → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → CharacteristicZeroLift
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace SupportedOverPrime
def IsSupportedOver {E : Fld} [NumberField E] [IsCMField E] (ℓ : ℕ) (x : UUa E) : Prop :=
  ∀ w : Pl E, (ℓ : 𝓞 E) ∉ w.asIdeal → unitaryLocalComponent w x = 1
def IsSupportedOverMulLevel {E : Fld} [NumberField E] [IsCMField E] (ℓ : ℕ) (K : Subgroup (UUa E)) (x : UUa E) : Prop :=
  ∃ u k, IsSupportedOver ℓ u ∧ k ∈ K ∧ x = u * k
end SupportedOverPrime
def SphAct : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ), ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ →
  (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → UnitaryLift.cP w ≠ w) → ∀ (Λ : Type) [CommRing Λ] (J : LocalLevelFamily E) (L : Level Λ (UUa E)),
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) → L.K = unitaryProductLevel₂ J →
    (∀ k : L.K, SupportedOverPrime.IsSupportedOver ℓ k.1 → L.χ k = 1) →
    ∃ (a : L.Act (MvPolynomial (Pl E × ℕ) Λ)) (g : MvPolynomial (Pl E × ℕ) Λ), IsGen a ℓ g ∧
      ∀ t, ∃ x : MonoidAlgebra Λ (UUa E), a.op t - x ∈ L.ideal ∧ ∀ h ∈ x.coeff.support, SupportedOverPrime.IsSupportedOver ℓ h
def GenInt : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ), ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ →
  ∃ c : ℕ → UUa E → ℤ, (∀ n x, c n x⁻¹ = c n x) ∧
    ∀ (Λ T : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] (J : LocalLevelFamily E) (a : (Level.triv Λ (unitaryProductLevel₂ J)).Act T) (g : T),
      (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) → IsGen a ℓ g → ∀ (n : ℕ) (x : UUa E),
      ArithmeticGroupCohomology.cosetCoef (unitaryProductLevel₂ J) (a.op (g ^ n)) x = ((if SupportedOverPrime.IsSupportedOverMulLevel ℓ (unitaryProductLevel₂ J) x then c n x else 0 : ℤ) : Λ)
def GenSame : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ), ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ →
  ∀ (Λ Λ' T T' : Type) [CommRing Λ] [CommRing Λ'] [CommRing T] [CommRing T'] [Algebra Λ T] [Algebra Λ' T'] (J : LocalLevelFamily E)
    (a : (Level.triv Λ (unitaryProductLevel₂ J)).Act T) (a' : (Level.triv Λ' (unitaryProductLevel₂ J)).Act T') (g : T) (g' : T'),
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) → IsGen a ℓ g → IsGen a' ℓ g' →
    ∀ (n : ℕ) (tr : Bool), IntegralDuality.SameOp a a' {g ^ n} (Ideal.span {g' ^ n}) tr
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DeepLevelVanishingStatements

def DeepLevelConstantVanishing [Rank] : Prop := ∀ d : ℕ, ∃ N : ℕ, ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime]
  (S : Finset (Pl E)) (J₀ : LocalLevelFamily E), Fintype.card (AutomorphicRepresentationsGL.CP E) = d → MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo E → UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → (∀ w ∈ S, (ℓ : 𝓞 E) ∉ w.asIdeal) ∧ (MiddleDegreeVanishing.SplitsCompletelyIn E ℓ →
    ∀ (S₀ : Finset (Pl E)) (J : LocalLevelFamily E), LevelShape p S₀ S J → (∀ w ∉ UnitaryTraceFormula.ovP E p, J w = J₀ w) → ∀ k m : ℕ,
    ∃ Γ'' : Subgroup (unitaryCongruenceSubgroup₂ S₀ J), Γ''.Normal ∧ Γ''.FiniteIndex ∧
      (∀ γ ∈ Γ'', ∀ w ∈ UnitaryTraceFormula.ovP E p, unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) ∧
      ∃ (T' : Type) (_ : CommRing T') (_ : Algebra (ZMod (p ^ k)) T') (a' : (unitaryLevelAwayFrom (ZMod (p ^ k)) S₀ J).Act T') (g' : T'),
        IsGen a' ℓ g' ∧ ∀ b < middleDegree E, IntegralDuality.Kills (Ideal.span {g' ^ N}) (ArithmeticGroupCohomology.coh a' (ZMod (p ^ k)) ((ιU S₀ J).comp Γ''.subtype) b))
def DeepLevelVanishingOfTrivial [Rank] : Prop := UnitaryVanishing.Van → IntegralDuality.ShP → IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → SphAct → GenInt → DeepLevelConstantVanishing
end DeepLevelVanishingStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DeepLevelLocalStatements

def PrincipalCongruenceBasis : Prop := ∀ (E : Fld) [NumberField E] (N : ℕ) (w : Pl E),
  (∀ H : Subgroup (GL (Fin N) (Fv E w)), IsOpen (H : Set (GL (Fin N) (Fv E w))) → ∃ m, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ H) ∧
  ∀ p : ℕ, p.Prime → (p : 𝓞 E) ∈ w.asIdeal → ∀ m, 1 ≤ m → ∃ e : ℕ, (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1) = p ^ e

def RepsProd [Rank] : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ), ℓ.Prime →
  (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → cP w ≠ w) → ∃ (ι : Type) (_ : Fintype ι) (w : ι → Pl E), MiddleDegreeVanishing.Reps ℓ w ∧
    ∀ (T : Type) [CommRing T] (f : Pl E → T), ∃ c : T, ∏ᶠ u ∈ {u : Pl E | (ℓ : 𝓞 E) ∈ u.asIdeal}, f u = (∏ v, f (w v)) * c

def DoubleCosetPushforward [Rank] : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (w : Pl E) (i : ℕ) (Λ : Type) [CommRing Λ]
  (j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E), IwahoriModel.VH.IsLocalUnitaryEmbedding w j →
  IwahoriModel.IsUniformiserDiagonal w i (UnitaryTraceFormula.tk w (2 * Rank.r) i) ∧
  MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) =
    ArithmeticGroupCohomology.dbl Λ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)

def TransU [Rank] : Prop := IntegralDuality.ShP → IntegralDuality.UnitarySPartExists → ∀ (E : Fld) [NumberField E] [IsCMField E] (Λ T : Type) [CommRing Λ]
  [CommRing T] [Algebra Λ T] (S₀ : Finset (Pl E)) (J J' : LocalLevelFamily E), IsLev J → IsLev J' → (∀ w, cP w ∈ S₀ ↔ w ∈ S₀) →
  (∀ w, J' w ≤ J w) → (∀ w ∉ S₀, J' w = J w) → ∀ a : (Level.triv Λ (unitaryProductLevel₂ J')).Act T,
  ∃ a' : (unitaryLevelAwayFrom Λ S₀ J).Act T, (∀ t (y : MonoidAlgebra Λ (UUa E)), a.op t - y ∈ (Level.triv Λ (unitaryProductLevel₂ J')).ideal →
      (∀ g ∈ y.coeff.support, ∀ w ∈ S₀, unitaryLocalComponent w g = 1) → a'.op t - y ∈ (unitaryLevelAwayFrom Λ S₀ J).ideal) ∧
    (IsSupportedAwayFrom a S₀ → ∀ (c : T) (D : ℕ), MiddleDegreeVanishing.KillsBelow a Λ (rationalToAdelicUnitary₂ E) c D → ∀ b < D,
      IntegralDuality.Kills (Ideal.span {c}) (ArithmeticGroupCohomology.coh a' Λ ((ιU S₀ J).comp ((unitaryCongruenceSubgroup₂ S₀ J').subgroupOf (unitaryCongruenceSubgroup₂ S₀ J)).subtype) b))

def CongFin [Rank] : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (S₀ : Finset (Pl E)) (J J' : LocalLevelFamily E), IsLev J → IsLev J' →
  (∀ w, J' w ≤ J w) → ((unitaryCongruenceSubgroup₂ S₀ J').subgroupOf (unitaryCongruenceSubgroup₂ S₀ J)).FiniteIndex

end DeepLevelLocalStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DeepLevelConstruction
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

def deep (p : ℕ) (J₀ : LocalLevelFamily E) (m : ℕ) : LocalLevelFamily E := fun w => if w ∈ UnitaryTraceFormula.ovP E p then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m else J₀ w

theorem finite_placesOver₂ {p : ℕ} (hp : p.Prime) : (UnitaryTraceFormula.ovP E p).Finite :=
  Set.finite_coe_iff.mp (ConjugatePlacePairs.finite_over (E := E) hp)

theorem isOpen_principalCongruence (w : Pl E) (m : ℕ) : IsOpen (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m : Set (GLv (Fin (2 * Rank.r)) w)) :=
  UnitaryTraceFormula.LocalRepresentationTraces.isOpen_principalCongruenceSubgroup₃ UnitaryTraceFormula.os0 m

theorem principalCongruence_le_integralGL (w : Pl E) (m : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) :=
  UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 m

theorem antitone_principalCongruence (w : Pl E) : Antitone (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r)) :=
  antitone_nat_of_succ_le fun k => ((UnitaryTraceFormula.os0 E w (2 * Rank.r)).2.2.2.2.2.1 k).2.1

theorem deep_pos {p : ℕ} {J₀ : LocalLevelFamily E} {m : ℕ} {w : Pl E} (hw : w ∈ UnitaryTraceFormula.ovP E p) : deep p J₀ m w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m :=
  if_pos hw

theorem deep_neg {p : ℕ} {J₀ : LocalLevelFamily E} {m : ℕ} {w : Pl E} (hw : w ∉ UnitaryTraceFormula.ovP E p) : deep p J₀ m w = J₀ w :=
  if_neg hw

theorem isLev_deep {p : ℕ} (hp : p.Prime) {J₀ J : LocalLevelFamily E} (hJ : IsLev J) (h0 : ∀ w ∉ UnitaryTraceFormula.ovP E p, J w = J₀ w) (m : ℕ) :
    IsLev (deep p J₀ m) := by
  refine ⟨fun w => ?_, ?_⟩
  · by_cases hw : w ∈ UnitaryTraceFormula.ovP E p
    · rw [deep_pos hw]; exact ⟨isOpen_principalCongruence w m, principalCongruence_le_integralGL w m⟩
    · rw [deep_neg hw, ← h0 w hw]; exact hJ.1 w
  · refine (hJ.2.union (finite_placesOver₂ (E := E) hp)).subset fun w hw => ?_
    by_cases hp' : w ∈ UnitaryTraceFormula.ovP E p
    · exact Or.inr hp'
    · left
      have hw' : deep p J₀ m w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := hw
      rw [deep_neg hp'] at hw'
      show J w ≠ _
      rw [h0 w hp']; exact hw'

theorem deepAt {p : ℕ} (hK : DeepLevelLocalStatements.PrincipalCongruenceBasis) (hp : p.Prime) (J₀ : LocalLevelFamily E) {m : ℕ} (hm : 1 ≤ m) :
    UnitaryVanishing.DeepAt p (deep p J₀ m) (deep p J₀ 1) := by
  intro w
  by_cases hw : w ∈ UnitaryTraceFormula.ovP E p
  · rw [deep_pos hw, deep_pos hw]
    obtain ⟨e, he⟩ := (hK E (2 * Rank.r) w).2 p hp hw m hm
    exact ⟨antitone_principalCongruence w hm, fun h => absurd hw h,
      fun a ha x hx => UnitaryTraceFormula.LocalRepresentationTraces.conj_mem_principalCongruenceSubgroup₂ UnitaryTraceFormula.os0 m (principalCongruence_le_integralGL w 1 ha) hx, e, he⟩
  · rw [deep_neg hw, deep_neg hw]
    exact ⟨le_rfl, fun _ => rfl, fun a ha x hx => (J₀ w).mul_mem ((J₀ w).mul_mem ha hx) ((J₀ w).inv_mem ha), 0, by simp⟩

end DeepLevelConstruction
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CongruenceLevelGeometry
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem mem_prod {J : LocalLevelFamily E} (g : UUa E) : g ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w g ∈ J w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]

theorem mem_cong {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} (γ : UUq E) :
    γ ∈ unitaryCongruenceSubgroup₂ S₀ J ↔ ∀ w ∈ S₀, unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ) ∈ J w := by
  simp [unitaryCongruenceSubgroup₂, Subgroup.mem_iInf]

theorem geo (hG : IntegralDuality.UnitaryGeometricData) (hP : IntegralDuality.GeometricDatumSLevel) (hU : IntegralDuality.UnitarySPartExists) (hE : UnitaryLift.Unr E) {p : ℕ} {S₀ S : Finset (Pl E)}
    {J : LocalLevelFamily E} (h : LevelShape p S₀ S J) (Λ : Type) [CommRing Λ] :
    IntegralDuality.HasGeo (ιU S₀ J) (unitaryLevelAwayFrom Λ S₀ J).K (IntegralDuality.unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily
      (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) := by
  obtain ⟨e, he, hidem, hcomm, -⟩ := hU E S₀ fun w => h.cj w
  have hlev : IntegralDuality.IsUnitaryLevel (unitaryProductLevel₂ J) := ⟨fun g hg => (mem_prod g).2 fun w => h.lev.1 w |>.2 ((mem_prod g).1 hg w),
    J, h.lev, le_rfl⟩
  have h0 := hG E (unitaryProductLevel₂ J) hE hlev h.neat
  refine hP (UUq E) (UUa E) (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (MonoidHom.id _))) (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype)) (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (unitaryLevelAwayFrom Λ S₀ J).K (unitaryCongruenceSubgroup₂ S₀ J) e _ _ _ id ?_ Function.bijective_id
    (fun _ _ => rfl) (fun A => by erw [Set.image_id]; rfl) h0
  refine ⟨hidem, hcomm, ?_, ?_, ?_⟩
  · intro k hk
    refine (mem_prod _).2 fun w => ?_
    rw [he]; split_ifs
    · exact (mem_prod k).1 hk w
    · exact (J w).one_mem
  · intro g
    show g ∈ unitaryProductLevel₂ _ ↔ _
    rw [mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, he]
    split_ifs with hw
    · simp
    · simp
  · intro γ
    rw [mem_cong, mem_prod]
    constructor
    · intro hγ w
      rw [he]; split_ifs with hw
      · exact hγ w hw
      · exact (J w).one_mem
    · intro hγ w hw
      have := hγ w
      rwa [he, if_pos hw] at this

end CongruenceLevelGeometry
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DeepLevelExistence
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem prime_uniq {w : Pl E} {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime) (h1 : (ℓ : 𝓞 E) ∈ w.asIdeal)
    (h2 : (q : 𝓞 E) ∈ w.asIdeal) : ℓ = q := by
  by_contra hne
  have hc : Nat.Coprime ℓ q := (Nat.coprime_primes hℓ hq).2 hne
  have h3 : (((Nat.gcd ℓ q : ℤ)) : 𝓞 E) ∈ w.asIdeal := by
    rw [Nat.gcd_eq_gcd_ab]; push_cast
    exact add_mem (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_right _ _ h2)
  rw [hc] at h3
  simp only [Nat.cast_one, Int.cast_one] at h3
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem bad_S (S : Finset (Pl E)) : ∃ B : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ B → ∀ w ∈ S, (ℓ : 𝓞 E) ∉ w.asIdeal := by
  refine ⟨S.biUnion fun w => if h : ∃ q : ℕ, q.Prime ∧ (q : 𝓞 E) ∈ w.asIdeal then {h.choose} else ∅,
    fun ℓ hℓ hb w hw hmem => hb ?_⟩
  have h : ∃ q : ℕ, q.Prime ∧ (q : 𝓞 E) ∈ w.asIdeal := ⟨ℓ, hℓ, hmem⟩
  refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
  rw [dif_pos h, Finset.mem_singleton]
  exact prime_uniq hℓ h.choose_spec.1 hmem h.choose_spec.2

theorem exists_deep (hK : DeepLevelLocalStatements.PrincipalCongruenceBasis) {p : ℕ} (hp : p.Prime) (J : LocalLevelFamily E) (hJ : IsLev J) (m : ℕ) :
    ∃ m₁, 1 ≤ m₁ ∧ m ≤ m₁ ∧ ∀ w ∈ UnitaryTraceFormula.ovP E p, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m₁ ≤ J w := by
  have hf := DeepLevelConstruction.finite_placesOver₂ (E := E) hp
  have hc : ∀ w : Pl E, ∃ n, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) n ≤ J w := fun w => (hK E (2 * Rank.r) w).1 (J w) (hJ.1 w).1
  choose f hf' using hc
  refine ⟨hf.toFinset.sup f + m + 1, by omega, by omega, fun w hw => le_trans ?_ (hf' w)⟩
  apply DeepLevelConstruction.antitone_principalCongruence
  have : f w ≤ hf.toFinset.sup f := Finset.le_sup (hf.mem_toFinset.2 hw)
  omega

end DeepLevelExistence
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DeepLevelNormality
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem gamma_normal (S₀ : Finset (Pl E)) {J J₀ : LocalLevelFamily E} (hJ : IsLev J) {p : ℕ} (hJ0 : ∀ w ∉ UnitaryTraceFormula.ovP E p, J w = J₀ w)
    (m : ℕ) : ((unitaryCongruenceSubgroup₂ S₀ (DeepLevelConstruction.deep p J₀ m)).subgroupOf (unitaryCongruenceSubgroup₂ S₀ J)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  rw [CongruenceLevelGeometry.mem_cong] at hn ⊢
  intro w hw
  have hg := (CongruenceLevelGeometry.mem_cong g.1).1 g.2 w hw
  have hn' := hn w hw
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  by_cases hp : w ∈ UnitaryTraceFormula.ovP E p
  · rw [DeepLevelConstruction.deep_pos hp] at hn' ⊢; exact UnitaryTraceFormula.LocalRepresentationTraces.conj_mem_principalCongruenceSubgroup₂ UnitaryTraceFormula.os0 m ((hJ.1 w).2 hg) hn'
  · rw [DeepLevelConstruction.deep_neg hp, ← hJ0 w hp] at hn' ⊢; exact mul_mem (mul_mem hg hn') (inv_mem hg)

theorem deepLevel_component_mem_principalCongruence (S₀ : Finset (Pl E)) {J J₀ : LocalLevelFamily E} {p : ℕ} (hov : UnitaryTraceFormula.ovP E p ⊆ S₀) {m m₁ : ℕ} (hm : m ≤ m₁) :
    ∀ γ ∈ (unitaryCongruenceSubgroup₂ S₀ (DeepLevelConstruction.deep p J₀ m₁)).subgroupOf (unitaryCongruenceSubgroup₂ S₀ J), ∀ w ∈ UnitaryTraceFormula.ovP E p,
      unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m := by
  intro γ hγ w hw
  rw [Subgroup.mem_subgroupOf, CongruenceLevelGeometry.mem_cong] at hγ
  have h := hγ w (hov hw)
  rw [DeepLevelConstruction.deep_pos hw] at h
  exact DeepLevelConstruction.antitone_principalCongruence w hm h

end DeepLevelNormality
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ConstantCoefficientVanishing

theorem deepLevelConstantVanishing_of_transU [Rank] (hW : UnitaryVanishing.Van) (hShP : IntegralDuality.ShP) (hU : IntegralDuality.UnitarySPartExists) (hL : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) (hSph : SphAct)
    (hK : DeepLevelLocalStatements.PrincipalCongruenceBasis) (hRP : DeepLevelLocalStatements.RepsProd) (hDT : DeepLevelLocalStatements.DoubleCosetPushforward) (hT : DeepLevelLocalStatements.TransU)
    (hCF : DeepLevelLocalStatements.CongFin) : DeepLevelVanishingStatements.DeepLevelConstantVanishing := by
  intro d
  obtain ⟨N, hN⟩ := hW d
  refine ⟨N, fun E _ _ p _ S J₀ hd hIQ hB => ?_⟩
  have hp : p.Prime := Fact.out
  obtain ⟨B, hBd⟩ := DeepLevelExistence.bad_S (E := E) S
  by_cases hex : ∃ J : LocalLevelFamily E, IsLev J ∧ ∀ w ∉ UnitaryTraceFormula.ovP E p, J w = J₀ w
  swap
  · exact ⟨B, fun ℓ hℓ hb => ⟨hBd ℓ hℓ hb, fun _ S₀ J hJ hJ0 _ _ => absurd ⟨J, hJ.lev, hJ0⟩ hex⟩⟩
  obtain ⟨J₁, hJ₁, hJ₁0⟩ := hex
  have hcard : Fintype.card (InfinitePlace E) = d := by
    rw [← hd]; exact (Fintype.card_congr (Equiv.subtypeUnivEquiv fun w => NumberField.IsTotallyComplex.isComplex w)).symm
  have hr : 1 < Rank.r ∨ 1 < d := Or.inr (by have := hB.2.2; omega)
  obtain ⟨bad₀, hbad₀⟩ := hN E hIQ hB.1.1 hcard hr p hp (DeepLevelConstruction.deep p J₀ 1) (DeepLevelConstruction.isLev_deep hp hJ₁ hJ₁0 1)
  refine ⟨B ∪ {p} ∪ bad₀, fun ℓ hℓ hb => ?_⟩
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb
  obtain ⟨⟨hbB, hbp⟩, hb0⟩ := hb
  have hoff := hBd ℓ hℓ hbB
  refine ⟨hoff, fun hsp S₀ J hJ hJ0 k m => ?_⟩
  obtain ⟨m₁, hm1, hmm, hmJ⟩ := DeepLevelExistence.exists_deep hK hp J hJ.lev m
  have hJ' : IsLev (DeepLevelConstruction.deep p J₀ m₁) := DeepLevelConstruction.isLev_deep hp hJ.lev hJ0 m₁
  have hle : ∀ w, DeepLevelConstruction.deep p J₀ m₁ w ≤ J w := fun w => by
    by_cases hw : w ∈ UnitaryTraceFormula.ovP E p
    · rw [DeepLevelConstruction.deep_pos hw]; exact hmJ w hw
    · rw [DeepLevelConstruction.deep_neg hw, ← hJ0 w hw]
  have hoS : ∀ w ∉ S₀, DeepLevelConstruction.deep p J₀ m₁ w = J w := fun w hw => by
    have h1 : w ∉ UnitaryTraceFormula.ovP E p := fun h => hw (hJ.ov h)
    rw [DeepLevelConstruction.deep_neg h1, hJ0 w h1]
  have hℓS : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S := fun w hw hwS => hoff w hwS hw
  have hns : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → cP w ≠ w := fun w hw => splitC_ne E ℓ hℓ hsp w hw
  have hJℓ : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → DeepLevelConstruction.deep p J₀ m₁ w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := fun w hw => by
    have h1 := hℓS w hw
    have h2 : w ∉ UnitaryTraceFormula.ovP E p := fun h => h1 (hJ.sub (hJ.ov h))
    rw [DeepLevelConstruction.deep_neg h2, ← hJ0 w h2]; exact hJ.off w h1
  obtain ⟨a, g, hg, hsupp⟩ := hSph E ℓ hℓ hsp hns (ZMod (p ^ k)) (DeepLevelConstruction.deep p J₀ m₁)
    (Level.triv (ZMod (p ^ k)) (unitaryProductLevel₂ (DeepLevelConstruction.deep p J₀ m₁))) hJℓ rfl (fun _ _ => rfl)
  obtain ⟨t, hgt, ht⟩ := hg
  obtain ⟨ι, _, wv, hRep, hprod⟩ := hRP E ℓ hℓ hns
  have hjx : ∀ v, ∃ j, IwahoriModel.VH.IsLocalUnitaryEmbedding (wv v) j := fun v => (hL E (wv v) (hRep.1 v).2).exists
  choose jv hjv using hjx
  have ht' : ∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → ∃ δ, IwahoriModel.IsUniformiserDiagonal (wv v) i δ ∧
      a.op (t (wv v) i) - ArithmeticGroupCohomology.dbl (ZMod (p ^ k)) (jv v) (SymplecticTransfer.IntegralGLSubgroup (wv v) (Fin (2 * Rank.r))) δ ∈
        (Level.triv (ZMod (p ^ k)) (unitaryProductLevel₂ (DeepLevelConstruction.deep p J₀ m₁))).ideal := by
    intro v i h1 h2
    obtain ⟨-, j', hj', hmem⟩ := (ht (wv v) (hRep.1 v).1).2 i h1 h2
    have e : j' = jv v := (hL E (wv v) (hRep.1 v).2).unique hj' (hjv v)
    rw [e] at hmem
    obtain ⟨hdj, hmap⟩ := hDT E (wv v) i (ZMod (p ^ k)) (jv v) (hjv v)
    exact ⟨_, hdj, hmap ▸ hmem⟩
  have hkv := hbad₀ ℓ hℓ hb0 hsp k (DeepLevelConstruction.deep p J₀ m₁) hJ' (DeepLevelConstruction.deepAt hK hp J₀ hm1) ι wv jv hRep hjv _ a
    (fun v => t (wv v)) (fun v => (ht (wv v) (hRep.1 v).1).1) ht'
  obtain ⟨c, hc⟩ := hprod (MvPolynomial (Pl E × ℕ) (ZMod (p ^ k))) (fun u => WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t u))
  have hD : middleDegree E = Rank.r ^ 2 * d := by simp [middleDegree, hd]
  have hkg : MiddleDegreeVanishing.KillsBelow a (ZMod (p ^ k)) (rationalToAdelicUnitary₂ E) (g ^ N) (middleDegree E) := by
    intro b hb x
    have e2 : (∏ v, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t (wv v))) = ∏ v, UnitaryVanishing.genericHeckeElement₂ ℓ (t (wv v)) := rfl
    rw [hgt, hc, mul_pow, mul_comm, mul_smul, e2, hkv b (by rw [← hD]; exact hb) x, smul_zero]
  obtain ⟨a', hop, hkill⟩ := hT hShP hU E (ZMod (p ^ k)) _ S₀ J (DeepLevelConstruction.deep p J₀ m₁) hJ.lev hJ' hJ.cj hle hoS a
  have hOff : IsSupportedAwayFrom a S₀ := fun τ => by
    obtain ⟨x, hx, hs⟩ := hsupp τ
    exact ⟨x, hx, fun h hh w hw => hs h hh w (fun hwℓ => hℓS w hwℓ (hJ.sub hw))⟩
  refine ⟨(unitaryCongruenceSubgroup₂ S₀ (DeepLevelConstruction.deep p J₀ m₁)).subgroupOf (unitaryCongruenceSubgroup₂ S₀ J), DeepLevelNormality.gamma_normal S₀ hJ.lev hJ0 m₁,
    hCF E S₀ J _ hJ.lev hJ' hle, DeepLevelNormality.deepLevel_component_mem_principalCongruence S₀ hJ.ov hmm, _, inferInstance, inferInstance, a', g,
    ⟨t, hgt, fun w hw => ⟨(ht w hw).1, fun i h1 h2 => ?_⟩⟩, fun b hb => hkill hOff (g ^ N) (middleDegree E) hkg b hb⟩
  obtain ⟨hne, j', hj', hmem⟩ := (ht w hw).2 i h1 h2
  refine ⟨hne, j', hj', hop _ _ hmem fun x hx w' hw' => ?_⟩
  have hx' := Finsupp.mapDomain_support hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx'
  have e1 : w' ≠ w := fun e => hℓS w hw (e ▸ hJ.sub hw')
  have e2 : w' ≠ cP w := fun e => by
    have h3 : cP w' ∈ S₀ := (hJ.cj w').2 hw'
    rw [e, show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at h3
    exact hℓS w hw (hJ.sub h3)
  exact hj'.other y w' e1 e2

end ConstantCoefficientVanishing
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PadicValuationDivisibility

section ol
variable (p : ℕ) [Fact p.Prime]

theorem vp : Valued.v ((p : Ol p) : Ql p) = 1 / (p : NNReal) := by
  have : ((p : Ol p) : Ql p) = (p : Ql p) := by simp
  rw [this]; exact PadicAlgCl.valuation_p p

theorem one_div_prime_nnreal_lt_one : (1 / (p : NNReal)) < 1 := by
  have h1 : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [div_lt_one (by positivity)]; exact h1

theorem one_div_prime_pos : 0 < (1 / (p : NNReal)) := by
  have : (0 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

theorem p_ne : (p : Ol p) ≠ 0 := by
  intro h
  have := vp p
  rw [h] at this
  have hp : (p : NNReal) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp at this
  exact hp this.symm

theorem p_nu : ¬ IsUnit (p : Ol p) := by
  rintro ⟨u, hu⟩
  have h1 : ((u : Ol p) : Ql p) * ((u⁻¹ : (Ol p)ˣ) : Ol p) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul]; simp
  have h2 : Valued.v (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) ≤ 1 := ((u⁻¹ : (Ol p)ˣ) : Ol p).2
  have h3 := congrArg Valued.v h1
  rw [map_mul, map_one, hu, vp] at h3
  have h4 : 1 / (p : NNReal) * Valued.v (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h2) (one_div_prime_nnreal_lt_one p)
  rw [h3] at h4; exact lt_irrefl _ h4

theorem dvd_pow (c : Ol p) (hc : c ≠ 0) : ∃ k : ℕ, c ∣ (p : Ol p) ^ k := by
  have hc' : (c : Ql p) ≠ 0 := fun h => hc (Subtype.ext h)
  have hv : 0 < Valued.v (c : Ql p) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hc'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hv (one_div_prime_nnreal_lt_one p)
  have hq : ((p : Ol p) : Ql p) ^ k / (c : Ql p) ∈ Ol p := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow, vp]
    exact (div_le_one hv).2 hk.le
  refine ⟨k, ⟨⟨_, hq⟩, Subtype.ext ?_⟩⟩
  show _ = (c : Ql p) * (((p : Ol p) : Ql p) ^ k / (c : Ql p))
  field_simp
  rfl
end ol
end PadicValuationDivisibility
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticeQuotientAnnihilation

open IntegralDuality (Hcs powerTorsionSubmodule Kills)
variable [Rank] {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime]

abbrev QuotientModPrimePower (N : Type) [AddCommGroup N] [Module (Ol p) N] (k : ℕ) : Type :=
  N ⧸ ((Ideal.span {(p : Ol p) ^ k} : Ideal (Ol p)) • ⊤ : Submodule (Ol p) N)

theorem padic_q {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} {N : Type} [AddCommGroup N] [Module (Ol p) N]
    (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (hρ : IsPadicallyContinuous p ρ) (k : ℕ) (ρk : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) (QuotientModPrimePower (p := p) N k))
    (hk : ∀ γ v, ρk γ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ γ v)) : IsPadicallyContinuous p ρk := by
  intro s
  obtain ⟨m, hm⟩ := hρ s
  refine ⟨m, fun γ hγ v => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨v', hv'⟩ := hm γ hγ v
  refine ⟨Submodule.Quotient.mk v', ?_⟩
  rw [hk, ← Submodule.Quotient.mk_sub, hv']
  rfl

theorem kill_q (N : Type) [AddCommGroup N] [Module (Ol p) N] (k : ℕ) (v : QuotientModPrimePower (p := p) N k) : p ^ k • v = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul (Ol p), Nat.cast_pow]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

theorem kills_of {T H : Type} [CommRing T] [AddCommGroup H] [Module T H] (g : T) (h : ∀ x : H, g • x = 0) :
    Kills (Ideal.span {g}) H := by
  intro t ht x
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ht
  rw [mul_smul, h, smul_zero]

theorem mid_pos (hB : UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r)) : 0 < middleDegree E := by
  have h1 := Rank.pos
  have h2 : 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := hB.2.2
  unfold middleDegree; positivity

end LatticeQuotientAnnihilation
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticeCoefficientVanishing

open IntegralDuality (Hcs powerTorsionSubmodule Kills)
open LatticeQuotientAnnihilation (QuotientModPrimePower padic_q kill_q kills_of mid_pos)

theorem integralVanishingImplication_holds [Rank] : VanOOf := by
  intro hT hP hQ hC hS hU hG hPl d
  obtain ⟨N₁, hN⟩ := hT d
  refine ⟨N₁, fun E _ _ p _ S J₀ hd hIQ hB => ?_⟩
  obtain ⟨bad, hbad⟩ := hN E p S J₀ hd hIQ hB
  refine ⟨bad, fun ℓ hℓ hb hsp S₀ J hJ hJ0 T N _ _ _ _ a ρ g hg hρ hfree hfin => ?_⟩
  have key := hbad ℓ hℓ hb hsp S₀ J hJ hJ0
  have geo := CongruenceLevelGeometry.geo hG hPl hU hB.1.1 hJ (Ol p)
  have hps : IntegralDuality.FGSubmodulesAdicallyClosed (Ol p) (p : Ol p) :=
    hS.1 (Ol p) (p : Ol p) (PadicValuationDivisibility.p_ne p) (PadicValuationDivisibility.p_nu p) (PadicValuationDivisibility.dvd_pow p)
  have htf : ∀ v : N, (p : Ol p) • v = 0 → v = 0 := by
    have := hfree
    intro v hv
    exact (smul_eq_zero.1 hv).resolve_left (PadicValuationDivisibility.p_ne p)
  have hk : ∀ k (ρk : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) (QuotientModPrimePower (p := p) N k)),
      (∀ γ v, ρk γ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ γ v)) →
      (∀ b < middleDegree E, ∀ x : coefficientCohomology a ρk (ιU S₀ J) b, g ^ N₁ • x = 0) ∧
      ∀ b, middleDegree E < b → ∀ x : Hcs (IntegralDuality.unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily (coefficientModule a ρk (ιU S₀ J)) b, g ^ N₁ • x = 0 :=
    fun k ρk hρk => key (Ol p) T (QuotientModPrimePower (p := p) N k) a ρk g k hg (padic_q ρ hρ k ρk hρk) (kill_q N k)
  have hm := mid_pos hB
  have vp := fun (j e : ℕ) (hj : middleDegree E < j) =>
    hP (Ol p) T (unitaryCongruenceSubgroup₂ S₀ J) (UUa E) N (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype))
      (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w) a ρ (ιU S₀ J) (IntegralDuality.unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily
      (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) (p : Ol p) (Ideal.span {g ^ N₁}) j (middleDegree E) geo hfree hfin hps (hC.1 (Ol p)) htf
      (fun k ρk hρk => ⟨kills_of _ ((hk k ρk hρk).2 j hj), kills_of _ ((hk k ρk hρk).1 _ (by omega))⟩)
  refine ⟨fun b hb => ?_, fun x hx => ?_, fun b hb x => ?_⟩
  · intro x
    exact hQ (Ol p) T (unitaryCongruenceSubgroup₂ S₀ J) (UUa E) N (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype))
      (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w) a ρ (ιU S₀ J) (IntegralDuality.unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily
      (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) (p : Ol p) (Ideal.span {g ^ N₁}) b geo hfree hfin hps (hC.1 (Ol p)) htf
      (fun k ρk hρk => kills_of _ ((hk k ρk hρk).1 b hb)) _ (Ideal.mem_span_singleton_self _) x
  · exact (vp (middleDegree E + 1) (middleDegree E) (by omega)).2 x hx _ (Ideal.mem_span_singleton_self _)
  · exact (vp b (middleDegree E) hb).1 _ (Ideal.mem_span_singleton_self _) x

end LatticeCoefficientVanishing
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TorsionCoefficientVanishing

open IntegralDuality (Hcs Kills)

theorem pow_mem {T : Type} [CommRing T] (g : T) (N D b : ℕ) (hb : b + 1 ≤ D) :
    g ^ (N * D) ∈ Ideal.span {g ^ N} ^ (b + 1) := by
  have h1 : (g ^ N) ^ (b + 1) ∈ Ideal.span {g ^ N} ^ (b + 1) := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  have h2 : g ^ (N * D) = (g ^ N) ^ (b + 1) * g ^ (N * (D - (b + 1))) := by
    rw [← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' hb]
  rw [h2]; exact Ideal.mul_mem_right _ _ h1

theorem torsionCoefficientVanishing_of [Rank] (hZ : DeepLevelVanishingStatements.DeepLevelConstantVanishing) (hH : IntegralDuality.TorsionCoefficientVanishing₂) (hC : IntegralDuality.CompactSupportVanishingAboveMiddle) (hG : IntegralDuality.UnitaryGeometricData) (hU : IntegralDuality.UnitarySPartExists) (hPl : IntegralDuality.GeometricDatumSLevel)
    (hS : GenSame) : TorsionCoefficientVanishingStatement := by
  intro d
  obtain ⟨N, hN⟩ := hZ d
  refine ⟨N * (Rank.r ^ 2 * d), fun E _ _ p _ S J₀ hd hIQ hB => ?_⟩
  obtain ⟨bad, hbad⟩ := hN E p S J₀ hd hIQ hB
  refine ⟨bad, fun ℓ hℓ hb hsp S₀ J hJ hJ0 Λ T Nm _ _ _ _ _ a ρ g s hg hρ hs => ?_⟩
  obtain ⟨hoff, hmain⟩ := hbad ℓ hℓ hb
  obtain ⟨m, hm⟩ := hρ s
  obtain ⟨Γ'', hn, hfi, hKm, T', _, _, a', g', hg', hk⟩ := hmain hsp S₀ J hJ hJ0 s m
  have htriv : ∀ γ ∈ Γ'', ∀ v, ρ γ v = v := fun γ hγ v => by
    obtain ⟨v', hv'⟩ := hm γ (hKm γ hγ) v
    rw [hs] at hv'; exact sub_eq_zero.1 hv'
  have hJl : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal →
      (fun w => if w ∈ S₀ then ⊤ else J w) w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
    intro w hw
    have hwS : w ∉ S := fun h => hoff w h hw
    simp only [if_neg (fun h => hwS (hJ.sub h))]
    exact hJ.off w hwS
  have hSame := hS E ℓ hℓ hsp Λ (ZMod (p ^ s)) T T' (fun w => if w ∈ S₀ then ⊤ else J w) a a' g g' hJl hg hg' N
  have geo := CongruenceLevelGeometry.geo hG hPl hU hB.1.1 hJ Λ
  have hD : middleDegree E = Rank.r ^ 2 * d := by simp [middleDegree, hd]
  have hDp : 0 < middleDegree E := by
    have h1 := Rank.pos
    have h2 : 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := hB.2.2
    unfold middleDegree; positivity
  have hn2 : 2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) = 2 * middleDegree E := by unfold middleDegree; ring
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rw [← hD]
  refine ⟨fun b hb x => ?_, fun b hb x => ?_⟩
  · exact hH Λ T (unitaryCongruenceSubgroup₂ S₀ J) (UUa E) Nm (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w) a ρ (ιU S₀ J) p s (middleDegree E - 1) Γ'' T' a'
      {g ^ N} (Ideal.span {g' ^ N}) hn hfi htriv hp0 hs (hSame false) (fun b hb' => hk b (by omega)) b (by omega)
      _ (pow_mem g N (middleDegree E) b (by omega)) x
  · exact hC Λ T (unitaryCongruenceSubgroup₂ S₀ J) (UUa E) Nm (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype))
      (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w) a ρ (ιU S₀ J) (IntegralDuality.unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily
      (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) p s (middleDegree E - 1) Γ'' T' a' {g ^ N} (Ideal.span {g' ^ N}) geo hn hfi htriv hp0 hs
      (hSame true) (fun b hb' => hk b (by omega)) b (by rw [hn2]; omega)
      _ (pow_mem g N (middleDegree E) (middleDegree E - 1) (by omega)) x

end TorsionCoefficientVanishing
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology

theorem vanOOf_holds [Rank] : VanOOf := LatticeCoefficientVanishing.integralVanishingImplication_holds

theorem vanTOf_of [Rank] (hZ : DeepLevelVanishingStatements.DeepLevelVanishingOfTrivial) (hSph : SphAct) (hGI : GenInt) (hS : GenSame) : VanTOf :=
  fun hW hH hC hShP hU hG hPl hL => TorsionCoefficientVanishing.torsionCoefficientVanishing_of (hZ hW hShP hU hL hSph hGI) hH hC hG hU hPl hS

end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace UnitaryHeckeGenerators
variable {E : Fld} [NumberField E] [IsCMField E]
def jw (w : Pl E) : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E :=
  if h : UnitaryLift.cP w ≠ w then IwahoriModel.VC.UnitaryInvolutionComparison.jU w h else 1
def opU (Λ : Type) [CommRing Λ] (ℓ : ℕ) (p : Pl E × ℕ) : MonoidAlgebra Λ (UUa E) :=
  if (ℓ : 𝓞 E) ∈ p.1.asIdeal ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * Rank.r then
    ArithmeticGroupCohomology.dbl Λ (jw p.1) (SymplecticTransfer.IntegralGLSubgroup p.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk p.1 (2 * Rank.r) p.2) else 1
def genericHeckePolynomial (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ) : MvPolynomial (Pl E × ℕ) ℤ :=
  ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ fun i => if i = 0 then 1 else MvPolynomial.X (w, i)
def K0 (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ) : Subgroup (UUa E) :=
  unitaryProductLevel₂ fun w => if (ℓ : 𝓞 E) ∈ w.asIdeal then SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) else ⊤
end UnitaryHeckeGenerators
def HeckeOperatorsCommuteModIdeal : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ), ℓ.Prime →
  (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → UnitaryLift.cP w ≠ w) → ∀ (Λ : Type) [CommRing Λ] (J : LocalLevelFamily E) (L : Level Λ (UUa E)),
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) → L.K = unitaryProductLevel₂ J →
    (∀ k : L.K, SupportedOverPrime.IsSupportedOver ℓ k.1 → L.χ k = 1) →
    (∀ p, UnitaryHeckeGenerators.opU Λ ℓ p ∈ L.hecke) ∧
    ∀ p q, UnitaryHeckeGenerators.opU Λ ℓ p * UnitaryHeckeGenerators.opU Λ ℓ q - UnitaryHeckeGenerators.opU Λ ℓ q * UnitaryHeckeGenerators.opU Λ ℓ p ∈ L.ideal
def OpTr : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ), ℓ.Prime →
  (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → UnitaryLift.cP w ≠ w) → ∀ J : LocalLevelFamily E,
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) → ∀ p : Pl E × ℕ,
    ArithmeticGroupCohomology.ReversedDiagonalTranspose.TrRel (unitaryProductLevel₂ J) (UnitaryHeckeGenerators.opU ℤ ℓ p) (UnitaryHeckeGenerators.opU ℤ ℓ (UnitaryLift.cP p.1, p.2))
def ResultantDependsOnInitialTerms : Prop := ∀ (R : Type) [CommRing R] (N q : ℕ) (t t' : ℕ → R), (∀ i ≤ N, t i = t' i) →
  MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres N q) = MvPolynomial.aeval t' (UnitarySimilitudeShimura.CC.Pres N q)
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace ConjugateInvolutionOrbits
variable {E : Fld} [NumberField E] [IsCMField E]

theorem tau_tau (a : Fin (2 * Rank.r)) : IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.tau (IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.tau a) = a := by
  simp [IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.tau]

def conjPlaceComponentHom (w : Pl E) (hw : UnitaryLift.cP w ≠ w) : GL (Fin (2 * Rank.r)) (Fv E w) →* GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) :=
  (unitaryLocalComponent (UnitaryLift.cP w)).comp (IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw)

theorem conjPlaceComponentHom_apply (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (d : GL (Fin (2 * Rank.r)) (Fv E w)) (a b : Fin (2 * Rank.r)) :
    (conjPlaceComponentHom w hw d).val a b = UnitaryLift.cL rfl ((d⁻¹).val (IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.tau b) (IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.tau a)) := by
  show (unitaryLocalComponent (UnitaryLift.cP w) (IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw d)).val a b = _
  rw [IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.cmp_conj rfl, ← map_inv, (IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace w hw).self]

theorem cc (w : Pl E) : UnitaryLift.cP (UnitaryLift.cP w) = w := AutomorphyLiftingStatement.cPl_cPl w

theorem ne_c {w : Pl E} (hw : UnitaryLift.cP w ≠ w) : UnitaryLift.cP (UnitaryLift.cP w) ≠ UnitaryLift.cP w := by
  rw [cc]; exact hw.symm

theorem embedding_conjPlaceComponentHom (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (d : GL (Fin (2 * Rank.r)) (Fv E w)) :
    IwahoriModel.VC.UnitaryInvolutionComparison.jU (UnitaryLift.cP w) (ne_c hw) (conjPlaceComponentHom w hw d) = IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw d := by
  refine IwahoriModel.VC.UnitaryInvolutionComparison.eq_of (UnitaryLift.cP w) _ _ ?_ fun u h1 h2 => ?_
  · rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _).self]; rfl
  · rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _).other _ u h1 h2]
    rw [cc] at h2
    rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _).other _ u h2 h1]

theorem int_of {w u : Pl E} (h : UnitaryLift.cP w = u) {g : UUa E} (hg : unitaryLocalComponent w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    unitaryLocalComponent u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by
  subst h; exact IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.comp_int hg

theorem conjPlaceComponentHom_mem_integralGL (w : Pl E) (hw : UnitaryLift.cP w ≠ w) {k : GL (Fin (2 * Rank.r)) (Fv E w)}
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) : conjPlaceComponentHom w hw k ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r)) := by
  refine int_of rfl ?_
  rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace w hw).self]; exact hk

theorem jU_cmpUU_jU (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (k : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w))) :
    IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw (unitaryLocalComponent w (IwahoriModel.VC.UnitaryInvolutionComparison.jU (UnitaryLift.cP w) (ne_c hw) k)) = IwahoriModel.VC.UnitaryInvolutionComparison.jU (UnitaryLift.cP w) (ne_c hw) k := by
  refine IwahoriModel.VC.UnitaryInvolutionComparison.eq_of w _ _ ?_ fun u h1 h2 => ?_
  · rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _).self]
  · rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _).other _ u h1 h2]
    have h1' : u ≠ UnitaryLift.cP (UnitaryLift.cP w) := by rw [cc]; exact h1
    rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _).other _ u h2 h1']

theorem conjPlaceComponentHom_surjOn_integralGL (w : Pl E) (hw : UnitaryLift.cP w ≠ w) {k : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w))}
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r))) :
    ∃ m ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), conjPlaceComponentHom w hw m = k := by
  refine ⟨unitaryLocalComponent w (IwahoriModel.VC.UnitaryInvolutionComparison.jU (UnitaryLift.cP w) (ne_c hw) k), int_of (cc w) ?_, ?_⟩
  · rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _).self]; exact hk
  · show unitaryLocalComponent (UnitaryLift.cP w) (IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw _) = k
    rw [jU_cmpUU_jU, (IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _).self]

theorem orb_fin (w : Pl E) (δ : GL (Fin (2 * Rank.r)) (Fv E w)) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (δ : GL (Fin (2 * Rank.r)) (Fv E w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).Finite := by
  have := IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.orb_fin w δ
  rwa [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq] at this

end ConjugateInvolutionOrbits
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace LocalPermutationMatrix
open IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite (tau)
open ConjugateInvolutionOrbits (tau_tau conjPlaceComponentHom conjPlaceComponentHom_apply)

def pM (A : Type) [CommRing A] : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) A := fun a b => if tau a = b then 1 else 0

theorem permMatrix_mul_apply {A : Type} [CommRing A] (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) A) (a b) :
    (pM A * M) a b = M (tau a) b := by
  simp [Matrix.mul_apply, pM]

theorem mul_permMatrix_apply₂ {A : Type} [CommRing A] (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) A) (a b) :
    (M * pM A) a b = M a (tau b) := by
  have e : ∀ c, (tau c = b) ↔ (c = tau b) := fun c => ⟨fun h => by rw [← h, tau_tau], fun h => by rw [h, tau_tau]⟩
  simp [Matrix.mul_apply, pM, e]

theorem permMatrix_mul_self (A : Type) [CommRing A] : pM A * pM A = 1 := by
  ext a b
  rw [permMatrix_mul_apply, pM, tau_tau, Matrix.one_apply]

def pG (A : Type) [CommRing A] : GL (Fin (2 * Rank.r)) A := ⟨pM A, pM A, permMatrix_mul_self A, permMatrix_mul_self A⟩

variable {E : Fld} [NumberField E] [IsCMField E]

theorem permGL_mem_integralGL (u : Pl E) : pG (Fv E u) ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by
  have h : SymplecticTransfer.IsIntegralMatrix₃ u (pM (Fv E u)) := fun a b => by
    unfold pM; split_ifs <;> simp
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨h, h⟩

end LocalPermutationMatrix
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace DoubleCosetRelation
open IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite (tau)
open ConjugateInvolutionOrbits (tau_tau conjPlaceComponentHom conjPlaceComponentHom_apply)
open LocalPermutationMatrix (pM pG permMatrix_mul_apply mul_permMatrix_apply₂ permGL_mem_integralGL)
variable {E : Fld} [NumberField E] [IsCMField E]

def qU (w : Pl E) (μ : Fin (2 * Rank.r) → ℤ) (b : Fin (2 * Rank.r)) : (Fv E (UnitaryLift.cP w))ˣ :=
  (Units.map (UnitaryLift.cL rfl).toMonoidHom (SymplecticTransfer.unif w ^ μ b))⁻¹ * SymplecticTransfer.unif (UnitaryLift.cP w) ^ μ b

theorem norm_qU (w : Pl E) (μ : Fin (2 * Rank.r) → ℤ) (b : Fin (2 * Rank.r)) : ‖(qU w μ b).val‖ = 1 := by
  have e1 : ‖((Units.map (UnitaryLift.cL rfl).toMonoidHom (SymplecticTransfer.unif w ^ μ b) : (Fv E (UnitaryLift.cP w))ˣ) : Fv E (UnitaryLift.cP w))‖ =
      ‖((SymplecticTransfer.unif w ^ μ b : (Fv E w)ˣ) : Fv E w)‖ := UnitaryLift.norm_cL rfl _
  rw [qU, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, e1, SymplecticTransfer.norm_unif_zpow, SymplecticTransfer.norm_unif_zpow,
    UnitaryLift.residueCard_conjPlace₅]
  exact inv_mul_cancel₀ (zpow_ne_zero _ (ne_of_gt (SymplecticTransfer.residueCard_pos₃ w)))

theorem norm_qU_inv (w : Pl E) (μ : Fin (2 * Rank.r) → ℤ) (b : Fin (2 * Rank.r)) : ‖((qU w μ b)⁻¹).val‖ = 1 := by
  rw [Units.val_inv_eq_inv_val, norm_inv, norm_qU, inv_one]

theorem diagonal_unit_mem_integralGL (w : Pl E) (μ : Fin (2 * Rank.r) → ℤ) : SymplecticTransfer.dg (qU w μ) ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r)) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
  · show ‖Matrix.diagonal (fun i => (qU w μ i).val) a b‖ ≤ 1
    by_cases h : a = b
    · subst h; rw [Matrix.diagonal_apply_eq, norm_qU]
    · rw [Matrix.diagonal_apply_ne _ h]; simp
  · show ‖Matrix.diagonal (fun i => ((qU w μ i)⁻¹).val) a b‖ ≤ 1
    by_cases h : a = b
    · subst h; rw [Matrix.diagonal_apply_eq, norm_qU_inv]
    · rw [Matrix.diagonal_apply_ne _ h]; simp

theorem key (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (μ : Fin (2 * Rank.r) → ℤ) :
    SymplecticTransfer.tμ (2 * Rank.r) (UnitaryLift.cP w) μ =
      pG _ * conjPlaceComponentHom w hw (SymplecticTransfer.tμ (2 * Rank.r) w μ)⁻¹ * (pG _ * SymplecticTransfer.dg (qU w μ)) := by
  rw [show pG _ * conjPlaceComponentHom w hw (SymplecticTransfer.tμ (2 * Rank.r) w μ)⁻¹ * (pG _ * SymplecticTransfer.dg (qU w μ)) =
    pG _ * conjPlaceComponentHom w hw (SymplecticTransfer.tμ (2 * Rank.r) w μ)⁻¹ * pG _ * SymplecticTransfer.dg (qU w μ) by simp only [mul_assoc]]
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, Units.val_mul, Units.val_mul]
  show Matrix.diagonal (fun i => (SymplecticTransfer.unif (UnitaryLift.cP w) ^ μ i : (Fv E (UnitaryLift.cP w))ˣ).val) a b =
    ((pM (Fv E (UnitaryLift.cP w)) * (conjPlaceComponentHom w hw (SymplecticTransfer.tμ (2 * Rank.r) w μ)⁻¹).val * pM (Fv E (UnitaryLift.cP w))) *
      Matrix.diagonal fun i => (qU w μ i).val) a b
  rw [Matrix.mul_diagonal, mul_permMatrix_apply₂, permMatrix_mul_apply, conjPlaceComponentHom_apply, inv_inv, tau_tau, tau_tau]
  show _ = UnitaryLift.cL rfl (Matrix.diagonal (fun i => (SymplecticTransfer.unif w ^ μ i : (Fv E w)ˣ).val) b a) * _
  by_cases h : a = b
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    have := congrArg Units.val (mul_inv_cancel_left (Units.map (UnitaryLift.cL rfl).toMonoidHom (SymplecticTransfer.unif w ^ μ a))
      (SymplecticTransfer.unif (UnitaryLift.cP w) ^ μ a))
    rw [Units.val_mul, Units.coe_map] at this
    exact this.symm
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), map_zero, zero_mul]

theorem dbl_rel (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (μ : Fin (2 * Rank.r) → ℤ) :
    ∃ k₁ ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r)), ∃ k₂ ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r)),
      SymplecticTransfer.tμ (2 * Rank.r) (UnitaryLift.cP w) μ = k₁ * conjPlaceComponentHom w hw (SymplecticTransfer.tμ (2 * Rank.r) w μ)⁻¹ * k₂ :=
  ⟨_, permGL_mem_integralGL _, _, mul_mem (permGL_mem_integralGL _) (diagonal_unit_mem_integralGL w μ), key w hw μ⟩

end DoubleCosetRelation
end AutomorphicCohomology
end
end
section
open Polynomial
noncomputable section
namespace AutomorphicCohomology
namespace HeckePolynomialPresentation

theorem hpoly_congr {R : Type} [CommRing R] (N q : ℕ) (t t' : ℕ → R) (h : ∀ i ≤ N, t i = t' i) :
    UnitarySimilitudeShimura.hpoly N q t = UnitarySimilitudeShimura.hpoly N q t' := by
  unfold UnitarySimilitudeShimura.hpoly
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

theorem resultantDependsOnInitialTerms₂ [IwahoriModel.Rank] : ResultantDependsOnInitialTerms := by
  intro R _ N q t t' h
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval, hpoly_congr N q t t' h]

end HeckePolynomialPresentation

end AutomorphicCohomology
end
end
