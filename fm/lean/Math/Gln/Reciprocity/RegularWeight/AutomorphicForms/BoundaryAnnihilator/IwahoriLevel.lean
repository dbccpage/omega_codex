import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.FixedPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.SplitPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.SphericalExtension
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingIntegrality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace IwahoriHyperspecialStatements
variable [Rank]
def lvK {E : Fld} [NumberField E] (J : LocalLevelFamily E) (v : Pl E) : LocalLevelFamily E := Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)))
def MaximalLevelStatementBody (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ) : Prop :=
  (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (Λ M' T : Type) [CommRing Λ] [Algebra Λ (Ol p)] [AddCommGroup M']
  [Module Λ M'] [CommRing T] [Algebra Λ T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) Λ) (κ' : Representation Λ (unitaryProductLevel₂ J) M')
  (κ : Representation Λ (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev (g : T) (X : Type) (s : X → T) (pl : X → Pl E)
  (z : ∀ x, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl x))),
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) → Function.Injective (algebraMap Λ (Ol p)) →
  WeightComponentContinuity ι l v W → (∀ u : unitaryProductLevel₂ J, (W₀ u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = matrixActionEnd (W₀ u) fun i => κ' u (y i)) →
  (∃ (r : ℕ) (f : M' →+ (Fin r → WeightedShifting.Ok p k)), Function.Injective f ∧ ∀ (c : Λ) y, f (c • y) = algebraMap Λ (Ol p) c • f y) →
  IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  (∃ t : Pl E → ℕ → T, g = ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w) ∧ ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal →
    t w 0 = 1 ∧ ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → OpV (Λ := Λ) W 𝓜 ev w
      (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (t w i)) →
  (∀ x, OpV (Λ := Λ) W 𝓜 ev (pl x) (z x) (s x)) →
  (∀ x, (ℓ : 𝓞 E) ∈ (pl x).asIdeal → ∃ i ≤ 2 * Rank.r,
    z x = ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (pl x) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (pl x) (2 * Rank.r) i)) →
  (∀ x j, IsLocalUnitaryEmbedding (pl x) j → MonoidAlgebra.mapDomain j (z x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ J)).hecke ∧ ∀ x' j', IsLocalUnitaryEmbedding (pl x') j' →
    MonoidAlgebra.mapDomain j (z x) * MonoidAlgebra.mapDomain j' (z x') - MonoidAlgebra.mapDomain j' (z x') * MonoidAlgebra.mapDomain j (z x) ∈
      (Level.triv (Ql p) (unitaryProductLevel₂ J)).ideal) →
  ∃ (m : ℕ) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh l.a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, (w = v ∨ w ∉ S₀) → cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc w) y) ∧
    ∀ (c : Fin m → X → ℂ) (Q : MvPolynomial X Λ),
      (∀ j x e y, IsLocalUnitaryEmbedding (pl x) e → IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc (pl x)) y →
        ((Pi j).loc (pl x)).π.asAlgebraHom (complexGroupAlgebraImage ι (z x)) y = c j x • y) →
      (∀ j, MvPolynomial.eval₂ ((toC ι).comp (algebraMap Λ (Ol p))) (c j) Q = 0) →
      ∀ y ∈ InteriorCohomology (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 (middleDegree E), (g ^ N₁ * MvPolynomial.aeval s Q) • y = 0
def IwahoriLevelStatementBody (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ) : Prop :=
  (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p) (K : ℕ) (x : T → Ql p) (g : T),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
  ApH K x → (∀ o, ‖x (algebraMap (LocalLiftingRing.OE E') T o) - o‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ b : T, (∀ y ∈ InteriorCohomology (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 (AutomorphicCohomology.middleDegree E), b • y = 0) → ‖x (g * b)‖ ≤ ‖(p : Ql p)‖ ^ K) →
  ∃ (m : ℕ) (P : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh l.a (P j) ∧ UnitaryTraceFormula.SphIn (P j) ∧ (∀ w ∉ S, ((P j).loc w).Sph) ∧ ((P j).loc v).Sph ∧ ∀ y, ‖scaledHeckeEigenvalues ι S v c (P j) y‖ ≤ 1) ∧
    ∀ Q : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p), (∀ j, MvPolynomial.aeval (scaledHeckeEigenvalues ι S v c (P j)) Q = 0) →
      ‖x g * x ξ * MvPolynomial.aeval (fun y => x (s y)) (WeightedShifting.gen p (2 * Rank.r) S ℓ) ^ N₁ *
        MvPolynomial.aeval (Sum.elim (fun y => x (s y)) fun i => x (z i)) Q‖ ≤ ‖(p : Ql p)‖ ^ K
theorem galoisDeterminantStatement_eq : MaximalLevelStatement = ForAllAdmissibleData MaximalLevelStatementBody := rfl
theorem iwahoriGaloisDeterminant_eq : Classicality.T.IwahoriGaloisDeterminant = ForAllAdmissibleData IwahoriLevelStatementBody := rfl
def HyperspecialLevelIsAdmissible : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (v : Pl E),
  LevelShape p S₀ S J → v ∈ S₀ → IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (lvK J v)) → LevelShape p S₀ S (lvK J v)
def Core : Prop := ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ), ℓ.Prime → ℓ ≠ p → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → LevelShape p S₀ S J →
  (∀ v, v ∈ UnitaryTraceFormula.ovP E p → IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (lvK J v)) → MaximalLevelStatementBody N₁ E p S₀ S (lvK J v) ℓ) → IwahoriLevelStatementBody N₁ E p S₀ S J ℓ
end IwahoriHyperspecialStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace IwahoriHyperspecialStatements
variable [Rank]
section dat
variable {E : Fld} [NumberField E] [IsCMField E] {S : Finset (Pl E)}
def plK (v : Pl E) : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ → Pl E := Sum.elim (fun y => y.1.1) fun _ => v
def heckeOperatorFamily₂ {p : ℕ} [Fact p.Prime] (v : Pl E) (c : Ql p)
    (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ)) :
    ∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (plK v x))
  | .inl y => ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)
  | .inr i => scQ c (a.op (cfT (2 * Rank.r) i))
def tT {T : Type} [CommRing T] (S : Finset (Pl E)) (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (w : Pl E) (i : ℕ) : T :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ 2 * Rank.r then s (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩) else 0
def gT {T : Type} [CommRing T] (S : Finset (Pl E)) (ℓ : ℕ) (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) : T :=
  ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (tT S s w)
def genericElementAtPrime (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (ℓ : ℕ) : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p) :=
  ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ fun i => MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i)
end dat
def MkK : Prop := ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ),
  ℓ.Prime → ℓ ≠ p → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → LevelShape p S₀ S J → (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
  ∃ (M'K : Type) (_ : AddCommGroup M'K) (_ : Module (Ol p) M'K) (W₀K : unitaryProductLevel₂ (lvK J v) →* Matrix (Fin d) (Fin d) (Ol p))
    (κ'K : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) M'K) (κK : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) (Fin d → M'K))
    (𝓜K : _root_.Rep.{0} (MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)) (UUq E)) (evK : 𝓜K.V →+ (UUa E → Fin d → M'K)),
    (∀ u : unitaryProductLevel₂ (lvK J v), (W₀K u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) ∧
    (∃ m, ∀ u : unitaryProductLevel₂ (lvK J v), (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ'K u = 1) ∧
    (∀ u y, κK u y = matrixActionEnd (W₀K u) fun i => κ'K u (y i)) ∧
    (∃ (r : ℕ) (f : M'K →+ (Fin r → WeightedShifting.Ok p k)), Function.Injective f ∧ ∀ (c : Ol p) y, f (c • y) = algebraMap (Ol p) (Ol p) c • f y) ∧
    IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (lvK J v)) κK 𝓜K evK ∧
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → OpV (Λ := Ol p) W 𝓜K evK w
      (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i))) ∧
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, OpV (Λ := Ol p) W 𝓜K evK (plK v x) (heckeOperatorFamily₂ v c a x) (MvPolynomial.X x)) ∧
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, (ℓ : 𝓞 E) ∈ (plK v x).asIdeal → ∃ i ≤ 2 * Rank.r,
      heckeOperatorFamily₂ v c a x = ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (plK v x) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (plK v x) (2 * Rank.r) i)) ∧
    (∀ (x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j, IsLocalUnitaryEmbedding (plK v x) j → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).hecke ∧
      ∀ (x' : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j', IsLocalUnitaryEmbedding (plK v x') j' → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) * MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') -
        MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') * MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).ideal) ∧
    ∃ (n₀ : ℕ) (Φ : Fin n₀ → 𝓜.V →+ 𝓜K.V), (∀ q γ y, Φ q (𝓜.ρ γ y) = 𝓜K.ρ γ (Φ q y)) ∧
      ∀ ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k}), ∃ Ψ : Fin n₀ → 𝓜K.V →+ 𝓜.V,
        (∀ q γ y, Ψ q (𝓜K.ρ γ y) = 𝓜.ρ γ (Ψ q y)) ∧
        ∀ (n : ℕ) (β : Fin n → Ol p) (Qo : Fin n → MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (LocalLiftingRing.OE E')) (i : Fin n),
          (∀ j, ρ (β j) = if j = i then 1 else 0) → ∀ y : 𝓜.V,
          (ξ * gT S ℓ s ^ N₁ * MvPolynomial.aeval (Sum.elim s z) (Qo i)) • y =
            ∑ q, Ψ q ((genericElementAtPrime p S ℓ ^ N₁ * ∑ j, MvPolynomial.C (β j) * MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo j)) • Φ q y)
def HyperspecialEigenvalues : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (S₀ S : Finset (Pl E))
  (J : LocalLevelFamily E) (v : Pl E) (l : UnitaryWeight E) (c : Ql p) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (P : Cusp E (Fin (2 * Rank.r))),
  LevelShape p S₀ S J → v ∈ S₀ → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) → IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  UnitaryTraceFormula.Coh l.a P → UnitaryTraceFormula.SphIn P → (∀ w ∉ S, (P.loc w).Sph) →
  (∀ w e, (w = v ∨ w ∉ S₀) → cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (Level.triv ℂ (unitaryProductLevel₂ (lvK J v))) e (P.loc w) y) →
  (P.loc v).Sph ∧ ∀ (x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) e y, IsLocalUnitaryEmbedding (plK v x) e → IsoAt (Level.triv ℂ (unitaryProductLevel₂ (lvK J v))) e (P.loc (plK v x)) y →
    (P.loc (plK v x)).π.asAlgebraHom (complexGroupAlgebraImage ι (heckeOperatorFamily₂ v c a x)) y = ι (scaledHeckeEigenvalues ι S v c P x) • y
def AnnihilatorTransfer : Prop := ∀ (Γ Y T T' : Type) [Group Γ] [MulAction Γ Y] [CommRing T] [CommRing T'] (𝒜 : IntegralDuality.InvariantDownwardFamily Γ Y)
  (M : _root_.Rep.{0} T Γ) (M' : _root_.Rep.{0} T' Γ) (n₀ n : ℕ) (Φ : Fin n₀ → M.V →+ M'.V) (Ψ : Fin n₀ → M'.V →+ M.V) (b : T) (b' : T'),
  (∀ q γ y, Φ q (M.ρ γ y) = M'.ρ γ (Φ q y)) → (∀ q γ y, Ψ q (M'.ρ γ y) = M.ρ γ (Ψ q y)) → (∀ y, b • y = ∑ q, Ψ q (b' • Φ q y)) →
  (∀ y ∈ InteriorCohomology 𝒜 M' n, b' • y = 0) → ∀ y ∈ InteriorCohomology 𝒜 M n, b • y = 0
def Filt : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Type) (m : ℕ) (pts : Fin m → Y → Ql p), ∃ R : MvPolynomial Y (Ol p),
  (∀ j, (∃ y, 1 < ‖pts j y‖) → MvPolynomial.aeval (pts j) R = 0) ∧ ∀ u : Y → Ql p, (∀ y, ‖u y‖ ≤ 1) → ‖MvPolynomial.aeval u R‖ = 1
def DualBasisPolynomialDecomposition : Prop := ∀ (p : ℕ) [Fact p.Prime] (E' : LocalLiftingRing.Cf p) [Algebra (LocalLiftingRing.OE E') (Ol p)] (k : ℕ) (σ : Type) (Q : MvPolynomial σ (Ol p)),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) →
  ∃ (n : ℕ) (β : Fin n → Ol p) (Qo : Fin n → MvPolynomial σ (LocalLiftingRing.OE E'))
    (ρ : Fin n → Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k})),
    Q = ∑ i, MvPolynomial.C (β i) * MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo i) ∧ ∀ i j, ρ i (β j) = if j = i then 1 else 0
def ApproximateHomEstimate : Prop := ∀ (p : ℕ) [Fact p.Prime] (E' : LocalLiftingRing.Cf p) [Algebra (LocalLiftingRing.OE E') (Ol p)] (T : Type) [CommRing T] [Algebra (LocalLiftingRing.OE E') T]
  (K : ℕ) (x : T → Ql p) (Y : Type) (u : Y → T) (g ξ G : T) (γ : Ql p) (N₁ n : ℕ) (β : Fin n → Ol p) (Qo : Fin n → MvPolynomial Y (LocalLiftingRing.OE E')),
  (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → ApH K x → (∀ o, ‖x (algebraMap (LocalLiftingRing.OE E') T o) - o‖ ≤ ‖(p : Ql p)‖ ^ K) →
  ‖x G - γ‖ ≤ ‖(p : Ql p)‖ ^ K → ‖γ‖ ≤ 1 → (∀ i, ‖x (g * (ξ * G ^ N₁ * MvPolynomial.aeval u (Qo i)))‖ ≤ ‖(p : Ql p)‖ ^ K) →
  ‖x g * x ξ * γ ^ N₁ * MvPolynomial.aeval (fun y => x (u y))
    (∑ i, MvPolynomial.C (β i) * MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo i))‖ ≤ ‖(p : Ql p)‖ ^ K
def GenericElementApproximation : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (ℓ : ℕ) (T : Type) [CommRing T]
  (K : ℕ) (x : T → Ql p) (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T), ℓ.Prime → ApH K x →
  ‖x (gT S ℓ s) - MvPolynomial.aeval (fun y => x (s y)) (WeightedShifting.gen p (2 * Rank.r) S ℓ)‖ ≤ ‖(p : Ql p)‖ ^ K ∧
    ‖MvPolynomial.aeval (fun y => x (s y)) (WeightedShifting.gen p (2 * Rank.r) S ℓ)‖ ≤ 1
end IwahoriHyperspecialStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace HyperspecialHeckeStatements
open IwahoriHyperspecialStatements
variable [Rank]
def HkZ : Prop := ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ),
  ℓ.Prime → ℓ ≠ p → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → LevelShape p S₀ S J → (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, (ℓ : 𝓞 E) ∈ (plK v x).asIdeal → ∃ i ≤ 2 * Rank.r,
      heckeOperatorFamily₂ v c a x = ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (plK v x) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (plK v x) (2 * Rank.r) i)) ∧
    (∀ (x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j, IsLocalUnitaryEmbedding (plK v x) j → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).hecke ∧
      ∀ (x' : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j', IsLocalUnitaryEmbedding (plK v x') j' → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) * MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') -
        MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') * MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).ideal)
def BdK : Prop := ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ),
  ℓ.Prime → ℓ ≠ p → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → LevelShape p S₀ S J → (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
  ∃ (M'K : Type) (_ : AddCommGroup M'K) (_ : Module (Ol p) M'K) (W₀K : unitaryProductLevel₂ (lvK J v) →* Matrix (Fin d) (Fin d) (Ol p))
    (κ'K : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) M'K) (κK : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) (Fin d → M'K))
    (𝓜K : _root_.Rep.{0} (MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)) (UUq E)) (evK : 𝓜K.V →+ (UUa E → Fin d → M'K)),
    (∀ u : unitaryProductLevel₂ (lvK J v), (W₀K u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) ∧
    (∃ m, ∀ u : unitaryProductLevel₂ (lvK J v), (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ'K u = 1) ∧
    (∀ u y, κK u y = matrixActionEnd (W₀K u) fun i => κ'K u (y i)) ∧
    (∃ (r : ℕ) (f : M'K →+ (Fin r → WeightedShifting.Ok p k)), Function.Injective f ∧ ∀ (c : Ol p) y, f (c • y) = algebraMap (Ol p) (Ol p) c • f y) ∧
    IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (lvK J v)) κK 𝓜K evK ∧
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → OpV (Λ := Ol p) W 𝓜K evK w
      (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i))) ∧
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, OpV (Λ := Ol p) W 𝓜K evK (plK v x) (heckeOperatorFamily₂ v c a x) (MvPolynomial.X x)) ∧
    (∃ τ : M' →+ M'K, (∀ (o : LocalLiftingRing.OE E') y, τ (o • y) = algebraMap (LocalLiftingRing.OE E') (Ol p) o • τ y) ∧
      (∀ (u : unitaryProductLevel₂ (lvK J v)) (u' : unitaryProductLevel₂ J), (∀ w, w ≠ v → unitaryLocalComponent w u.1 = unitaryLocalComponent w u'.1) → ∀ y, κ'K u (τ y) = τ (κ' u' y)) ∧
      ∀ ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k}), ∃ σ : M'K →+ M',
        (∀ (o : LocalLiftingRing.OE E') y, σ (algebraMap (LocalLiftingRing.OE E') (Ol p) o • y) = o • σ y) ∧
        (∀ (b : Ol p) (o : LocalLiftingRing.OE E') y, Ideal.Quotient.mk (Ideal.span {(p : LocalLiftingRing.OE E') ^ k}) o = ρ b → σ (b • τ y) = o • y) ∧
        ∀ (u : unitaryProductLevel₂ (lvK J v)) (u' : unitaryProductLevel₂ J), (∀ w, w ≠ v → unitaryLocalComponent w u.1 = unitaryLocalComponent w u'.1) → ∀ y, σ (κ'K u y) = κ' u' (σ y))
def IwahoriIntertwinerIdentity : Prop := ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ),
  ℓ.Prime → ℓ ≠ p → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → LevelShape p S₀ S J → (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
  ∀ (M'K : Type) (_ : AddCommGroup M'K) (_ : Module (Ol p) M'K) (W₀K : unitaryProductLevel₂ (lvK J v) →* Matrix (Fin d) (Fin d) (Ol p))
    (κ'K : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) M'K) (κK : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) (Fin d → M'K))
    (𝓜K : _root_.Rep.{0} (MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)) (UUq E)) (evK : 𝓜K.V →+ (UUa E → Fin d → M'K)),
    (∀ u : unitaryProductLevel₂ (lvK J v), (W₀K u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
    (∀ u y, κK u y = matrixActionEnd (W₀K u) fun i => κ'K u (y i)) →
    IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (lvK J v)) κK 𝓜K evK →
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → OpV (Λ := Ol p) W 𝓜K evK w
      (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i))) →
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, OpV (Λ := Ol p) W 𝓜K evK (plK v x) (heckeOperatorFamily₂ v c a x) (MvPolynomial.X x)) →
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, (ℓ : 𝓞 E) ∈ (plK v x).asIdeal → ∃ i ≤ 2 * Rank.r,
      heckeOperatorFamily₂ v c a x = ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (plK v x) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (plK v x) (2 * Rank.r) i)) →
    (∀ (x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j, IsLocalUnitaryEmbedding (plK v x) j → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).hecke ∧
      ∀ (x' : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j', IsLocalUnitaryEmbedding (plK v x') j' → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) * MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') -
        MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') * MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).ideal) →
    (∃ τ : M' →+ M'K, (∀ (o : LocalLiftingRing.OE E') y, τ (o • y) = algebraMap (LocalLiftingRing.OE E') (Ol p) o • τ y) ∧
      (∀ (u : unitaryProductLevel₂ (lvK J v)) (u' : unitaryProductLevel₂ J), (∀ w, w ≠ v → unitaryLocalComponent w u.1 = unitaryLocalComponent w u'.1) → ∀ y, κ'K u (τ y) = τ (κ' u' y)) ∧
      ∀ ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k}), ∃ σ : M'K →+ M',
        (∀ (o : LocalLiftingRing.OE E') y, σ (algebraMap (LocalLiftingRing.OE E') (Ol p) o • y) = o • σ y) ∧
        (∀ (b : Ol p) (o : LocalLiftingRing.OE E') y, Ideal.Quotient.mk (Ideal.span {(p : LocalLiftingRing.OE E') ^ k}) o = ρ b → σ (b • τ y) = o • y) ∧
        ∀ (u : unitaryProductLevel₂ (lvK J v)) (u' : unitaryProductLevel₂ J), (∀ w, w ≠ v → unitaryLocalComponent w u.1 = unitaryLocalComponent w u'.1) → ∀ y, σ (κ'K u y) = κ' u' (σ y)) →
    ∃ (n₀ : ℕ) (Φ : Fin n₀ → 𝓜.V →+ 𝓜K.V), (∀ q γ y, Φ q (𝓜.ρ γ y) = 𝓜K.ρ γ (Φ q y)) ∧
      ∀ ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k}), ∃ Ψ : Fin n₀ → 𝓜K.V →+ 𝓜.V,
        (∀ q γ y, Ψ q (𝓜K.ρ γ y) = 𝓜.ρ γ (Ψ q y)) ∧
        ∀ (n : ℕ) (β : Fin n → Ol p) (Qo : Fin n → MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (LocalLiftingRing.OE E')) (i : Fin n),
          (∀ j, ρ (β j) = if j = i then 1 else 0) → ∀ y : 𝓜.V,
          (ξ * gT S ℓ s ^ N₁ * MvPolynomial.aeval (Sum.elim s z) (Qo i)) • y =
            ∑ q, Ψ q ((genericElementAtPrime p S ℓ ^ N₁ * ∑ j, MvPolynomial.C (β j) * MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo j)) • Φ q y)
theorem mkK_of (h1 : HkZ) (h2 : BdK) (h3 : IwahoriIntertwinerIdentity) : MkK := by
  intro N₁ E _ _ p _ S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T _ _ _ _ _ W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  obtain ⟨h8, h9⟩ := h1 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  obtain ⟨M'K, i1, i2, W₀K, κ'K, κK, 𝓜K, evK, k1, k2, k3, k4, k5, k6, k7, lk⟩ := h2 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  exact ⟨M'K, i1, i2, W₀K, κ'K, κK, 𝓜K, evK, k1, k2, k3, k4, k5, k6, k7, h8, h9,
    h3 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 M'K i1 i2 W₀K κ'K κK 𝓜K evK k1 k3 k5 k6 k7 h8 h9 lk⟩
end HyperspecialHeckeStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level)
open Classicality (IwahoriHeckeIdentityData scQ cfT)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ScaledHeckeGenerators
section abs
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]
theorem gen_eq (K : Subgroup 𝒢) (k : K) :
    MonoidAlgebra.single k.1 (1 : S) - MonoidAlgebra.single 1 ((Level.triv S K).χ k).val =
      MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 1 := rfl
theorem gen_mem (K : Subgroup 𝒢) {k : 𝒢} (hk : k ∈ K) :
    MonoidAlgebra.single k (1 : S) - MonoidAlgebra.single 1 (1 : S) ∈ (Level.triv S K).ideal :=
  Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
theorem ideal_mono {I K : Subgroup 𝒢} (h : I ≤ K) : (Level.triv S I).ideal ≤ (Level.triv S K).ideal := by
  apply Ideal.span_le.2
  rintro _ ⟨k, rfl⟩
  exact gen_mem (S := S) K (h k.2)
theorem map_ideal {S' : Type} [CommRing S'] (f : S →+* S') (K : Subgroup 𝒢) {x : MonoidAlgebra S 𝒢}
    (hx : x ∈ (Level.triv S K).ideal) : MonoidAlgebra.mapRingHom 𝒢 f x ∈ (Level.triv S' K).ideal := by
  have : (Level.triv S K).ideal ≤ (Level.triv S' K).ideal.comap (MonoidAlgebra.mapRingHom 𝒢 f) := by
    apply Ideal.span_le.2
    rintro _ ⟨k, rfl⟩
    show _ ∈ (Level.triv S' K).ideal.comap _
    rw [Ideal.mem_comap]
    change MonoidAlgebra.mapRingHom 𝒢 f (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 1) ∈ _
    rw [map_sub, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_one]
    exact gen_mem K k.2
  exact this hx
theorem map_hecke {S' : Type} [CommRing S'] (f : S →+* S') (K : Subgroup 𝒢) {t : MonoidAlgebra S 𝒢}
    (ht : t ∈ (Level.triv S K).hecke) : MonoidAlgebra.mapRingHom 𝒢 f t ∈ (Level.triv S' K).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    change (MonoidAlgebra.single k.1 (1 : S') - MonoidAlgebra.single 1 1) * _ ∈ _
    have e : MonoidAlgebra.single k.1 (1 : S') - MonoidAlgebra.single 1 1 =
        MonoidAlgebra.mapRingHom 𝒢 f (MonoidAlgebra.single k.1 (1 : S) - MonoidAlgebra.single 1 1) := by
      rw [map_sub, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_one]
    rw [e, ← map_mul]
    exact map_ideal f K (ht _ (gen_mem K k.2))
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hx
end abs
section sc
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
theorem scalarExtension_eq_smul_mapRingHom (c : Ql p) (z : MonoidAlgebra ℚ G) :
    scQ c z = c • MonoidAlgebra.mapRingHom G (Rat.castHom (Ql p)) z := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext m
  show (scQ c z).coeff m = (c • MonoidAlgebra.mapRingHom G (Rat.castHom (Ql p)) z).coeff m
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_mapRingHom, scQ, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq', smul_eq_mul]
  split_ifs with h
  · simp
  · rw [Finsupp.notMem_support_iff.1 h]; simp
theorem scalarExtension_mem_hecke (K : Subgroup G) (c : Ql p) {z : MonoidAlgebra ℚ G} (hz : z ∈ (Level.triv ℚ K).hecke) :
    scQ c z ∈ (Level.triv (Ql p) K).hecke := by
  rw [scalarExtension_eq_smul_mapRingHom]; exact Subalgebra.smul_mem _ (map_hecke _ K hz) c
theorem scalarExtension_commutator_mem_ideal (K : Subgroup G) (c : Ql p) {z z' : MonoidAlgebra ℚ G} (h : z * z' - z' * z ∈ (Level.triv ℚ K).ideal) :
    scQ c z * scQ c z' - scQ c z' * scQ c z ∈ (Level.triv (Ql p) K).ideal := by
  rw [scalarExtension_eq_smul_mapRingHom, scalarExtension_eq_smul_mapRingHom, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← map_mul, ← map_mul, ← map_sub,
    Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (map_ideal _ K h)
end sc
end ScaledHeckeGenerators
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
open Classicality (IwahoriHeckeIdentityData scQ cfT)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IwahoriOperatorCommutation
theorem iwahori_le_integralGL₅ {L : Fld} [NumberField L] (v : Pl L) (N : ℕ) : AutomorphicRepresentationsGL.Iw v N ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin N) :=
  by unfold AutomorphicRepresentationsGL.Iw; exact (Subgroup.closure_le _).2 fun _ hg => hg.1
theorem op_charpolyCoeff_mem_hecke {L : Fld} [NumberField L] (v : Pl L) (N : ℕ) (a : (Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ))
    (eK : MonoidAlgebra ℚ (GLv (Fin N) v)) {r : ℕ} (h h' : Fin r → MonoidAlgebra ℚ (GLv (Fin N) v)) (e : ℕ)
    (hI : IwahoriHeckeIdentityData v N a eK h h' e) (i : ℕ) : a.op (cfT N i) ∈ (Level.triv ℚ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))).hecke := by
  obtain ⟨-, -, -, h4, -, -⟩ := hI
  have hIK := ScaledHeckeGenerators.ideal_mono (S := ℚ) (iwahori_le_integralGL₅ v N)
  rw [cfT]
  split_ifs with hi
  · have hP := (h4 (N - i) (by omega)).2.1
    set P : MvPolynomial (Fin N ⊕ Fin N) ℚ := MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ (N - i))
    have m := a.mul ((-1) ^ (N - i)) P
    have al := a.alg ((-1) ^ (N - i) : ℚ)
    have e1 : algebraMap ℚ (MvPolynomial (Fin N ⊕ Fin N) ℚ) ((-1) ^ (N - i)) = (-1) ^ (N - i) := by simp
    rw [e1] at al
    have r1 := a.mem P _ al
    have s1 := (Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal.add_mem m r1
    have e2 : a.op ((-1) ^ (N - i) * P) - a.op ((-1) ^ (N - i)) * a.op P +
        (a.op ((-1) ^ (N - i)) - algebraMap ℚ (MonoidAlgebra ℚ (GLv (Fin N) v)) ((-1) ^ (N - i))) * a.op P =
        -(algebraMap ℚ (MonoidAlgebra ℚ (GLv (Fin N) v)) ((-1) ^ (N - i)) * a.op P - a.op ((-1) ^ (N - i) * P)) := by
      noncomm_ring
    rw [e2, neg_mem_iff] at s1
    exact HeckeRingTransport.hecke_of _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hP) (hIK s1)
  · have m := a.add 0 0
    rw [add_zero, sub_add_eq_sub_sub, sub_self, zero_sub, neg_mem_iff] at m
    exact HeckeRingTransport.ideal_le_hecke _ (hIK m)
theorem op_comm {L : Fld} [NumberField L] (v : Pl L) (N : ℕ) (a : (Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ))
    (s t : MvPolynomial (Fin N ⊕ Fin N) ℚ) :
    a.op s * a.op t - a.op t * a.op s ∈ (Level.triv ℚ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))).ideal :=
  ScaledHeckeGenerators.ideal_mono (S := ℚ) (iwahori_le_integralGL₅ v N) (HeckeRingTransport.act_comm _ a s t)
end IwahoriOperatorCommutation
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HyperspecialHeckeCommutation
variable [Rank] {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime]
theorem gmem (J' : LocalLevelFamily E) (w : Pl E) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    (h1 : J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J' (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)))
    {t : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w)} (ht : t ∈ (Level.triv (Ql p) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).hecke) :
    MonoidAlgebra.mapDomain j t ∈ (Level.triv (Ql p) (unitaryProductLevel₂ J')).hecke :=
  (SplitHeckePlaceCommutation.glob (Ql p) (Level.triv (Ql p) (unitaryProductLevel₂ J')) rfl hj h1 h2 (fun _ _ => rfl)).2 t ht
theorem gcomm (J' : LocalLevelFamily E) (w : Pl E) {j j' : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) (hj' : IsLocalUnitaryEmbedding w j')
    (hne : cP w ≠ w) (h1 : J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J' (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)))
    {t t' : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w)}
    (h : t * t' - t' * t ∈ (Level.triv (Ql p) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).ideal) :
    MonoidAlgebra.mapDomain j t * MonoidAlgebra.mapDomain j' t' - MonoidAlgebra.mapDomain j' t' * MonoidAlgebra.mapDomain j t ∈
      (Level.triv (Ql p) (unitaryProductLevel₂ J')).ideal := by
  obtain rfl := (IwahoriModel.VC.localUnitaryEmbedding_exists E w hne).unique hj hj'
  have := (SplitHeckePlaceCommutation.glob (Ql p) (Level.triv (Ql p) (unitaryProductLevel₂ J')) rfl hj h1 h2 (fun _ _ => rfl)).1 _ h
  have e : MonoidAlgebra.mapDomain j (t * t' - t' * t) = MonoidAlgebra.mapDomainRingHom (Ql p) j (t * t' - t' * t) := rfl
  rw [e, map_sub, map_mul, map_mul] at this
  exact this
theorem commutator_mem_ideal_of_distinct_places (J' : LocalLevelFamily E) (w w' : Pl E) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} {j' : GLv (Fin (2 * Rank.r)) w' →* UUa E}
    (hj : IsLocalUnitaryEmbedding w j) (hj' : IsLocalUnitaryEmbedding w' j') (h1 : w' ≠ w) (h2 : w' ≠ cP w)
    (t : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w)) (t' : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w')) :
    MonoidAlgebra.mapDomain j t * MonoidAlgebra.mapDomain j' t' - MonoidAlgebra.mapDomain j' t' * MonoidAlgebra.mapDomain j t ∈
      (Level.triv (Ql p) (unitaryProductLevel₂ J')).ideal := by
  rw [SplitHeckeIdealCommutation.mapDomain_mul_comm j j' (SplitPlaceConjugateComponent.comm_far w w' j j' hj hj' h1 h2) t t', sub_self]
  exact zero_mem _
theorem commutator_conjugate_places_mem_ideal (J' : LocalLevelFamily E) (w : Pl E) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} {j' : GLv (Fin (2 * Rank.r)) (cP w) →* UUa E}
    (hj : IsLocalUnitaryEmbedding w j) (hj' : IsLocalUnitaryEmbedding (cP w) j')
    (h1 : J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J' (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) (i i' : ℕ) :
    MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) *
      MonoidAlgebra.mapDomain j' (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (cP w) (2 * Rank.r) i')) -
      MonoidAlgebra.mapDomain j' (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (cP w) (2 * Rank.r) i')) *
      MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) ∈
      (Level.triv (Ql p) (unitaryProductLevel₂ J')).ideal := by
  have := SplitHeckePlaceCommutation.cross (Ql p) (Level.triv (Ql p) (unitaryProductLevel₂ J')) rfl hj hj' h1 h2 (fun _ _ => rfl)
    (HeckeDiagonalElement.heckeDiagonal_offDiagonal_eq_zero w _ i) (HeckeDiagonalElement.heckeDiagonal_offDiagonal_eq_zero (cP w) _ i')
  rwa [SplitHeckeIdealCommutation.dbl_map j _ _ (SplitPlaceConjugateComponent.orb_fin _ _), SplitHeckeIdealCommutation.dbl_map j' _ _ (SplitPlaceConjugateComponent.orb_fin _ _)] at this
theorem swap_mem {R : Type} [Ring R] {I : Ideal R} {x y : R} (h : x * y - y * x ∈ I) : y * x - x * y ∈ I := by
  rw [← neg_sub]; exact I.neg_mem h
end HyperspecialHeckeCommutation
open HyperspecialHeckeCommutation in
theorem HyperspecialHeckeCommutation.hkZ_holds [Rank] : HyperspecialHeckeStatements.HkZ := by
  intro N₁ E _ _ p _ S₀ S J ℓ x1 x2 x3 hSh hS0 ι v w₀ l d k W E' M' T _ _ _ _ _ W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  have hne : cP v ≠ v := (y23 0).2.1
  have hvS : v ∈ S := hSh.sub y5
  have hcvS : cP v ∈ S := (hSh.split v hvS).2
  have hcS : ∀ w, w ∉ S → cP w ∉ S := fun w hw hc => hw (by have := (hSh.split _ hc).2; rwa [SplitPlaceConjugateComponent.cc] at this)
  have lv1 : IwahoriHyperspecialStatements.lvK J v v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by simp [IwahoriHyperspecialStatements.lvK]
  have lv2 : IwahoriHyperspecialStatements.lvK J v (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) := by simp [IwahoriHyperspecialStatements.lvK, hne, y10]
  have lvo : ∀ w, w ∉ S → IwahoriHyperspecialStatements.lvK J v w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := fun w hw => by
    have hwv : w ≠ v := fun e => hw (by rw [e]; exact hvS)
    rw [IwahoriHyperspecialStatements.lvK, Function.update_of_ne hwv, hSh.off w hw]
  refine ⟨?_, ?_⟩
  · rintro (⟨⟨w, hw, hcw⟩, i⟩ | i) hl
    · exact ⟨i, by omega, rfl⟩
    · exact absurd hvS (y12 v hl)
  rintro (⟨⟨w, hw, hcw⟩, i⟩ | i) j hj
  · refine ⟨gmem _ w hj (lvo w hw) (lvo _ (hcS w hw))
      (SplitHeckeIdealCommutation.loc (Ql p) w (HeckeDiagonalElement.heckeDiagonal_offDiagonal_eq_zero w (2 * Rank.r) i) (HeckeDiagonalElement.heckeDiagonal_offDiagonal_eq_zero w (2 * Rank.r) i)).1, ?_⟩
    rintro (⟨⟨w', hw', hcw'⟩, i'⟩ | i') j' hj'
    · by_cases e1 : w' = w
      · subst e1
        exact gcomm _ w' hj hj' hcw (lvo _ hw) (lvo _ (hcS _ hw))
          (SplitHeckeIdealCommutation.loc (Ql p) w' (HeckeDiagonalElement.heckeDiagonal_offDiagonal_eq_zero _ _ _) (HeckeDiagonalElement.heckeDiagonal_offDiagonal_eq_zero _ _ _)).2
      by_cases e2 : w' = cP w
      · subst e2
        exact commutator_conjugate_places_mem_ideal _ w hj hj' (lvo _ hw) (lvo _ (hcS _ hw)) _ _
      · exact commutator_mem_ideal_of_distinct_places _ w w' hj hj' e1 e2 _ _
    · exact commutator_mem_ideal_of_distinct_places _ w v hj hj' (fun e => hw (e ▸ hvS)) (fun e => hcS w hw (e ▸ hvS)) _ _
  · refine ⟨gmem _ v hj lv1 lv2 (ScaledHeckeGenerators.scalarExtension_mem_hecke _ c (IwahoriOperatorCommutation.op_charpolyCoeff_mem_hecke v _ a eK h h' e y20 _)), ?_⟩
    rintro (⟨⟨w', hw', hcw'⟩, i'⟩ | i') j' hj'
    · exact commutator_mem_ideal_of_distinct_places _ v w' hj hj' (fun e => hw' (e ▸ hvS)) (fun e => hw' (e ▸ hcvS)) _ _
    · exact gcomm _ v hj hj' hne lv1 lv2 (ScaledHeckeGenerators.scalarExtension_commutator_mem_ideal _ c (IwahoriOperatorCommutation.op_comm v _ a _ _))
end AutomorphicCohomology
end
end
section
open IwahoriModel (Rank)
noncomputable section
namespace AutomorphicCohomology
namespace HyperspecialHeckeModule
variable [Rank]
theorem hkZ_holds : HyperspecialHeckeStatements.HkZ := HyperspecialHeckeCommutation.hkZ_holds
theorem mkK_of (hB : HyperspecialHeckeStatements.BdK) (hI : HyperspecialHeckeStatements.IwahoriIntertwinerIdentity) : IwahoriHyperspecialStatements.MkK := HyperspecialHeckeStatements.mkK_of HyperspecialHeckeCommutation.hkZ_holds hB hI
end HyperspecialHeckeModule
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace HyperspecialModuleStatements
open IwahoriHyperspecialStatements HyperspecialHeckeStatements
variable [Rank]
def LnK : Prop := ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ),
  ℓ.Prime → ℓ ≠ p → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → LevelShape p S₀ S J → (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
  ∃ (M'K : Type) (_ : AddCommGroup M'K) (_ : Module (Ol p) M'K) (W₀K : unitaryProductLevel₂ (lvK J v) →* Matrix (Fin d) (Fin d) (Ol p))
    (κ'K : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) M'K) (κK : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) (Fin d → M'K)),
    (∀ u : unitaryProductLevel₂ (lvK J v), (W₀K u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) ∧
    (∃ m, ∀ u : unitaryProductLevel₂ (lvK J v), (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ'K u = 1) ∧
    (∀ u : unitaryProductLevel₂ (lvK J v), (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ'K u = 1) ∧
    (∀ u y, κK u y = matrixActionEnd (W₀K u) fun i => κ'K u (y i)) ∧
    (∃ (r : ℕ) (f : M'K →+ (Fin r → WeightedShifting.Ok p k)), Function.Injective f ∧ ∀ (c : Ol p) y, f (c • y) = algebraMap (Ol p) (Ol p) c • f y) ∧
    (∀ y : M'K, (p : Ol p) ^ k • y = 0) ∧
    (∃ τ : M' →+ M'K, (∀ (o : LocalLiftingRing.OE E') y, τ (o • y) = algebraMap (LocalLiftingRing.OE E') (Ol p) o • τ y) ∧
      (∀ (u : unitaryProductLevel₂ (lvK J v)) (u' : unitaryProductLevel₂ J), (∀ w, w ≠ v → unitaryLocalComponent w u.1 = unitaryLocalComponent w u'.1) → ∀ y, κ'K u (τ y) = τ (κ' u' y)) ∧
      ∀ ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k}), ∃ σ : M'K →+ M',
        (∀ (o : LocalLiftingRing.OE E') y, σ (algebraMap (LocalLiftingRing.OE E') (Ol p) o • y) = o • σ y) ∧
        (∀ (b : Ol p) (o : LocalLiftingRing.OE E') y, Ideal.Quotient.mk (Ideal.span {(p : LocalLiftingRing.OE E') ^ k}) o = ρ b → σ (b • τ y) = o • y) ∧
        ∀ (u : unitaryProductLevel₂ (lvK J v)) (u' : unitaryProductLevel₂ J), (∀ w, w ≠ v → unitaryLocalComponent w u.1 = unitaryLocalComponent w u'.1) → ∀ y, σ (κ'K u y) = κ' u' (σ y))
def InducedHyperspecialModule : Prop := ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ),
  ℓ.Prime → ℓ ≠ p → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → LevelShape p S₀ S J → (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, (ℓ : 𝓞 E) ∈ (plK v x).asIdeal → ∃ i ≤ 2 * Rank.r,
      heckeOperatorFamily₂ v c a x = ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (plK v x) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (plK v x) (2 * Rank.r) i)) →
    (∀ (x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j, IsLocalUnitaryEmbedding (plK v x) j → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).hecke ∧
      ∀ (x' : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j', IsLocalUnitaryEmbedding (plK v x') j' → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) * MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') -
        MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') * MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).ideal) →
  ∀ (M'K : Type) (_ : AddCommGroup M'K) (_ : Module (Ol p) M'K) (W₀K : unitaryProductLevel₂ (lvK J v) →* Matrix (Fin d) (Fin d) (Ol p))
    (κ'K : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) M'K) (κK : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) (Fin d → M'K)),
    (∀ u : unitaryProductLevel₂ (lvK J v), (W₀K u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
    (∃ m, ∀ u : unitaryProductLevel₂ (lvK J v), (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ'K u = 1) →
    (∀ u : unitaryProductLevel₂ (lvK J v), (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ'K u = 1) →
    (∀ u y, κK u y = matrixActionEnd (W₀K u) fun i => κ'K u (y i)) →
    (∀ y : M'K, (p : Ol p) ^ k • y = 0) →
    ∃ (𝓜K : _root_.Rep.{0} (MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)) (UUq E)) (evK : 𝓜K.V →+ (UUa E → Fin d → M'K)),
    IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (lvK J v)) κK 𝓜K evK ∧
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → OpV (Λ := Ol p) W 𝓜K evK w
      (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i))) ∧
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, OpV (Λ := Ol p) W 𝓜K evK (plK v x) (heckeOperatorFamily₂ v c a x) (MvPolynomial.X x))
theorem bdK_of (h0 : HkZ) (h1 : LnK) (h2 : InducedHyperspecialModule) : BdK := by
  intro N₁ E _ _ p _ S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T _ _ _ _ _ W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  obtain ⟨h8, h9⟩ := h0 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  obtain ⟨M'K, i1, i2, W₀K, κ'K, κK, k1, k2, k2', k3, k4, kt, lk⟩ := h1 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  obtain ⟨𝓜K, evK, k5, k6, k7⟩ := h2 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 h8 h9 M'K i1 i2 W₀K κ'K κK k1 k2 k2' k3 kt
  exact ⟨M'K, i1, i2, W₀K, κ'K, κK, 𝓜K, evK, k1, k2, k3, k4, k5, k6, k7, lk⟩
end HyperspecialModuleStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct
namespace AutomorphicCohomology
namespace HyperspecialTensorRetraction
open IwahoriHyperspecialStatements
variable [Rank]
section grp
variable {E : Fld} [NumberField E] [IsCMField E] {J : LocalLevelFamily E} {v : Pl E} {j : GLv (Fin (2 * Rank.r)) v →* UUa E}
theorem component_mem_integralGL₂ (u : unitaryProductLevel₂ (lvK J v)) : unitaryLocalComponent v u.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by
  have := Subgroup.mem_iInf.1 u.2 v
  simpa [lvK] using this
theorem memW (u : unitaryProductLevel₂ (lvK J v)) (w : Pl E) (hw : w ≠ v) : unitaryLocalComponent w u.1 ∈ J w := by
  have := Subgroup.mem_iInf.1 u.2 w
  simpa [lvK, Function.update_of_ne hw] using this
variable (hj : IsLocalUnitaryEmbedding v j) (hv : cP v ≠ v) (hJc : J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r))) (hJv : (1 : GLv (Fin (2 * Rank.r)) v) ∈ J v)
include hj hv hJc hJv in
theorem mul_component_inv_mem_prod (u : unitaryProductLevel₂ (lvK J v)) : u.1 * j (unitaryLocalComponent v u.1)⁻¹ ∈ unitaryProductLevel₂ J := by
  refine Subgroup.mem_iInf.2 fun w => ?_
  show unitaryLocalComponent w (u.1 * j (unitaryLocalComponent v u.1)⁻¹) ∈ J w
  rw [map_mul]
  by_cases h1 : w = v
  · subst h1
    rw [hj.self, mul_inv_cancel]
    exact hJv
  by_cases h2 : w = cP v
  · subst h2
    rw [hJc]
    refine mul_mem ?_ ?_
    · have := memW u (cP v) hv
      rwa [hJc] at this
    · exact AutomorphicCohomology.SplitPairComponents.component_conjPlace_mem_integralGL (by rw [hj.self]; exact inv_mem (component_mem_integralGL₂ u))
  · rw [hj.other _ w h1 h2, mul_one]
    exact memW u w h1
def cU (u : unitaryProductLevel₂ (lvK J v)) : unitaryProductLevel₂ J := ⟨u.1 * j (unitaryLocalComponent v u.1)⁻¹, mul_component_inv_mem_prod hj hv hJc hJv u⟩
include hj in
theorem cmpUU_cU_of_ne (u : unitaryProductLevel₂ (lvK J v)) (w : Pl E) (h1 : w ≠ v) (h2 : w ≠ cP v) : unitaryLocalComponent w (cU hj hv hJc hJv u).1 = unitaryLocalComponent w u.1 := by
  show unitaryLocalComponent w (u.1 * j (unitaryLocalComponent v u.1)⁻¹) = _
  rw [map_mul, hj.other _ w h1 h2, mul_one]
section rep
variable {p : ℕ} [Fact p.Prime] {E' : LocalLiftingRing.Cf p} {M' : Type} [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M'] [Algebra (LocalLiftingRing.OE E') (Ol p)]
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (S₀ : Finset (Pl E))
  (htr : ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1)
include htr in
theorem agr (a b : unitaryProductLevel₂ J) (h : ∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w a.1 = unitaryLocalComponent w b.1) : κ' a = κ' b := by
  have e := htr (b⁻¹ * a) (fun w hw h1 h2 => by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, h w hw h1 h2, inv_mul_cancel])
  calc κ' a = κ' (b * (b⁻¹ * a)) := by rw [mul_inv_cancel_left]
    _ = κ' b := by rw [map_mul, e, mul_one]
def kK : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) (Ol p ⊗[LocalLiftingRing.OE E'] M') where
  toFun u := LinearMap.baseChange (Ol p) (κ' (cU hj hv hJc hJv u))
  map_one' := by
    rw [agr κ' S₀ htr (cU hj hv hJc hJv 1) 1 (fun w _ h1 h2 => (cmpUU_cU_of_ne hj hv hJc hJv _ w h1 h2).trans (by simp)), map_one,
      Module.End.one_eq_id, LinearMap.baseChange_id, Module.End.one_eq_id]
  map_mul' a b := by
    rw [agr κ' S₀ htr (cU hj hv hJc hJv (a * b)) (cU hj hv hJc hJv a * cU hj hv hJc hJv b) (fun w _ h1 h2 => by
      rw [Subgroup.coe_mul, map_mul, cmpUU_cU_of_ne hj hv hJc hJv _ w h1 h2, cmpUU_cU_of_ne hj hv hJc hJv _ w h1 h2,
        cmpUU_cU_of_ne hj hv hJc hJv _ w h1 h2, Subgroup.coe_mul, map_mul]), map_mul, Module.End.mul_eq_comp,
      LinearMap.baseChange_comp, Module.End.mul_eq_comp]
theorem kK_apply_tmul (u : unitaryProductLevel₂ (lvK J v)) (b : Ol p) (y : M') :
    kK hj hv hJc hJv κ' S₀ htr u (b ⊗ₜ y) = b ⊗ₜ κ' (cU hj hv hJc hJv u) y := rfl
end rep
section wt
variable {p : ℕ} [Fact p.Prime] {E' : LocalLiftingRing.Cf p} {d : ℕ} (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p))
  (hW : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ a b, W u a b ∈ LocalLiftingRing.OE E')
def wK : unitaryProductLevel₂ (lvK J v) →* Matrix (Fin d) (Fin d) (Ol p) where
  toFun u := Matrix.of fun a b => ⟨W (unitaryLocalComponent v u.1) a b, (Subring.mem_inf.1 (hW _ (component_mem_integralGL₂ u) a b)).2⟩
  map_one' := by
    ext a b
    simp only [OneMemClass.coe_one, map_one, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' x y := by
    ext a b
    simp only [Subgroup.coe_mul, map_mul, Matrix.of_apply, Matrix.mul_apply]
    push_cast
    rfl
theorem wK_map_toQ (u : unitaryProductLevel₂ (lvK J v)) : (wK W hW u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1) := by
  ext a b
  simp [AutomorphicCohomology.toQ, wK]
end wt
section sig
variable {p : ℕ} [Fact p.Prime] {E' : LocalLiftingRing.Cf p} {M' : Type} [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M'] [Algebra (LocalLiftingRing.OE E') (Ol p)]
  {k : ℕ} (hk : ∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0)
def lQ : (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k}) →ₗ[LocalLiftingRing.OE E'] M' →ₗ[LocalLiftingRing.OE E'] M' :=
  (Ideal.span {(p : LocalLiftingRing.OE E') ^ k}).liftQ (LinearMap.lsmul (LocalLiftingRing.OE E') M') (by
    intro o ho
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ho
    rw [LinearMap.mem_ker]
    ext y
    simp [mul_smul, hk y])
theorem quotientAction_mk₃ (o : LocalLiftingRing.OE E') (y : M') : lQ hk (Ideal.Quotient.mk _ o) y = o • y := rfl
theorem quotientAction_comm_linearMap (f : M' →ₗ[LocalLiftingRing.OE E'] M') (q) (y : M') : lQ hk q (f y) = f (lQ hk q y) := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [quotientAction_mk₃, quotientAction_mk₃, map_smul]
def sig (ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k})) : Ol p ⊗[LocalLiftingRing.OE E'] M' →ₗ[LocalLiftingRing.OE E'] M' :=
  TensorProduct.lift (lQ hk ∘ₗ ρ)
theorem sig_tmul (ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k})) (b : Ol p) (y : M') :
    sig hk ρ (b ⊗ₜ y) = lQ hk (ρ b) y := rfl
end sig
end grp
end HyperspecialTensorRetraction
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct
namespace AutomorphicCohomology
namespace HyperspecialLevelLink
open IwahoriHyperspecialStatements HyperspecialTensorRetraction
variable [Rank]
theorem lnK : HyperspecialModuleStatements.LnK := by
  intro N₁ E _ _ p _ S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T _ _ _ _ _ W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  obtain ⟨-, hv, j, hj, -⟩ := y23 0
  have hJv : (1 : GLv (Fin (2 * Rank.r)) v) ∈ J v := one_mem _
  obtain ⟨m, hm⟩ := y17
  obtain ⟨rr, f, hf⟩ := BaseChangeTorsionEmbedding.emb y1 k M' y4
  refine ⟨Ol p ⊗[LocalLiftingRing.OE E'] M', inferInstance, inferInstance, wK W y14, kK hj hv y10 hJv κ' S₀ y16,
    VectorRepresentationStatements.vectorTensorRep (wK W y14) (kK hj hv y10 hJv κ' S₀ y16), fun u => wK_map_toQ W y14 u, ⟨m, fun u hu => ?_⟩,
    fun u hu => ?_, fun u y => rfl, ⟨rr, f.toAddMonoidHom, hf, fun c y => by simp⟩, fun y => ?_, ?_⟩
  · have e1 : κ' (cU hj hv y10 hJv u) = 1 := hm _ (fun w hw h1 h2 => by
      rw [cmpUU_cU_of_ne hj hv y10 hJv u w h1 h2]; exact hu w hw h1 h2)
    show LinearMap.baseChange (Ol p) (κ' (cU hj hv y10 hJv u)) = 1
    rw [e1, Module.End.one_eq_id, LinearMap.baseChange_id, Module.End.one_eq_id]
  · have e1 : κ' (cU hj hv y10 hJv u) = 1 := y16 _ (fun w hw h1 h2 => by
      rw [cmpUU_cU_of_ne hj hv y10 hJv u w h1 h2]; exact hu w hw h1 h2)
    show LinearMap.baseChange (Ol p) (κ' (cU hj hv y10 hJv u)) = 1
    rw [e1, Module.End.one_eq_id, LinearMap.baseChange_id, Module.End.one_eq_id]
  · induction y using TensorProduct.induction_on with
    | zero => rw [smul_zero]
    | tmul b y =>
      have e1 : ((p : Ol p) ^ k) • b = ((p : LocalLiftingRing.OE E') ^ k) • b := by
        rw [smul_eq_mul, Algebra.smul_def, map_pow, map_natCast]
      rw [TensorProduct.smul_tmul', e1, TensorProduct.smul_tmul, y4, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  refine ⟨(TensorProduct.mk (LocalLiftingRing.OE E') (Ol p) M' 1).toAddMonoidHom, fun o y => ?_, fun u u' hu y => ?_, fun ρ => ?_⟩
  · show (1 : Ol p) ⊗ₜ (o • y) = algebraMap (LocalLiftingRing.OE E') (Ol p) o • ((1 : Ol p) ⊗ₜ[LocalLiftingRing.OE E'] y)
    rw [algebraMap_smul]
    exact TensorProduct.tmul_smul o 1 y
  · show kK hj hv y10 hJv κ' S₀ y16 u ((1 : Ol p) ⊗ₜ y) = (1 : Ol p) ⊗ₜ κ' u' y
    rw [kK_apply_tmul, agr κ' S₀ y16 (cU hj hv y10 hJv u) u' (fun w _ h1 h2 => by
      rw [cmpUU_cU_of_ne hj hv y10 hJv u w h1 h2]; exact hu w h1)]
  refine ⟨(sig y4 ρ).toAddMonoidHom, fun o y => ?_, fun b o y hb => ?_, fun u u' hu t => ?_⟩
  · show sig y4 ρ (algebraMap (LocalLiftingRing.OE E') (Ol p) o • y) = o • sig y4 ρ y
    rw [algebraMap_smul, map_smul]
  · show sig y4 ρ (b • ((1 : Ol p) ⊗ₜ y)) = o • y
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, sig_tmul, ← hb, quotientAction_mk₃]
  · have e1 := agr κ' S₀ y16 (cU hj hv y10 hJv u) u' (fun w _ h1 h2 => by
      rw [cmpUU_cU_of_ne hj hv y10 hJv u w h1 h2]; exact hu w h1)
    show sig y4 ρ (kK hj hv y10 hJv κ' S₀ y16 u t) = κ' u' (sig y4 ρ t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b y => rw [kK_apply_tmul, sig_tmul, sig_tmul, e1, quotientAction_comm_linearMap]
    | add x y hx hy => simp only [map_add, hx, hy]
end HyperspecialLevelLink
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (rationalToAdelicUnitary₂ unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace HyperspecialLevelAdmissible
open IwahoriHyperspecialStatements
variable [Rank]
theorem hyperspecialLevelIsAdmissible_holds : HyperspecialLevelIsAdmissible := by
  intro E _ _ p _ S₀ S J v hJ hv hn
  have hvS : v ∈ S := hJ.sub hv
  refine ⟨⟨fun w => ?_, ?_⟩, fun w hw => ?_, hJ.split, hJ.sub, hJ.cj, hJ.ov, hn⟩
  · by_cases h : w = v
    · subst h; simp only [lvK, Function.update_self]; exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
    · simp only [lvK, Function.update_of_ne h]; exact hJ.lev.1 w
  · refine hJ.lev.2.subset fun w hw => ?_
    by_cases h : w = v
    · subst h; simp [lvK] at hw
    · simpa [lvK, Function.update_of_ne h] using hw
  · have h : w ≠ v := fun h => hw (h ▸ hvS)
    simp only [lvK, Function.update_of_ne h]; exact hJ.off w hw
theorem asm (hS : HyperspecialLevelIsAdmissible) (hC : Core) : MaximalLevelStatement → Classicality.T.IwahoriGaloisDeterminant := by
  intro hG d
  obtain ⟨N₁, hN⟩ := hG d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hd hq hb
  obtain ⟨bad, hbad⟩ := hN E p S J₀ hd hq hb
  refine ⟨insert p bad, ?_⟩
  intro ℓ hℓ hℓb hsp S₀ J hJ hJ₀
  refine hC N₁ E p S₀ S J ℓ hℓ (fun h => hℓb (h ▸ Finset.mem_insert_self _ _)) hsp hJ ?_
  intro v hv hn
  refine hbad ℓ hℓ (fun h => hℓb (Finset.mem_insert_of_mem h)) hsp S₀ (lvK J v) (hS E p S₀ S J v hJ (hJ.ov hv) hn) ?_
  intro w hw
  have h : w ≠ v := fun h => hw (h ▸ hv)
  simp only [lvK, Function.update_of_ne h]; exact hJ₀ w hw
end HyperspecialLevelAdmissible
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace ComplexEvaluationCore
open IwahoriHyperspecialStatements
variable [Rank]
theorem eval_toComplex_eq_aeval {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {σ : Type} (P : MvPolynomial σ (Ol p)) (pt : σ → Ql p) :
    MvPolynomial.eval₂ ((toC ι).comp (algebraMap (Ol p) (Ol p))) (fun y => ι (pt y)) P = ι (MvPolynomial.aeval pt P) := by
  rw [MvPolynomial.aeval_def]
  exact (MvPolynomial.eval₂_comp_left (ι : Ql p →+* ℂ) _ _ _).symm
theorem core_of (hM : MkK) (hE : HyperspecialEigenvalues) (hKT : AnnihilatorTransfer) (hF : Filt) (hR : DualBasisPolynomialDecomposition) (hN : ApproximateHomEstimate) (hGn : GenericElementApproximation) : Core := by
  intro N₁ E _ _ p _ S₀ S J ℓ hℓ hℓp hsp hJ hK hS₀ ι v w₀ l d k W E' M' T _ _ _ _ _ W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' K x g
    hfd htoQ hfin htor hv hw₀ hw₀v hw₀c hJv hJcv hyp454 hℓS hWt hWint hW₀ hκ'1 hκ'm hκ hInd hIHD hint hOs hOz hOξ hAp hxo hg
  obtain ⟨M'K, _, _, W₀K, κ'K, κK, 𝓜K, evK, hW₀K, hκ'K, hκK, hfK, hIndK, hgK, hOK, hℓK, hHK, n₀, Φ, hΦ, hΨ⟩ :=
    hM N₁ E p S₀ S J ℓ hℓ hℓp hsp hJ hS₀ ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' hfd htoQ hfin htor hv hw₀
      hw₀v hw₀c hJv hJcv hyp454 hℓS hWt hWint hW₀ hκ'1 hκ'm hκ hInd hIHD hint hOs hOz hOξ
  have hvP : v ∈ UnitaryTraceFormula.ovP E p := by rw [← hS₀]; exact hv
  have hcv : cP v ≠ v := (hJ.split v (hJ.sub hv)).1
  obtain ⟨m, Pi, hPi, hQ⟩ := hK v hvP hyp454 hS₀ ι v w₀ l d k W (Ol p) M'K (MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)) W₀K κ'K κK
    𝓜K evK (genericElementAtPrime p S ℓ) (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) MvPolynomial.X (plK v) (heckeOperatorFamily₂ v c a) hv hw₀ hw₀v hw₀c
    (by simp only [lvK, Function.update_of_ne hcv]; exact hJcv) (fun _ _ h => h) hWt hW₀K hκ'K hκK hfK hIndK
    ⟨fun w i => MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i), rfl, fun w hw => ⟨by simp [WeightedShifting.tu], hgK w hw⟩⟩ hOK hℓK hHK
  have hEig := fun j => hE E p ι S₀ S J v l c a eK r h h' e (Pi j) hJ hv hJv hJcv hIHD (hPi j).1 (hPi j).2.1 (hPi j).2.2.1 (hPi j).2.2.2
  obtain ⟨R, hR0, hR1⟩ := hF p (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) m fun j => scaledHeckeEigenvalues ι S v c (Pi j)
  set G := Finset.univ.filter fun j : Fin m => ∀ y, ‖scaledHeckeEigenvalues ι S v c (Pi j) y‖ ≤ 1 with hGdef
  refine ⟨G.card, fun j => Pi (G.orderIsoOfFin rfl j), fun j => ?_, ?_⟩
  · have hj := (Finset.mem_filter.mp (G.orderIsoOfFin rfl j).2).2
    exact ⟨(hPi _).1, (hPi _).2.1, (hPi _).2.2.1, (hEig _).1, hj⟩
  intro Q hQ0
  have hvan : ∀ j, MvPolynomial.aeval (scaledHeckeEigenvalues ι S v c (Pi j)) (R * Q) = 0 := by
    intro j
    by_cases hj : j ∈ G
    · have := hQ0 ((G.orderIsoOfFin rfl).symm ⟨j, hj⟩)
      simp only [OrderIso.apply_symm_apply] at this
      rw [map_mul, this, mul_zero]
    · have hj' : ¬ ∀ y, ‖scaledHeckeEigenvalues ι S v c (Pi j) y‖ ≤ 1 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push_neg at hj'
      obtain ⟨y, hy⟩ := hj'
      rw [map_mul, hR0 j ⟨y, hy⟩, zero_mul]
  have hkill := hQ (fun j y => ι (scaledHeckeEigenvalues ι S v c (Pi j) y)) (R * Q) (fun j x e y he hy => (hEig j).2 x e y he hy)
    (fun j => by rw [eval_toComplex_eq_aeval, hvan j, map_zero])
  obtain ⟨n, β, Qo, ρs, hQeq, hρ⟩ := hR p E' k _ (R * Q) hfd htoQ
  have hb : ∀ i, ‖x (g * (ξ * gT S ℓ s ^ N₁ * MvPolynomial.aeval (Sum.elim s z) (Qo i)))‖ ≤ ‖(p : Ql p)‖ ^ K := by
    intro i
    obtain ⟨Ψ, hΨe, hid⟩ := hΨ (ρs i)
    refine hg _ (hKT _ _ _ _ _ 𝓜 𝓜K n₀ _ Φ Ψ _ (genericElementAtPrime p S ℓ ^ N₁ * ∑ j, MvPolynomial.C (β j) *
      MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo j)) hΦ hΨe (hid n β Qo i (hρ i)) ?_)
    intro y hy
    have := hkill y hy
    rwa [MvPolynomial.aeval_X_left_apply, hQeq] at this
  obtain ⟨hγ1, hγ2⟩ := hGn E p S ℓ T K x s hℓ hAp
  have hfin' := hN p E' T K x _ (Sum.elim s z) g ξ (gT S ℓ s) _ N₁ n β Qo htoQ hAp hxo hγ1 hγ2 hb
  rw [← hQeq, map_mul] at hfin'
  have hxs : (fun y => x (Sum.elim s z y)) = Sum.elim (fun y => x (s y)) fun i => x (z i) := by
    funext y; cases y <;> rfl
  rw [hxs, mul_left_comm, norm_mul, hR1 _ (fun y => by cases y <;> exact hAp.1 _), one_mul] at hfin'
  exact hfin'
end ComplexEvaluationCore
end AutomorphicCohomology
end
end
section
open AutomorphyLiftingStatement (Ol Ql mem_padicClosureIntegers_iff_norm_le_one₂)
noncomputable section
namespace AutomorphicCohomology
namespace NormFiltration
theorem norm_one_sub {p : ℕ} [Fact p.Prime] {b : Ql p} (hb : ‖b‖ < 1) : ‖1 - b‖ = 1 := by
  have h1 : ‖1 - b‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) ?_)
    rw [norm_neg]; exact hb.le
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have := IsUltrametricDist.norm_add_le_max (1 - b) b
  rw [sub_add_cancel, norm_one] at this
  exact absurd (this.trans_lt (max_lt h hb)) (lt_irrefl _)
theorem filt_holds : IwahoriHyperspecialStatements.Filt := by
  intro p _ Y m pts
  classical
  let lam : ∀ j, (∃ y, 1 < ‖pts j y‖) → Ol p := fun j h =>
    ⟨(pts j h.choose)⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.choose_spec.le)⟩
  let fac : Fin m → MvPolynomial Y (Ol p) := fun j =>
    if h : ∃ y, 1 < ‖pts j y‖ then 1 - MvPolynomial.C (lam j h) * MvPolynomial.X h.choose else 1
  refine ⟨∏ j, fac j, fun j hj => ?_, fun u hu => ?_⟩
  · rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [fac, dif_pos hj, map_sub, map_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    have hne : pts j hj.choose ≠ 0 := by
      intro h0; have := hj.choose_spec; rw [h0, norm_zero] at this; linarith
    rw [show (algebraMap (Ol p) (Ql p)) (lam j hj) = (pts j hj.choose)⁻¹ from rfl, inv_mul_cancel₀ hne, sub_self]
  · rw [map_prod, norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [fac]
    split_ifs with hj
    · simp only [map_sub, map_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      refine norm_one_sub ?_
      rw [show (algebraMap (Ol p) (Ql p)) (lam j hj) = (pts j hj.choose)⁻¹ from rfl, norm_mul, norm_inv]
      have h1 := hj.choose_spec
      calc ‖pts j hj.choose‖⁻¹ * ‖u hj.choose‖ ≤ ‖pts j hj.choose‖⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (hu _) (inv_nonneg.2 (norm_nonneg _))
        _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ h1
    · simp
end NormFiltration
end AutomorphicCohomology
end
end
section
open AutomorphyLiftingStatement (Ol Ql mem_padicClosureIntegers_iff_norm_le_one₂)
open Classicality (ApH)
noncomputable section
namespace AutomorphicCohomology
namespace UltrametricAevalNorm
variable {p : ℕ} [Fact p.Prime]
theorem tri {a b c : Ql p} {ε : ℝ} (h1 : ‖a - b‖ ≤ ε) (h2 : ‖b - c‖ ≤ ε) : ‖a - c‖ ≤ ε := by
  rw [← sub_add_sub_cancel a b c]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
theorem add_le {a b : Ql p} {ε : ℝ} (h1 : ‖a‖ ≤ ε) (h2 : ‖b‖ ≤ ε) : ‖a + b‖ ≤ ε :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
theorem cl_add {a b a' b' : Ql p} {ε : ℝ} (h1 : ‖a - a'‖ ≤ ε) (h2 : ‖b - b'‖ ≤ ε) : ‖(a + b) - (a' + b')‖ ≤ ε := by
  rw [add_sub_add_comm]; exact add_le h1 h2
theorem cl_mul {a b a' b' : Ql p} {ε : ℝ} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (h1 : ‖a - a'‖ ≤ ε) (h2 : ‖b - b'‖ ≤ ε) :
    ‖a * b - a' * b'‖ ≤ ε := by
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this]
  refine add_le ?_ ?_
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h2
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb').trans h1
theorem norm_le_of_cl {a b : Ql p} {ε : ℝ} (h1 : ‖a - b‖ ≤ ε) (h2 : ‖b‖ ≤ ε) : ‖a‖ ≤ ε := by
  rw [← sub_add_cancel a b]; exact add_le h1 h2
theorem sum_le {ι : Type} (s : Finset ι) (f : ι → Ql p) {ε : ℝ} (he : 0 ≤ ε) (h : ∀ i ∈ s, ‖f i‖ ≤ ε) : ‖∑ i ∈ s, f i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem aeval_norm {Y : Type} (P : MvPolynomial Y (Ol p)) (pt : Y → Ql p) (hp : ∀ y, ‖pt y‖ ≤ 1) :
    ‖MvPolynomial.aeval pt P‖ ≤ 1 := by
  let pt' : Y → Ol p := fun y => ⟨pt y, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hp y)⟩
  have : MvPolynomial.aeval pt P = algebraMap (Ol p) (Ql p) (MvPolynomial.eval pt' P) := by
    rw [MvPolynomial.aeval_def]
    exact (MvPolynomial.eval₂_comp_left (algebraMap (Ol p) (Ql p)) (RingHom.id _) pt' P).symm
  rw [this]; exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (MvPolynomial.eval pt' P).2
end UltrametricAevalNorm
end AutomorphicCohomology
end
end
section
open AutomorphyLiftingStatement (Ol Ql mem_padicClosureIntegers_iff_norm_le_one₂)
open Classicality (ApH)
noncomputable section
namespace AutomorphicCohomology
namespace EigenvalueNormCloseness
open UltrametricAevalNorm
variable {p : ℕ} [Fact p.Prime]
theorem pow_cl {T : Type} [CommRing T] {K : ℕ} {x : T → Ql p} (hx : ApH K x) (G : T) (γ : Ql p) (hG : ‖x G - γ‖ ≤ ‖(p : Ql p)‖ ^ K)
    (hγ : ‖γ‖ ≤ 1) : ∀ n : ℕ, ‖x (G ^ n) - γ ^ n‖ ≤ ‖(p : Ql p)‖ ^ K
  | 0 => by simpa using hx.2.1
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact tri ((hx.2.2 _ _).2) (cl_mul (hx.1 _) hγ (pow_cl hx G γ hG hγ n) hG)
theorem poly_cl {E' : LocalLiftingRing.Cf p} [Algebra (LocalLiftingRing.OE E') (Ol p)] {T : Type} [CommRing T] [Algebra (LocalLiftingRing.OE E') T] {K : ℕ} {x : T → Ql p}
    {Y : Type} (u : Y → T) (htoQ : ∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) (hx : ApH K x)
    (hxo : ∀ o, ‖x (algebraMap (LocalLiftingRing.OE E') T o) - o‖ ≤ ‖(p : Ql p)‖ ^ K) (P : MvPolynomial Y (LocalLiftingRing.OE E')) :
    ‖x (MvPolynomial.aeval u P) - MvPolynomial.aeval (fun y => x (u y)) (MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) P)‖ ≤
      ‖(p : Ql p)‖ ^ K := by
  have he : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ K := pow_nonneg (norm_nonneg _) _
  induction P using MvPolynomial.induction_on with
  | C o =>
    rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
    have := hxo o
    rw [← htoQ o] at this
    exact this
  | add P Q hP hQ =>
    rw [map_add, map_add, map_add]
    exact tri ((hx.2.2 _ _).1) (cl_add hP hQ)
  | mul_X P y hP =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    exact tri ((hx.2.2 _ _).2) (cl_mul (hx.1 _) (hx.1 _) hP (by simpa using he))
theorem approximateHomEstimate_holds : IwahoriHyperspecialStatements.ApproximateHomEstimate := by
  intro p _ E' _ T _ _ K x Y u g ξ G γ N₁ n β Qo htoQ hx hxo hG hγ hb
  have he : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ K := pow_nonneg (norm_nonneg _) _
  have hγN : ‖γ ^ N₁‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hγ
  have hA : ∀ i, ‖MvPolynomial.aeval (fun y => x (u y)) (MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo i))‖ ≤ 1 :=
    fun i => aeval_norm _ _ fun y => hx.1 _
  have hc : ∀ i, ‖x g * (x ξ * γ ^ N₁ * MvPolynomial.aeval (fun y => x (u y))
      (MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo i)))‖ ≤ ‖(p : Ql p)‖ ^ K := by
    intro i
    have h1 : ‖x (ξ * G ^ N₁) - x ξ * γ ^ N₁‖ ≤ ‖(p : Ql p)‖ ^ K :=
      tri ((hx.2.2 _ _).2) (cl_mul (hx.1 _) hγN (by simpa using he) (pow_cl hx G γ hG hγ N₁))
    have h2 := tri ((hx.2.2 _ _).2) (cl_mul (hx.1 _) (hA i) h1 (poly_cl u htoQ hx hxo (Qo i)))
    have hB : ‖x ξ * γ ^ N₁ * MvPolynomial.aeval (fun y => x (u y))
        (MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo i))‖ ≤ 1 := by
      rw [norm_mul, norm_mul]
      exact mul_le_one₀ (mul_le_one₀ (hx.1 _) (norm_nonneg _) hγN) (norm_nonneg _) (hA i)
    have h0 : ‖x g - x g‖ ≤ ‖(p : Ql p)‖ ^ K := by rw [sub_self, norm_zero]; exact he
    have h3 := tri ((hx.2.2 g _).2) (cl_mul (hx.1 g) hB h0 h2)
    rw [norm_sub_rev] at h3
    exact norm_le_of_cl h3 (hb i)
  have heq : x g * x ξ * γ ^ N₁ * MvPolynomial.aeval (fun y => x (u y))
      (∑ i, MvPolynomial.C (β i) * MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo i)) =
      ∑ i, (β i : Ql p) * (x g * (x ξ * γ ^ N₁ * MvPolynomial.aeval (fun y => x (u y))
        (MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo i)))) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.aeval_C]
    change _ * ((β i : Ql p) * _) = _
    ring
  rw [heq]
  refine sum_le _ _ he fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 (β i).2)).trans (hc i)
end EigenvalueNormCloseness
end AutomorphicCohomology
end
end
section
open AutomorphyLiftingStatement (Ol Ql mem_padicClosureIntegers_iff_norm_le_one₂)
open Classicality (ApH)
open scoped NumberField
noncomputable section
namespace AutomorphicCohomology
namespace IntegralGeneratorCloseness
open UltrametricAevalNorm
variable {p : ℕ} [Fact p.Prime]
theorem int_norm (n : ℤ) : ‖(n : Ql p)‖ ≤ 1 := by
  have := mem_padicClosureIntegers_iff_norm_le_one₂.1 ((n : Ol p)).2
  simpa using this
theorem zero_cl {T : Type} [CommRing T] {K : ℕ} {x : T → Ql p} (hx : ApH K x) : ‖x 0‖ ≤ ‖(p : Ql p)‖ ^ K := by
  have := (hx.2.2 0 0).1
  simpa using this
theorem neg_cl {T : Type} [CommRing T] {K : ℕ} {x : T → Ql p} (hx : ApH K x) (a : T) : ‖x (-a) - -x a‖ ≤ ‖(p : Ql p)‖ ^ K := by
  have h1 := (hx.2.2 (-a) a).1
  rw [neg_add_cancel] at h1
  have h2 := zero_cl hx
  have : x (-a) - -x a = (x (-a) + x a - x 0) + x 0 := by ring
  rw [this]
  refine add_le ?_ h2
  rw [norm_sub_rev]; exact h1
theorem int_cl {T : Type} [CommRing T] {K : ℕ} {x : T → Ql p} (hx : ApH K x) : ∀ n : ℤ, ‖x (n : T) - (n : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  have hnat : ∀ n : ℕ, ‖x (n : T) - (n : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
    intro n
    induction n with
    | zero => simpa using zero_cl hx
    | succ n ih =>
      push_cast
      exact tri ((hx.2.2 _ _).1) (cl_add ih hx.2.1)
  intro n
  cases n with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [Int.cast_negSucc, Int.cast_negSucc]
    have := neg_cl hx ((n + 1 : ℕ) : T)
    refine tri this ?_
    rw [← neg_sub', norm_neg]
    have := hnat (n + 1)
    rw [norm_sub_rev] at this ⊢
    simpa [neg_sub_neg, norm_sub_rev] using this
theorem ringHom_aeval_int {A B σ : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : σ → A) (P : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval t P) = MvPolynomial.aeval (fun i => f (t i)) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _
def gp (N ℓ : ℕ) : MvPolynomial ℕ ℤ := (∏ i ∈ Finset.Icc 1 N, ((ℓ : MvPolynomial ℕ ℤ) ^ i - 1)) * UnitarySimilitudeShimura.CC.Pres N ℓ
theorem genericElement_eq_aeval {A : Type} [CommRing A] (N ℓ : ℕ) (t : ℕ → A) : WeightedShifting.heckeResultantGenericElement N ℓ t = MvPolynomial.aeval t (gp N ℓ) := by
  simp [WeightedShifting.heckeResultantGenericElement, gp, map_mul, map_prod, map_sub, map_pow, map_natCast]
theorem norm_aeval_int_le_one {σ : Type} (a : σ → Ql p) (ha : ∀ i, ‖a i‖ ≤ 1) (P : MvPolynomial σ ℤ) : ‖MvPolynomial.aeval a P‖ ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C n => simpa using int_norm (p := p) n
  | add P Q hP hQ => rw [map_add]; exact add_le hP hQ
  | mul_X P y hP => rw [map_mul, norm_mul, MvPolynomial.aeval_X]; exact mul_le_one₀ hP (norm_nonneg _) (ha y)
theorem lipschitz_norm_aeval_int_sub_le {σ : Type} {ε : ℝ} (he : 0 ≤ ε) (a b : σ → Ql p) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hab : ∀ i, ‖a i - b i‖ ≤ ε) (P : MvPolynomial σ ℤ) : ‖MvPolynomial.aeval a P - MvPolynomial.aeval b P‖ ≤ ε := by
  induction P using MvPolynomial.induction_on with
  | C n => simpa using he
  | add P Q hP hQ => rw [map_add, map_add]; exact cl_add hP hQ
  | mul_X P y hP =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact cl_mul (norm_aeval_int_le_one a ha P) (hb y) hP (hab y)
theorem norm_map_aeval_sub_aeval_le {T σ : Type} [CommRing T] {K : ℕ} {x : T → Ql p} (hx : ApH K x) (t : σ → T) (P : MvPolynomial σ ℤ) :
    ‖x (MvPolynomial.aeval t P) - MvPolynomial.aeval (fun i => x (t i)) P‖ ≤ ‖(p : Ql p)‖ ^ K := by
  have he : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ K := pow_nonneg (norm_nonneg _) _
  induction P using MvPolynomial.induction_on with
  | C n => simpa using int_cl hx n
  | add P Q hP hQ => rw [map_add, map_add]; exact tri ((hx.2.2 _ _).1) (cl_add hP hQ)
  | mul_X P y hP =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact tri ((hx.2.2 _ _).2) (cl_mul (hx.1 _) (hx.1 _) hP (by simpa using he))
theorem prod_cl {T ι : Type} [CommRing T] {K : ℕ} {x : T → Ql p} (hx : ApH K x) (F : Finset ι) (f : ι → T) (g : ι → Ql p)
    (hg : ∀ i, ‖g i‖ ≤ 1) (h : ∀ i ∈ F, ‖x (f i) - g i‖ ≤ ‖(p : Ql p)‖ ^ K) :
    ‖x (∏ i ∈ F, f i) - ∏ i ∈ F, g i‖ ≤ ‖(p : Ql p)‖ ^ K := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hx.2.1
  | insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hn : ‖∏ i ∈ F, g i‖ ≤ 1 := by rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hg i
    exact tri ((hx.2.2 _ _).2) (cl_mul (hx.1 _) hn (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
variable [IwahoriModel.Rank]
theorem genericElementApproximation_holds : IwahoriHyperspecialStatements.GenericElementApproximation := by
  intro E _ _ p _ S ℓ T _ K x s hℓ hx
  have he : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ K := pow_nonneg (norm_nonneg _) _
  refine ⟨?_, UltrametricAevalNorm.aeval_norm _ _ fun y => hx.1 _⟩
  have hfin : {w : AdelicSymplecticBasics.Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}.Finite := ArithmeticGroupCohomology.SiegelIntegralityBlocks.finite_over hℓ.ne_zero
  have hu : ∀ w i, ‖MvPolynomial.aeval (fun y => x (s y)) (WeightedShifting.tu p (2 * IwahoriModel.Rank.r) S w i)‖ ≤ 1 :=
    fun w i => UltrametricAevalNorm.aeval_norm _ _ fun y => hx.1 _
  have ht : ∀ w i, ‖x (IwahoriHyperspecialStatements.tT S s w i) - MvPolynomial.aeval (fun y => x (s y)) (WeightedShifting.tu p (2 * IwahoriModel.Rank.r) S w i)‖ ≤
      ‖(p : Ql p)‖ ^ K := by
    intro w i
    unfold IwahoriHyperspecialStatements.tT WeightedShifting.tu
    split_ifs
    · simpa using hx.2.1
    · simpa using he
    · simpa using zero_cl hx
  have key : ∀ w, (MvPolynomial.aeval fun y => x (s y)) ((MvPolynomial.aeval (WeightedShifting.tu p (2 * IwahoriModel.Rank.r) S w)) (gp (2 * IwahoriModel.Rank.r) ℓ)) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval (fun y => x (s y)) (WeightedShifting.tu p (2 * IwahoriModel.Rank.r) S w i)) (gp (2 * IwahoriModel.Rank.r) ℓ) :=
    fun w => ringHom_aeval_int (MvPolynomial.aeval (R := Ol p) fun y => x (s y)).toRingHom (WeightedShifting.tu p (2 * IwahoriModel.Rank.r) S w) (gp _ ℓ)
  rw [IwahoriHyperspecialStatements.gT, WeightedShifting.gen, finprod_mem_eq_finite_toFinset_prod _ hfin, finprod_mem_eq_finite_toFinset_prod _ hfin, map_prod]
  refine prod_cl hx _ _ _ (fun w => ?_) fun w _ => ?_
  · rw [genericElement_eq_aeval]
    erw [key w]
    exact norm_aeval_int_le_one _ (hu w) _
  · rw [genericElement_eq_aeval, genericElement_eq_aeval]
    erw [key w]
    exact tri (norm_map_aeval_sub_aeval_le hx _ _) (lipschitz_norm_aeval_int_sub_le he _ _ (fun i => hx.1 _) (hu w) (ht w) _)
end IntegralGeneratorCloseness
end AutomorphicCohomology
end
end
section
open scoped Classical
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ol Ql)
open Classicality (scQ)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeActionBaseChange
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem zQ_scQ_eq_smul {G : Type} [Group G] (c : Ql p) (z : MonoidAlgebra ℚ G) :
    complexGroupAlgebraImage ι (scQ c z) = ι c • MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) z := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext m
  show (complexGroupAlgebraImage ι (scQ c z)).coeff m = (ι c • MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) z).coeff m
  have e1 : (scQ c z).coeff m = c * (z.coeff m : Ql p) := by
    rw [scQ, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h]; simp
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_mapRingHom, complexGroupAlgebraImage, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq', smul_eq_mul, eq_ratCast, ← map_ratCast ι, ← map_mul, ← e1]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero]

theorem act_map {G : Type} [Group G] (ρ : Rp G) (z : MonoidAlgebra ℚ G) (y : ρ.Y) :
    ρ.π.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) z) y = z.coeff.sum fun g c => (c : ℂ) • ρ.π g y := by
  have e : (MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) z).coeff = z.coeff.mapRange (Rat.castHom ℂ) (map_zero _) := by
    ext m; simp
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, e,
    Finsupp.sum_mapRange_index (h := fun a (b : ℂ) => b • ρ.π a) (fun _ => zero_smul _ _)]
  simp [Finsupp.sum, LinearMap.sum_apply]

theorem ideal_kill {G : Type} [Group G] (ρ : Rp G) (K : Subgroup G) {y : ρ.Y} (hy : ∀ k ∈ K, ρ.π k y = y)
    {x : MonoidAlgebra ℚ G} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv ℚ K).ideal) :
    ρ.π.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) x) y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h1 : ((ArithmeticGroupCohomology.Level.triv ℚ K).χ k).val = 1 := rfl
    simp [h1, MonoidAlgebra.mapRingHom_single, hy k.1 k.2]
  | zero => simp
  | add x x' _ _ h h' => rw [map_add, map_add, LinearMap.add_apply, h, h', add_zero]
  | smul b x _ h => rw [smul_eq_mul, map_mul, map_mul, Module.End.mul_apply, h, map_zero]

theorem act_eq {G : Type} [Group G] (ρ : Rp G) (K : Subgroup G) {y : ρ.Y} (hy : ∀ k ∈ K, ρ.π k y = y)
    {x x' : MonoidAlgebra ℚ G} (hx : x - x' ∈ (ArithmeticGroupCohomology.Level.triv ℚ K).ideal) :
    ρ.π.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) x) y =
      ρ.π.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) x') y := by
  have := ideal_kill ρ K hy hx
  rwa [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at this

theorem op_zero {G : Type} [Group G] {K : Subgroup G} {T : Type} [CommRing T] [Algebra ℚ T]
    (a : (ArithmeticGroupCohomology.Level.triv ℚ K).Act T) : a.op 0 ∈ (ArithmeticGroupCohomology.Level.triv ℚ K).ideal := by
  have h := a.add 0 0
  rw [add_zero] at h
  have e : a.op 0 = -(a.op 0 - (a.op 0 + a.op 0)) := by abel
  rw [e]; exact neg_mem h

theorem act_alg {G : Type} [Group G] (ρ : Rp G) (s : ℚ) (y : ρ.Y) :
    ρ.π.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) (algebraMap ℚ (MonoidAlgebra ℚ G) s)) y = (s : ℂ) • y := by
  simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.mapRingHom_single]

theorem act_mul_alg {G : Type} [Group G] (ρ : Rp G) (K : Subgroup G) {y : ρ.Y} (hy : ∀ k ∈ K, ρ.π k y = y)
    {T : Type} [CommRing T] [Algebra ℚ T] (a : (ArithmeticGroupCohomology.Level.triv ℚ K).Act T) (t : T) (s : ℚ) :
    ρ.π.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) (a.op (t * algebraMap ℚ T s))) y =
      (s : ℂ) • ρ.π.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) (a.op t)) y := by
  rw [act_eq ρ K hy (a.mul t (algebraMap ℚ T s)), map_mul, map_mul, Module.End.mul_apply,
    act_eq ρ K hy (a.alg s), act_alg, LinearMap.map_smul]

end HeckeActionBaseChange
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
open Classicality (IwahoriHeckeIdentityData scQ cfT)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace EigenvaluesAwayFromPlace
variable [Rank]
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem changeScalars_eq_mapRingHom {G : Type} [Monoid G] (z : MonoidAlgebra (Ql p) G) : complexGroupAlgebraImage ι z = MonoidAlgebra.mapRingHom G ι.toRingHom z := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext m
  show (complexGroupAlgebraImage ι z).coeff m = (MonoidAlgebra.mapRingHom G ι.toRingHom z).coeff m
  rw [MonoidAlgebra.coeff_mapRingHom, complexGroupAlgebraImage, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero]

theorem zQ_dbl_eq_dbl {H : Type} [Group H] (K : Subgroup H) (t : H) (hf : (UnitaryTraceComparison.dc K t).Finite) :
    complexGroupAlgebraImage ι (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id H) K t) = ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) K t := by
  rw [changeScalars_eq_mapRingHom]
  unfold ArithmeticGroupCohomology.dbl
  rw [DoubleCosetOrbitIsotypic.orbit_quotient_eq_doubleCoset, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.mapRingHom_single, map_one]

theorem mem_prod {E : Fld} [NumberField E] [IsCMField E] {J : LocalLevelFamily E} {w : Pl E}
    (hw : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (hc : J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) {j}
    (hj : IsLocalUnitaryEmbedding w j) {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) : j k ∈ unitaryProductLevel₂ J :=
  Subgroup.mem_iInf.2 fun t => by
    show unitaryLocalComponent t (j k) ∈ J t
    by_cases e : t = w
    · subst e; rw [hj.self, hw]; exact hk
    by_cases e' : t = cP w
    · subst e'; rw [hc]; exact SplitPairComponents.component_conjPlace_mem_integralGL (by rw [hj.self]; exact hk)
    rw [hj.other k t e e']; exact one_mem _

theorem fixed {E : Fld} [NumberField E] [IsCMField E] {J : LocalLevelFamily E} {w : Pl E}
    (hw : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (hc : J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) {j}
    (hj : IsLocalUnitaryEmbedding w j) {σ : Rp (GLv (Fin (2 * Rank.r)) w)} {y : σ.Y} (hy : IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) j σ y) :
    ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), σ.π u y = y := by
  intro u hu
  have h1 : ((Level.triv ℂ (unitaryProductLevel₂ J)).χ ⟨j u, mem_prod hw hc hj hu⟩).val = 1 := rfl
  rw [hy u (mem_prod hw hc hj hu), h1, one_smul]

theorem eig_off {E : Fld} [NumberField E] [IsCMField E] {w : Pl E} {σ : Rp (GLv (Fin (2 * Rank.r)) w)} (hg : σ.Good)
    (hs : σ.Sph) {n : ℕ} (hn : n ≤ 2 * Rank.r) {y : σ.Y} (hy : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), σ.π u y = y) :
    σ.π.asAlgebraHom (complexGroupAlgebraImage ι (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) n))) y =
      UnitaryTraceFormula.ev w (2 * Rank.r) n (AutomorphicTensorProduct.sat σ) • y := by
  rw [zQ_dbl_eq_dbl ι _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _), DoubleCosetOrbitIsotypic.act_dbl σ _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)]
  exact UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul hg hs hn hy

end EigenvaluesAwayFromPlace
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open Classicality (IwahoriHeckeIdentityData scQ cfT)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace EigenvaluesAtIwahoriPlace
variable [Rank]
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem iwahori_le_maximalCompact₄ {E : Fld} [NumberField E] (v : Pl E) (n : ℕ) : AutomorphicRepresentationsGL.Iw v n ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem hp_coeff {E : Fld} [NumberField E] [IsCMField E] (N : ℕ) (v : Pl E) (s : Multiset ℂ) (hc : Multiset.card s = N) (e : ℕ) :
    (UnitaryTraceFormula.NormalizedHeckePolynomial N v s).coeff e = if e ≤ N then
      (-1) ^ (N - e) * (s.map fun α => (SymplecticTransfer.qv v : ℂ) ^ (((N : ℂ) - 1) / 2) * α).esymm (N - e) else 0 := by
  have h : UnitaryTraceFormula.NormalizedHeckePolynomial N v s =
      ((s.map fun α => (SymplecticTransfer.qv v : ℂ) ^ (((N : ℂ) - 1) / 2) * α).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]; rfl
  split_ifs with he
  · rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa [hc] using he), Multiset.card_map, hc]
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [h, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hc]; omega

theorem eig_v {E : Fld} [NumberField E] [IsCMField E] {v : Pl E} {a eK} {r : ℕ} {h h' : Fin r → _} {e : ℕ}
    (hI : IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e) {σ : Rp (GLv (Fin (2 * Rank.r)) v)} (hg : σ.Good) (hs : σ.Sph)
    (hc : Multiset.card (AutomorphicTensorProduct.sat σ) = 2 * Rank.r) {y : σ.Y} (hy : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), σ.π u y = y)
    (c : Ql p) (i : ℕ) :
    σ.π.asAlgebraHom (complexGroupAlgebraImage ι (scQ c (a.op (cfT (2 * Rank.r) i)))) y =
      ι (c * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial (2 * Rank.r) v (AutomorphicTensorProduct.sat σ)).coeff i)) • y := by
  have hyI : ∀ u ∈ AutomorphicRepresentationsGL.Iw v (2 * Rank.r), σ.π u y = y := fun u hu => hy u (iwahori_le_maximalCompact₄ v _ hu)
  rw [HeckeActionBaseChange.zQ_scQ_eq_smul, map_smul, LinearMap.smul_apply, map_mul, RingEquiv.apply_symm_apply, hp_coeff _ v _ hc]
  split_ifs with hi
  · have e1 : cfT (2 * Rank.r) i = MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin (2 * Rank.r)) ℚ (2 * Rank.r - i)) *
        algebraMap ℚ _ ((-1) ^ (2 * Rank.r - i)) := by
      rw [cfT, if_pos hi, map_pow, map_neg, map_one]
      exact mul_comm _ _
    rw [e1, HeckeActionBaseChange.act_mul_alg σ _ hyI, HeckeActionBaseChange.act_map, (hI.2.2.2.1 _ (Nat.sub_le _ _)).2.2 σ hg hs y hy, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  · rw [cfT, if_neg hi, HeckeActionBaseChange.ideal_kill σ _ hyI (HeckeActionBaseChange.op_zero a), smul_zero, mul_zero, zero_smul]

end EigenvaluesAtIwahoriPlace
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HyperspecialEigensystem
variable [Rank]

theorem eigK : IwahoriHyperspecialStatements.HyperspecialEigenvalues := by
  intro E _ _ p _ ι S₀ S J v l c a eK r h h' e P hS hv hJv hJc hI hCoh hSphIn hoff hiso
  have hN : 0 < 2 * Rank.r := by have := Rank.pos; omega
  have Lc := fun w (sph : (P.loc w).Sph) =>
    (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E (2 * Rank.r) w hN (P.loc w) (LocalHarmonicAnalysis.locAll.1 E _ P w).1.1).2.2.2.2.2.2.2 sph
  have good : ∀ w, (P.loc w).Good := fun w => (LocalHarmonicAnalysis.locAll.1 E _ P w).1.1
  have hvS : v ∈ S := hS.sub hv
  have hcv : cP v ≠ v := (hS.split v hvS).1
  have hK1 : IwahoriHyperspecialStatements.lvK J v v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := Function.update_self _ _ _
  have hK2 : IwahoriHyperspecialStatements.lvK J v (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) := by
    rw [IwahoriHyperspecialStatements.lvK, Function.update_of_ne hcv, hJc]
  have offK : ∀ w ∉ S, IwahoriHyperspecialStatements.lvK J v w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := fun w hw => by
    rw [IwahoriHyperspecialStatements.lvK, Function.update_of_ne (fun e => hw (by rw [e]; exact hvS)), hS.off w hw]
  have offC : ∀ w ∉ S, cP w ∉ S := fun w hw hc => hw (by have := (hS.split _ hc).2; rwa [UnitaryLift.conjPlace_conjPlace₆] at this)
  have sphv : (P.loc v).Sph := by
    obtain ⟨j, hj, -⟩ := IwahoriModel.VC.localUnitaryEmbedding_exists _ v hcv
    obtain ⟨y, hy0, hy⟩ := hiso v j (Or.inl rfl) hcv hj
    exact ⟨y, hy0, EigenvaluesAwayFromPlace.fixed hK1 hK2 hj hy⟩
  refine ⟨sphv, fun x j y hj hy => ?_⟩
  rcases x with ⟨⟨w, hwS, hcw⟩, n⟩ | i
  · have fx := EigenvaluesAwayFromPlace.fixed (offK w hwS) (offK _ (offC w hwS)) hj hy
    have := EigenvaluesAwayFromPlace.eig_off ι (good w) (hoff w hwS) (Nat.lt_succ_iff.1 n.2) fx
    exact this.trans (by rw [Classicality.scaledHeckeEigenvalues, Sum.elim_inl, RingEquiv.apply_symm_apply]; rfl)
  · have fx := EigenvaluesAwayFromPlace.fixed hK1 hK2 hj hy
    exact EigenvaluesAtIwahoriPlace.eig_v ι hI (good v) sphv (Lc v sphv).1 fx c i

end HyperspecialEigensystem

theorem hyperspecialEigenvalues_holds [Rank] : IwahoriHyperspecialStatements.HyperspecialEigenvalues := HyperspecialEigensystem.eigK

end AutomorphicCohomology

end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace AutomorphicCohomology
open SpanSaturation

theorem dualBasisPolynomialDecomposition_holds : IwahoriHyperspecialStatements.DualBasisPolynomialDecomposition := by
  intro p _ E _ k σ Q fd hQ
  classical
  have h : Cpt E := hQ
  let C : Finset (Ol p) := Q.support.image (fun m => Q.coeff m)
  have := BaerCriterionValuationRing.isPrincipalIdealRing_integers₃ fd
  have := SaturationFiniteTorsionFree.satFin h fd C
  have := SaturationFiniteTorsionFree.saturation_isTorsionFree h C
  obtain ⟨n, B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := OE E) (M := Sat E C)
  have hc : ∀ m, Q.coeff m ∈ Sat E C := fun m => by
    by_cases hm : m ∈ Q.support
    · exact mem_sat C (Finset.mem_image_of_mem _ hm)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem _
  obtain ⟨ρ, hρ⟩ := SaturationRetraction.retr fd k n (fun j => ((B j : Sat E C) : Ol p)) (SaturationFiniteTorsionFree.indep h C B k)
  refine ⟨n, fun j => ((B j : Sat E C) : Ol p), fun j => ∑ m ∈ Q.support,
    MvPolynomial.monomial m (B.repr ⟨Q.coeff m, hc m⟩ j), ρ, ?_, hρ⟩
  ext m
  have hco : ∀ j, MvPolynomial.coeff m (∑ m' ∈ Q.support,
      MvPolynomial.monomial m' (B.repr ⟨Q.coeff m', hc m'⟩ j)) = B.repr ⟨Q.coeff m, hc m⟩ j := by
    intro j
    rw [CompatibilityTheory.MvPolynomial.coeff_sum]
    simp only [CompatibilityTheory.MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · have h0 : (⟨Q.coeff m, hc m⟩ : Sat E C) = 0 :=
        Subtype.ext (CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm)
      rw [h0, map_zero, Finsupp.zero_apply]
  have e := congrArg Subtype.val (B.sum_repr ⟨Q.coeff m, hc m⟩)
  rw [Submodule.coe_sum] at e
  simp only [Submodule.coe_smul, Algebra.smul_def] at e
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_map, hco]
  conv_lhs => rw [← e]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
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
namespace HypercohomologyNormStatements
def RelativeAnnihilatorKillsComplex : Prop := ∀ (T Γ Y : Type) [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (I : Ideal T) (j : ℕ),
  IntegralDuality.Kills I (IntegralDuality.Hrel 𝒜 ℬ N j) → IntegralDuality.Kills I (ComplexCohomology (cyC 𝒜 ℬ N) j)
def NormBd : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  ∀ (n : ℕ) (a : FiniteCoefficientModule A P.Δ), (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ (j : ℕ) (y : 𝒬.T J n),
    (∀ x' : ComplexCohomology (cyC (bdG L m) IntegralDuality.InvariantDownwardFamily.emp (indRep P (Pk.ℰ.F n) a)) j,
      (C (algebraMap (𝒬.T J n) (𝒬.R J n) y) : MvPolynomial σ (𝒬.R J n)) • x' = 0) →
    ∀ x : ComplexCohomology (cyC (bdG L m) IntegralDuality.InvariantDownwardFamily.emp (indRep P (Pk.𝒟.F n) a)) j,
      (C ((Fintype.card (NormFunctor.WQ q m) : 𝒬.WeylInvariantLevelRing J n) * 𝒬.tW J n y) : MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) • x = 0
def FlagStabiliserAnnihilation : Prop := ∀ m q D : ℕ, ∃ N : ℕ, ForallGLData fun L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => m' = m → q' = q →
  Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ D → ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m' (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ k ≥ k₀, ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) → ∀ (Ac : (WeightedShifting.hyperspecialAwayLevel l m' (Sn n)).Act (WeightedShifting.HeckeRingGLAwayS l m' (Sn n))), WeightedShifting.IsSphG l Ac →
    ∀ t : MvPolynomial (WeightedShifting.IxG m' (Sn n)) (OE E), (∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') → ∀ j ≤ D,
      t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m' (Sn n)) (WeightedShifting.HeckeCohomologyGL l Ac (WeightedShifting.cong m' (Sn n) mm ⊓ AutomorphicCohomology.standardParabolic L m' s) k j)) →
    ∀ F : Finset (Submodule L (Fin m' → L)), F.Nonempty → (∀ W ∈ F, W ≠ ⊤ ∧ W ≠ ⊥) → (∀ W ∈ F, ∀ W' ∈ F, W ≤ W' ∨ W' ≤ W) →
    ∀ j, IntegralDuality.Kills (Ideal.span {(C (algebraMap (𝒬.T J n) (𝒬.R J n) (eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A)))
        (fun x => X (e n x)) t ^ N)) : MvPolynomial σ (𝒬.R J n))})
      (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer (IntegralDuality.stdRep L (Fin m')) (F : Set (Submodule L (Fin m' → L)))).subtype (indRep P (Pk.ℰ.F n) a)) j)
end HypercohomologyNormStatements
end AutomorphicCohomology
end
end
section

open CategoryTheory MvPolynomial
noncomputable section
namespace AutomorphicCohomology
namespace InvariantLatticeNorm
open Classicality ChangeOfWeight
section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  {W : Type} [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)] {ℰ : PrimeToPFunctor A Γ U R} {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W}
  {s : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V} {i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V}
  (hN : IsNorm ℰ 𝒟 s i) (n : ℕ)
include hN
theorem s_i (X : ModuleCat.{0} A) (w : W) (v : ((𝒟.F n).obj X).V) : s n w X (i n X v) = i n X v := by
  obtain ⟨x, hx⟩ := (hN.rng n X (i n X v)).1 ⟨v, rfl⟩
  rw [← hx, map_sum]
  simp only [hN.s_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun _ => rfl
theorem exists_i_eq_sum (X : ModuleCat.{0} A) (v : ((ℰ.F n).obj X).V) : ∃ d, i n X d = ∑ w, s n w X v :=
  (hN.rng n X _).2 ⟨v, rfl⟩
def nm (X : ModuleCat.{0} A) (v : ((ℰ.F n).obj X).V) : ((𝒟.F n).obj X).V := Classical.choose (exists_i_eq_sum hN n X v)
theorem i_nm_eq_sum (X : ModuleCat.{0} A) (v : ((ℰ.F n).obj X).V) : i n X (nm hN n X v) = ∑ w, s n w X v :=
  Classical.choose_spec (exists_i_eq_sum hN n X v)
theorem nm_add (X : ModuleCat.{0} A) (v v' : ((ℰ.F n).obj X).V) : nm hN n X (v + v') = nm hN n X v + nm hN n X v' :=
  hN.inj n X (by rw [i_nm_eq_sum, map_add, i_nm_eq_sum, i_nm_eq_sum]; simp only [map_add, Finset.sum_add_distrib])
theorem normMap_naturality {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v : ((ℰ.F n).obj X).V) :
    nm hN n Y (((ℰ.F n).map f).hom v) = ((𝒟.F n).map f).hom (nm hN n X v) :=
  hN.inj n Y (by rw [i_nm_eq_sum, hN.nat, i_nm_eq_sum, map_sum]; simp only [hN.s_nat])
theorem normMap_equivariant (X : ModuleCat.{0} A) (γ : Γ) (v : ((ℰ.F n).obj X).V) :
    nm hN n X (((ℰ.F n).obj X).ρ γ v) = ((𝒟.F n).obj X).ρ γ (nm hN n X v) :=
  hN.inj n X (by rw [i_nm_eq_sum, hN.rho, i_nm_eq_sum, map_sum]; simp only [hN.s_rho])
theorem nm_smul_i_eq_card_mul_smul (X : ModuleCat.{0} A) (r : InvariantRing (R n) W) (v : ((𝒟.F n).obj X).V) :
    nm hN n X (InvariantRing.val _ W r • i n X v) = ((Fintype.card W : InvariantRing (R n) W) * r) • v := by
  apply hN.inj n X
  rw [i_nm_eq_sum, hN.lin]
  simp only [hN.s_smul, s_i hN n]
  have hr : ∀ w : W, w • InvariantRing.val _ W r = InvariantRing.val _ W r := fun w => r.2 w
  simp only [hr, Finset.sum_const, Finset.card_univ, map_mul, map_natCast, mul_smul]
  exact (Nat.cast_smul_eq_nsmul (R n) _ _).symm
end
end InvariantLatticeNorm
end AutomorphicCohomology
end
end
section

open CategoryTheory MvPolynomial
noncomputable section
namespace AutomorphicCohomology
namespace EigenvalueNormEstimate
open Classicality ChangeOfWeight InvariantLatticeNorm
set_option linter.unusedVariables false
section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (a : FiniteCoefficientModule A P.Δ)
theorem C_smul_val {R' : Type} [CommRing R'] (F : ModuleCat.{0} A ⥤ Rep.{0} R' Γ) (r : R') (f : Ind P F a) (g : 𝒢) :
    (show IndS P F a from ((C r : MvPolynomial σ R') • f)).1 g = r • (show IndS P F a from f).1 g := by
  show (indA P F a (C r) f).1 g = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl
variable {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  {W : Type} [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)] {ℰ : PrimeToPFunctor A Γ U R} {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W}
  {s : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V} {i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V}
  (hN : IsNorm ℰ 𝒟 s i) (n : ℕ)
def iS (f : IndS P (𝒟.F n) a) : IndS P (ℰ.F n) a :=
  ⟨fun g => i n (ModuleCat.of A a.X) (f.1 g), fun k hk g => by
    have e := hN.nat n (ModuleCat.ofHom (a.act ⟨k, P.le k hk⟩)) (f.1 (g * k))
    show ((ℰ.F n).map (ModuleCat.ofHom (a.act _))).hom (i n _ (f.1 (g * k))) = i n _ (f.1 g)
    rw [← e]
    exact congrArg _ (f.2 k hk g)⟩
def nS (f : IndS P (ℰ.F n) a) : IndS P (𝒟.F n) a :=
  ⟨fun g => nm hN n (ModuleCat.of A a.X) (f.1 g), fun k hk g => by
    have e := normMap_naturality hN n (ModuleCat.ofHom (a.act ⟨k, P.le k hk⟩)) (f.1 (g * k))
    show ((𝒟.F n).map (ModuleCat.ofHom (a.act _))).hom (nm hN n _ (f.1 (g * k))) = nm hN n _ (f.1 g)
    rw [← e]
    exact congrArg _ (f.2 k hk g)⟩
def uI : (indRep P (𝒟.F n) a).V →+ (indRep P (ℰ.F n) a).V where
  toFun f := (iS P a hN n f : IndS P (ℰ.F n) a)
  map_zero' := Subtype.ext (funext fun g => map_zero (i n (ModuleCat.of A a.X)))
  map_add' f f' := Subtype.ext (funext fun g => map_add (i n (ModuleCat.of A a.X)) _ _)
def boundaryCoefficientNorm : (indRep P (ℰ.F n) a).V →+ (indRep P (𝒟.F n) a).V where
  toFun f := (nS P a hN n f : IndS P (𝒟.F n) a)
  map_zero' := Subtype.ext (funext fun g => by
    show nm hN n _ 0 = 0
    exact hN.inj n _ (by rw [i_nm_eq_sum, map_zero]; simp only [map_zero, Finset.sum_const_zero]))
  map_add' f f' := Subtype.ext (funext fun g => nm_add hN n _ _ _)
theorem inducedMap_equivariant (γ : Γ) (f : (indRep P (𝒟.F n) a).V) :
    uI P a hN n ((indRep P (𝒟.F n) a).ρ γ f) = (indRep P (ℰ.F n) a).ρ γ (uI P a hN n f) :=
  Subtype.ext (funext fun g => hN.rho n _ γ _)
theorem vI_equivariant (γ : Γ) (f : (indRep P (ℰ.F n) a).V) :
    boundaryCoefficientNorm P a hN n ((indRep P (ℰ.F n) a).ρ γ f) = (indRep P (𝒟.F n) a).ρ γ (boundaryCoefficientNorm P a hN n f) :=
  Subtype.ext (funext fun g => normMap_equivariant hN n _ γ _)
theorem key (r : InvariantRing (R n) W) (f : (indRep P (𝒟.F n) a).V) :
    boundaryCoefficientNorm P a hN n ((C (InvariantRing.val _ W r) : MvPolynomial σ (R n)) • uI P a hN n f) =
      (C ((Fintype.card W : InvariantRing (R n) W) * r) : MvPolynomial σ (InvariantRing (R n) W)) • f := by
  apply Subtype.ext; funext g
  have h1 := C_smul_val P a (ℰ.F n) (InvariantRing.val _ W r) (uI P a hN n f) g
  have h2 := C_smul_val P a (𝒟.F n) ((Fintype.card W : InvariantRing (R n) W) * r) f g
  exact (congrArg (nm hN n _) h1).trans ((nm_smul_i_eq_card_mul_smul hN n _ r _).trans h2.symm)
end
end EigenvalueNormEstimate
end AutomorphicCohomology
end
end
section

open CategoryTheory MvPolynomial
noncomputable section
namespace AutomorphicCohomology
namespace EigenvalueNormBound₂
open Classicality Classicality.T ChangeOfWeight
set_option linter.unusedVariables false
theorem normBd_holds : HypercohomologyNormStatements.NormBd := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hGL hJ hAt hη hl n a hn j y hE x
  exact CochainAnnihilationTransfer.hcTr (bdG L m) IntegralDuality.InvariantDownwardFamily.emp (EigenvalueNormEstimate.uI P a Pk.hD n) (EigenvalueNormEstimate.inducedMap_equivariant P a Pk.hD n)
    (EigenvalueNormEstimate.boundaryCoefficientNorm P a Pk.hD n) (EigenvalueNormEstimate.vI_equivariant P a Pk.hD n) _ _ (EigenvalueNormEstimate.key P a Pk.hD n (𝒬.tW J n y)) j hE x
end EigenvalueNormBound₂
end AutomorphicCohomology
end
end
