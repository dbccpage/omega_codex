import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.Statements.MiddleDegreeVanishing.Vanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.TwistLemmas
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
variable {F : Fld} [NumberField F] [IsCMField F]
abbrev Spl (S : Finset (Pl F)) : Type := {w : Pl F // w ∉ S ∧ cP w ≠ w}
abbrev IxG (n : ℕ) (S : Finset (Pl F)) : Type := Spl S × Fin (n + 1) × Bool
abbrev HeckeRingGLAwayS (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) : Type := MvPolynomial (IxG n S) (Ol p)
abbrev HeckeRingUnitaryAwayS (p : ℕ) [Fact p.Prime] (N : ℕ) (S : Finset (Pl F)) : Type := MvPolynomial (UnitaryTraceFormula.Ix N S) (Ol p)
abbrev LeviHeckeRing (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)) : Type := MvPolynomial (IxG a S ⊕ IxG b S) (Ol p)
variable (p : ℕ) [Fact p.Prime]
def qu (w : Pl F) : (Ol p)ˣ := if h : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) then h.unit else 1
def tv (n : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) (b : Bool) : HeckeRingGLAwayS p n S :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ n then X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩, b) else 0
def tu (N : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) : HeckeRingUnitaryAwayS p N S :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ N then X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩) else 0
def tw (n : ℕ) (S : Finset (Pl F)) (j : ℤ) : HeckeRingGLAwayS p n S →ₐ[Ol p] HeckeRingGLAwayS p n S :=
  aeval fun x => C (((qu p x.1.1 : (Ol p)ˣ) ^ (if x.2.2 then j * (x.2.1 : ℕ) else -(j * (x.2.1 : ℕ))) : (Ol p)ˣ) : Ol p) * X x
def siegelSatake (n : ℕ) (S : Finset (Pl F)) (j : ℤ) : HeckeRingUnitaryAwayS p (2 * n) S →ₐ[Ol p] HeckeRingGLAwayS p n S :=
  (tw p n S j).comp (aeval fun x => ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
    if a + b = (x.2 : ℕ) then C ((qu p x.1.1 : Ol p) ^ (a * (n - b))) * tv p n S x.1.1 a true * tv p n S (cP x.1.1) b false
    else 0)
def parabolicSatake (a b : ℕ) (S : Finset (Pl F)) : HeckeRingGLAwayS p (a + b) S →ₐ[Ol p] LeviHeckeRing p a b S :=
  aeval fun x => ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
    if i + j = (x.2.1 : ℕ) then C ((qu p x.1.1 : Ol p) ^ (if x.2.2 then i * (b - j) else (a - i) * j)) *
      rename Sum.inl (tv p a S x.1.1 i x.2.2) * rename Sum.inr (tv p b S x.1.1 j x.2.2) else 0
def heckeResultantGenericElement {T : Type} [CommRing T] (N ℓ : ℕ) (t : ℕ → T) : T :=
  (∏ i ∈ Finset.Icc 1 N, ((ℓ : T) ^ i - 1)) * MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres N ℓ)
def gen (N : ℕ) (S : Finset (Pl F)) (ℓ : ℕ) : HeckeRingUnitaryAwayS p N S := ∏ᶠ w ∈ {w : Pl F | (ℓ : 𝓞 F) ∈ w.asIdeal}, heckeResultantGenericElement N ℓ (tu p N S w)
variable (ι : Ql p ≃+* ℂ)
structure GPt (E₀ : Fld) (N : ℕ) (S : Finset (Pl F)) where
  b : UnitaryTraceFormula.Ix N S → Ol p
  lam : Pl F → Multiset ℂ
  r : Rep N (Ol p)
  ev : UnitaryTraceFormula.IsEv ι lam b
  at' : UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) lam r
def galoisPointVanishingIdeal {E₀ : Fld} {N : ℕ} {S : Finset (Pl F)} {J : Type} (x : J → GPt p ι E₀ N S) : Ideal (HeckeRingUnitaryAwayS p N S) :=
  ⨅ j, RingHom.ker (MvPolynomial.eval (x j).b)
def IsUnramifiedFamilyOutside {E₀ : Fld} {N : ℕ} {S : Finset (Pl F)} {J : Type} (x : J → GPt p ι E₀ N S) : Prop :=
  ∀ j (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → Unram F v.P (x j).r
def gI {N : ℕ} {S : Finset (Pl F)} (ℓ : ℕ) (I : Ideal (HeckeRingUnitaryAwayS p N S)) : Ideal (HeckeRingUnitaryAwayS p N S) :=
  Ideal.span {(p : HeckeRingUnitaryAwayS p N S) * gen p N S ℓ} * I
def hyperspecialAwayLevel (n : ℕ) (S : Finset (Pl F)) : Level (Ol p) (GLa F n) :=
  Level.triv _ (prodGL fun w => if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin n))
def cong (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) : Subgroup (GLq F n) :=
  ⨅ w ∈ S, (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)).comap ((ArithmeticGroupCohomology.localComponentGL w).comp (rationalToAdelicGL₅ F n))
def IsSphG {n : ℕ} {S : Finset (Pl F)} (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) : Prop :=
  ∀ x : IxG n S, a.op (X x) - dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
    (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹) ∈ (hyperspecialAwayLevel p n S).ideal
abbrev Ok (k : ℕ) : Type := Ol p ⧸ Ideal.span {(p : Ol p) ^ k}
abbrev HeckeCohomologyGL {n : ℕ} {S : Finset (Pl F)} (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (Γ : Subgroup (GLq F n)) (k q : ℕ) :=
  AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) Γ (Ok p k)) ((rationalToAdelicGL₅ F n).comp Γ.subtype) q
end WeightedShifting
namespace WeightedShifting
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
def TGn (n : ℕ) : Prop := ∀ d B : ℕ, ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad →
  MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∀ (σ : Finset ℕ) (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p a → ∃ (J : Type) (_ : Fintype J)
    (x : J → GPt p ι E₀ (2 * n) S), ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N).map (siegelSatake p n S 0))
      (HeckeCohomologyGL p a (cong n S m ⊓ AutomorphicCohomology.standardParabolic F n σ) k q)
def TwK : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F))
  (m : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k q : ℕ) (j : ℤ) (I : Ideal (HeckeRingGLAwayS p n S)),
  UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  Γ ≤ cong n S m → IsSphG p a → Kills I (HeckeCohomologyGL p a Γ k q) → Kills (I.map (tw p n S j)) (HeckeCohomologyGL p a Γ k q)
def FamProd : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (a b : ℕ)
  (S : Finset (Pl F)), 0 < a → 0 < b → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∃ j₁ j₂ : ℤ, ∀ (ℓ : ℕ) (J₁ J₂ : Type)
  [Fintype J₁] [Fintype J₂] (x₁ : J₁ → GPt p ι E₀ (2 * a) S) (x₂ : J₂ → GPt p ι E₀ (2 * b) S), ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * (a + b)) S),
    ((gI p ℓ (galoisPointVanishingIdeal p ι x)).map (siegelSatake p (a + b) S 0)).map (parabolicSatake p a b S) ≤
      ((gI p ℓ (galoisPointVanishingIdeal p ι x₁)).map (siegelSatake p a S j₁)).map (rename Sum.inl) ⊔
        ((gI p ℓ (galoisPointVanishingIdeal p ι x₂)).map (siegelSatake p b S j₂)).map (rename Sum.inr)
def FamProdU : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (a b : ℕ)
  (S : Finset (Pl F)), 0 < a → 0 < b → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∃ j₁ j₂ : ℤ, ∀ (ℓ : ℕ) (J₁ J₂ : Type)
  [Fintype J₁] [Fintype J₂] (x₁ : J₁ → GPt p ι E₀ (2 * a) S) (x₂ : J₂ → GPt p ι E₀ (2 * b) S), ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * (a + b)) S),
    (IsUnramifiedFamilyOutside p ι x₁ → IsUnramifiedFamilyOutside p ι x₂ → IsUnramifiedFamilyOutside p ι x) ∧
    ((gI p ℓ (galoisPointVanishingIdeal p ι x)).map (siegelSatake p (a + b) S 0)).map (parabolicSatake p a b S) ≤
      ((gI p ℓ (galoisPointVanishingIdeal p ι x₁)).map (siegelSatake p a S j₁)).map (rename Sum.inl) ⊔
        ((gI p ℓ (galoisPointVanishingIdeal p ι x₂)).map (siegelSatake p b S j₂)).map (rename Sum.inr)
def thP {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ) (S : Finset (Pl F))
    (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p :=
  aeval fun x => ι.symm (UnitaryTraceFormula.ev x.1.1 n x.2.1 (if x.2.2 then AutomorphicTensorProduct.sat (P.loc x.1.1) else (AutomorphicTensorProduct.sat (P.loc x.1.1)).map (·⁻¹)))
def EigPi : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ)
  (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ) (S : Finset (Pl F)), 0 < n → P.Wt wt →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∉ S, (P.loc w).Sph) →
  ∃ (q c : ℕ) (m₀ : Pl F → ℕ), q ≤ n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧ (∀ w, m₀ (cP w) = m₀ w) ∧ (∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) →
    (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → ∀ (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p a →
    ∀ I : Ideal (HeckeRingGLAwayS p n S), (∀ j ≤ q, Kills I (HeckeCohomologyGL p a (cong n S m) k j)) → ∀ t ∈ I,
      ∃ o : Ol p, thP p ι n S P t ^ (q + 1) = ((p : Ql p) ^ (k - c)) * (o : Ql p)) ∧
  ∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ ∀ x, thP p ι n S P (X x) ∈ E'
def PureSat : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ),
  P.Wt wt → ∃ s : ℝ, ∀ w, (P.loc w).Sph → ∀ z ∈ AutomorphicTensorProduct.sat (P.loc w), ‖z‖ = (SymplecticTransfer.qv w : ℝ) ^ s
def DivGal : Prop := Div → MultisetEqOfPowerSumsEq → UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (S : Finset (Pl F))
  (α β : Pl F → Multiset ℂ) (e₀ e₁ : ℤ), UnitarySimilitudeShimura.Base F E₀ → 0 < N → UnitaryTraceFormula.ovP F p ⊆ S →
  (∀ w ∉ S, (α w).card = N ∧ (β w).card = N ∧ 0 ∉ α w ∧ 0 ∉ β w) →
  (∀ i ≤ 2 * N + 1, ∃ R : Rep (2 * N) (Ol p), UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F))
    (fun w => (α w).map (· * (SymplecticTransfer.qv w : ℂ) ^ (((e₀ + i : ℤ) : ℂ) - (N : ℂ) / 2)) +
      (β w).map (· * (SymplecticTransfer.qv w : ℂ) ^ (((e₁ - i : ℤ) : ℂ) - (N : ℂ) / 2))) R) →
  ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) α r
def GaloisOfCuspForm : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ)
  (S : Finset (Pl F)), 0 < N → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * N) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S →
  P.Wt wt → (∀ w ∉ S, (P.loc w).Sph) → ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
def SphericalOperatorsAct : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)),
  ∃ a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S), IsSphG p a
def intG {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)}
    (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k q : ℕ) : Submodule (HeckeRingGLAwayS p n S) (HeckeCohomologyGL p a Γ k q) :=
  IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) q
def InteriorTorsionGalois (n : ℕ) : Prop := ∀ d B : ℕ, ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad →
  MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∃ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (m' : Pl F → ℕ), Γ ≤ cong n S m ∧ (Γ.subgroupOf (cong n S m)).Normal ∧ cong n S m' ≤ Γ ∧
    (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧
    ∀ (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p a → ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S), ∀ q ≤ B,
      ∀ t ∈ ((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N).map (siegelSatake p n S 0), ∀ y ∈ intG a Γ k q, t • y = 0
def FlagStd : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F))
  (m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k q : ℕ) (Fl : Finset (Submodule F (Fin n → F))),
  IsSphG p a → cong n S m' ≤ Γ → Γ ≤ cong n S (fun _ => 0) → Fl.Nonempty → (∀ W ∈ Fl, W ≠ ⊤ ∧ W ≠ ⊥) → (∀ W ∈ Fl, ∀ W' ∈ Fl, W ≤ W' ∨ W' ≤ W) →
  ∃ σ : Finset ℕ, σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < n) ∧ ∀ I : Ideal (HeckeRingGLAwayS p n S),
    (∀ j ≤ q, Kills I (HeckeCohomologyGL p a (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ) k j)) →
    Kills (I ^ (q + 1)) (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) q)
def ParKillG : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F))
  (m : Pl F → ℕ) (σ : Finset ℕ) (A : (hyperspecialAwayLevel p (a + b) S).Act (HeckeRingGLAwayS p (a + b) S)) (A₁ : (hyperspecialAwayLevel p a S).Act (HeckeRingGLAwayS p a S))
  (A₂ : (hyperspecialAwayLevel p b S).Act (HeckeRingGLAwayS p b S)) (k q : ℕ) (I₁ : Ideal (HeckeRingGLAwayS p a S)) (I₂ : Ideal (HeckeRingGLAwayS p b S)), 0 < a → 0 < b →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  IsSphG p A → IsSphG p A₁ → IsSphG p A₂ →
  (∀ j ≤ q, Kills I₁ (HeckeCohomologyGL p A₁ (cong a S m) k j)) → (∀ j ≤ q, Kills I₂ (HeckeCohomologyGL p A₂ (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) k j)) →
  Kills (((I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)).comap (parabolicSatake p a b S)) ^ ((2 * q + 2) * (q + 1)))
    (HeckeCohomologyGL p A (cong (a + b) S m ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))) k q)
def TorsionGaloisInduction : Prop := (∀ n, 0 < n → InteriorTorsionGalois n) → FlagStd → ParKillG → IntegralDuality.BdK → HochschildSerreIdealPower → FamProd → TwK → SphericalOperatorsAct → ∀ n, 0 < n → TGn n
def GalOf : Prop := (∀ n, 0 < n → TGn n) → TwK → EigPi → PureSat → SphericalOperatorsAct → UnitaryTraceFormula.GaloisLimitsAndTwists → DivGal → Div → MultisetEqOfPowerSumsEq → GaloisOfCuspForm
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GaloisOfStatements

def doubledSatakeMultiset {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (j : ℤ) (w : Pl F) : Multiset ℂ :=
  (AutomorphicTensorProduct.sat (P.loc w)).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((n : ℂ) / 2 + (j : ℂ))) +
    ((AutomorphicTensorProduct.sat (P.loc (cP w))).map (·⁻¹)).map (· * (SymplecticTransfer.qv w : ℂ) ^ (-((n : ℂ) / 2 + (j : ℂ))))

def ExistsEll : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (T : Finset ℕ) (S : Finset (Pl F)),
  ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ T ∧ MiddleDegreeVanishing.SplitsCompletelyIn F ℓ ∧ ∀ w ∈ S, (ℓ : 𝓞 F) ∉ w.asIdeal

def SatPar : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (w : Pl F),
  (P.loc w).Sph → (AutomorphicTensorProduct.sat (P.loc w)).card = n ∧ (0 : ℂ) ∉ AutomorphicTensorProduct.sat (P.loc w)

def SatEv : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ)
  (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (S : Finset (Pl F)) (j : ℤ), 0 < n → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S →
  (∀ w ∉ S, (P.loc w).Sph) → ∀ x : UnitaryTraceFormula.Ix (2 * n) S,
    ι (thP p ι n S P (siegelSatake p n S j (X x))) = UnitaryTraceFormula.ev x.1.1 (2 * n) x.2 (doubledSatakeMultiset n P j x.1.1)

def GenericElementNonzero : Prop := PureSat → ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ) (S : Finset (Pl F)) (ℓ : ℕ), 0 < n → P.Wt wt →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∉ S, (P.loc w).Sph) → ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  (∀ w ∈ S, (ℓ : 𝓞 F) ∉ w.asIdeal) → ∃ j₀ : ℤ, ∀ j ≥ j₀, thP p ι n S P (siegelSatake p n S j (gen p (2 * n) S ℓ)) ≠ 0

def PadicDivisibilityBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Ql p) (e m c : ℕ), G ≠ 0 → 0 < e → ∃ K : ℕ, ∀ k ≥ K, ∀ z o : Ol p,
  (G * (z : Ql p)) ^ e = (p : Ql p) ^ (k - c) * (o : Ql p) → (p : Ol p) ^ m ∣ z

def IntegralityOfPowerDivisibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (G A : Ql p) (e c : ℕ), G ≠ 0 → 0 < e →
  (∀ k : ℕ, ∃ (J : Type) (_ : Fintype J) (b : J → Ol p) (o : Ol p),
    (G * ∏ i, (A - (b i : Ql p))) ^ e = (p : Ql p) ^ (k - c) * (o : Ql p)) → ∃ a : Ol p, (a : Ql p) = A

def SatakeValuesInIntermediateField : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ)
  (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (S : Finset (Pl F)) (E' : IntermediateField ℚ_[p] (Ql p)),
  (∀ x, thP p ι n S P (X x) ∈ E') → ∀ (j : ℤ) (y : UnitaryTraceFormula.Ix (2 * n) S), thP p ι n S P (siegelSatake p n S j (X y)) ∈ E'

end GaloisOfStatements
end WeightedShifting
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
namespace TwistedSatakeMultiset
open GaloisOfStatements
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem tw_zero (n : ℕ) (S : Finset (Pl F)) : tw p n S 0 = AlgHom.id (Ol p) (HeckeRingGLAwayS p n S) := by
  apply MvPolynomial.algHom_ext
  intro x
  simp [tw]

theorem tw_siegelSatake_zero (n : ℕ) (S : Finset (Pl F)) (j : ℤ) (t : HeckeRingUnitaryAwayS p (2 * n) S) :
    tw p n S j (siegelSatake p n S 0 t) = siegelSatake p n S j t := by
  simp only [siegelSatake, AlgHom.comp_apply, tw_zero, AlgHom.id_apply]

theorem cong_inf_parS_empty (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) : cong n S m ⊓ AutomorphicCohomology.standardParabolic F n ∅ = cong n S m := by
  simp [AutomorphicCohomology.standardParabolic]

theorem eval_lift {N : ℕ} {S : Finset (Pl F)} (φ : HeckeRingUnitaryAwayS p N S →ₐ[Ol p] Ql p) (a : UnitaryTraceFormula.Ix N S → Ol p)
    (ha : ∀ y, (a y : Ql p) = φ (X y)) (Q : HeckeRingUnitaryAwayS p N S) : ((MvPolynomial.eval a Q : Ol p) : Ql p) = φ Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact (φ.commutes c).symm
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; rfl
  | mul_X f y hf => rw [map_mul, map_mul, eval_X, ← hf, ← ha]; rfl

theorem cP_not_mem₂ {S : Finset (Pl F)} (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) {w : Pl F} (hw : w ∉ S) : cP w ∉ S := by
  intro h
  exact hw (by simpa [UnitaryLift.conjPlace_conjPlace₆] using (hS _ h).2)

theorem card_doubledSatakeMultiset (hSP : SatPar) {n : ℕ} (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) {S : Finset (Pl F)}
    (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hSph : ∀ w ∉ S, (P.loc w).Sph) (j : ℤ) {w : Pl F} (hw : w ∉ S) :
    (doubledSatakeMultiset n P j w).card = 2 * n := by
  simp only [doubledSatakeMultiset, Multiset.card_add, Multiset.card_map, (hSP F n P w (hSph w hw)).1,
    (hSP F n P (cP w) (hSph _ (cP_not_mem₂ hS hw))).1]
  ring

end TwistedSatakeMultiset
end WeightedShifting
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
namespace GaloisFromCuspidal
open GaloisOfStatements

theorem galOf_of (hE : ExistsEll) (hSP : SatPar) (hSE : SatEv) (hG : GenericElementNonzero) (hI : IntegralityOfPowerDivisibility) (hD : PadicDivisibilityBound)
    (hF : SatakeValuesInIntermediateField) : GalOf := by
  intro hT hTw hEig hPure hAct hGaloisLimitsAndTwists hDG hDiv hPS
  intro F _ _ p _ ι E₀ n P wt S hn hBase hBs hScl hovP hWt hSph
  obtain ⟨q, c, m₀, hq, hsym, hkill, E', hE'f, hE'⟩ := hEig F p ι n P wt S hn hWt hScl hovP hSph
  obtain ⟨N', hN'⟩ := hT n hn (Fintype.card (AutomorphicRepresentationsGL.CP F)) (n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F))
  obtain ⟨bad, hbad⟩ := hN' F p ι E₀ S rfl hBase hBs hScl hovP m₀ hsym
  obtain ⟨ℓ, hℓ, hℓbad, hℓs, hℓS⟩ := hE F bad S
  obtain ⟨j₀, hj₀⟩ := hG hPure F p ι n P wt S ℓ hn hWt hScl hovP hSph hℓ hℓs hℓS
  obtain ⟨a0, ha0⟩ := hAct F p n S
  have key : ∀ (j : ℤ) (k : ℕ), ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S), ∀ Q ∈ galoisPointVanishingIdeal p ι x,
      ∃ o : Ol p, (thP p ι n S P (siegelSatake p n S j ((p : HeckeRingUnitaryAwayS p (2 * n) S) * gen p (2 * n) S ℓ)) *
        thP p ι n S P (siegelSatake p n S j Q)) ^ ((N' + 1) * (q + 1)) = (p : Ql p) ^ (k - c) * (o : Ql p) := by
    intro j k
    let m : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then k * Module.finrank ℚ F else m₀ w
    have hm1 : ∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w := fun w hw => if_neg hw
    have hm2 : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w := fun w hw => by simp only [m, if_pos hw, le_refl]
    obtain ⟨J, hJ, x, hx⟩ := hbad ℓ hℓ hℓbad hℓs k m hm1 hm2 ∅ a0 ha0
    refine ⟨J, hJ, x, fun Q hQ => ?_⟩
    have hK : ∀ q' ≤ q, Kills ((((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N').map (siegelSatake p n S 0)).map (tw p n S j))
        (HeckeCohomologyGL p a0 (cong n S m) k q') := fun q' hq' => by
      have h1 := hx q' (hq'.trans hq)
      rw [TwistedSatakeMultiset.cong_inf_parS_empty] at h1
      exact hTw F p n S m (cong n S m) a0 k q' j _ hovP hm2 le_rfl ha0 h1
    have hmem : ((p : HeckeRingUnitaryAwayS p (2 * n) S) * gen p (2 * n) S ℓ * Q) ∈ gI p ℓ (galoisPointVanishingIdeal p ι x) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hQ
    have ht : tw p n S j (siegelSatake p n S 0 (((p : HeckeRingUnitaryAwayS p (2 * n) S) * gen p (2 * n) S ℓ * Q) ^ (N' + 1))) ∈
        (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N').map (siegelSatake p n S 0)).map (tw p n S j) := by
      refine Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ?_)
      rw [pow_succ]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem N')
    obtain ⟨o, ho⟩ := hkill k m hm1 hm2 a0 ha0 _ hK _ ht
    refine ⟨o, ?_⟩
    rw [TwistedSatakeMultiset.tw_siegelSatake_zero, map_pow, map_pow, map_mul, map_mul, ← pow_mul] at ho
    exact ho
  have hGnz : ∀ j ≥ j₀, thP p ι n S P (siegelSatake p n S j ((p : HeckeRingUnitaryAwayS p (2 * n) S) * gen p (2 * n) S ℓ)) ≠ 0 := by
    intro j hj
    rw [map_mul, map_mul, map_natCast, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (hj₀ j hj)
  have hint : ∀ j ≥ j₀, ∀ y : UnitaryTraceFormula.Ix (2 * n) S, ∃ a : Ol p, (a : Ql p) = thP p ι n S P (siegelSatake p n S j (X y)) := by
    intro j hj y
    refine hI p _ _ ((N' + 1) * (q + 1)) c (hGnz j hj) (by positivity) fun k => ?_
    obtain ⟨J, hJ, x, hx⟩ := key j k
    refine ⟨J, hJ, fun i => (x i).b y, ?_⟩
    have hQ : (∏ i, (X y - C ((x i).b y)) : HeckeRingUnitaryAwayS p (2 * n) S) ∈ galoisPointVanishingIdeal p ι x := by
      refine (Submodule.mem_iInf _).2 fun i => ?_
      rw [RingHom.mem_ker, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨o, ho⟩ := hx _ hQ
    refine ⟨o, ?_⟩
    have hc : ∀ b : Ol p, thP p ι n S P (siegelSatake p n S j (C b)) = (b : Ql p) := fun b => by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]; rfl
    rw [map_prod, map_prod] at ho
    simpa only [map_sub, hc] using ho
  have hR : ∀ i : ℕ, ∃ R : Rep (2 * n) (Ol p), UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (doubledSatakeMultiset n P (j₀ + i)) R := by
    intro i
    have hj : j₀ + i ≥ j₀ := by omega
    choose a ha using hint (j₀ + i) hj
    refine (hGaloisLimitsAndTwists F p ι E₀ (2 * n) hBase).1 S (doubledSatakeMultiset n P (j₀ + i)) a hovP ?_ ?_ ?_
    · intro y
      refine ⟨TwistedSatakeMultiset.card_doubledSatakeMultiset hSP P hScl hSph _ y.1.2.1, ?_⟩
      rw [ha y]
      exact hSE F p ι n P S _ hn hScl hovP hSph y
    · exact ⟨E', hE'f, fun y => by rw [ha y]; exact hF F p ι n P S E' hE' _ y⟩
    · intro mm
      obtain ⟨K, hK⟩ := hD p _ ((N' + 1) * (q + 1)) mm c (hGnz _ hj) (by positivity)
      obtain ⟨J, hJ, x, hx⟩ := key (j₀ + i) K
      refine ⟨J, hJ, fun t => (x t).lam, fun t => (x t).b, fun t => ⟨(x t).ev, (x t).r, (x t).at'⟩, fun Q hQ => ?_⟩
      have hQ' : Q ∈ galoisPointVanishingIdeal p ι x := (Submodule.mem_iInf _).2 fun t => RingHom.mem_ker.2 (hQ t)
      obtain ⟨o, ho⟩ := hx Q hQ'
      refine hK K le_rfl _ o ?_
      rw [TwistedSatakeMultiset.eval_lift p ((thP p ι n S P).comp (siegelSatake p n S (j₀ + i))) a (fun y => ha y) Q]
      exact ho
  refine hDG hDiv hPS F p ι E₀ n S (fun w => AutomorphicTensorProduct.sat (P.loc w))
    (fun w => (AutomorphicTensorProduct.sat (P.loc (cP w))).map (·⁻¹)) ((n : ℤ) + j₀) (-j₀) hBase hn hovP ?_ ?_
  · intro w hw
    obtain ⟨h1, h2⟩ := hSP F n P w (hSph w hw)
    obtain ⟨h3, h4⟩ := hSP F n P (cP w) (hSph _ (TwistedSatakeMultiset.cP_not_mem₂ hScl hw))
    refine ⟨h1, by simpa using h3, h2, ?_⟩
    intro h0
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    exact h4 (by rwa [inv_eq_zero.1 hz0] at hz)
  · intro i hi
    obtain ⟨R, hR'⟩ := hR i
    refine ⟨R, ?_⟩
    convert hR' using 2
    simp only [doubledSatakeMultiset]
    congr 2 <;> funext z <;> congr 2 <;> push_cast <;> ring

end GaloisFromCuspidal
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralHeckePolynomial
variable {p : ℕ} [Fact p.Prime]

theorem mem_integers_iff_norm_le_one₉ (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]

theorem norm_coe_Ol_le_one₂ (z : Ol p) : ‖(z : Ql p)‖ ≤ 1 := (mem_integers_iff_norm_le_one₉ _).1 z.2

theorem norm_p_pos : 0 < ‖(p : Ql p)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem norm_p_lt_one : ‖(p : Ql p)‖ < 1 := by
  have h := PadicAlgCl.valuation_coe (p := p) (p : Ql p)
  rw [← h, PadicAlgCl.valuation_p]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  push_cast
  rw [div_lt_one (by linarith)]
  exact hp

theorem dvd_of_norm (m : ℕ) (z : Ol p) (h : ‖(z : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ m) : (p : Ol p) ^ m ∣ z := by
  have hp0 : (p : Ql p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hw : (z : Ql p) / (p : Ql p) ^ m ∈ Ol p := by
    rw [mem_integers_iff_norm_le_one₉, norm_div, norm_pow, div_le_one (pow_pos norm_p_pos m)]
    exact h
  refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
  change (z : Ql p) = (p : Ql p) ^ m * ((z : Ql p) / (p : Ql p) ^ m)
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hp0)]

theorem pDiv_holds : GaloisOfStatements.PadicDivisibilityBound := by
  intro p _ G e m c hG he
  have hpos : 0 < (‖G‖ * ‖(p : Ql p)‖ ^ m) ^ e := pow_pos (mul_pos (norm_pos_iff.2 hG) (pow_pos (norm_p_pos (p := p)) m)) e
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hpos (norm_p_lt_one (p := p))
  refine ⟨n0 + c, fun k hk z o hz => dvd_of_norm m z ?_⟩
  have h1 : ‖(p : Ql p)‖ ^ (k - c) ≤ ‖(p : Ql p)‖ ^ n0 :=
    pow_le_pow_of_le_one (norm_p_pos (p := p)).le (norm_p_lt_one (p := p)).le (by omega)
  have h2 : ‖G‖ ^ e * ‖(z : Ql p)‖ ^ e ≤ ‖G‖ ^ e * (‖(p : Ql p)‖ ^ m) ^ e := by
    have := congrArg norm hz
    rw [norm_pow, norm_mul, norm_mul, norm_pow, mul_pow] at this
    rw [this, ← mul_pow]
    calc ‖(p : Ql p)‖ ^ (k - c) * ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ (k - c) * 1 :=
          mul_le_mul_of_nonneg_left (norm_coe_Ol_le_one₂ o) (pow_nonneg (norm_nonneg _) _)
      _ ≤ _ := by rw [mul_one]; exact (h1.trans hn0.le)
  have h3 := le_of_mul_le_mul_left h2 (pow_pos (norm_pos_iff.2 hG) e)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) (by omega)).1 h3

theorem integralityOfPowerDivisibility_holds : GaloisOfStatements.IntegralityOfPowerDivisibility := by
  intro p _ G A e c hG he hk
  have hGe : 0 < ‖G‖ ^ e := pow_pos (norm_pos_iff.2 hG) e
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hGe (norm_p_lt_one (p := p))
  obtain ⟨J, hJ, b, o, ho⟩ := hk (n0 + c)
  refine ⟨⟨A, ?_⟩, rfl⟩
  rw [mem_integers_iff_norm_le_one₉]
  by_contra hA
  rw [not_le] at hA
  have hb : ∀ i, 1 ≤ ‖A - (b i : Ql p)‖ := fun i => by
    have h := IsUltrametricDist.norm_add_le_max (A - (b i : Ql p)) (b i : Ql p)
    rw [sub_add_cancel] at h
    have := norm_coe_Ol_le_one₂ (b i)
    rcases le_max_iff.1 h with h' | h'
    · linarith
    · linarith
  have hprod : 1 ≤ ‖∏ i, (A - (b i : Ql p))‖ := by
    rw [norm_prod]
    calc (1 : ℝ) = ∏ i : J, (1 : ℝ) := by simp
      _ ≤ ∏ i, ‖A - (b i : Ql p)‖ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => hb i)
  have h := congrArg norm ho
  rw [norm_pow, norm_mul, norm_mul, norm_pow, Nat.add_sub_cancel] at h
  have h1 : ‖G‖ ^ e ≤ (‖G‖ * ‖∏ i, (A - (b i : Ql p))‖) ^ e :=
    pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) hprod) e
  have h2 : ‖(p : Ql p)‖ ^ n0 * ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ n0 :=
    mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_coe_Ol_le_one₂ o)
  linarith

end IntegralHeckePolynomial
end WeightedShifting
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
namespace HeckeFieldFiniteness
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (E' : IntermediateField ℚ_[p] (Ql p))

theorem coe_inv_mem (u : (Ol p)ˣ) (h : ((u : Ol p) : Ql p) ∈ E') : (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) ∈ E' := by
  have h1 : ((u : Ol p) : Ql p) * (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = 1 := by
    rw [← (Ol p).coe_mul, Units.mul_inv]; rfl
  rw [eq_inv_of_mul_eq_one_right h1]
  exact inv_mem h

theorem coe_zpow_mem (u : (Ol p)ˣ) (h : ((u : Ol p) : Ql p) ∈ E') (z : ℤ) :
    (((u ^ z : (Ol p)ˣ) : Ol p) : Ql p) ∈ E' := by
  have hn : ∀ n : ℕ, (((u ^ n : (Ol p)ˣ) : Ol p) : Ql p) ∈ E' := fun n => by
    rw [Units.val_pow_eq_pow_val, (Ol p).coe_pow]
    exact pow_mem h n
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hn n
  | negSucc n => rw [zpow_negSucc]; exact coe_inv_mem E' _ (hn (n + 1))

theorem qu_mem_intermediateField (w : Pl F) : (((qu p w : (Ol p)ˣ) : Ol p) : Ql p) ∈ E' := by
  unfold qu
  split_ifs with h
  · rw [IsUnit.unit_spec]
    have : (((Ideal.absNorm w.asIdeal : ℕ) : Ol p) : Ql p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) :=
      map_natCast (Ol p).subtype _
    rw [this]
    exact natCast_mem E' _
  · exact one_mem E'

theorem satakeValuesInIntermediateField_holds : GaloisOfStatements.SatakeValuesInIntermediateField := by
  intro F _ _ p _ ι n P S E' hE j y
  have hC : ∀ c : Ol p, thP p ι n S P (C c) = (c : Ql p) := fun c => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  have htwX : ∀ x : IxG n S, thP p ι n S P (tw p n S j (X x)) ∈ E' := fun x => by
    simp only [tw, aeval_X, map_mul, hC]
    exact mul_mem (coe_zpow_mem E' _ (qu_mem_intermediateField E' _) _) (hE x)
  have htv : ∀ w i b, thP p ι n S P (tw p n S j (tv p n S w i b)) ∈ E' := fun w i b => by
    unfold tv
    split_ifs
    · rw [map_one, map_one]; exact one_mem E'
    · exact htwX _
    · rw [map_zero, map_zero]; exact zero_mem E'
  have hq : ∀ (w : Pl F) (k : ℕ), thP p ι n S P (tw p n S j (C ((qu p w : Ol p) ^ k))) ∈ E' := fun w k => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    change (((qu p w : Ol p) ^ k : Ol p) : Ql p) ∈ E'
    rw [(Ol p).coe_pow]
    exact pow_mem (qu_mem_intermediateField E' w) k
  simp only [siegelSatake, AlgHom.comp_apply, aeval_X, map_sum]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  split_ifs
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact mul_mem (mul_mem (hq _ _) (htv _ _ _)) (htv _ _ _)
  · rw [map_zero, map_zero]; exact zero_mem E'

end HeckeFieldFiniteness
end WeightedShifting
end
end
section
namespace WeightedShifting
open GaloisOfStatements

theorem galOf_holds (hE : ExistsEll) (hSP : SatPar) (hSE : SatEv) (hG : GenericElementNonzero) : GalOf :=
  GaloisFromCuspidal.galOf_of hE hSP hSE hG IntegralHeckePolynomial.integralityOfPowerDivisibility_holds IntegralHeckePolynomial.pDiv_holds HeckeFieldFiniteness.satakeValuesInIntermediateField_holds

end WeightedShifting
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistCharacterExistence
def NuEx : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F))
  (m : Pl F → ℕ) (k : ℕ) (j : ℤ), UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∃ ν : ArithmeticGroupCohomology.GLa F n →* (Ol p)ˣ, (∀ u ∈ (hyperspecialAwayLevel p n S).K, ν u = 1) ∧
    (∀ w ∉ S, ∀ h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), ν (localToAdelicGL w h) = 1) ∧
    (∀ γ ∈ cong n S m, ∀ x : Ok p k, ((ν (rationalToAdelicGL₅ F n γ) : (Ol p)ˣ) : Ol p) • x = x) ∧
    ∀ x : IxG n S, ν (localToAdelicGL x.1.1 (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) =
      (qu p x.1.1) ^ (-(if x.2.2 then j * (x.2.1 : ℕ) else -(j * (x.2.1 : ℕ))))
end TwistCharacterExistence
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace HeckeDoubleCosetTwist
theorem nu_out {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H] (j : H →* 𝒢) (Kw : Subgroup H) (ν : 𝒢 →* Sˣ)
    (hK : ∀ h ∈ Kw, ν (j h) = 1) (δ : H) (h : H ⧸ Kw) (hh : h ∈ MulAction.orbit Kw (δ : H ⧸ Kw)) :
    ν (j h.out) = ν (j δ) := by
  obtain ⟨k, hk⟩ := hh
  have e1 : ((k.1 * δ : H) : H ⧸ Kw) = (h.out : H ⧸ Kw) := by
    rw [QuotientGroup.out_eq', ← hk]; rfl
  have hu := QuotientGroup.eq.1 e1
  have e2 : h.out = k.1 * δ * ((k.1 * δ)⁻¹ * h.out) := by group
  rw [e2, map_mul, map_mul, map_mul, map_mul, hK _ k.2, hK _ hu]
  simp
theorem dbl_twist {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H] (j : H →* 𝒢) (Kw : Subgroup H) (ν : 𝒢 →* Sˣ)
    (hK : ∀ h ∈ Kw, ν (j h) = 1) (δ : H) :
    AutomorphicCohomology.CharacterTwistCohomology.twist ν (dbl S j Kw δ) = ((ν (j δ) : Sˣ) : S) • dbl S j Kw δ := by
  unfold ArithmeticGroupCohomology.dbl
  exact TwistedSumCongruence.twist_sum ν _ _ (fun h : H ⧸ Kw => j h.out) fun h hh => by rw [nu_out j Kw ν hK δ h hh]
theorem twK_of_nuEx (hnu : TwistCharacterExistence.NuEx) : TwK := by
  intro F _ _ p _ n S m Γ a k q j I hS hm hΓ hsph hkill
  obtain ⟨ν, hK, hKw, hcong, htk⟩ := hnu F p n S m k j hS hm
  obtain ⟨a', hco, hiso⟩ := AutomorphicCohomology.twChar_holds (Ol p) (HeckeRingGLAwayS p n S) (ArithmeticGroupCohomology.GLa F n) Γ (Ok p k) (hyperspecialAwayLevel p n S) a ν hK
  obtain ⟨E⟩ := hiso 1 1 ((rationalToAdelicGL₅ F n).comp Γ.subtype) (fun γ x => by
    change x = ((ν ((rationalToAdelicGL₅ F n).comp Γ.subtype γ) : (Ol p)ˣ) : Ol p) • x
    exact (hcong _ (hΓ γ.2) x).symm) q
  have hKi : ∀ u ∈ (hyperspecialAwayLevel p n S).K, ν⁻¹ u = 1 := fun u hu => by simp [hK u hu]
  have hop : ∀ t, a'.op t = AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op t) := fun t => by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [AutomorphicCohomology.CharacterTwistCohomology.twist_coeff, hco, MonoidHom.inv_apply]
  have hgen : ∀ x, a'.op (X x) - a.op (tw p n S j (X x)) ∈ (hyperspecialAwayLevel p n S).ideal := fun x => by
    set δ := if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹
    set D := dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) δ
    set c : Ol p := (((qu p x.1.1 : (Ol p)ˣ) ^ (if x.2.2 then j * (x.2.1 : ℕ) else -(j * (x.2.1 : ℕ))) : (Ol p)ˣ) : Ol p)
    have htw : tw p n S j (X x) = C c * X x := by simp [tw, c]
    have h1 : a.op (X x) - D ∈ (hyperspecialAwayLevel p n S).ideal := hsph x
    have h2 : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op (X x)) - AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ D ∈ (hyperspecialAwayLevel p n S).ideal := by
      rw [← map_sub]; exact AutomorphicCohomology.CharacterTwistCohomology.twist_ideal _ ν⁻¹ hKi h1
    have hKl : ∀ h ∈ SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n), ν⁻¹ (localToAdelicGL x.1.1 h) = 1 := fun h hh => by
      simp [hKw x.1.1 x.1.2.1 h hh]
    have h3 : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ D = algebraMap (Ol p) _ c * D := by
      rw [HeckeDoubleCosetTwist.dbl_twist _ _ ν⁻¹ hKl δ, Algebra.smul_def, MonoidHom.inv_apply, htk x]
      congr 1
      simp [c, zpow_neg]
    have h4 := a.mul (C c) (X x)
    have h5 : (a.op (C c) - algebraMap (Ol p) _ c) * a.op (X x) ∈ (hyperspecialAwayLevel p n S).ideal :=
      a.mem (X x) _ (by have := a.alg c; rwa [MvPolynomial.algebraMap_eq] at this)
    have h6 : algebraMap (Ol p) _ c * (a.op (X x) - D) ∈ (hyperspecialAwayLevel p n S).ideal := Ideal.mul_mem_left _ _ h1
    rw [hop, htw]
    convert sub_mem (sub_mem (sub_mem h2 h4) h5) h6 using 1
    rw [h3]
    noncomm_ring
  have hall := TwistedSumCongruence.cong_poly a' a (tw p n S j) hgen
  obtain ⟨e, he⟩ := AutomorphicCohomology.resAct_holds (Ol p) (HeckeRingGLAwayS p n S) (HeckeRingGLAwayS p n S) (ArithmeticGroupCohomology.GLa F n) Γ (Ok p k) (hyperspecialAwayLevel p n S) a' a 1
    ((rationalToAdelicGL₅ F n).comp Γ.subtype) q
  have hk' : ∀ t ∈ I, ∀ x, t • x = (0 : AutomorphicCohomology.coefficientCohomology a' (1 : Representation (Ol p) Γ (Ok p k)) ((rationalToAdelicGL₅ F n).comp Γ.subtype) q) :=
    fun t ht x => by
      apply E.symm.injective
      rw [map_smul, map_zero]
      exact hkill t ht _
  have hle : I.map (tw p n S j) ≤ Module.annihilator (HeckeRingGLAwayS p n S) (HeckeCohomologyGL p a Γ k q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he t _ (hall t) x, hk' t ht x, map_zero]
  intro t ht y
  exact Module.mem_annihilator.1 (hle ht) y
end HeckeDoubleCosetTwist
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem twK_holds (hnu : TwistCharacterExistence.NuEx) : TwK := HeckeDoubleCosetTwist.twK_of_nuEx hnu
end WeightedShifting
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
namespace ProductHeckeRing
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
abbrev HeckeRingUnitaryProduct (a b : ℕ) (S : Finset (Pl F)) : Type := MvPolynomial (UnitaryTraceFormula.Ix (2 * a) S ⊕ UnitaryTraceFormula.Ix (2 * b) S) (Ol p)
def dlt (a b : ℕ) (S : Finset (Pl F)) : HeckeRingUnitaryAwayS p (2 * (a + b)) S →ₐ[Ol p] HeckeRingUnitaryProduct p a b S :=
  aeval fun x => ∑ k₁ ∈ Finset.range (2 * a + 1), ∑ k₂ ∈ Finset.range (2 * b + 1),
    if k₁ + k₂ = (x.2 : ℕ) then
      C ((((qu p x.1.1 : (Ol p)ˣ) ^ (((b * k₁ + a * k₂ : ℕ) : ℤ) - ((k₁ * k₂ : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p)) *
        rename Sum.inl (tu p (2 * a) S x.1.1 k₁) * rename Sum.inr (tu p (2 * b) S x.1.1 k₂)
    else 0
def sU (a b : ℕ) (S : Finset (Pl F)) (j₁ j₂ : ℤ) : HeckeRingUnitaryProduct p a b S →ₐ[Ol p] LeviHeckeRing p a b S :=
  aeval (Sum.elim (fun i => rename Sum.inl (siegelSatake p a S j₁ (X i))) fun i => rename Sum.inr (siegelSatake p b S j₂ (X i)))
end ProductHeckeRing
open ProductHeckeRing
def HeckeProd : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)),
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → (parabolicSatake p a b S).comp (siegelSatake p (a + b) S 0) = (sU p a b S b 0).comp (dlt p a b S)
def PtSum : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (a b : ℕ) (S : Finset (Pl F)), 0 < a → 0 < b → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S →
  ∀ (x₁ : GPt p ι E₀ (2 * a) S) (x₂ : GPt p ι E₀ (2 * b) S), ∃ y : GPt p ι E₀ (2 * (a + b)) S,
    ∀ i, y.b i = MvPolynomial.eval (Sum.elim x₁.b x₂.b) (dlt p a b S (X i))
def GenDiv : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)) (ℓ : ℕ),
  0 < a → 0 < b → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∃ c : HeckeRingUnitaryProduct p a b S,
    dlt p a b S (gen p (2 * (a + b)) S ℓ) = c * (rename Sum.inl (gen p (2 * a) S ℓ) * rename Sum.inr (gen p (2 * b) S ℓ))
def PairVanishingIdealSum : Prop := ∀ (p : ℕ) [Fact p.Prime] (I₁ I₂ J₁ J₂ : Type) [Fintype J₁] [Fintype J₂] (b₁ : J₁ → I₁ → Ol p)
  (b₂ : J₂ → I₂ → Ol p) (Q : MvPolynomial (I₁ ⊕ I₂) (Ol p)), (∀ j k, MvPolynomial.eval (Sum.elim (b₁ j) (b₂ k)) Q = 0) →
  Q ∈ (⨅ j, RingHom.ker (MvPolynomial.eval (b₁ j))).map (rename Sum.inl) ⊔
    (⨅ k, RingHom.ker (MvPolynomial.eval (b₂ k))).map (rename Sum.inr)
end WeightedShifting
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
namespace FamilyProductAssembly
open ProductHeckeRing
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem sU_rename_inl (a b : ℕ) (S : Finset (Pl F)) (j₁ j₂ : ℤ) (t : HeckeRingUnitaryAwayS p (2 * a) S) :
    sU p a b S j₁ j₂ (rename Sum.inl t) = rename Sum.inl (siegelSatake p a S j₁ t) := by
  have : (sU p a b S j₁ j₂).comp (rename Sum.inl) = (rename Sum.inl).comp (siegelSatake p a S j₁) :=
    MvPolynomial.algHom_ext fun i => by simp [sU]
  exact DFunLike.congr_fun this t

theorem sU_rename_inr (a b : ℕ) (S : Finset (Pl F)) (j₁ j₂ : ℤ) (t : HeckeRingUnitaryAwayS p (2 * b) S) :
    sU p a b S j₁ j₂ (rename Sum.inr t) = rename Sum.inr (siegelSatake p b S j₂ t) := by
  have : (sU p a b S j₁ j₂).comp (rename Sum.inr) = (rename Sum.inr).comp (siegelSatake p b S j₂) :=
    MvPolynomial.algHom_ext fun i => by simp [sU]
  exact DFunLike.congr_fun this t

theorem key {I₁ I₂ : Type} (g₁ : MvPolynomial I₁ (Ol p)) (g₂ : MvPolynomial I₂ (Ol p))
    (V₁ : Ideal (MvPolynomial I₁ (Ol p))) (V₂ : Ideal (MvPolynomial I₂ (Ol p)))
    (z : MvPolynomial (I₁ ⊕ I₂) (Ol p)) (hz : z ∈ V₁.map (rename Sum.inl) ⊔ V₂.map (rename Sum.inr)) :
    (p : MvPolynomial (I₁ ⊕ I₂) (Ol p)) * (rename Sum.inl g₁ * rename Sum.inr g₂) * z ∈
      (Ideal.span {(p : MvPolynomial I₁ (Ol p)) * g₁} * V₁).map (rename Sum.inl) ⊔
        (Ideal.span {(p : MvPolynomial I₂ (Ol p)) * g₂} * V₂).map (rename Sum.inr) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz
  rw [mul_add]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
  · rw [Ideal.map_mul]
    have h1 : rename Sum.inl ((p : MvPolynomial I₁ (Ol p)) * g₁) ∈
        (Ideal.span {(p : MvPolynomial I₁ (Ol p)) * g₁}).map (rename (R := Ol p) (Sum.inl (β := I₂))) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    have h2 := Ideal.mul_mem_mul h1 hu
    have : (p : MvPolynomial (I₁ ⊕ I₂) (Ol p)) * (rename Sum.inl g₁ * rename Sum.inr g₂) * u =
        rename Sum.inr g₂ * (rename Sum.inl ((p : MvPolynomial I₁ (Ol p)) * g₁) * u) := by
      simp only [map_mul, map_natCast]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ h2
  · rw [Ideal.map_mul]
    have h1 : rename Sum.inr ((p : MvPolynomial I₂ (Ol p)) * g₂) ∈
        (Ideal.span {(p : MvPolynomial I₂ (Ol p)) * g₂}).map (rename (R := Ol p) (Sum.inr (α := I₁))) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    have h2 := Ideal.mul_mem_mul h1 hv
    have : (p : MvPolynomial (I₁ ⊕ I₂) (Ol p)) * (rename Sum.inl g₁ * rename Sum.inr g₂) * v =
        rename Sum.inl g₁ * (rename Sum.inr ((p : MvPolynomial I₂ (Ol p)) * g₂) * v) := by
      simp only [map_mul, map_natCast]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ h2

end FamilyProductAssembly
end WeightedShifting

namespace WeightedShifting
namespace FamilyProductAssembly
open ProductHeckeRing
theorem asm (hH : HeckeProd) (hP : PtSum) (hG : GenDiv) (hK : PairVanishingIdealSum) : FamProd := by
  intro F _ _ p _ ι E₀ a b S ha hb hS hp
  refine ⟨b, 0, ?_⟩
  intro ℓ J₁ J₂ _ _ x₁ x₂ hℓ hsp
  choose y hy using fun jk : J₁ × J₂ => hP F p ι E₀ a b S ha hb hS hp (x₁ jk.1) (x₂ jk.2)
  refine ⟨J₁ × J₂, inferInstance, y, ?_⟩
  obtain ⟨c', hc'⟩ := hG F p a b S ℓ ha hb hS hp hℓ hsp
  have hfac := hH F p a b S hS
  rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  refine Ideal.mul_le.2 fun r hr s hs => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  simp only [Ideal.mem_comap]
  have e1 : parabolicSatake p a b S (siegelSatake p (a + b) S 0 (c * ((p : HeckeRingUnitaryAwayS p (2 * (a + b)) S) * gen p (2 * (a + b)) S ℓ) * s)) =
      sU p a b S b 0 (dlt p a b S (c * ((p : HeckeRingUnitaryAwayS p (2 * (a + b)) S) * gen p (2 * (a + b)) S ℓ) * s)) :=
    DFunLike.congr_fun hfac _
  rw [e1]
  have hz : dlt p a b S s ∈ (galoisPointVanishingIdeal p ι x₁).map (rename Sum.inl) ⊔ (galoisPointVanishingIdeal p ι x₂).map (rename Sum.inr) := by
    refine hK p _ _ J₁ J₂ (fun j => (x₁ j).b) (fun k => (x₂ k).b) _ fun j k => ?_
    have hev : (aeval (Sum.elim (x₁ j).b (x₂ k).b)).comp (dlt p a b S) = aeval (y (j, k)).b :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, aeval_X, hy (j, k) i]; rfl
    have := DFunLike.congr_fun hev s
    have h3 : MvPolynomial.eval (Sum.elim (x₁ j).b (x₂ k).b) (dlt p a b S s) = MvPolynomial.eval (y (j, k)).b s := this
    rw [h3]
    exact (Ideal.mem_iInf.1 hs) (j, k)
  have hk := key p (gen p (2 * a) S ℓ) (gen p (2 * b) S ℓ) _ _ _ hz
  have e2 : dlt p a b S (c * ((p : HeckeRingUnitaryAwayS p (2 * (a + b)) S) * gen p (2 * (a + b)) S ℓ) * s) =
      dlt p a b S c * c' * ((p : HeckeRingUnitaryProduct p a b S) * (rename Sum.inl (gen p (2 * a) S ℓ) *
        rename Sum.inr (gen p (2 * b) S ℓ)) * dlt p a b S s) := by
    rw [map_mul, map_mul, map_mul, hc', map_natCast]; ring
  rw [e2, map_mul]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hk
  rw [← huv, map_add]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
  · have H1 : (gI p ℓ (galoisPointVanishingIdeal p ι x₁)).map (rename (R := Ol p) (Sum.inl (β := UnitaryTraceFormula.Ix (2 * b) S))) ≤
        Ideal.comap (sU p a b S b 0) (((gI p ℓ (galoisPointVanishingIdeal p ι x₁)).map (siegelSatake p a S b)).map (rename Sum.inl)) := by
      rw [Ideal.map_le_iff_le_comap]; intro t ht
      simp only [Ideal.mem_comap, sU_rename_inl]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)
    exact H1 hu
  · have H2 : (gI p ℓ (galoisPointVanishingIdeal p ι x₂)).map (rename (R := Ol p) (Sum.inr (α := UnitaryTraceFormula.Ix (2 * a) S))) ≤
        Ideal.comap (sU p a b S b 0) (((gI p ℓ (galoisPointVanishingIdeal p ι x₂)).map (siegelSatake p b S 0)).map (rename Sum.inr)) := by
      rw [Ideal.map_le_iff_le_comap]; intro t ht
      simp only [Ideal.mem_comap, sU_rename_inr]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)
    exact H2 hv
end FamilyProductAssembly
end WeightedShifting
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
namespace HeckeProductSums
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem residueCardUnit_conj (w : Pl F) : qu p (cP w) = qu p w := by
  have h : Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal := by
    have := UnitaryLift.residueCard_conjPlace₅ w
    unfold SymplecticTransfer.qv at this
    exact_mod_cast this
  simp only [qu, h]

theorem tw_zero (n : ℕ) (S : Finset (Pl F)) : tw p n S 0 = AlgHom.id (Ol p) (HeckeRingGLAwayS p n S) := by
  refine MvPolynomial.algHom_ext fun x => ?_
  simp [tw]

theorem tv_eq_zero (n : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) (s : Bool) (h0 : i ≠ 0)
    (h : ¬ (w ∉ S ∧ cP w ≠ w ∧ i ≤ n)) : tv p n S w i s = 0 := by
  unfold tv; simp [h0, h]

theorem twist_heckeVariable₅ (n : ℕ) (S : Finset (Pl F)) (j : ℤ) (w : Pl F) (i : ℕ) (s : Bool) :
    tw p n S j (tv p n S w i s) =
      C ((((qu p w : (Ol p)ˣ) ^ (if s then j * (i : ℤ) else -(j * (i : ℤ))) : (Ol p)ˣ) : Ol p)) * tv p n S w i s := by
  by_cases h0 : i = 0
  · subst h0; simp [tv]
  by_cases h1 : w ∉ S ∧ cP w ≠ w ∧ i ≤ n
  · rw [show tv p n S w i s = X (⟨w, h1.1, h1.2.1⟩, ⟨i, by omega⟩, s) from by simp [tv, h0, h1]]
    simp only [tw, aeval_X]
  · rw [tv_eq_zero p n S w i s h0 h1]; simp

theorem sum_sum_ite_add_eq_zero {R : Type} [AddCommMonoid R] (A B : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ Finset.range (A + 1), ∑ j ∈ Finset.range (B + 1), (if i + j = 0 then f i j else 0) = f 0 0 := by
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi]
  · simp

theorem parabolicSatake_tv (a b : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) (s : Bool) :
    parabolicSatake p a b S (tv p (a + b) S w i s) = ∑ i₁ ∈ Finset.range (a + 1), ∑ i₂ ∈ Finset.range (b + 1),
      if i₁ + i₂ = i then C ((qu p w : Ol p) ^ (if s then i₁ * (b - i₂) else (a - i₁) * i₂)) *
        rename Sum.inl (tv p a S w i₁ s) * rename Sum.inr (tv p b S w i₂ s) else 0 := by
  by_cases h0 : i = 0
  · subst h0; rw [sum_sum_ite_add_eq_zero]; simp [tv]
  by_cases h1 : w ∉ S ∧ cP w ≠ w ∧ i ≤ a + b
  · rw [show tv p (a + b) S w i s = X (⟨w, h1.1, h1.2.1⟩, ⟨i, by omega⟩, s) from by simp [tv, h0, h1]]
    simp only [parabolicSatake, aeval_X]
  · rw [tv_eq_zero p (a + b) S w i s h0 h1, map_zero]
    symm
    refine Finset.sum_eq_zero fun i₁ hi₁ => Finset.sum_eq_zero fun i₂ hi₂ => ?_
    by_cases h : i₁ + i₂ = i
    · rw [if_pos h]
      have hi₁' := Finset.mem_range.1 hi₁
      have hi₂' := Finset.mem_range.1 hi₂
      have hw : ¬ (w ∉ S ∧ cP w ≠ w) := fun hw => h1 ⟨hw.1, hw.2, by omega⟩
      by_cases hz : i₁ = 0
      · rw [tv_eq_zero p b S w i₂ s (by omega) (fun h' => hw ⟨h'.1, h'.2.1⟩)]; simp
      · rw [tv_eq_zero p a S w i₁ s hz (fun h' => hw ⟨h'.1, h'.2.1⟩)]; simp
    · rw [if_neg h]

theorem siegelSatake_tu (n : ℕ) (S : Finset (Pl F)) (j : ℤ) (w : Pl F) (hw : w ∉ S ∧ cP w ≠ w) (k : ℕ) (hk : k ≤ 2 * n) :
    siegelSatake p n S j (tu p (2 * n) S w k) = tw p n S j (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      if a + b = k then C ((qu p w : Ol p) ^ (a * (n - b))) * tv p n S w a true * tv p n S (cP w) b false
      else 0) := by
  by_cases h0 : k = 0
  · subst h0; rw [sum_sum_ite_add_eq_zero]; simp [tu, tv]
  · rw [show tu p (2 * n) S w k = X (⟨w, hw.1, hw.2⟩, ⟨k, by omega⟩) from by simp [tu, h0, hw, hk]]
    simp only [siegelSatake, AlgHom.comp_apply, aeval_X]
end HeckeProductSums
end WeightedShifting

namespace WeightedShifting
namespace HeckeProductSums
section sums
variable {R : Type} [CommRing R]

theorem ite_sum (P : Prop) [Decidable P] (s : Finset ℕ) (f : ℕ → R) :
    (if P then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if P then f x else 0 := by
  split_ifs <;> simp

theorem sum_range_ite_eq_of_le (N x : ℕ) (hx : x ≤ N) (φ : ℕ → R) :
    ∑ y ∈ Finset.range (N + 1), (if x = y then φ y else 0) = φ x := by
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]

theorem sum_sum_ite_mul_sum_sum_ite (A B C' D x y : ℕ) (f g : ℕ → ℕ → R) (c : R) :
    c * (∑ i ∈ Finset.range (A + 1), ∑ j ∈ Finset.range (B + 1), if i + j = x then f i j else 0) *
      (∑ m ∈ Finset.range (C' + 1), ∑ n ∈ Finset.range (D + 1), if m + n = y then g m n else 0) =
    ∑ i ∈ Finset.range (A + 1), ∑ m ∈ Finset.range (C' + 1), ∑ j ∈ Finset.range (B + 1),
      ∑ n ∈ Finset.range (D + 1), if i + j = x ∧ m + n = y then c * (f i j * g m n) else 0 := by
  rw [mul_assoc, Finset.sum_mul_sum]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : i + j = x <;> by_cases h2 : m + n = y <;> simp [h1, h2]

theorem sum_comm_four {α : Type} (s : Finset α) (t₁ t₂ t₃ t₄ : Finset ℕ) (F : α → ℕ → ℕ → ℕ → ℕ → R) :
    ∑ x ∈ s, ∑ a ∈ t₁, ∑ b ∈ t₂, ∑ c ∈ t₃, ∑ d ∈ t₄, F x a b c d =
      ∑ a ∈ t₁, ∑ b ∈ t₂, ∑ c ∈ t₃, ∑ d ∈ t₄, ∑ x ∈ s, F x a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

theorem sum_sum_ite_ite_eq (N N' u v k : ℕ) (hu : u ≤ N) (hv : v ≤ N') (φ : ℕ → ℕ → R) :
    ∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N' + 1),
      (if x + y = k then (if u = x ∧ v = y then φ x y else 0) else 0) = if u + v = k then φ u v else 0 := by
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem sum_convolution_left_eq (N A B k : ℕ) (hN : A + B = N) (c : ℕ → ℕ → R) (f g : ℕ → ℕ → R) :
    ∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N + 1), (if x + y = k then
      c x y * (∑ i₁ ∈ Finset.range (A + 1), ∑ i₂ ∈ Finset.range (B + 1), if i₁ + i₂ = x then f i₁ i₂ else 0) *
        (∑ m₁ ∈ Finset.range (A + 1), ∑ m₂ ∈ Finset.range (B + 1), if m₁ + m₂ = y then g m₁ m₂ else 0) else 0) =
    ∑ i₁ ∈ Finset.range (A + 1), ∑ m₁ ∈ Finset.range (A + 1), ∑ i₂ ∈ Finset.range (B + 1),
      ∑ m₂ ∈ Finset.range (B + 1), if i₁ + i₂ + (m₁ + m₂) = k then
        c (i₁ + i₂) (m₁ + m₂) * (f i₁ i₂ * g m₁ m₂) else 0 := by
  simp only [sum_sum_ite_mul_sum_sum_ite, ite_sum]
  simp only [sum_comm_four (Finset.range (N + 1))]
  refine Finset.sum_congr rfl fun i₁ hi₁ => Finset.sum_congr rfl fun m₁ hm₁ =>
    Finset.sum_congr rfl fun i₂ hi₂ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
  simp only [Finset.mem_range] at hi₁ hm₁ hi₂ hm₂
  exact sum_sum_ite_ite_eq N N (i₁ + i₂) (m₁ + m₂) k (by omega) (by omega) fun x y => c x y * (f i₁ i₂ * g m₁ m₂)

theorem sum_convolution_right_eq (A B k : ℕ) (c : ℕ → ℕ → R) (f g : ℕ → ℕ → R) :
    ∑ x ∈ Finset.range (2 * A + 1), ∑ y ∈ Finset.range (2 * B + 1), (if x + y = k then
      c x y * (∑ i₁ ∈ Finset.range (A + 1), ∑ m₁ ∈ Finset.range (A + 1), if i₁ + m₁ = x then f i₁ m₁ else 0) *
        (∑ i₂ ∈ Finset.range (B + 1), ∑ m₂ ∈ Finset.range (B + 1), if i₂ + m₂ = y then g i₂ m₂ else 0) else 0) =
    ∑ i₁ ∈ Finset.range (A + 1), ∑ m₁ ∈ Finset.range (A + 1), ∑ i₂ ∈ Finset.range (B + 1),
      ∑ m₂ ∈ Finset.range (B + 1), if i₁ + m₁ + (i₂ + m₂) = k then
        c (i₁ + m₁) (i₂ + m₂) * (f i₁ m₁ * g i₂ m₂) else 0 := by
  simp only [sum_sum_ite_mul_sum_sum_ite, ite_sum]
  simp only [sum_comm_four (Finset.range (2 * B + 1)), sum_comm_four (Finset.range (2 * A + 1))]
  refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun i₂ hi₂ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
  simp only [Finset.mem_range] at hi₁ hm₁ hi₂ hm₂
  exact sum_sum_ite_ite_eq (2 * A) (2 * B) (i₁ + m₁) (i₂ + m₂) k (by omega) (by omega) fun x y => c x y * (f i₁ m₁ * g i₂ m₂)
end sums
end HeckeProductSums
end WeightedShifting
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
namespace HeckePolynomialProduct
open ProductHeckeRing HeckeProductSums
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)) (w : Pl F)

theorem left_sum₂ (k : ℕ) (hw : w ∉ S ∧ cP w ≠ w) (hk : k < 2 * (a + b) + 1) :
    parabolicSatake p a b S (siegelSatake p (a + b) S 0 (X (⟨w, hw.1, hw.2⟩, ⟨k, hk⟩))) =
    ∑ x ∈ Finset.range (a + b + 1), ∑ y ∈ Finset.range (a + b + 1), (if x + y = k then
      C ((qu p w : Ol p) ^ (x * (a + b - y))) *
      (∑ i₁ ∈ Finset.range (a + 1), ∑ i₂ ∈ Finset.range (b + 1), if i₁ + i₂ = x then
        C ((qu p w : Ol p) ^ (i₁ * (b - i₂))) * rename Sum.inl (tv p a S w i₁ true) *
          rename Sum.inr (tv p b S w i₂ true) else 0) *
      (∑ m₁ ∈ Finset.range (a + 1), ∑ m₂ ∈ Finset.range (b + 1), if m₁ + m₂ = y then
        C ((qu p w : Ol p) ^ ((a - m₁) * m₂)) * rename Sum.inl (tv p a S (cP w) m₁ false) *
          rename Sum.inr (tv p b S (cP w) m₂ false) else 0) else 0) := by
  simp only [siegelSatake, AlgHom.comp_apply, aeval_X, tw_zero, AlgHom.id_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y = k
  · rw [if_pos h, if_pos h, map_mul, map_mul, parabolicSatake_tv, parabolicSatake_tv, residueCardUnit_conj]
    simp only [parabolicSatake, aeval_C, algebraMap_eq]
    simp
  · rw [if_neg h, if_neg h, map_zero]
end HeckePolynomialProduct
end WeightedShifting

namespace WeightedShifting
namespace HeckePolynomialProduct
open ProductHeckeRing HeckeProductSums
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)) (w : Pl F)

theorem tw_C (n : ℕ) (j : ℤ) (c : Ol p) : tw p n S j (C c) = C c := by simp [tw]

theorem satake_rhs_sum (k : ℕ) (hw : w ∉ S ∧ cP w ≠ w) (hk : k < 2 * (a + b) + 1) :
    sU p a b S b 0 (dlt p a b S (X (⟨w, hw.1, hw.2⟩, ⟨k, hk⟩))) =
    ∑ x ∈ Finset.range (2 * a + 1), ∑ y ∈ Finset.range (2 * b + 1), (if x + y = k then
      C ((((qu p w : (Ol p)ˣ) ^ (((b * x + a * y : ℕ) : ℤ) - ((x * y : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p)) *
      (∑ i₁ ∈ Finset.range (a + 1), ∑ m₁ ∈ Finset.range (a + 1), if i₁ + m₁ = x then
        C ((qu p w : Ol p) ^ (i₁ * (a - m₁)) * (((qu p w : (Ol p)ˣ) ^ ((b : ℤ) * (i₁ : ℤ)) : (Ol p)ˣ) : Ol p) *
          (((qu p w : (Ol p)ˣ) ^ (-((b : ℤ) * (m₁ : ℤ))) : (Ol p)ˣ) : Ol p)) *
          rename Sum.inl (tv p a S w i₁ true) * rename Sum.inl (tv p a S (cP w) m₁ false) else 0) *
      (∑ i₂ ∈ Finset.range (b + 1), ∑ m₂ ∈ Finset.range (b + 1), if i₂ + m₂ = y then
        C ((qu p w : Ol p) ^ (i₂ * (b - m₂))) *
          rename Sum.inr (tv p b S w i₂ true) * rename Sum.inr (tv p b S (cP w) m₂ false) else 0) else 0) := by
  simp only [dlt, aeval_X, map_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_range] at hx hy
  by_cases h : x + y = k
  · rw [if_pos h, if_pos h]
    rw [map_mul, map_mul, FamilyProductAssembly.sU_rename_inl, FamilyProductAssembly.sU_rename_inr, siegelSatake_tu p a S b w hw x (by omega),
      siegelSatake_tu p b S 0 w hw y (by omega), tw_zero, AlgHom.id_apply]
    simp only [map_sum]
    have hC : ∀ c : Ol p, sU p a b S b 0 (C c) = C c := fun c => by simp [sU]
    rw [hC]
    congr 2
    · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
      by_cases h' : i₁ + m₁ = x
      · rw [if_pos h', if_pos h']
        simp only [map_mul, twist_heckeVariable₅, tw_C, rename_C, residueCardUnit_conj, Bool.false_eq_true, if_true, if_false]
        ring
      · rw [if_neg h', if_neg h', map_zero, map_zero]
    · funext i₂
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      by_cases h' : i₂ + m₂ = y
      · rw [if_pos h', if_pos h']
        simp only [map_mul, rename_C]
      · rw [if_neg h', if_neg h', map_zero]
  · rw [if_neg h, if_neg h, map_zero]
end HeckePolynomialProduct
end WeightedShifting

namespace WeightedShifting
namespace HeckePolynomialProduct
open ProductHeckeRing HeckeProductSums

theorem coef {M : Type} [CommRing M] (u : Mˣ) (a b i₁ i₂ m₁ m₂ : ℕ) (h1 : i₂ ≤ b) (h2 : m₁ ≤ a) (h3 : m₂ ≤ b) :
    (u : M) ^ ((i₁ + i₂) * (a + b - (m₁ + m₂))) * (u : M) ^ (i₁ * (b - i₂)) * (u : M) ^ ((a - m₁) * m₂) =
      ((u ^ (((b * (i₁ + m₁) + a * (i₂ + m₂) : ℕ) : ℤ) - (((i₁ + m₁) * (i₂ + m₂) : ℕ) : ℤ)) : Mˣ) : M) *
        ((u : M) ^ (i₁ * (a - m₁)) * ((u ^ ((b : ℤ) * (i₁ : ℤ)) : Mˣ) : M) * ((u ^ (-((b : ℤ) * (m₁ : ℤ))) : Mˣ) : M)) *
        (u : M) ^ (i₂ * (b - m₂)) := by
  have e : ∀ n : ℕ, (u : M) ^ n = ((u ^ (n : ℤ) : Mˣ) : M) := fun n => by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  simp only [e, ← Units.val_mul, ← zpow_add]
  congr 2
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub (show m₁ + m₂ ≤ a + b by omega)]
  ring

theorem heckeProd : HeckeProd := by
  intro F _ _ p _ a b S hS
  refine MvPolynomial.algHom_ext fun x => ?_
  obtain ⟨⟨w, hw⟩, ⟨k, hk⟩⟩ := x
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  refine (left_sum₂ p a b S w k hw hk).trans ((sum_convolution_left_eq (a + b) a b k rfl
    (fun x y => C ((qu p w : Ol p) ^ (x * (a + b - y))))
    (fun i₁ i₂ => C ((qu p w : Ol p) ^ (i₁ * (b - i₂))) * rename Sum.inl (tv p a S w i₁ true) *
          rename Sum.inr (tv p b S w i₂ true))
    (fun m₁ m₂ => C ((qu p w : Ol p) ^ ((a - m₁) * m₂)) * rename Sum.inl (tv p a S (cP w) m₁ false) *
          rename Sum.inr (tv p b S (cP w) m₂ false))).trans ?_)
  refine Eq.trans ?_ ((satake_rhs_sum p a b S w k hw hk).trans (sum_convolution_right_eq a b k
    (fun x y => C ((((qu p w : (Ol p)ˣ) ^ (((b * x + a * y : ℕ) : ℤ) - ((x * y : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p)))
    (fun i₁ m₁ => C ((qu p w : Ol p) ^ (i₁ * (a - m₁)) * (((qu p w : (Ol p)ˣ) ^ ((b : ℤ) * (i₁ : ℤ)) : (Ol p)ˣ) : Ol p) *
          (((qu p w : (Ol p)ˣ) ^ (-((b : ℤ) * (m₁ : ℤ))) : (Ol p)ˣ) : Ol p)) *
          rename Sum.inl (tv p a S w i₁ true) * rename Sum.inl (tv p a S (cP w) m₁ false))
    (fun i₂ m₂ => C ((qu p w : Ol p) ^ (i₂ * (b - m₂))) *
          rename Sum.inr (tv p b S w i₂ true) * rename Sum.inr (tv p b S (cP w) m₂ false)))).symm
  refine Finset.sum_congr rfl fun i₁ hi₁ => Finset.sum_congr rfl fun m₁ hm₁ =>
    Finset.sum_congr rfl fun i₂ hi₂ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
  simp only [Finset.mem_range] at hi₁ hm₁ hi₂ hm₂
  by_cases h : i₁ + i₂ + (m₁ + m₂) = k
  · rw [if_pos h, if_pos (by omega)]
    have hc := congrArg (C (σ := IxG a S ⊕ IxG b S)) (coef (qu p w) a b i₁ i₂ m₁ m₂ (by omega) (by omega) (by omega))
    simp only [map_mul] at hc ⊢
    linear_combination (rename Sum.inl (tv p a S w i₁ true) * rename Sum.inr (tv p b S w i₂ true) *
      rename Sum.inl (tv p a S (cP w) m₁ false) * rename Sum.inr (tv p b S (cP w) m₂ false)) * hc
  · rw [if_neg h, if_neg (by omega)]
end HeckePolynomialProduct
end WeightedShifting
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GaussianBinomialFactor
variable {T : Type} [CommRing T]

def prodPowSubOne (x : T) (k : ℕ) : T := ∏ i ∈ Finset.Icc 1 k, (x ^ i - 1)

theorem qP_succ_eq_mul (x : T) (k : ℕ) : prodPowSubOne x (k + 1) = prodPowSubOne x k * (x ^ (k + 1) - 1) := by
  unfold prodPowSubOne
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem qP_zero_eq_one (x : T) : prodPowSubOne x 0 = 1 := by simp [prodPowSubOne]

theorem gaussian_binomial_integral (x : T) : ∀ m n : ℕ, ∃ g : T, prodPowSubOne x (m + n) = g * (prodPowSubOne x m * prodPowSubOne x n) := by
  intro m
  induction m with
  | zero => intro n; exact ⟨1, by simp [qP_zero_eq_one]⟩
  | succ m ih =>
    intro n
    induction n with
    | zero => exact ⟨1, by simp [qP_zero_eq_one]⟩
    | succ n ihn =>
      obtain ⟨g₁, h₁⟩ := ih (n + 1)
      obtain ⟨g₂, h₂⟩ := ihn
      refine ⟨g₁ + x ^ (m + 1) * g₂, ?_⟩
      have e1 : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
      have e2 : m + (n + 1) = m + n + 1 := by omega
      have e3 : m + 1 + n = m + n + 1 := by omega
      rw [e2] at h₁
      rw [e3] at h₂
      rw [e1, qP_succ_eq_mul, qP_succ_eq_mul x m, qP_succ_eq_mul x n]
      rw [qP_succ_eq_mul x n] at h₁
      rw [qP_succ_eq_mul x m] at h₂
      linear_combination (x ^ (m + 1) - 1) * h₁ + x ^ (m + 1) * (x ^ (n + 1) - 1) * h₂

theorem tri (k₁ k₂ : ℕ) : (k₁ + k₂) * (k₁ + k₂ - 1) / 2 = k₁ * (k₁ - 1) / 2 + k₂ * (k₂ - 1) / 2 + k₁ * k₂ := by
  have ev : ∀ k : ℕ, k * (k - 1) / 2 * 2 = k * (k - 1) := fun k =>
    Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  rw [Nat.add_mul (k₁ * (k₁ - 1) / 2 + k₂ * (k₂ - 1) / 2), Nat.add_mul (k₁ * (k₁ - 1) / 2), ev, ev]
  rcases k₁ with _ | k₁ <;> rcases k₂ with _ | k₂
  · simp
  · simp
  · simp
  · simp only [Nat.add_sub_cancel, show k₁ + 1 + (k₂ + 1) - 1 = k₁ + k₂ + 1 by omega]
    ring
end GaussianBinomialFactor
end WeightedShifting

namespace WeightedShifting
namespace GaussianBinomialFactor
variable {T : Type} [CommRing T]

theorem exp_le (A B k₁ k₂ : ℕ) (h₁ : k₁ ≤ 2 * A) (h₂ : k₂ ≤ 2 * B) : k₁ * k₂ ≤ B * k₁ + A * k₂ := by
  zify at h₁ h₂ ⊢
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ k₁ by positivity) (show (0 : ℤ) ≤ 2 * B - k₂ by linarith),
    mul_nonneg (show (0 : ℤ) ≤ k₂ by positivity) (show (0 : ℤ) ≤ 2 * A - k₁ by linarith)]

theorem hpoly_fac (A B ℓ : ℕ) (t₁ t₂ : ℕ → T) :
    UnitarySimilitudeShimura.hpoly (2 * (A + B)) ℓ (fun k => ∑ k₁ ∈ Finset.range (2 * A + 1), ∑ k₂ ∈ Finset.range (2 * B + 1),
      if k₁ + k₂ = k then (ℓ : T) ^ (B * k₁ + A * k₂ - k₁ * k₂) * t₁ k₁ * t₂ k₂ else 0) =
    UnitarySimilitudeShimura.hpoly (2 * A) ℓ (fun k => (ℓ : T) ^ (B * k) * t₁ k) * UnitarySimilitudeShimura.hpoly (2 * B) ℓ (fun k => (ℓ : T) ^ (A * k) * t₂ k) := by
  unfold UnitarySimilitudeShimura.hpoly
  rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum, map_sum]
  have e : ∀ k ∈ Finset.range (2 * (A + B) + 1), ∀ k₁ ∈ Finset.range (2 * A + 1), ∀ k₂ ∈ Finset.range (2 * B + 1),
      monomial (2 * (A + B) - k) ((-1) ^ k * (ℓ : T) ^ (k * (k - 1) / 2) *
        (if k₁ + k₂ = k then (ℓ : T) ^ (B * k₁ + A * k₂ - k₁ * k₂) * t₁ k₁ * t₂ k₂ else 0)) =
      if k₁ + k₂ = k then monomial (2 * (A + B) - (k₁ + k₂)) ((-1) ^ (k₁ + k₂) *
        (ℓ : T) ^ ((k₁ + k₂) * (k₁ + k₂ - 1) / 2) * ((ℓ : T) ^ (B * k₁ + A * k₂ - k₁ * k₂) * t₁ k₁ * t₂ k₂)) else 0 := by
    intro k _ k₁ _ k₂ _
    split_ifs with h
    · subst h; rfl
    · simp
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ =>
    e k hk k₁ hk₁ k₂ hk₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  simp only [Finset.mem_range] at hk₁ hk₂
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega)), monomial_mul_monomial]
  rw [show 2 * (A + B) - (k₁ + k₂) = 2 * A - k₁ + (2 * B - k₂) by omega]
  congr 1
  · rw [tri, pow_add (-1 : T)]
    have hle := exp_le A B k₁ k₂ (by omega) (by omega)
    have hx : (ℓ : T) ^ (k₁ * (k₁ - 1) / 2 + k₂ * (k₂ - 1) / 2 + k₁ * k₂) * (ℓ : T) ^ (B * k₁ + A * k₂ - k₁ * k₂) =
        (ℓ : T) ^ (k₁ * (k₁ - 1) / 2) * (ℓ : T) ^ (B * k₁) * ((ℓ : T) ^ (k₂ * (k₂ - 1) / 2) * (ℓ : T) ^ (A * k₂)) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [show B * k₁ + A * k₂ - k₁ * k₂ = d from Nat.sub_eq_of_eq_add (by rw [hd]; ring)]
      linarith
    linear_combination ((-1 : T) ^ k₁ * (-1) ^ k₂ * t₁ k₁ * t₂ k₂) * hx
end GaussianBinomialFactor
end WeightedShifting
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ResultantFactorisation
variable {T : Type} [CommRing T]

theorem hp_coeff (N q : ℕ) (τ : ℕ → T) (i : ℕ) :
    (UnitarySimilitudeShimura.hpoly N q τ).coeff i =
      if i ≤ N then (-1) ^ (N - i) * (q : T) ^ ((N - i) * (N - i - 1) / 2) * τ (N - i) else 0 := by
  unfold UnitarySimilitudeShimura.hpoly
  rw [finset_sum_coeff]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (N - i)]
    · rw [if_pos (by omega)]
    · intro j hj hji
      rw [if_neg]
      simp only [Finset.mem_range] at hj
      omega
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    simp only [Finset.mem_range] at hj
    omega

theorem hp_natDeg [Nontrivial T] (N q : ℕ) (τ : ℕ → T) (h0 : τ 0 = 1) : (UnitarySimilitudeShimura.hpoly N q τ).natDegree = N := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (UnitarySimilitudeShimura.CC.natDeg_hpoly N q τ) ?_
  rw [hp_coeff, if_pos le_rfl]
  simp [h0]

theorem hp_scale [Nontrivial T] (N q : ℕ) (τ : ℕ → T) (h0 : τ 0 = 1) (c : T) :
    UnitarySimilitudeShimura.hpoly N q (fun k => c ^ k * τ k) = (UnitarySimilitudeShimura.hpoly N q τ).scaleRoots c := by
  ext i
  rw [coeff_scaleRoots, hp_coeff, hp_coeff, hp_natDeg N q τ h0]
  split_ifs <;> ring

theorem comp_coeff (p : T[X]) (a : T) (i : ℕ) : (p.comp (C a * X)).coeff i = a ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

theorem comp_scale (p : T[X]) (a c : T) (hd : (p.comp (C a * X)).natDegree = p.natDegree) :
    (p.scaleRoots c).comp (C a * X) = (p.comp (C a * X)).scaleRoots c := by
  ext i
  rw [comp_coeff, coeff_scaleRoots, coeff_scaleRoots, comp_coeff, hd]
  ring

theorem comp_natDeg [IsDomain T] (p : T[X]) (a : T) (ha : a ≠ 0) : (p.comp (C a * X)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X a ha, mul_one]
end ResultantFactorisation
end WeightedShifting

namespace WeightedShifting
namespace ResultantFactorisation
variable {T : Type} [CommRing T]

theorem resultant_factorisation [IsDomain T] (A B ℓ : ℕ) (hℓ : (ℓ : T) ≠ 0) (τ₁ τ₂ : ℕ → T) (h₁ : τ₁ 0 = 1) (h₂ : τ₂ 0 = 1) :
    ∃ c : T, MvPolynomial.aeval (fun k => ∑ k₁ ∈ Finset.range (2 * A + 1), ∑ k₂ ∈ Finset.range (2 * B + 1),
      if k₁ + k₂ = k then (ℓ : T) ^ (B * k₁ + A * k₂ - k₁ * k₂) * τ₁ k₁ * τ₂ k₂ else 0) (UnitarySimilitudeShimura.CC.Pres (2 * (A + B)) ℓ) =
    c * (MvPolynomial.aeval τ₁ (UnitarySimilitudeShimura.CC.Pres (2 * A) ℓ) * MvPolynomial.aeval τ₂ (UnitarySimilitudeShimura.CC.Pres (2 * B) ℓ)) := by
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval, GaussianBinomialFactor.hpoly_fac]
  have hs₁ : UnitarySimilitudeShimura.hpoly (2 * A) ℓ (fun k => (ℓ : T) ^ (B * k) * τ₁ k) =
      (UnitarySimilitudeShimura.hpoly (2 * A) ℓ τ₁).scaleRoots ((ℓ : T) ^ B) := by
    rw [← hp_scale _ _ _ h₁]; congr 1; funext k; rw [pow_mul]
  have hs₂ : UnitarySimilitudeShimura.hpoly (2 * B) ℓ (fun k => (ℓ : T) ^ (A * k) * τ₂ k) =
      (UnitarySimilitudeShimura.hpoly (2 * B) ℓ τ₂).scaleRoots ((ℓ : T) ^ A) := by
    rw [← hp_scale _ _ _ h₂]; congr 1; funext k; rw [pow_mul]
  set f₁ := UnitarySimilitudeShimura.hpoly (2 * A) ℓ τ₁
  set f₂ := UnitarySimilitudeShimura.hpoly (2 * B) ℓ τ₂
  have d₁ : f₁.natDegree = 2 * A := hp_natDeg _ _ _ h₁
  have d₂ : f₂.natDegree = 2 * B := hp_natDeg _ _ _ h₂
  have e₁ : (f₁.comp (C (ℓ : T) * X)).natDegree = f₁.natDegree := comp_natDeg _ _ hℓ
  have e₂ : (f₂.comp (C (ℓ : T) * X)).natDegree = f₂.natDegree := comp_natDeg _ _ hℓ
  rw [hs₁, hs₂, mul_comp, comp_scale f₁ _ _ e₁, comp_scale f₂ _ _ e₂]
  set g₁ := f₁.comp (C (ℓ : T) * X)
  set g₂ := f₂.comp (C (ℓ : T) * X)
  set A₁ := f₁.scaleRoots ((ℓ : T) ^ B)
  set A₂ := f₂.scaleRoots ((ℓ : T) ^ A)
  set B₁ := g₁.scaleRoots ((ℓ : T) ^ B)
  set B₂ := g₂.scaleRoots ((ℓ : T) ^ A)
  have a₁ : A₁.natDegree = 2 * A := by rw [natDegree_scaleRoots, d₁]
  have a₂ : A₂.natDegree = 2 * B := by rw [natDegree_scaleRoots, d₂]
  have b₁ : B₁.natDegree = 2 * A := by rw [natDegree_scaleRoots, e₁, d₁]
  have b₂ : B₂.natDegree = 2 * B := by rw [natDegree_scaleRoots, e₂, d₂]
  have hB : (B₁ * B₂).natDegree ≤ 2 * (A + B) :=
    natDegree_mul_le.trans (by rw [b₁, b₂]; omega)
  have r0 := resultant_mul_left A₁ A₂ (B₁ * B₂) (2 * (A + B)) hB
  rw [a₁, a₂, show 2 * A + 2 * B = 2 * (A + B) by ring] at r0
  have hm₁ := resultant_mul_right A₁ B₁ B₂ A₁.natDegree le_rfl
  have hm₂ := resultant_mul_right A₂ B₁ B₂ A₂.natDegree le_rfl
  rw [b₁, b₂, show 2 * A + 2 * B = 2 * (A + B) by ring, a₁] at hm₁
  rw [b₁, b₂, show 2 * A + 2 * B = 2 * (A + B) by ring, a₂] at hm₂
  rw [r0, hm₁, hm₂]
  have k₁ := resultant_scaleRoots f₁ g₁ ((ℓ : T) ^ B)
  have k₂ := resultant_scaleRoots f₂ g₂ ((ℓ : T) ^ A)
  rw [e₁, d₁] at k₁
  rw [e₂, d₂] at k₂
  have k₁' : A₁.resultant B₁ (2 * A) (2 * A) = ((ℓ : T) ^ B) ^ (2 * A * (2 * A)) * f₁.resultant g₁ (2 * A) (2 * A) := by
    rw [← k₁, a₁, b₁]
  have k₂' : A₂.resultant B₂ (2 * B) (2 * B) = ((ℓ : T) ^ A) ^ (2 * B * (2 * B)) * f₂.resultant g₂ (2 * B) (2 * B) := by
    rw [← k₂, a₂, b₂]
  refine ⟨((ℓ : T) ^ B) ^ (2 * A * (2 * A)) * A₁.resultant B₂ (2 * A) (2 * B) *
    (A₂.resultant B₁ (2 * B) (2 * A) * ((ℓ : T) ^ A) ^ (2 * B * (2 * B))), ?_⟩
  rw [k₁', k₂']
  ring
end ResultantFactorisation
end WeightedShifting
end
end
