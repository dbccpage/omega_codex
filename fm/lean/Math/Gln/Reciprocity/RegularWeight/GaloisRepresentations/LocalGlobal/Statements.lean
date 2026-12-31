import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.Induction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LocalGlobal₂
open AutomorphyLifting.TrivialMonodromyCompatibility (IsAttachedSemisimple NoN)
def AllG (Q : ∀ (l m : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → ∀ (π : AutomorphicRepresentationsGL.FC m), Rep m (Ol l) → ∀ P : Ideal Zb, P.IsMaximal → Prop) : Prop :=
  ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal),
    0 < m → Nice π.k → π.π.IsRegularAlgebraic → IsAttachedSemisimple π l ι r → (l : Zb) ∉ P → Q l m ι π r P hP
def LocalGlobalSemisimple₂ : Prop := AllG fun l m _ ι π r P hP => ∀ g ∈ (π.pt P hP).W, ι (gen r g).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) g
def LocalGlobalFull₂ : Prop := AllG fun l m _ ι π r P hP => wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP
def LocalGlobalZeroMonodromy : Prop := AllG fun l m _ ι π r P hP => NoN (π.normalizedTwistParameter P hP) →
  (∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal, NoN (π.normalizedTwistParameter (c • P) hc)) →
  wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP
open UnitaryTraceFormula in
def IwahoriLocalGlobalSemisimple : Prop := AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ)
  (S : Finset (Pl F)) (r : Rep N (Ol p)), 0 < N → UnitarySimilitudeShimura.Base F E₀ → IsLargeCMField F (2 * N) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → ovP F p ⊆ S →
  P.Wt wt → (∀ w ∉ S, (P.loc w).Sph) → IsRep (Gal F) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) →
  (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over F w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w) (α : Fin N → ℂ), w ∉ ovP F p → UnitarySimilitudeShimura.SplitE E₀ w → NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w) α →
    AutomorphicRepresentationsGL.Fixes (P.loc (cP w)) (AutomorphicRepresentationsGL.Iw (cP w) N) →
    (∀ φ, IsFrob F v.P φ → (gen r φ⁻¹).val.charpoly.map ι.toRingHom = NormalizedHeckePolynomial N w (Finset.univ.val.map α)) ∧
      ∀ s ∈ Ine v.P ⊓ Gal F, IsNilpotent ((gen r s).val - 1)
def LocalGlobalSemisimpleOfIwahori : Prop := St.GaloisRepExistsAlmostEverywhere → IwahoriLocalGlobalSemisimple → LocalGlobalSemisimple₂
def ZeroOf : Prop := St.GaloisRepExistsConjUnramified → LocalGlobalZeroMonodromy
def AllOf : Prop := St.GaloisRepExistsAlmostEverywhere → LocalGlobalSemisimple₂ → St.GaloisRepresentationExists
def LevOf : Prop := LocalGlobalFull₂ → ∀ k, St.FontaineMazurIrreducible k → St.FontaineMazurExactUnramified k
def LocalGlobalImplications : Prop := St.GaloisRepExistsAlmostEverywhere → (LocalGlobalSemisimple₂ → St.LocalGlobalSemisimple) ∧ (LocalGlobalFull₂ → St.LocalGlobalFull) ∧ (LocalGlobalZeroMonodromy → St.LocalGlobalMonodromyZero)
def TwoOf : Prop := ∀ k, St.FontaineMazurIrreducible k → St.OddTwo k
def ConjugateSelfDualPairingSymmetric : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ F → W0.rk π = n →
  World.Alg (W := W0) {π} ((n : ℤ) - 1) → World.Reg (W := W0) {π} → World.IsConjugateSelfDualTwist (W := W0) {π} 1 → DworkFamily.St.IsRep F ρ → St.IsUnramifiedAlmostEverywhere F ρ → St.Irr F ρ →
  World.FrobeniusSatakeMatch (W := W0) ι {π} ((n : ℤ) - 1) ρ → IsSymmetricPairingPolarised F ρ
def SgnCOf : Prop := St.GaloisRepresentationIrreducible → ConjugateSelfDualPairingSymmetric
def SignOf : Prop := ConjugateSelfDualPairingSymmetric → ∀ k, St.FontaineMazurIrreducible k → St.OddSign k
end RegularReciprocity.LocalGlobal₂
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation
open RegularReciprocity.LocalGlobal₂

def SymmetricPairingHypotheses (p : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n) : Prop :=
  IsCMNumberField₂ F ∧ W0.rk π = n ∧ World.Alg (W := W0) {π} ((n : ℤ) - 1) ∧ World.Reg (W := W0) {π} ∧
    World.IsConjugateSelfDualTwist (W := W0) {π} 1 ∧ DworkFamily.St.IsRep F ρ ∧ St.IsUnramifiedAlmostEverywhere F ρ ∧ St.Irr F ρ ∧ World.FrobeniusSatakeMatch (W := W0) ι {π} ((n : ℤ) - 1) ρ

def IsCyclotomicMultiplierPairing {p : ℕ} [Fact p.Prime] {n : ℕ} (F : Fld) (ρ : DworkFamily.St.Rep p n) (c : DworkFamily.St.AbsGaloisRat) (X : Matrix (Fin n) (Fin n) (Ql p)) : Prop :=
  ∀ g ∈ DworkFamily.St.Gal F, (ρ g).valᵀ * X * (ρ (c * g * c)).val = (DworkFamily.St.eps p g)⁻¹ ^ (n - 1) • X

def ExX : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n),
  SymmetricPairingHypotheses p F ι π n ρ → ∀ c, St.IsComplexConjugationElement c → ∃ X : GL (Fin n) (Ql p), IsCyclotomicMultiplierPairing F ρ c X.val

def SchurT : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (n : ℕ) (ρ : DworkFamily.St.Rep p n) (c : DworkFamily.St.AbsGaloisRat), IsCMNumberField₂ F → DworkFamily.St.IsRep F ρ →
  St.Irr F ρ → St.IsComplexConjugationElement c → ∀ X : GL (Fin n) (Ql p), IsCyclotomicMultiplierPairing F ρ c X.val → X.valᵀ = X.val ∨ X.valᵀ = -X.val

def NoAltEven : Prop := St.GaloisRepresentationIrreducible → ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n),
  SymmetricPairingHypotheses p F ι π n ρ → Even n → ∀ c, St.IsComplexConjugationElement c → ∀ X : GL (Fin n) (Ql p), IsCyclotomicMultiplierPairing F ρ c X.val → X.valᵀ = -X.val → False


section
variable {p : ℕ} [Fact p.Prime]
def IsPairingWithMultiplier {m : ℕ} (F : Fld) (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (c : DworkFamily.St.AbsGaloisRat) (χ : DworkFamily.St.AbsGaloisRat → Ql p)
    (X : Matrix (Fin m) (Fin m) (Ql p)) : Prop :=
  ∀ g ∈ DworkFamily.St.Gal F, (r g)ᵀ * X * r (c * g * c) = χ g • X
def IsMultiplicativeOnGalois {m : ℕ} (F : Fld) (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) : Prop :=
  r 1 = 1 ∧ ∀ a ∈ DworkFamily.St.Gal F, ∀ b ∈ DworkFamily.St.Gal F, r (a * b) = r a * r b
def IsIrreducibleOnGalois {m : ℕ} (F : Fld) (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) : Prop :=
  ∀ V : Submodule (Ql p) (Fin m → Ql p), (∀ g ∈ DworkFamily.St.Gal F, ∀ v ∈ V, r g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def IsInvolutionInvariantCharacter (F : Fld) (c : DworkFamily.St.AbsGaloisRat) (χ : DworkFamily.St.AbsGaloisRat → Ql p) : Prop :=
  c * c = 1 ∧ (∀ a ∈ DworkFamily.St.Gal F, ∀ b ∈ DworkFamily.St.Gal F, χ (a * b) = χ a * χ b) ∧
    ∀ g ∈ DworkFamily.St.Gal F, c * g * c ∈ DworkFamily.St.Gal F ∧ χ (c * g * c) = χ g ∧ χ g ≠ 0
def rA {m : ℕ} (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (y : DworkFamily.St.AbsGaloisRat →₀ Ql p) : Matrix (Fin m) (Fin m) (Ql p) :=
  y.sum fun g a => a • r g
def twistedAntiInvolution (c : DworkFamily.St.AbsGaloisRat) (χ : DworkFamily.St.AbsGaloisRat → Ql p) (y : DworkFamily.St.AbsGaloisRat →₀ Ql p) : DworkFamily.St.AbsGaloisRat →₀ Ql p :=
  y.sum fun g a => Finsupp.single (c * g⁻¹ * c) (χ g * a)
def SkV {m : ℕ} (F : Fld) (c : DworkFamily.St.AbsGaloisRat) (χ : DworkFamily.St.AbsGaloisRat → Ql p) (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) : Prop :=
  ∀ y z : DworkFamily.St.AbsGaloisRat →₀ Ql p, (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F → (↑z.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F →
    twistedAntiInvolution c χ y = -y → twistedAntiInvolution c χ z = -z → ¬ (rA r y * rA r z).charpoly.Separable
def directSumCharacter {m : ℕ} (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (ψ : DworkFamily.St.AbsGaloisRat → Ql p) :
    DworkFamily.St.AbsGaloisRat → Matrix (Fin (m + 1)) (Fin (m + 1)) (Ql p) :=
  fun g => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (r g) 0 0 (Matrix.of fun _ _ => ψ g))
end
def TrLim {p : ℕ} [Fact p.Prime] {m : ℕ} (F : Fld) (rs : ℕ → DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p))
    (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) : Prop :=
  ∀ g ∈ DworkFamily.St.Gal F, Tendsto (fun j => (rs j g).trace) atTop (nhds (r g).trace)

def SchurM : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (m : ℕ) (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (c : DworkFamily.St.AbsGaloisRat)
  (χ : DworkFamily.St.AbsGaloisRat → Ql p) (X : Matrix (Fin m) (Fin m) (Ql p)), IsInvolutionInvariantCharacter F c χ → IsMultiplicativeOnGalois F r → IsIrreducibleOnGalois F r → X.det ≠ 0 →
  IsPairingWithMultiplier F r c χ X → Xᵀ = X ∨ Xᵀ = -X
def SkSym : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (m : ℕ) (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (c : DworkFamily.St.AbsGaloisRat)
  (χ : DworkFamily.St.AbsGaloisRat → Ql p) (X : Matrix (Fin m) (Fin m) (Ql p)), 2 ≤ m → IsInvolutionInvariantCharacter F c χ → IsMultiplicativeOnGalois F r → Xᵀ = X → X.det ≠ 0 →
  IsPairingWithMultiplier F r c χ X → SkV F c χ r
def SkAlt : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (m : ℕ) (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (c : DworkFamily.St.AbsGaloisRat)
  (χ : DworkFamily.St.AbsGaloisRat → Ql p) (X : Matrix (Fin m) (Fin m) (Ql p)) (ψ : DworkFamily.St.AbsGaloisRat → Ql p), 2 ≤ m → IsInvolutionInvariantCharacter F c χ → IsMultiplicativeOnGalois F r →
  IsIrreducibleOnGalois F r → Xᵀ = -X → X.det ≠ 0 → IsPairingWithMultiplier F r c χ X → IsMultiplicativeOnGalois F (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) →
  (∀ g ∈ DworkFamily.St.Gal F, ψ g * ψ (c * g * c) = χ g) → ¬ SkV F c χ r ∧ ¬ SkV F c χ (directSumCharacter r ψ)
def SkLim : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (m : ℕ) (rs : ℕ → DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p))
  (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (c : DworkFamily.St.AbsGaloisRat) (χ : DworkFamily.St.AbsGaloisRat → Ql p), IsInvolutionInvariantCharacter F c χ →
  (∀ j, IsMultiplicativeOnGalois F (rs j)) → IsMultiplicativeOnGalois F r → TrLim F rs r → (∀ j, SkV F c χ (rs j)) → SkV F c χ r
def Approx : Prop := St.GaloisRepresentationIrreducible → ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n),
  SymmetricPairingHypotheses p F ι π n ρ → Even n → 2 ≤ n → ∀ c, St.IsComplexConjugationElement c → ∃ (L : Fld), DworkFamily.St.Gal L ≤ DworkFamily.St.Gal F ∧
    IsInvolutionInvariantCharacter L c (fun g => (DworkFamily.St.eps p g)⁻¹ ^ (n - 1)) ∧ IsIrreducibleOnGalois L (fun g => (ρ g).val) ∧
    ∃ rs : ℕ → DworkFamily.St.AbsGaloisRat → Matrix (Fin n) (Fin n) (Ql p), TrLim L rs (fun g => (ρ g).val) ∧ ∀ j, IsMultiplicativeOnGalois L (rs j) ∧
      IsIrreducibleOnGalois L (rs j) ∧ (∃ X : Matrix (Fin n) (Fin n) (Ql p), X.det ≠ 0 ∧ IsPairingWithMultiplier L (rs j) c (fun g => (DworkFamily.St.eps p g)⁻¹ ^ (n - 1)) X) ∧
      ∃ ψ : DworkFamily.St.AbsGaloisRat → Ql p, IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧
        (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = (DworkFamily.St.eps p g)⁻¹ ^ (n - 1)) ∧
        ∃ ss : ℕ → DworkFamily.St.AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p), TrLim L ss (directSumCharacter (rs j) ψ) ∧ ∀ k, IsMultiplicativeOnGalois L (ss k) ∧
          ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p), Xᵀ = X ∧ X.det ≠ 0 ∧
            IsPairingWithMultiplier L (ss k) c (fun g => (DworkFamily.St.eps p g)⁻¹ ^ (n - 1)) X

theorem not_alt_odd {p n : ℕ} [Fact p.Prime] (hn : Odd n) (X : GL (Fin n) (Ql p)) (hX : X.valᵀ = -X.val) : False := by
  have h1 : X.val.det = -X.val.det := by
    have := congrArg Matrix.det hX
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow] at this
    simpa using this
  have h2 : X.val.det = 0 := by
    have : (2 : Ql p) * X.val.det = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne_zero
    · exact h
  have hu : IsUnit X.val.det := (Matrix.isUnit_iff_isUnit_det _).mp X.isUnit
  exact hu.ne_zero h2

theorem sgnCOf_of (hX : ExX) (hS : SchurT) (hE : NoAltEven) : SgnCOf := by
  intro hirr p _ F ι π n ρ hF hrk halg hreg polarization_condition hrep hunr hI hmt c hc
  have hH : SymmetricPairingHypotheses p F ι π n ρ := ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩
  obtain ⟨X, hXp⟩ := hX p F ι π n ρ hH c hc
  rcases hS p F n ρ c hF hrep hI hc X hXp with hs | ha
  · exact ⟨X, hs, hXp⟩
  · exfalso
    rcases Nat.even_or_odd n with he | ho
    · exact hE hirr p F ι π n ρ hH he c hc X hXp ha
    · exact not_alt_odd ho X ha

end RegularReciprocity.SignApproximation
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem r_inv {F : Fld} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (hr : IsMultiplicativeOnGalois F r) {g : DworkFamily.St.AbsGaloisRat}
    (hg : g ∈ DworkFamily.St.Gal F) : IsUnit (r g) := by
  have h := hr.2 g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, hr.1] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b := (r g⁻¹).det)
    (by rw [← Matrix.det_mul, ← h, Matrix.det_one])))

theorem pair_tr {F : Fld} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → Ql p}
    {X : Matrix (Fin m) (Fin m) (Ql p)} (hc : IsInvolutionInvariantCharacter F c χ) (hX : IsPairingWithMultiplier F r c χ X) : IsPairingWithMultiplier F r c χ Xᵀ := by
  intro g hg
  obtain ⟨hg', hχ, -⟩ := hc.2.2 g hg
  have h := congrArg Matrix.transpose (hX (c * g * c) hg')
  have e : c * (c * g * c) * c = g := by
    calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
      _ = g := by rw [hc.1]; simp
  rw [e, hχ] at h
  simpa [Matrix.transpose_mul, Matrix.transpose_smul, mul_assoc] using h

theorem comm_Y {F : Fld} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → Ql p}
    {X : Matrix (Fin m) (Fin m) (Ql p)} (hc : IsInvolutionInvariantCharacter F c χ) (hr : IsMultiplicativeOnGalois F r) (hd : X.det ≠ 0) (hX : IsPairingWithMultiplier F r c χ X)
    {h : DworkFamily.St.AbsGaloisRat} (hh : h ∈ DworkFamily.St.Gal F) : r h * (X⁻¹ * Xᵀ) = X⁻¹ * Xᵀ * r h := by
  obtain ⟨hh', -, -⟩ := hc.2.2 h hh
  set g := c * h * c
  have e : c * g * c = h := by
    calc c * g * c = (c * c) * h * (c * c) := by simp only [g, mul_assoc]
      _ = h := by rw [hc.1]; simp
  have h1 := hX g hh'
  have h2 := pair_tr hc hX g hh'
  rw [e] at h1 h2
  have hdu : IsUnit X.det := isUnit_iff_ne_zero.mpr hd
  have hA : IsUnit ((r g)ᵀ * X) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (r_inv hr hh')).mul hdu)
  apply hA.mul_left_cancel
  have eX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdu
  calc (r g)ᵀ * X * (r h * (X⁻¹ * Xᵀ)) = ((r g)ᵀ * X * r h) * (X⁻¹ * Xᵀ) := by simp only [mul_assoc]
    _ = χ g • Xᵀ := by rw [h1, Matrix.smul_mul, ← mul_assoc, eX, one_mul]
    _ = (r g)ᵀ * X * (X⁻¹ * Xᵀ * r h) := by
      rw [← h2]; simp only [← mul_assoc]; rw [mul_assoc ((r g)ᵀ) X X⁻¹, eX, mul_one]

theorem schur_scalar {F : Fld} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (hI : IsIrreducibleOnGalois F r) [NeZero m]
    {Y : Matrix (Fin m) (Fin m) (Ql p)} (hY : ∀ h ∈ DworkFamily.St.Gal F, r h * Y = Y * r h) : ∃ a : Ql p, Y = a • 1 := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Y)
  refine ⟨a, ?_⟩
  set V := Module.End.eigenspace (Matrix.toLin' Y) a
  have hst : ∀ g ∈ DworkFamily.St.Gal F, ∀ v ∈ V, r g *ᵥ v ∈ V := by
    intro g hg v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    simp only [Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hY g hg, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hI V hst with h | h
  · exact absurd h ha
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ V := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv]; simp

theorem schurM : SchurM := by
  intro p _ F m r c χ X hc hr hI hd hX
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; left; ext i; exact i.elim0
  have : NeZero m := ⟨hpos.ne'⟩
  obtain ⟨a, ha⟩ := schur_scalar hI fun h hh => comm_Y hc hr hd hX hh
  have hXu : IsUnit X := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have e1 : Xᵀ = a • X := by
    have : X * (X⁻¹ * Xᵀ) = Xᵀ := by rw [← mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hXu), one_mul]
    rw [← this, ha, Matrix.mul_smul, mul_one]
  have e2 : X = (a * a) • X := by
    have := congrArg Matrix.transpose e1
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, e1, smul_smul] at this
    exact this
  have hX0 : X ≠ 0 := by
    intro h0; apply hd; rw [h0]; simp
  have ha2 : a * a = 1 := by
    by_contra hne
    apply hX0
    have : (a * a - 1) • X = 0 := by rw [sub_smul, ← e2, one_smul, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  have : (a - 1) * (a + 1) = 0 := by linear_combination ha2
  rcases mul_eq_zero.mp this with h1 | h1
  · left; rw [e1, sub_eq_zero.mp h1, one_smul]
  · right; rw [e1, eq_neg_of_add_eq_zero_left h1, neg_one_smul]

theorem eps_mul' (a b : DworkFamily.St.AbsGaloisRat) : DworkFamily.St.eps p (a * b) = DworkFamily.St.eps p a * DworkFamily.St.eps p b := by
  unfold DworkFamily.St.eps
  have e : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  rw [e, map_mul, Units.val_mul, PadicInt.coe_mul, map_mul]

theorem eps_one' : DworkFamily.St.eps p (1 : DworkFamily.St.AbsGaloisRat) = 1 := by
  unfold DworkFamily.St.eps
  rw [show (1 : DworkFamily.St.AbsGaloisRat).toRingEquiv = 1 from rfl, map_one, Units.val_one, PadicInt.coe_one, map_one]

theorem eps_ne' (g : DworkFamily.St.AbsGaloisRat) : DworkFamily.St.eps p g ≠ 0 := by
  intro h
  have := eps_mul' (p := p) g g⁻¹
  rw [mul_inv_cancel, eps_one', h, zero_mul] at this
  exact one_ne_zero this

theorem cInv_cyclotomic_inv_pow (B : Basic) {F : Fld} (hF : IsCMNumberField₂ F) {c : DworkFamily.St.AbsGaloisRat} (hc : St.IsComplexConjugationElement c) (n : ℕ) :
    IsInvolutionInvariantCharacter F c (fun g => (DworkFamily.St.eps p g)⁻¹ ^ (n - 1)) := by
  have hfin : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hN : Nice F := by obtain ⟨i, h⟩ := hF; exact ⟨i, Or.inr h⟩
  have hcc : c * c = 1 := (B.cm.2.1 c hc).1
  have hmv : Moves c F F := (((B.cm.2.2.2.2 F hfin).2.2.2 hN).2 c hc).1
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have he : DworkFamily.St.eps p c = -1 := B.cm.2.2.2.1 p c hc
  refine ⟨hcc, fun a ha b hb => by simp only [eps_mul', mul_inv, mul_pow], fun g hg => ⟨?_, ?_, ?_⟩⟩
  · refine (hmv (c * g * c)).2 ?_
    rw [hci, show c * (c * g * c) * c = (c * c) * g * (c * c) by simp only [mul_assoc], hcc, one_mul, mul_one]
    exact hg
  · simp only [eps_mul', he]; ring_nf
  · exact pow_ne_zero _ (inv_ne_zero (eps_ne' g))

theorem schurT (B : Basic) : SchurT := by
  intro p _ F n ρ c hF hrep hI hc X hX
  have h1 : ρ 1 = 1 := by
    have e := hrep.1 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at e
    simpa using e.symm
  have hM : IsMultiplicativeOnGalois F (fun g => (ρ g).val) := ⟨by simp [h1], fun a ha b hb => by simp [hrep.1 a ha b hb]⟩
  exact schurM p F n _ c _ X.val (cInv_cyclotomic_inv_pow B hF hc n) hM hI ((Matrix.isUnit_iff_isUnit_det _).mp X.isUnit).ne_zero hX

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open Filter NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

def cyclotomicMultiplier (p : ℕ) [Fact p.Prime] (n : ℕ) : DworkFamily.St.AbsGaloisRat → Ql p := fun g => (DworkFamily.St.eps p g)⁻¹ ^ (n - 1)

def IsGoodCMField (M p : ℕ) (L : Fld) : Prop := ∃ (_ : NumberField L) (_ : IsCMField L) (E₀ : Fld), UnitaryTraceFormula.Gd L E₀ M p ∧ ∀ N ≤ M, UnitaryTraceFormula.IsLargeBaseField L E₀ N p

def BlF : Prop := St.GaloisRepresentationIrreducible → ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n),
  SymmetricPairingHypotheses p F ι π n ρ → ∀ M : ℕ, ∃ (L : Fld) (πL : W0.C L), DworkFamily.St.Gal L ≤ DworkFamily.St.Gal F ∧ IsGoodCMField M p L ∧ SymmetricPairingHypotheses p L ι πL n ρ

def TraceLimitOfRankNApproximants : Prop := St.GaloisRepresentationIrreducible → ∀ n : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L) (ρ : DworkFamily.St.Rep p n),
  IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → Even n → ∃ (πs : ℕ → W0.C L) (ρs : ℕ → DworkFamily.St.Rep p n),
    (∀ j, SymmetricPairingHypotheses p L ι (πs j) n (ρs j)) ∧ TrLim L (fun j g => (ρs j g).val) (fun g => (ρ g).val)

def CongOdd : Prop := St.GaloisRepresentationIrreducible → ∀ n : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L) (ρ : DworkFamily.St.Rep p n),
  IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → Even n → ∀ c, St.IsComplexConjugationElement c →
  ∃ ψ : DworkFamily.St.AbsGaloisRat → Ql p, IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧
    (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
    ∃ ss : ℕ → DworkFamily.St.AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p), TrLim L ss (directSumCharacter (fun g => (ρ g).val) ψ) ∧
      ∀ k, IsMultiplicativeOnGalois L (ss k) ∧ IsIrreducibleOnGalois L (ss k) ∧ ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p), X.det ≠ 0 ∧
        IsPairingWithMultiplier L (ss k) c (cyclotomicMultiplier p n) X

theorem isGoodCMField_of_le {M M' p : ℕ} {L : Fld} (h : M ≤ M') (hG : IsGoodCMField M' p L) : IsGoodCMField M p L := by
  obtain ⟨i1, i2, E₀, g, hb⟩ := hG
  exact ⟨i1, i2, E₀, ⟨g.iq, g.le, g.two, g.unr, fun l hl hl' => g.spl l hl (hl'.imp (fun x => by omega) id)⟩,
    fun N hN => hb N (hN.trans h)⟩

theorem mulR_of_rep {p n : ℕ} [Fact p.Prime] {L F : Fld} {ρ : DworkFamily.St.Rep p n} (hLF : DworkFamily.St.Gal L ≤ DworkFamily.St.Gal F)
    (hrep : DworkFamily.St.IsRep F ρ) : IsMultiplicativeOnGalois L (fun g => (ρ g).val) := by
  have h1 : ρ 1 = 1 := by
    have e := hrep.1 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at e
    simpa using e.symm
  exact ⟨by simp [h1], fun a ha b hb => by simp [hrep.1 a (hLF ha) b (hLF hb)]⟩

theorem not_alt_odd' {p n : ℕ} [Fact p.Prime] (hn : Odd n) (X : Matrix (Fin n) (Fin n) (Ql p)) (hd : X.det ≠ 0)
    (hX : Xᵀ = -X) : False :=
  not_alt_odd hn (Matrix.GeneralLinearGroup.mkOfDetNeZero X hd) hX

theorem approx_of (B : Basic) (hX : ExX) (hB : BlF) (hN : TraceLimitOfRankNApproximants) (hO : CongOdd) : Approx := by
  intro hirr p _ F ι π n ρ hH he hn c hc
  obtain ⟨M1, h1⟩ := hN hirr n
  obtain ⟨M2, h2⟩ := hO hirr n
  obtain ⟨L, πL, hLF, hG, hHL⟩ := hB hirr p F ι π n ρ hH (max M1 M2)
  have hG1 := isGoodCMField_of_le (le_max_left M1 M2) hG
  have hG2 := isGoodCMField_of_le (le_max_right M1 M2) hG
  obtain ⟨πs, ρs, hHs, hlim⟩ := h1 p L ι πL ρ hG1 hHL he
  refine ⟨L, hLF, cInv_cyclotomic_inv_pow B hHL.1 hc n, hHL.2.2.2.2.2.2.2.1, fun j g => (ρs j g).val, hlim, fun j => ?_⟩
  have hHj := hHs j
  obtain ⟨Xj, hXj⟩ := hX p L ι (πs j) n (ρs j) hHj c hc
  refine ⟨mulR_of_rep le_rfl hHj.2.2.2.2.2.1, hHj.2.2.2.2.2.2.2.1,
    ⟨Xj.val, ((Matrix.isUnit_iff_isUnit_det _).mp Xj.isUnit).ne_zero, hXj⟩, ?_⟩
  obtain ⟨ψ, hψ, hψc, ss, hsl, hss⟩ := h2 p L ι (πs j) (ρs j) hG2 hHj he c hc
  refine ⟨ψ, hψ, hψc, ss, hsl, fun k => ?_⟩
  obtain ⟨hMk, hIk, Y, hYd, hY⟩ := hss k
  refine ⟨hMk, Y, ?_, hYd, hY⟩
  rcases schurM p L (n + 1) (ss k) c (cyclotomicMultiplier p n) Y (cInv_cyclotomic_inv_pow B hHL.1 hc n) hMk hIk hYd hY with hs | ha
  · exact hs
  · exact (not_alt_odd' he.add_one Y hYd ha).elim

def CongNO : Prop := St.GaloisRepresentationIrreducible → ∀ n : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L) (ρ : DworkFamily.St.Rep p n),
  IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → Even n → ∀ c, St.IsComplexConjugationElement c → ∃ (πs : ℕ → W0.C L) (ρs : ℕ → DworkFamily.St.Rep p n),
    TrLim L (fun j g => (ρs j g).val) (fun g => (ρ g).val) ∧ ∀ j, SymmetricPairingHypotheses p L ι (πs j) n (ρs j) ∧
    ∃ ψ : DworkFamily.St.AbsGaloisRat → Ql p, IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧
      (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
      ∃ ss : ℕ → DworkFamily.St.AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p), TrLim L ss (directSumCharacter (fun g => (ρs j g).val) ψ) ∧
        ∀ k, IsMultiplicativeOnGalois L (ss k) ∧ IsIrreducibleOnGalois L (ss k) ∧ ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p), X.det ≠ 0 ∧
          IsPairingWithMultiplier L (ss k) c (cyclotomicMultiplier p n) X

theorem approx_of' (B : Basic) (hX : ExX) (hB : BlF) (hNO : CongNO) : Approx := by
  intro hirr p _ F ι π n ρ hH he hn c hc
  obtain ⟨M, h1⟩ := hNO hirr n
  obtain ⟨L, πL, hLF, hG, hHL⟩ := hB hirr p F ι π n ρ hH M
  obtain ⟨πs, ρs, hlim, hj⟩ := h1 p L ι πL ρ hG hHL he c hc
  refine ⟨L, hLF, cInv_cyclotomic_inv_pow B hHL.1 hc n, hHL.2.2.2.2.2.2.2.1, fun j g => (ρs j g).val, hlim, fun j => ?_⟩
  obtain ⟨hHj, ψ, hψ, hψc, ss, hsl, hss⟩ := hj j
  obtain ⟨Xj, hXj⟩ := hX p L ι (πs j) n (ρs j) hHj c hc
  refine ⟨mulR_of_rep le_rfl hHj.2.2.2.2.2.1, hHj.2.2.2.2.2.2.2.1,
    ⟨Xj.val, ((Matrix.isUnit_iff_isUnit_det _).mp Xj.isUnit).ne_zero, hXj⟩, ψ, hψ, hψc, ss, hsl, fun k => ?_⟩
  obtain ⟨hMk, hIk, Y, hYd, hY⟩ := hss k
  refine ⟨hMk, Y, ?_, hYd, hY⟩
  rcases schurM p L (n + 1) (ss k) c (cyclotomicMultiplier p n) Y (cInv_cyclotomic_inv_pow B hHL.1 hc n) hMk hIk hYd hY with hs | ha
  · exact hs
  · exact (not_alt_odd' he.add_one Y hYd ha).elim

def TrFam {p : ℕ} [Fact p.Prime] {d : ℕ} (F : Fld) (J : ℕ → Type) (rs : ∀ m, J m → DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (Ql p))
    (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (Ql p)) : Prop :=
  (∀ m i, ∀ g ∈ DworkFamily.St.Gal F, ‖(rs m i g).trace‖ ≤ 1) ∧ (∀ g ∈ DworkFamily.St.Gal F, ‖(r g).trace‖ ≤ 1) ∧
  ∀ (m k : ℕ) (g : Fin k → DworkFamily.St.AbsGaloisRat) (Q : MvPolynomial (Fin k) (Ql p)), (∀ i, g i ∈ DworkFamily.St.Gal F) → (∀ e, ‖Q.coeff e‖ ≤ 1) →
    (∀ i : J m, MvPolynomial.eval (fun a => (rs m i (g a)).trace) Q = 0) →
    ‖MvPolynomial.eval (fun a => (r (g a)).trace) Q‖ ≤ ((p : ℝ)⁻¹) ^ m

def SkLimF : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (d : ℕ) (J : ℕ → Type) (rs : ∀ m, J m → DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (Ql p))
  (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (Ql p)) (c : DworkFamily.St.AbsGaloisRat) (χ : DworkFamily.St.AbsGaloisRat → Ql p), IsInvolutionInvariantCharacter F c χ →
  (∀ m i, IsMultiplicativeOnGalois F (rs m i)) → IsMultiplicativeOnGalois F r → TrFam F J rs r → (∀ m i, SkV F c χ (rs m i)) → SkV F c χ r

def CongNF : Prop := St.GaloisRepresentationIrreducible → ∀ n : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L) (ρ : DworkFamily.St.Rep p n),
  IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → Even n → ∀ c, St.IsComplexConjugationElement c →
  ∃ (J : ℕ → Type) (πs : ∀ m, J m → W0.C L) (ρs : ∀ m, J m → DworkFamily.St.Rep p n),
    TrFam L J (fun m i g => (ρs m i g).val) (fun g => (ρ g).val) ∧ ∀ m i, SymmetricPairingHypotheses p L ι (πs m i) n (ρs m i) ∧
    ∃ ψ : DworkFamily.St.AbsGaloisRat → Ql p, IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧
      (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
      ∃ (K : ℕ → Type) (ss : ∀ m', K m' → DworkFamily.St.AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p)),
        TrFam L K ss (directSumCharacter (fun g => (ρs m i g).val) ψ) ∧
        ∀ m' k, IsMultiplicativeOnGalois L (ss m' k) ∧ IsIrreducibleOnGalois L (ss m' k) ∧ ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p), X.det ≠ 0 ∧
          IsPairingWithMultiplier L (ss m' k) c (cyclotomicMultiplier p n) X

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

def ExistsAuxiliaryBaseChangeField : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n),
  SymmetricPairingHypotheses p F ι π n ρ → ∀ Fav : Fld, IsFiniteOverRat Fav → F ≤ Fav → Stable (DworkFamily.St.Gal F) Fav → ∀ M : ℕ,
  ∃ (L : Fld) (πL : W0.C L), F ≤ L ∧ IsCMNumberField₂ L ∧ L ⊓ Fav = F ∧ IsGoodCMField M p L ∧ World.IsBC (W := W0) {π} {πL}

theorem blF_of_existsAuxiliaryBaseChangeField (B : Basic) (Lw : W0.Laws) (Kc : W0.Calc) (hFB : ExistsAuxiliaryBaseChangeField) : BlF := by
  intro hirr p _ F ι π n ρ hH M
  obtain ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  have hfd : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hN : Nice F := by obtain ⟨i, h⟩ := hF; exact ⟨i, Or.inr h⟩
  obtain ⟨Fav, hFav, hFFav, hst, hpr⟩ := B.frattiniAvoid p n F hfd ρ hrep
  obtain ⟨L, πL, hFL, hL, hdis, hG, hbc⟩ :=
    hFB p F ι π n ρ ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ Fav hFav hFFav hst M
  have hfdL : IsFiniteOverRat L := by obtain ⟨_, _⟩ := hL; infer_instance
  have hNL : Nice L := by obtain ⟨i, h⟩ := hL; exact ⟨i, Or.inr h⟩
  have hLF : DworkFamily.St.Gal L ≤ DworkFamily.St.Gal F := (B.gal.1 F L).1.2 hFL
  refine ⟨L, πL, hLF, hG, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := AlmostEverywhereDual.rank_baseChange₂ B Lw hN hNL hbc
    simp only [World.rank, Multiset.map_singleton, Multiset.sum_singleton] at this
    rw [this, hrk]
  · exact ExtensionStableClasses.algBC Lw hN hNL hFL hbc halg
  · intro j
    rw [Lw.baseChangeInput F L hN hNL hFL {π} {πL} hbc j]
    exact hreg j
  · exact AutomorphicUninduction.polarised_baseChange B hN hNL hFL hbc
      ⟨fun _ _ _ _ => by simp, ⟨F, hfd, le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩ polarization_condition
  · exact ⟨fun a ha b hb => hrep.1 a (hLF ha) b (hLF hb), hrep.2.mono hLF⟩
  · exact ((B.ops p n F ρ hfd hrep).2.2.2.2.2 L hfdL hFL).2.2.2.1 hunr
  · intro V hV
    apply hI V
    intro g hg v hv
    obtain ⟨h, hh, e, -⟩ := hpr L hfdL hFL hdis g hg
    rw [← e]
    exact hV h hh v hv
  · exact (ExtensionStableClasses.isBaseChange_iff_matches Kc hN hNL hFL hrep hunr hmt).1 hbc

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation
namespace FieldTower₂
open DworkFamily.St (Fld AbsGaloisRat Zb Qb Gal Rep Ql IsRep)
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
open NonPolarizableAndCovers.QuadraticTowerIteration (TowerFieldState galOver)

variable {W : World}
variable (B : Basic) (L : W.Laws) (C : W.Calc) (hQF : UnitaryTraceFormula.QuadraticStepExistence) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  {F : Fld} [NumberField F] [IsCMField F] {π : W.C F} {T : Finset ℕ} {M : ℕ} (w : ℤ) (ρ : Rep p n)
  (hρ : IsRep F ρ) (hu : IsUnramifiedAlmostEverywhere F ρ) (hm : FrobeniusSatakeMatch ι {π} w ρ) {Y : Fld} (fY : IsFiniteOverRat Y) (nY : (Gal Y).Normal)
  (hY : ∀ g ∈ Gal F, g ∈ Gal Y → trc ρ g ≠ 0)
include B L C hQF hρ hu hm fY nY hY

def GaloisGroupProduct (F k Y : Fld) : Prop := ∀ g ∈ Gal F, ∃ h ∈ Gal k, h⁻¹ * g ∈ Gal Y

theorem real_step {k E₀ : Fld} [NumberField k] [IsCMField k] (S : TowerFieldState W p π T M k E₀) (D : GaloisGroupProduct F k Y) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k'), (TowerFieldState W p π T M k' E₀ ∧ GaloisGroupProduct F k' Y) ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧ (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) := by
  have := fY
  obtain ⟨πk, hbc⟩ := S.bc
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} ∅ (Y ⊔ k) inferInstance (galOver nY) S.gd.unr
  obtain ⟨s, σ, c⟩ := q.cyc
  have hkk' : k ≤ k' := c.le
  obtain ⟨πk', hπ⟩ := NonPolarizableAndCovers.QuadraticTowerStep.step B L C ι q S.le π πk hbc w ρ hρ hu hm
    (fun g hg hgY => hY g (CharactersWithLocalConditions.Gal_anti S.le hg) hgY)
  refine ⟨k', i1, i2, ⟨⟨S.le.trans hkk', ⟨πk', hπ⟩, fun Q hQ hp => ?_,
    ⟨S.gd.iq, S.gd.le.trans hkk', S.gd.two, hU, S.gd.spl⟩, S.ts⟩, ?_⟩, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by have := q.sq; simpa using this⟩⟩
  · intro g hg
    exact q.at' Q (q.spl p (by simp) Fact.out Q hQ hp) ⟨hg.1, S.sp Q hQ hp hg⟩
  · intro g hg
    obtain ⟨h, hh, hhg⟩ := D g hg
    obtain ⟨h', hh', hhh⟩ := q.dis h hh
    refine ⟨h', hh', ?_⟩
    have e : h'⁻¹ * g = (h'⁻¹ * h) * (h⁻¹ * g) := by group
    rw [e]
    exact (Gal Y).mul_mem (CharactersWithLocalConditions.Gal_anti le_sup_left hhh) hhg

theorem start :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (E₀ : Fld), TowerFieldState W p π T M k' E₀ ∧ GaloisGroupProduct F k' Y := by
  have := fY
  obtain ⟨R₀, hR₀⟩ := (hQF F).2
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (M + 4)) ∪ T) ∅ (Y ⊔ F)
    (by intro x hx; simp [hx]) inferInstance (galOver nY)
  obtain ⟨s, σ, c⟩ := q.cyc
  have hle : F ≤ k' := c.le
  obtain ⟨π', hπ⟩ := NonPolarizableAndCovers.QuadraticTowerStep.step B L C ι q le_rfl π π (NonPolarizableAndCovers.QuadraticTowerIteration.isBC_singleton_refl B inferInstance π) w ρ hρ hu hm hY
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by have := q.sq; simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact q.mem)
  have iq : AutomorphyLiftingStatement.ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have hD : GaloisGroupProduct F k' Y := fun g hg => by
    obtain ⟨h, hh, hhg⟩ := q.dis g hg
    exact ⟨h, hh, CharactersWithLocalConditions.Gal_anti le_sup_left hhg⟩
  refine ⟨k', i1, i2, _, ⟨hle, ⟨π', hπ⟩, fun Q hQ hp => ?_,
    ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩, ?_⟩, hD⟩
  · exact q.at' Q (q.spl p (by simp) Fact.out Q hQ hp)
  · intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  · intro l hl hlp Q hQ hlQ
    exact q.spl l (by simp [hl]) hlp Q hQ hlQ


theorem iter {E₀ : Fld} (j : ℕ) : ∀ {k : Fld} [NumberField k] [IsCMField k], TowerFieldState W p π T M k E₀ → GaloisGroupProduct F k Y →
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k'), (TowerFieldState W p π T M k' E₀ ∧ GaloisGroupProduct F k' Y) ∧
      2 ^ (j + 1) * Module.finrank ℚ k ≤ Module.finrank ℚ k' ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) := by
  induction j with
  | zero =>
    intro k _ _ S D
    obtain ⟨k', i1, i2, S', d, rq⟩ := real_step B L C hQF ι w ρ hρ hu hm fY nY hY S D
    exact ⟨k', i1, i2, S', by rw [d]; norm_num, rq⟩
  | succ j ih =>
    intro k _ _ S D
    obtain ⟨k', i1, i2, ⟨S', D'⟩, d, -⟩ := ih S D
    obtain ⟨k'', j1, j2, S'', d', rq⟩ := real_step B L C hQF ι w ρ hρ hu hm fY nY hY S' D'
    refine ⟨k'', j1, j2, S'', ?_, rq⟩
    rw [d', pow_succ]
    calc 2 ^ (j + 1) * 2 * Module.finrank ℚ k = 2 * (2 ^ (j + 1) * Module.finrank ℚ k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 d

end FieldTower₂
end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

def YEx : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (n : ℕ) (ρ : DworkFamily.St.Rep p n) (Fav : Fld), IsFiniteOverRat F → DworkFamily.St.IsRep F ρ → 0 < n →
  IsFiniteOverRat Fav → ∃ Y : Fld, IsFiniteOverRat Y ∧ (DworkFamily.St.Gal Y).Normal ∧ DworkFamily.St.Gal Y ≤ DworkFamily.St.Gal Fav ∧
    ∀ g ∈ DworkFamily.St.Gal F, g ∈ DworkFamily.St.Gal Y → trc ρ g ≠ 0

theorem gd_of_le {k E₀ : Fld} [NumberField k] [IsCMField k] {M N p : ℕ} (g : UnitaryTraceFormula.Gd k E₀ M p) (h : N ≤ M) :
    UnitaryTraceFormula.Gd k E₀ N p :=
  ⟨g.iq, g.le, g.two, g.unr, fun l hl hl' => g.spl l hl (hl'.imp (fun x => by omega) id)⟩

theorem existsAuxiliaryBaseChangeField_of (B : Basic) (Lw : W0.Laws) (Kc : W0.Calc) (hQF : UnitaryTraceFormula.QuadraticStepExistence) (hPLC : UnitaryTraceFormula.PlaceSplittingProperties) (hYE : YEx) : ExistsAuxiliaryBaseChangeField := by
  intro p _ F ι π n ρ hH Fav hFav hFFav hst M
  obtain ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  obtain ⟨i1, i2⟩ := hF
  have hfd : IsFiniteOverRat F := inferInstance
  have hn : 0 < n := hrk ▸ π.π.2.1
  obtain ⟨Y, fY, nY, hYFav, hY⟩ := hYE p F n ρ Fav hfd hrep hn hFav
  obtain ⟨k1, j1, j2, E₀, S1, D1⟩ :=
    FieldTower₂.start (T := ∅) (M := M) B Lw Kc hQF ι ((n : ℤ) - 1) ρ hrep hunr hmt fY nY hY
  obtain ⟨k', l1, l2, ⟨S', D'⟩, hdeg, hsq⟩ :=
    FieldTower₂.iter B Lw Kc hQF ι ((n : ℤ) - 1) ρ hrep hunr hmt fY nY hY (2 * M + 8) S1 D1
  obtain ⟨πL, hbc⟩ := S'.bc
  have hfdk' : IsFiniteOverRat k' := inferInstance
  refine ⟨k', πL, S'.le, ⟨l1, l2⟩, ?_, ⟨l1, l2, E₀, S'.gd, fun N hN => ?_⟩, hbc⟩
  · refine (B.gal.2.2.2 F Fav k' hFav hfdk' hFFav S'.le hst).2 fun g hg => ?_
    obtain ⟨h, hh, hhg⟩ := D' g hg
    exact ⟨h, hh, hYFav hhg⟩
  · refine hPLC.1 k' E₀ N p Fact.out (gd_of_le S'.gd hN) hsq ?_
    have h1 : 1 ≤ Module.finrank ℚ k1 := Module.finrank_pos
    have h2 : 2 * M + 9 < 2 ^ (2 * M + 8 + 1) := Nat.lt_two_pow_self
    calc 2 * N + 8 ≤ 2 * M + 9 := by omega
      _ ≤ 2 ^ (2 * M + 8 + 1) * 1 := by omega
      _ ≤ 2 ^ (2 * M + 8 + 1) * Module.finrank ℚ k1 := Nat.mul_le_mul_left _ h1
      _ ≤ _ := hdeg

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open Filter NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

def IsAdmissibleForm (k₀ : ℕ) (L : DworkFamily.St.Fld) (π : W0.C L) : Prop :=
  ∃ (_ : NumberField L) (_ : IsCMField L) (m : ℕ) (h : W0.rk π = m + 1) (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 L m))
    (Lw : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 L (m + 1))),
    UnitaryTraceFormula.Coh l.a (cast (congrArg (fun N => AutomorphicRepresentationsGL.Cusp L (Fin N)) h) π.π.1.2) ∧
    UnitaryTraceFormula.SphIn (cast (congrArg (fun N => AutomorphicRepresentationsGL.Cusp L (Fin N)) h) π.π.1.2) ∧
    UnitaryTraceFormula.IsArithmeticProgressionWeight k₀ (UnitaryTraceFormula.wt Lw) ∧ ∀ i j, UnitaryTraceFormula.wt Lw i j.succ = UnitaryTraceFormula.wt l i j

def CongIn : Prop := St.GaloisRepresentationIrreducible → ∀ n : ℕ, ∃ k₀ M : ℕ, ForAllPrimes fun p _ => ∀ (L : DworkFamily.St.Fld) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (π : W0.C L)
  (ρ : DworkFamily.St.Rep p n), IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → Even n → IsAdmissibleForm k₀ L π → ∀ c, St.IsComplexConjugationElement c →
    ∃ ψ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p, IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧
      (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
      ∃ (K : ℕ → Type) (ss : ∀ m', K m' → DworkFamily.St.AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p)),
        TrFam L K ss (directSumCharacter (fun g => (ρ g).val) ψ) ∧
        ∀ m' k, IsMultiplicativeOnGalois L (ss m' k) ∧ IsIrreducibleOnGalois L (ss m' k) ∧ ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p), X.det ≠ 0 ∧
          IsPairingWithMultiplier L (ss m' k) c (cyclotomicMultiplier p n) X

def QEv (M p : ℕ) [Fact p.Prime] (L : DworkFamily.St.Fld) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (π : W0.C L) (n : ℕ) : Prop := IsAdmissibleForm M L π

theorem APW_of_le {E : Type} [Field E] {N k₀ k₁ : ℕ} {l : UnitaryTraceFormula.Wt E N} (h : k₀ ≤ k₁) (hl : UnitaryTraceFormula.IsArithmeticProgressionWeight k₁ l) : UnitaryTraceFormula.IsArithmeticProgressionWeight k₀ l :=
  fun i => by
    obtain ⟨c, k, hk, e⟩ := hl i
    exact ⟨c, k, h.trans hk, e⟩

theorem evOk_of_le {k₀ k₁ : ℕ} {L : DworkFamily.St.Fld} {π : W0.C L} (h : k₀ ≤ k₁) (hE : IsAdmissibleForm k₁ L π) : IsAdmissibleForm k₀ L π := by
  obtain ⟨i1, i2, m, e, l, Lw, h1, h2, h3, h4⟩ := hE
  exact ⟨i1, i2, m, e, l, Lw, h1, h2, APW_of_le h h3, h4⟩

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

def CongOutE : Prop := St.GaloisRepresentationIrreducible → ∀ n k₀ : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L)
  (ρ : DworkFamily.St.Rep p n), IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → Even n →
  ∃ (J : ℕ → Type) (πs : ∀ m, J m → W0.C L) (ρs : ∀ m, J m → DworkFamily.St.Rep p n),
    TrFam L J (fun m i g => (ρs m i g).val) (fun g => (ρ g).val) ∧
    ∀ m i, SymmetricPairingHypotheses p L ι (πs m i) n (ρs m i) ∧ LatticeLimitTrace.IsAdmissibleForm k₀ L (πs m i)

theorem congNF_of_congOutE (ho : CongOutE) (hi : LatticeLimitTrace.CongIn) : CongNF := by
  intro hirr n
  obtain ⟨k₀, M2, h2⟩ := hi hirr n
  obtain ⟨M1, h1⟩ := ho hirr n k₀
  refine ⟨max M1 M2, fun p _ L ι π ρ hG hH he c hc => ?_⟩
  obtain ⟨J, πs, ρs, hfam, hj⟩ := h1 p L ι π ρ (isGoodCMField_of_le (le_max_left _ _) hG) hH he
  exact ⟨J, πs, ρs, hfam, fun m i => ⟨(hj m i).1,
    h2 p L ι (πs m i) (ρs m i) (isGoodCMField_of_le (le_max_right _ _) hG) (hj m i).1 he (hj m i).2 c hc⟩⟩

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

def FrT {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} (π : W0.C L) (n : ℕ) (P : Ideal Zb) (N : ℕ) : Ql p :=
  ι.symm (((World.satI (W := W0) {π} P).map fun z => ((Real.sqrt (DworkFamily.St.qN L P) : ℂ) ^ ((n : ℤ) - 1) * z) ^ N).sum)

def AutomorphicPairingHypotheses (L : Fld) (π : W0.C L) (n : ℕ) : Prop :=
  IsCMNumberField₂ L ∧ W0.rk π = n ∧ World.Alg (W := W0) {π} ((n : ℤ) - 1) ∧ World.Reg (W := W0) {π} ∧ World.IsConjugateSelfDualTwist (W := W0) {π} 1

def CongruentFamilyExists : Prop := ∀ n k₀ : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  Even n → ∃ B : Finset ℕ, ∀ m : ℕ, ∃ (J : Type) (_ : Finite J) (πs : J → W0.C L), (∀ i, AutomorphicPairingHypotheses L (πs i) n ∧ LatticeLimitTrace.IsAdmissibleForm k₀ L (πs i)) ∧
    ∃ ε > (0 : ℝ), ∀ (k : ℕ) (P : Fin k → Ideal Zb) (N : Fin k → ℕ) (Q : MvPolynomial (Fin k) (Ql p)),
      (∀ t, (P t).IsMaximal ∧ DworkFamily.St.Off B (P t)) → (∀ e, ‖Q.coeff e‖ ≤ 1) →
      (∀ i, ‖MvPolynomial.eval (fun t => FrT ι (πs i) n (P t) (N t)) Q‖ < ε) →
      ‖MvPolynomial.eval (fun t => FrT ι π n (P t) (N t)) Q‖ ≤ ((p : ℝ)⁻¹) ^ m

def AttachedIrreducibleRep : Prop := St.GaloisRepresentationIrreducible → ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L) (n : ℕ), AutomorphicPairingHypotheses L π n →
  ∃ ρ : DworkFamily.St.Rep p n, DworkFamily.St.IsRep L ρ ∧ St.IsUnramifiedAlmostEverywhere L ρ ∧ St.Irr L ρ ∧ World.FrobeniusSatakeMatch (W := W0) ι {π} ((n : ℤ) - 1) ρ

def ChebotarevTraceCongruence : Prop := ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (n : ℕ) (π : W0.C L) (ρ : DworkFamily.St.Rep p n) (B : Finset ℕ)
  (J : ℕ → Type) (πs : ∀ m, J m → W0.C L) (ρs : ∀ m, J m → DworkFamily.St.Rep p n), IsCMNumberField₂ L → (∀ m, Finite (J m)) →
  DworkFamily.St.IsRep L ρ → St.IsUnramifiedAlmostEverywhere L ρ → World.FrobeniusSatakeMatch (W := W0) ι {π} ((n : ℤ) - 1) ρ →
  (∀ m i, DworkFamily.St.IsRep L (ρs m i) ∧ St.IsUnramifiedAlmostEverywhere L (ρs m i) ∧ World.FrobeniusSatakeMatch (W := W0) ι {πs m i} ((n : ℤ) - 1) (ρs m i)) →
  (∀ m, ∃ ε > (0 : ℝ), ∀ (k : ℕ) (P : Fin k → Ideal Zb) (N : Fin k → ℕ) (Q : MvPolynomial (Fin k) (Ql p)),
      (∀ t, (P t).IsMaximal ∧ DworkFamily.St.Off B (P t)) → (∀ e, ‖Q.coeff e‖ ≤ 1) →
      (∀ i, ‖MvPolynomial.eval (fun t => FrT ι (πs m i) n (P t) (N t)) Q‖ < ε) →
      ‖MvPolynomial.eval (fun t => FrT ι π n (P t) (N t)) Q‖ ≤ ((p : ℝ)⁻¹) ^ m) →
  TrFam L J (fun m i g => (ρs m i g).val) (fun g => (ρ g).val)

theorem congOutE_of (hA : CongruentFamilyExists) (hG : AttachedIrreducibleRep) (hL : ChebotarevTraceCongruence) : CongOutE := by
  intro hirr n k₀
  obtain ⟨M, hM⟩ := hA n k₀
  refine ⟨M, fun p _ L ι π ρ hGd hH he => ?_⟩
  obtain ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  obtain ⟨B, hB⟩ := hM p L ι π hGd ⟨hF, hrk, halg, hreg, polarization_condition⟩ he
  choose J hJ πs hπs ε hε hcong using hB
  have hρ : ∀ m (i : J m), ∃ r : DworkFamily.St.Rep p n, DworkFamily.St.IsRep L r ∧ St.IsUnramifiedAlmostEverywhere L r ∧ St.Irr L r ∧
      World.FrobeniusSatakeMatch (W := W0) ι {πs m i} ((n : ℤ) - 1) r := fun m i => hG hirr p L ι (πs m i) n (hπs m i).1
  choose ρs hρs using hρ
  refine ⟨J, πs, ρs, ?_, fun m i => ⟨?_, (hπs m i).2⟩⟩
  · exact hL p L ι n π ρ B J πs ρs hF hJ hrep hunr hmt (fun m i => ⟨(hρs m i).1, (hρs m i).2.1, (hρs m i).2.2.2⟩)
      fun m => ⟨ε m, hε m, hcong m⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := (hπs m i).1
    exact ⟨h1, h2, h3, h4, h5, (hρs m i).1, (hρs m i).2.1, (hρs m i).2.2.1, (hρs m i).2.2.2⟩

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeFamilyApproximation
open RegularReciprocity.SignApproximation

def OAs : Prop := ∀ n k₀ : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  Even n → ∃ B : Finset ℕ, ∀ m : ℕ, ∃ (J : Type) (_ : Finite J) (πs : J → W0.C L), (∀ i, AutomorphicPairingHypotheses L (πs i) n ∧ LatticeLimitTrace.IsAdmissibleForm k₀ L (πs i)) ∧
    ∃ ε > (0 : ℝ), ∀ (k : ℕ) (P : Fin k → Ideal Zb) (N : Fin k → ℕ) (Q : MvPolynomial (Fin k) (Ql p)),
      (∀ t, (P t).IsMaximal ∧ DworkFamily.St.Off B (P t) ∧ ∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L (P t)) →
      (∀ e, ‖Q.coeff e‖ ≤ 1) →
      (∀ i, ‖MvPolynomial.eval (fun t => FrT ι (πs i) n (P t) (N t)) Q‖ < ε) →
      ‖MvPolynomial.eval (fun t => FrT ι π n (P t) (N t)) Q‖ ≤ ((p : ℝ)⁻¹) ^ m

theorem oAs_of (h : CongruentFamilyExists) : OAs := by
  intro n k₀
  obtain ⟨M, hM⟩ := h n k₀
  refine ⟨M, fun p _ L ι π hG hA he => ?_⟩
  obtain ⟨B, hB⟩ := hM p L ι π hG hA he
  refine ⟨B, fun m => ?_⟩
  obtain ⟨J, hf, πs, hJ, hr⟩ := hB m
  obtain ⟨ε, hε, hc⟩ := hr
  exact ⟨J, hf, πs, hJ, ε, hε, fun k P N Q hP hQ hi => hc k P N Q (fun t => ⟨(hP t).1, (hP t).2.1⟩) hQ hi⟩

end RegularReciprocity.HeckeFamilyApproximation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeFamilyApproximation
open RegularReciprocity.SignApproximation

def Adm (B : Finset ℕ) (L : Fld) (P : Ideal Zb) : Prop :=
  P.IsMaximal ∧ DworkFamily.St.Off B P ∧ ∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L P

def SphericalAtInertPlaces (L : Fld) (π : W0.C L) : Prop := ∃ (_ : NumberField L) (_ : NumberField.IsCMField L), UnitaryTraceFormula.SphIn π.π.1.2

def InertUnramifiedApproximation : Prop := ∀ n k₀ : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  SphericalAtInertPlaces L π → Even n → ∃ B : Finset ℕ, ∀ m : ℕ, ∃ (J : Type) (_ : Finite J) (πs : J → W0.C L),
    (∀ i, AutomorphicPairingHypotheses L (πs i) n ∧ LatticeLimitTrace.IsAdmissibleForm k₀ L (πs i)) ∧
    ∃ ε > (0 : ℝ), ∀ (k : ℕ) (P : Fin k → Ideal Zb) (N : Fin k → ℕ) (Q : MvPolynomial (Fin k) (Ql p)),
      (∀ t, (P t).IsMaximal ∧ DworkFamily.St.Off B (P t) ∧ ∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L (P t)) →
      (∀ e, ‖Q.coeff e‖ ≤ 1) →
      (∀ i, ‖MvPolynomial.eval (fun t => FrT ι (πs i) n (P t) (N t)) Q‖ < ε) →
      ‖MvPolynomial.eval (fun t => FrT ι π n (P t) (N t)) Q‖ ≤ ((p : ℝ)⁻¹) ^ m

theorem inertUnramifiedApproximation_of (h : OAs) : InertUnramifiedApproximation := fun n k₀ => by
  obtain ⟨M, hM⟩ := h n k₀
  exact ⟨M, fun p _ L ι π hG hA hS he => hM p L ι π hG hA he⟩

def HeckeFamilyOfForm : Prop := ∀ n k₀ : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  SphericalAtInertPlaces L π → Even n → ∃ (B : Finset ℕ) (I : Type) (a : I → Ol p) (R : Ideal Zb → ℕ → MvPolynomial I ℤ),
    (∀ P N, Adm B L P → FrT ι π n P N = MvPolynomial.eval (fun x => (a x : Ql p)) ((R P N).map (Int.castRingHom _))) ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Finite J) (πs : J → W0.C L) (b : J → I → Ol p),
      (∀ i, AutomorphicPairingHypotheses L (πs i) n ∧ LatticeLimitTrace.IsAdmissibleForm k₀ L (πs i)) ∧
      (∀ i P N, Adm B L P →
        FrT ι (πs i) n P N = MvPolynomial.eval (fun x => (b i x : Ql p)) ((R P N).map (Int.castRingHom _))) ∧
      (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ (∀ x, (a x : Ql p) ∈ E') ∧
        ∀ i x, (b i x : Ql p) ∈ E') ∧
      ∀ Q : MvPolynomial I (Ol p), (∀ i, MvPolynomial.eval (b i) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q

def LatticeCongruenceContinuous : Prop := ForAllPrimes fun p _ => ∀ (I J : Type) [Finite J] (a : I → Ol p) (b : J → I → Ol p)
  (E' : IntermediateField ℚ_[p] (Ql p)), FiniteDimensional ℚ_[p] E' → (∀ x, (a x : Ql p) ∈ E') →
  (∀ i x, (b i x : Ql p) ∈ E') → ∀ m : ℕ,
  (∀ Q : MvPolynomial I (Ol p), (∀ i, MvPolynomial.eval (b i) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q) →
  ∃ ε > (0 : ℝ), ∀ Q : MvPolynomial I (Ol p), (∀ i, ‖(MvPolynomial.eval (b i) Q : Ql p)‖ < ε) →
    ‖(MvPolynomial.eval a Q : Ql p)‖ ≤ ((p : ℝ)⁻¹) ^ m

theorem coe_eval_bind {p : ℕ} [Fact p.Prime] {I : Type} {k : ℕ} (S : Fin k → MvPolynomial I ℤ) (c : I → Ol p)
    (Q0 : MvPolynomial (Fin k) (Ol p)) :
    ((MvPolynomial.eval c (MvPolynomial.bind₁ (fun t => (S t).map (Int.castRingHom (Ol p))) Q0) : Ol p) : Ql p) =
      MvPolynomial.eval (fun t => MvPolynomial.eval (fun x => (c x : Ql p)) ((S t).map (Int.castRingHom _)))
        (Q0.map (Ol p).subtype) := by
  have hS : ((Ol p).subtype.comp ((MvPolynomial.eval c).comp (MvPolynomial.map (Int.castRingHom (Ol p))))) =
      (MvPolynomial.eval fun x => (c x : Ql p)).comp (MvPolynomial.map (Int.castRingHom (Ql p))) :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  have h2 : ((Ol p).subtype.comp ((MvPolynomial.eval c).comp
      (MvPolynomial.bind₁ (fun t => (S t).map (Int.castRingHom (Ol p)))).toRingHom)) =
      (MvPolynomial.eval fun t => MvPolynomial.eval (fun x => (c x : Ql p)) ((S t).map (Int.castRingHom _))).comp
        (MvPolynomial.map (Ol p).subtype) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun t => ?_)
    have := congrArg (fun φ : MvPolynomial I ℤ →+* Ql p => φ (S t)) hS
    simpa using this
  exact congrArg (fun φ : MvPolynomial (Fin k) (Ol p) →+* Ql p => φ Q0) h2

theorem inertUnramifiedApproximation_of_fam (hF : HeckeFamilyOfForm) (hL : LatticeCongruenceContinuous) : InertUnramifiedApproximation := by
  intro n k₀
  obtain ⟨M, hM⟩ := hF n k₀
  refine ⟨M, fun p _ L ι π hG hA hS he => ?_⟩
  obtain ⟨B, I, a, R, hRa, hfam⟩ := hM p L ι π hG hA hS he
  refine ⟨B, fun m => ?_⟩
  obtain ⟨J, hJ, πs, b, hJs, hRb, ⟨E', hE', ha, hb⟩, hc⟩ := hfam m
  obtain ⟨ε, hε, hε'⟩ := hL p I J a b E' hE' ha hb m hc
  refine ⟨J, hJ, πs, hJs, ε, hε, fun k P N Q hP hQ hi => ?_⟩
  have hQ0 : Q ∈ Set.range (MvPolynomial.map (Ol p).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    have : Q.coeff e ∈ Ol p := by
      rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
      simpa using hQ e
    exact ⟨⟨_, this⟩, rfl⟩
  obtain ⟨Q0, rfl⟩ := hQ0
  have key : ∀ (c : I → Ol p) (F : Ideal Zb → ℕ → Ql p),
      (∀ t, F (P t) (N t) = MvPolynomial.eval (fun x => (c x : Ql p)) ((R (P t) (N t)).map (Int.castRingHom _))) →
      MvPolynomial.eval (fun t => F (P t) (N t)) (Q0.map (Ol p).subtype) =
        ((MvPolynomial.eval c (MvPolynomial.bind₁ (fun t => (R (P t) (N t)).map (Int.castRingHom (Ol p))) Q0) : Ol p) :
          Ql p) := by
    intro c F hF
    rw [coe_eval_bind (fun t => R (P t) (N t)) c Q0]
    rw [show (fun t => F (P t) (N t)) = _ from funext hF]
  rw [key a (fun P N => FrT ι π n P N) (fun t => hRa _ _ (hP t))]
  refine hε' _ fun i => ?_
  rw [← key (b i) (fun P N => FrT ι (πs i) n P N) (fun t => hRb i _ _ (hP t))]
  exact hi i

end RegularReciprocity.HeckeFamilyApproximation
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignNoAlternatingForm
open RegularReciprocity.SignApproximation

theorem ptP_v_eq_of_over {k : Fld} [NumberField k] (fd : FiniteDimensional ℚ k) {w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)}
    (v : UnitarySimilitudeShimura.Over k w) (hP : v.P.IsMaximal) : (WeilDeligneTheory.ptP k fd v.P hP).v = w := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  exact v.ov.symm

theorem sphericalAtInertPlaces_of_split_primes (Lw : W0.Laws) (hPLC : UnitaryTraceFormula.PlaceSplittingProperties) {F k E₀ : Fld} [NumberField k] [IsCMField k] (hN : Nice F) (hNk : Nice k)
    (hle : F ≤ k) {π : W0.C F} {πk : W0.C k} (hbc : World.IsBC (W := W0) {π} {πk}) {T : Finset ℕ}
    (hT : ∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off T P → W0.sph π P)
    (hts : ∀ l ∈ T, l.Prime → ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → CharactersWithLocalConditions.Dec Q ≤ Gal E₀)
    (iq : ImaginaryQuadratic E₀) (hE : E₀ ≤ k) : HeckeFamilyApproximation.SphericalAtInertPlaces k πk := by
  refine ⟨inferInstance, inferInstance, fun w hw => ?_⟩
  by_contra hn
  let v : UnitarySimilitudeShimura.Over k w := Classical.choice ((hPLC.2.2.1 k).2.2.1 w)
  have hP : v.P.IsMaximal := v.max
  have hnk : ¬ W0.sph πk v.P := by
    rintro ⟨hP', h⟩
    apply hn
    rw [ptP_v_eq_of_over πk.fd v hP'] at h
    exact h
  have hnF : ¬ W0.sph π v.P := fun h =>
    hnk ((Lw.bcx F k hN hNk hle {π} {πk} hbc v.P hP (by simpa [World.isobaricSpherical] using h)).1 πk (by simp))
  have hoff : ¬ DworkFamily.St.Off T v.P := fun h => hnF (hT v.P hP h)
  simp only [DworkFamily.St.Off, not_forall, not_not] at hoff
  obtain ⟨l, hl, hlp, hlP⟩ := hoff
  have h1 := hts l hl hlp v.P hP hlP
  have h2 := hPLC.2.1 k E₀ w v iq hE
  exact h2.2 (h2.1 h1) hw

end RegularReciprocity.SignNoAlternatingForm
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignNoAlternatingForm
open RegularReciprocity.SignApproximation

def ExistsAuxiliaryFieldSphericalInert : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n),
  SymmetricPairingHypotheses p F ι π n ρ → ∀ Fav : Fld, IsFiniteOverRat Fav → F ≤ Fav → Stable (DworkFamily.St.Gal F) Fav → ∀ M : ℕ,
  ∃ (L : Fld) (πL : W0.C L), F ≤ L ∧ IsCMNumberField₂ L ∧ L ⊓ Fav = F ∧ IsGoodCMField M p L ∧ World.IsBC (W := W0) {π} {πL} ∧
    HeckeFamilyApproximation.SphericalAtInertPlaces L πL

def BaseChangeSphericalAtInertPlaces : Prop := St.GaloisRepresentationIrreducible → ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (n : ℕ) (ρ : DworkFamily.St.Rep p n),
  SymmetricPairingHypotheses p F ι π n ρ → ∀ M : ℕ, ∃ (L : Fld) (πL : W0.C L), DworkFamily.St.Gal L ≤ DworkFamily.St.Gal F ∧ IsGoodCMField M p L ∧ SymmetricPairingHypotheses p L ι πL n ρ ∧
    HeckeFamilyApproximation.SphericalAtInertPlaces L πL

theorem existsAuxiliaryBaseChangeField'_of (B : Basic) (Lw : W0.Laws) (Kc : W0.Calc) (hQF : UnitaryTraceFormula.QuadraticStepExistence) (hPLC : UnitaryTraceFormula.PlaceSplittingProperties) (hYE : YEx) : ExistsAuxiliaryFieldSphericalInert := by
  intro p _ F ι π n ρ hH Fav hFav hFFav hst M
  obtain ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  obtain ⟨i1, i2⟩ := hF
  have hfd : IsFiniteOverRat F := inferInstance
  have hN : Nice F := ⟨i1, Or.inr i2⟩
  obtain ⟨T, hT⟩ := (Lw.bas F hN π).2.1
  have hn : 0 < n := hrk ▸ π.π.2.1
  obtain ⟨Y, fY, nY, hYFav, hY⟩ := hYE p F n ρ Fav hfd hrep hn hFav
  obtain ⟨k1, j1, j2, E₀, S1, D1⟩ :=
    FieldTower₂.start (T := T) (M := M) B Lw Kc hQF ι ((n : ℤ) - 1) ρ hrep hunr hmt fY nY hY
  obtain ⟨k', l1, l2, ⟨S', D'⟩, hdeg, hsq⟩ :=
    FieldTower₂.iter B Lw Kc hQF ι ((n : ℤ) - 1) ρ hrep hunr hmt fY nY hY (2 * M + 8) S1 D1
  obtain ⟨πL, hbc⟩ := S'.bc
  have hfdk' : IsFiniteOverRat k' := inferInstance
  have hNk : Nice k' := ⟨l1, Or.inr l2⟩
  refine ⟨k', πL, S'.le, ⟨l1, l2⟩, ?_, ⟨l1, l2, E₀, S'.gd, fun N hN => ?_⟩, hbc,
    sphericalAtInertPlaces_of_split_primes Lw hPLC hN hNk S'.le hbc hT S'.ts S'.gd.iq S'.gd.le⟩
  · refine (B.gal.2.2.2 F Fav k' hFav hfdk' hFFav S'.le hst).2 fun g hg => ?_
    obtain ⟨h, hh, hhg⟩ := D' g hg
    exact ⟨h, hh, hYFav hhg⟩
  · refine hPLC.1 k' E₀ N p Fact.out (gd_of_le S'.gd hN) hsq ?_
    have h1 : 1 ≤ Module.finrank ℚ k1 := Module.finrank_pos
    have h2 : 2 * M + 9 < 2 ^ (2 * M + 8 + 1) := Nat.lt_two_pow_self
    calc 2 * N + 8 ≤ 2 * M + 9 := by omega
      _ ≤ 2 ^ (2 * M + 8 + 1) * 1 := by omega
      _ ≤ 2 ^ (2 * M + 8 + 1) * Module.finrank ℚ k1 := Nat.mul_le_mul_left _ h1
      _ ≤ _ := hdeg

end RegularReciprocity.SignNoAlternatingForm
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

theorem yEx (B : Basic) : YEx := by
  intro p _ F n ρ Fav hfd hrep hn hFav
  have oF : IsOpen (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat) := (B.gal.2.1 F hfd).1
  have oA : IsOpen (DworkFamily.St.Gal Fav : Set DworkFamily.St.AbsGaloisRat) := (B.gal.2.1 Fav hFav).1
  have ct : ContinuousOn (fun g => trc ρ g) (DworkFamily.St.Gal F) :=
    (continuous_id.matrix_trace).comp_continuousOn hrep.2
  have oU : IsOpen ((DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat) ∩ (fun g => trc ρ g) ⁻¹' {0}ᶜ ∩ DworkFamily.St.Gal Fav) :=
    (ct.isOpen_inter_preimage oF isOpen_compl_singleton).inter oA
  have h1 : ρ 1 = 1 := by
    have e := hrep.1 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at e
    simpa using e.symm
  have hin : (1 : DworkFamily.St.AbsGaloisRat) ∈ (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat) ∩ (fun g => trc ρ g) ⁻¹' {0}ᶜ ∩ DworkFamily.St.Gal Fav := by
    refine ⟨⟨one_mem _, ?_⟩, one_mem _⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, trc, h1, Units.val_one, Matrix.trace_one,
      Fintype.card_fin]
    exact_mod_cast hn.ne'
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oU hin
  obtain ⟨Y, hY, hYH⟩ := B.gal.2.2.1 H.toOpenSubgroup.toSubgroup H.toOpenSubgroup.isOpen
  refine ⟨Y, hY, hYH ▸ H.isNormal', fun g hg => (hH (hYH ▸ hg : g ∈ H.toOpenSubgroup.toSubgroup)).2,
    fun g hg hgY => (hH (hYH ▸ hgY : g ∈ H.toOpenSubgroup.toSubgroup)).1.2⟩

theorem blF (B : Basic) (Lw : W0.Laws) (Kc : W0.Calc) (hQF : UnitaryTraceFormula.QuadraticStepExistence) (hPLC : UnitaryTraceFormula.PlaceSplittingProperties) : BlF :=
  blF_of_existsAuxiliaryBaseChangeField B Lw Kc (existsAuxiliaryBaseChangeField_of B Lw Kc hQF hPLC (yEx B))

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignNoAlternatingForm
open RegularReciprocity.SignApproximation

theorem blF'_of (B : Basic) (Lw : W0.Laws) (Kc : W0.Calc) (hFB : ExistsAuxiliaryFieldSphericalInert) : BaseChangeSphericalAtInertPlaces := by
  intro hirr p _ F ι π n ρ hH M
  obtain ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  have hfd : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hN : Nice F := by obtain ⟨i, h⟩ := hF; exact ⟨i, Or.inr h⟩
  obtain ⟨Fav, hFav, hFFav, hst, hpr⟩ := B.frattiniAvoid p n F hfd ρ hrep
  obtain ⟨L, πL, hFL, hL, hdis, hG, hbc, hSW⟩ :=
    hFB p F ι π n ρ ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ Fav hFav hFFav hst M
  have hfdL : IsFiniteOverRat L := by obtain ⟨_, _⟩ := hL; infer_instance
  have hNL : Nice L := by obtain ⟨i, h⟩ := hL; exact ⟨i, Or.inr h⟩
  have hLF : DworkFamily.St.Gal L ≤ DworkFamily.St.Gal F := (B.gal.1 F L).1.2 hFL
  refine ⟨L, πL, hLF, hG, ⟨hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hSW⟩
  · have := AlmostEverywhereDual.rank_baseChange₂ B Lw hN hNL hbc
    simp only [World.rank, Multiset.map_singleton, Multiset.sum_singleton] at this
    rw [this, hrk]
  · exact ExtensionStableClasses.algBC Lw hN hNL hFL hbc halg
  · intro j
    rw [Lw.baseChangeInput F L hN hNL hFL {π} {πL} hbc j]
    exact hreg j
  · exact AutomorphicUninduction.polarised_baseChange B hN hNL hFL hbc
      ⟨fun _ _ _ _ => by simp, ⟨F, hfd, le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩ polarization_condition
  · exact ⟨fun a ha b hb => hrep.1 a (hLF ha) b (hLF hb), hrep.2.mono hLF⟩
  · exact ((B.ops p n F ρ hfd hrep).2.2.2.2.2 L hfdL hFL).2.2.2.1 hunr
  · intro V hV
    apply hI V
    intro g hg v hv
    obtain ⟨h, hh, e, -⟩ := hpr L hfdL hFL hdis g hg
    rw [← e]
    exact hV h hh v hv
  · exact (ExtensionStableClasses.isBaseChange_iff_matches Kc hN hNL hFL hrep hunr hmt).1 hbc

theorem baseChangeSphericalAtInertPlaces_of_laws (B : Basic) (Lw : W0.Laws) (Kc : W0.Calc) (hQF : UnitaryTraceFormula.QuadraticStepExistence) (hPLC : UnitaryTraceFormula.PlaceSplittingProperties) : BaseChangeSphericalAtInertPlaces :=
  blF'_of B Lw Kc (existsAuxiliaryBaseChangeField'_of B Lw Kc hQF hPLC (yEx B))

end RegularReciprocity.SignNoAlternatingForm
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

def OLs : Prop := ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (n : ℕ) (π : W0.C L) (ρ : DworkFamily.St.Rep p n) (B : Finset ℕ)
  (J : ℕ → Type) (πs : ∀ m, J m → W0.C L) (ρs : ∀ m, J m → DworkFamily.St.Rep p n), IsCMNumberField₂ L → (∀ m, Finite (J m)) →
  DworkFamily.St.IsRep L ρ → St.IsUnramifiedAlmostEverywhere L ρ → World.FrobeniusSatakeMatch (W := W0) ι {π} ((n : ℤ) - 1) ρ →
  (∀ m i, DworkFamily.St.IsRep L (ρs m i) ∧ St.IsUnramifiedAlmostEverywhere L (ρs m i) ∧ World.FrobeniusSatakeMatch (W := W0) ι {πs m i} ((n : ℤ) - 1) (ρs m i)) →
  (∀ m, ∃ ε > (0 : ℝ), ∀ (k : ℕ) (P : Fin k → Ideal Zb) (N : Fin k → ℕ) (Q : MvPolynomial (Fin k) (Ql p)),
      (∀ t, (P t).IsMaximal ∧ DworkFamily.St.Off B (P t) ∧ ∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L (P t)) →
      (∀ e, ‖Q.coeff e‖ ≤ 1) →
      (∀ i, ‖MvPolynomial.eval (fun t => FrT ι (πs m i) n (P t) (N t)) Q‖ < ε) →
      ‖MvPolynomial.eval (fun t => FrT ι π n (P t) (N t)) Q‖ ≤ ((p : ℝ)⁻¹) ^ m) →
  TrFam L J (fun m i g => (ρs m i g).val) (fun g => (ρ g).val)

theorem congOutE_ofS (hA : HeckeFamilyApproximation.OAs) (hG : AttachedIrreducibleRep) (hL : OLs) : CongOutE := by
  intro hirr n k₀
  obtain ⟨M, hM⟩ := hA n k₀
  refine ⟨M, fun p _ L ι π ρ hGd hH he => ?_⟩
  obtain ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  obtain ⟨B, hB⟩ := hM p L ι π hGd ⟨hF, hrk, halg, hreg, polarization_condition⟩ he
  choose J hJ πs hπs ε hε hcong using hB
  have hρ : ∀ m (i : J m), ∃ r : DworkFamily.St.Rep p n, DworkFamily.St.IsRep L r ∧ St.IsUnramifiedAlmostEverywhere L r ∧ St.Irr L r ∧
      World.FrobeniusSatakeMatch (W := W0) ι {πs m i} ((n : ℤ) - 1) r := fun m i => hG hirr p L ι (πs m i) n (hπs m i).1
  choose ρs hρs using hρ
  refine ⟨J, πs, ρs, ?_, fun m i => ⟨?_, (hπs m i).2⟩⟩
  · exact hL p L ι n π ρ B J πs ρs hF hJ hrep hunr hmt (fun m i => ⟨(hρs m i).1, (hρs m i).2.1, (hρs m i).2.2.2⟩)
      fun m => ⟨ε m, hε m, hcong m⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := (hπs m i).1
    exact ⟨h1, h2, h3, h4, h5, (hρs m i).1, (hρs m i).2.1, (hρs m i).2.2.1, (hρs m i).2.2.2⟩

end RegularReciprocity.SignApproximation
end
end
section
open scoped Matrix Classical
open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

theorem directSum_char_map_mul {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)}
    {ψ : DworkFamily.St.AbsGaloisRat → Ql p} (hr : IsMultiplicativeOnGalois F r) (hψ : IsMultiplicativeOnGalois F (fun g => Matrix.of fun _ _ : Fin 1 => ψ g)) :
    IsMultiplicativeOnGalois F (directSumCharacter r ψ) := by
  have h1 : ψ 1 = 1 := by simpa using congrFun (congrFun hψ.1 0) 0
  have hm : ∀ a ∈ DworkFamily.St.Gal F, ∀ b ∈ DworkFamily.St.Gal F, ψ (a * b) = ψ a * ψ b := fun a ha b hb => by
    simpa [Matrix.mul_apply] using congrFun (congrFun (hψ.2 a ha b hb) 0) 0
  have e1 : (Matrix.of fun _ _ : Fin 1 => ψ 1) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [h1]
  refine ⟨?_, fun a ha b hb => ?_⟩
  · simp only [directSumCharacter, hr.1, e1, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  · have em : (Matrix.of fun _ _ : Fin 1 => ψ (a * b)) = (Matrix.of fun _ _ : Fin 1 => ψ a) * Matrix.of fun _ _ : Fin 1 => ψ b := by
      ext i j; simp [Matrix.mul_apply, hm a ha b hb]
    simp only [directSumCharacter, hr.2 a ha b hb, em, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

theorem noAltEven_of (h0 : SchurM) (h1 : SkSym) (h2 : SkAlt) (h3 : SkLim) (h4 : Approx) : NoAltEven := by
  intro hirr p _ F ι π n ρ hH he c hc X hXp ha
  have hn : 2 ≤ n := by
    have hpos : 0 < W0.rk π := π.π.2.1
    rw [hH.2.1] at hpos
    obtain ⟨k, hk⟩ := he
    omega
  obtain ⟨L, hLF, hCI, hIL, rs, hlim, hrs⟩ := h4 hirr p F ι π n ρ hH he hn c hc
  set χ : DworkFamily.St.AbsGaloisRat → Ql p := fun g => (DworkFamily.St.eps p g)⁻¹ ^ (n - 1) with hχ
  have hrep := hH.2.2.2.2.2.1
  have hρM : IsMultiplicativeOnGalois L (fun g => (ρ g).val) := by
    refine ⟨?_, fun a ha b hb => by simp [hrep.1 a (hLF ha) b (hLF hb)]⟩
    have e := hrep.1 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at e
    have : ρ 1 = 1 := by simpa using e.symm
    simp [this]
  have hXL : IsPairingWithMultiplier L (fun g => (ρ g).val) c χ X.val :=
    fun g hg => hXp g (hLF hg)
  have hXd : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp X.isUnit).ne_zero
  have hsk : ∀ j, SkV L c χ (rs j) := by
    intro j
    obtain ⟨hMj, hIj, ⟨Xj, hXjd, hXj⟩, ψ, hψ, hψc, ss, hsl, hss⟩ := hrs j
    rcases h0 p L n (rs j) c χ Xj hCI hMj hIj hXjd hXj with hs | hal
    · exact h1 p L n (rs j) c χ Xj hn hCI hMj hs hXjd hXj
    · exfalso
      have hv : SkV L c χ (directSumCharacter (rs j) ψ) := by
        refine h3 p L (n + 1) ss (directSumCharacter (rs j) ψ) c χ hCI (fun k => (hss k).1) (directSum_char_map_mul hMj hψ) hsl fun k => ?_
        obtain ⟨hMk, Y, hYs, hYd, hY⟩ := hss k
        exact h1 p L (n + 1) (ss k) c χ Y (by omega) hCI hMk hYs hYd hY
      exact (h2 p L n (rs j) c χ Xj ψ hn hCI hMj hIj hal hXjd hXj hψ hψc).2 hv
  have hvρ := h3 p L n rs _ c χ hCI (fun j => (hrs j).1) hρM hlim hsk
  obtain ⟨-, -, -, ψ, hψ, hψc, -⟩ := hrs 0
  exact (h2 p L n _ c χ X.val ψ hn hCI hρM hIL ha hXd hXL hψ hψc).1 hvρ

end RegularReciprocity.SignApproximation
end
end
section
open scoped Matrix Classical
open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

theorem fam_ne {p : ℕ} [Fact p.Prime] {d : ℕ} {F : Fld} {J : ℕ → Type}
    {rs : ∀ m, J m → DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (Ql p)} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (Ql p)}
    (h : TrFam F J rs r) : Nonempty (J 1) := by
  by_contra hne
  have := h.2.2 1 0 Fin.elim0 1 (fun i => i.elim0) (fun e => by
    rw [CompatibilityTheory.MvPolynomial.coeff_one]; split_ifs <;> simp) (fun i => (hne ⟨i⟩).elim)
  rw [map_one, norm_one, pow_one] at this
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  linarith

theorem noAltEvenF (B : Basic) (h0 : SchurM) (h1 : SkSym) (h2 : SkAlt) (h3 : SkLimF) (hX : ExX) (hB : BlF)
    (hNF : CongNF) : NoAltEven := by
  intro hirr p _ F ι π n ρ hH he c hc X hXp ha
  have hn : 2 ≤ n := by
    have hpos : 0 < W0.rk π := π.π.2.1
    rw [hH.2.1] at hpos
    obtain ⟨k, hk⟩ := he
    omega
  obtain ⟨M, hM⟩ := hNF hirr n
  obtain ⟨L, πL, hLF, hG, hHL⟩ := hB hirr p F ι π n ρ hH M
  obtain ⟨J, πs, ρs, hfam, hj⟩ := hM p L ι πL ρ hG hHL he c hc
  have hCI : IsInvolutionInvariantCharacter L c (cyclotomicMultiplier p n) := cInv_cyclotomic_inv_pow B hHL.1 hc n
  have hsk : ∀ m i, SkV L c (cyclotomicMultiplier p n) (fun g => (ρs m i g).val) := by
    intro m i
    obtain ⟨hHj, ψ, hψ, hψc, K, ss, hsl, hss⟩ := hj m i
    obtain ⟨Xj, hXj⟩ := hX p L ι (πs m i) n (ρs m i) hHj c hc
    have hMj := mulR_of_rep le_rfl hHj.2.2.2.2.2.1
    have hXjd := ((Matrix.isUnit_iff_isUnit_det _).mp Xj.isUnit).ne_zero
    rcases h0 p L n _ c (cyclotomicMultiplier p n) Xj.val hCI hMj hHj.2.2.2.2.2.2.2.1 hXjd hXj with hs | hal
    · exact h1 p L n _ c _ Xj.val hn hCI hMj hs hXjd hXj
    · exfalso
      have hv : SkV L c (cyclotomicMultiplier p n) (directSumCharacter (fun g => (ρs m i g).val) ψ) := by
        refine h3 p L (n + 1) K ss _ c _ hCI (fun m' k => (hss m' k).1) (directSum_char_map_mul hMj hψ) hsl fun m' k => ?_
        obtain ⟨hMk, hIk, Y, hYd, hY⟩ := hss m' k
        rcases h0 p L (n + 1) (ss m' k) c (cyclotomicMultiplier p n) Y hCI hMk hIk hYd hY with hYs | hYa
        · exact h1 p L (n + 1) (ss m' k) c _ Y (by omega) hCI hMk hYs hYd hY
        · exact (not_alt_odd' he.add_one Y hYd hYa).elim
      exact (h2 p L n _ c _ Xj.val ψ hn hCI hMj hHj.2.2.2.2.2.2.2.1 hal hXjd hXj hψ hψc).2 hv
  have hρM := mulR_of_rep le_rfl hHL.2.2.2.2.2.1
  have hvρ := h3 p L n J _ _ c _ hCI (fun m i => mulR_of_rep le_rfl (hj m i).1.2.2.2.2.2.1) hρM hfam hsk
  obtain ⟨i0⟩ := fam_ne hfam
  obtain ⟨-, ψ, hψ, hψc, -⟩ := hj 1 i0
  have hXL : IsPairingWithMultiplier L (fun g => (ρ g).val) c (cyclotomicMultiplier p n) X.val := fun g hg => hXp g (hLF hg)
  have hXd : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp X.isUnit).ne_zero
  exact (h2 p L n _ c _ X.val ψ hn hCI hρM hHL.2.2.2.2.2.2.2.1 ha hXd hXL hψ hψc).1 hvρ

theorem sgnCOf_steps (B : Basic) (h1 : SkSym) (h2 : SkAlt) (h3 : SkLimF) (hX : ExX) (hB : BlF) (hNF : CongNF) :
    RegularReciprocity.LocalGlobal₂.SgnCOf :=
  sgnCOf_of hX (schurT B) (noAltEvenF B schurM h1 h2 h3 hX hB hNF)

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignNoAlternatingForm
open RegularReciprocity.SignApproximation

def CongOutE' : Prop := St.GaloisRepresentationIrreducible → ∀ n k₀ : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L)
  (ρ : DworkFamily.St.Rep p n), IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → HeckeFamilyApproximation.SphericalAtInertPlaces L π → Even n →
  ∃ (J : ℕ → Type) (πs : ∀ m, J m → W0.C L) (ρs : ∀ m, J m → DworkFamily.St.Rep p n),
    TrFam L J (fun m i g => (ρs m i g).val) (fun g => (ρ g).val) ∧
    ∀ m i, SymmetricPairingHypotheses p L ι (πs m i) n (ρs m i) ∧ LatticeLimitTrace.IsAdmissibleForm k₀ L (πs m i)

def CongNF' : Prop := St.GaloisRepresentationIrreducible → ∀ n : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L)
  (ρ : DworkFamily.St.Rep p n), IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → HeckeFamilyApproximation.SphericalAtInertPlaces L π → Even n → ∀ c, St.IsComplexConjugationElement c →
  ∃ (J : ℕ → Type) (πs : ∀ m, J m → W0.C L) (ρs : ∀ m, J m → DworkFamily.St.Rep p n),
    TrFam L J (fun m i g => (ρs m i g).val) (fun g => (ρ g).val) ∧ ∀ m i, SymmetricPairingHypotheses p L ι (πs m i) n (ρs m i) ∧
    ∃ ψ : DworkFamily.St.AbsGaloisRat → Ql p, IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧
      (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
      ∃ (K : ℕ → Type) (ss : ∀ m', K m' → DworkFamily.St.AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p)),
        TrFam L K ss (directSumCharacter (fun g => (ρs m i g).val) ψ) ∧
        ∀ m' k, IsMultiplicativeOnGalois L (ss m' k) ∧ IsIrreducibleOnGalois L (ss m' k) ∧ ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p), X.det ≠ 0 ∧
          IsPairingWithMultiplier L (ss m' k) c (cyclotomicMultiplier p n) X

theorem congOutE_ofS' (hA : HeckeFamilyApproximation.InertUnramifiedApproximation) (hG : AttachedIrreducibleRep) (hL : OLs) : CongOutE' := by
  intro hirr n k₀
  obtain ⟨M, hM⟩ := hA n k₀
  refine ⟨M, fun p _ L ι π ρ hGd hH hSW he => ?_⟩
  obtain ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  obtain ⟨B, hB⟩ := hM p L ι π hGd ⟨hF, hrk, halg, hreg, polarization_condition⟩ hSW he
  choose J hJ πs hπs ε hε hcong using hB
  have hρ : ∀ m (i : J m), ∃ r : DworkFamily.St.Rep p n, DworkFamily.St.IsRep L r ∧ St.IsUnramifiedAlmostEverywhere L r ∧ St.Irr L r ∧
      World.FrobeniusSatakeMatch (W := W0) ι {πs m i} ((n : ℤ) - 1) r := fun m i => hG hirr p L ι (πs m i) n (hπs m i).1
  choose ρs hρs using hρ
  refine ⟨J, πs, ρs, ?_, fun m i => ⟨?_, (hπs m i).2⟩⟩
  · exact hL p L ι n π ρ B J πs ρs hF hJ hrep hunr hmt (fun m i => ⟨(hρs m i).1, (hρs m i).2.1, (hρs m i).2.2.2⟩)
      fun m => ⟨ε m, hε m, hcong m⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := (hπs m i).1
    exact ⟨h1, h2, h3, h4, h5, (hρs m i).1, (hρs m i).2.1, (hρs m i).2.2.1, (hρs m i).2.2.2⟩

theorem congNF_ofE' (ho : CongOutE') (hi : LatticeLimitTrace.CongIn) : CongNF' := by
  intro hirr n
  obtain ⟨k₀, M2, h2⟩ := hi hirr n
  obtain ⟨M1, h1⟩ := ho hirr n k₀
  refine ⟨max M1 M2, fun p _ L ι π ρ hG hH hSW he c hc => ?_⟩
  obtain ⟨J, πs, ρs, hfam, hj⟩ := h1 p L ι π ρ (isGoodCMField_of_le (le_max_left _ _) hG) hH hSW he
  exact ⟨J, πs, ρs, hfam, fun m i => ⟨(hj m i).1,
    h2 p L ι (πs m i) (ρs m i) (isGoodCMField_of_le (le_max_right _ _) hG) (hj m i).1 he (hj m i).2 c hc⟩⟩

end RegularReciprocity.SignNoAlternatingForm
end
end
section
open scoped Matrix Classical
open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignNoAlternatingForm
open RegularReciprocity.SignApproximation

theorem noAltEvenF' (B : Basic) (h0 : SchurM) (h1 : SkSym) (h2 : SkAlt) (h3 : SkLimF) (hX : ExX) (hB : BaseChangeSphericalAtInertPlaces)
    (hNF : CongNF') : NoAltEven := by
  intro hirr p _ F ι π n ρ hH he c hc X hXp ha
  have hn : 2 ≤ n := by
    have hpos : 0 < W0.rk π := π.π.2.1
    rw [hH.2.1] at hpos
    obtain ⟨k, hk⟩ := he
    omega
  obtain ⟨M, hM⟩ := hNF hirr n
  obtain ⟨L, πL, hLF, hG, hHL, hSW⟩ := hB hirr p F ι π n ρ hH M
  obtain ⟨J, πs, ρs, hfam, hj⟩ := hM p L ι πL ρ hG hHL hSW he c hc
  have hCI : IsInvolutionInvariantCharacter L c (cyclotomicMultiplier p n) := cInv_cyclotomic_inv_pow B hHL.1 hc n
  have hsk : ∀ m i, SkV L c (cyclotomicMultiplier p n) (fun g => (ρs m i g).val) := by
    intro m i
    obtain ⟨hHj, ψ, hψ, hψc, K, ss, hsl, hss⟩ := hj m i
    obtain ⟨Xj, hXj⟩ := hX p L ι (πs m i) n (ρs m i) hHj c hc
    have hMj := mulR_of_rep le_rfl hHj.2.2.2.2.2.1
    have hXjd := ((Matrix.isUnit_iff_isUnit_det _).mp Xj.isUnit).ne_zero
    rcases h0 p L n _ c (cyclotomicMultiplier p n) Xj.val hCI hMj hHj.2.2.2.2.2.2.2.1 hXjd hXj with hs | hal
    · exact h1 p L n _ c _ Xj.val hn hCI hMj hs hXjd hXj
    · exfalso
      have hv : SkV L c (cyclotomicMultiplier p n) (directSumCharacter (fun g => (ρs m i g).val) ψ) := by
        refine h3 p L (n + 1) K ss _ c _ hCI (fun m' k => (hss m' k).1) (directSum_char_map_mul hMj hψ) hsl fun m' k => ?_
        obtain ⟨hMk, hIk, Y, hYd, hY⟩ := hss m' k
        rcases h0 p L (n + 1) (ss m' k) c (cyclotomicMultiplier p n) Y hCI hMk hIk hYd hY with hYs | hYa
        · exact h1 p L (n + 1) (ss m' k) c _ Y (by omega) hCI hMk hYs hYd hY
        · exact (not_alt_odd' he.add_one Y hYd hYa).elim
      exact (h2 p L n _ c _ Xj.val ψ hn hCI hMj hHj.2.2.2.2.2.2.2.1 hal hXjd hXj hψ hψc).2 hv
  have hρM := mulR_of_rep le_rfl hHL.2.2.2.2.2.1
  have hvρ := h3 p L n J _ _ c _ hCI (fun m i => mulR_of_rep le_rfl (hj m i).1.2.2.2.2.2.1) hρM hfam hsk
  obtain ⟨i0⟩ := fam_ne hfam
  obtain ⟨-, ψ, hψ, hψc, -⟩ := hj 1 i0
  have hXL : IsPairingWithMultiplier L (fun g => (ρ g).val) c (cyclotomicMultiplier p n) X.val := fun g hg => hXp g (hLF hg)
  have hXd : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp X.isUnit).ne_zero
  exact (h2 p L n _ c _ X.val ψ hn hCI hρM hHL.2.2.2.2.2.2.2.1 ha hXd hXL hψ hψc).1 hvρ

theorem sgnCOf_steps' (B : Basic) (h1 : SkSym) (h2 : SkAlt) (h3 : SkLimF) (hX : ExX) (hB : BaseChangeSphericalAtInertPlaces) (hNF : CongNF') :
    RegularReciprocity.LocalGlobal₂.SgnCOf :=
  sgnCOf_of hX (schurT B) (noAltEvenF' B schurM h1 h2 h3 hX hB hNF)

end RegularReciprocity.SignNoAlternatingForm
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.GroupRingAntiInvolution
open RegularReciprocity.LocalGlobal₂ RegularReciprocity.SignApproximation

section
variable {p : ℕ} [Fact p.Prime]

theorem schurR {F : Fld} {m : ℕ} (hm : 0 < m) {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (hI : IsIrreducibleOnGalois F r)
    (Y : Matrix (Fin m) (Fin m) (Ql p)) (e : ∀ g ∈ DworkFamily.St.Gal F, Y * r g = r g * Y) : ∃ a : Ql p, Y = a • 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Y)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  refine ⟨a, ?_⟩
  have hinv : ∀ g ∈ DworkFamily.St.Gal F, ∀ w ∈ LinearMap.ker (Matrix.toLin' (Y - a • 1)),
      r g *ᵥ w ∈ LinearMap.ker (Matrix.toLin' (Y - a • 1)) := by
    intro g hg w hw
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    have h1 : (Y - a • 1) * r g = r g * (Y - a • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, e g hg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  rcases hI _ hinv with h | h
  · exfalso
    have hv1 := hv.apply_eq_smul
    rw [Matrix.toLin'_apply] at hv1
    have : v ∈ LinearMap.ker (Matrix.toLin' (Y - a • 1)) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, hv1, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_self]
    rw [h] at this
    exact hv.2 ((Submodule.mem_bot _).mp this)
  · have h2 : Matrix.toLin' (Y - a • 1) = 0 := LinearMap.ker_eq_top.mp h
    have h3 : Y - a • 1 = 0 := by
      apply Matrix.toLin'.injective
      rw [h2, map_zero]
    exact sub_eq_zero.mp h3

end

section
variable {p : ℕ} [Fact p.Prime]

theorem burnside_span_galois_image_eq_top {F : Fld} {m : ℕ} (hm : 0 < m) {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (hM : IsMultiplicativeOnGalois F r)
    (hI : IsIrreducibleOnGalois F r) : Submodule.span (Ql p) (r '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)) = ⊤ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Subalgebra (Ql p) (Module.End (Ql p) (Fin m → Ql p)) :=
    Algebra.adjoin (Ql p) ((fun g => Matrix.toLin' (r g)) '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat))
  have hS : ∀ g ∈ DworkFamily.St.Gal F, Matrix.toLin' (r g) ∈ S := fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩
  have : IsSimpleModule S (Fin m → Ql p) := by
    refine (isSimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    rcases hI (V.restrictScalars (Ql p)) (fun g hg v hv => V.smul_mem ⟨_, hS g hg⟩ hv) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  have : Module.Finite (Module.End S (Fin m → Ql p)) (Fin m → Ql p) :=
    Module.Finite.of_restrictScalars_finite (Ql p) _ _
  have key : ∀ f : Module.End (Ql p) (Fin m → Ql p), f ∈ S := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := S) (M := Fin m → Ql p)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, ha⟩ := schurR hm hI (LinearMap.toMatrix' (c.restrictScalars (Ql p))) fun g hg => by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
            exact LinearMap.ext fun v => c.map_smul ⟨_, hS g hg⟩ v
          have hc : ∀ v, c v = a • v := fun v => by
            have := congrArg (fun Z => Matrix.toLin' Z v) ha
            simpa using this
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ g ∈ DworkFamily.St.Gal F, ∀ Y ∈ Submodule.span (Ql p) (r '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)),
      r g * Y ∈ Submodule.span (Ql p) (r '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)) := fun g hg Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g', hg', rfl⟩ := hx
                  exact Submodule.subset_span ⟨_, (DworkFamily.St.Gal F).mul_mem hg hg', hM.2 g hg g' hg'⟩
    | zero => simp
    | add x y _ _ a b => rw [Matrix.mul_add]; exact add_mem a b
    | smul a x _ b => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ b
  have h1 : (1 : Matrix (Fin m) (Fin m) (Ql p)) ∈ Submodule.span (Ql p) (r '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)) :=
    Submodule.subset_span ⟨1, (DworkFamily.St.Gal F).one_mem, hM.1⟩
  have h2 : ∀ f ∈ S, ∀ Y ∈ Submodule.span (Ql p) (r '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)),
      LinearMap.toMatrix' f * Y ∈ Submodule.span (Ql p) (r '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; simpa using hmul g hg
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, Matrix.add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, Matrix.mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 h1

theorem burnside_exists_groupRing_preimage_matrix {F : Fld} {m : ℕ} (hm : 0 < m) {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (hM : IsMultiplicativeOnGalois F r)
    (hI : IsIrreducibleOnGalois F r) (M : Matrix (Fin m) (Fin m) (Ql p)) :
    ∃ y : DworkFamily.St.AbsGaloisRat →₀ Ql p, (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F ∧ rA r y = M := by
  have hM' : M ∈ Submodule.span (Ql p) (r '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)) := by
    rw [burnside_span_galois_image_eq_top hm hM hI]; exact Submodule.mem_top
  obtain ⟨l, hl, e⟩ := (Finsupp.mem_span_image_iff_linearCombination (Ql p)).mp hM'
  exact ⟨l, (Finsupp.mem_supported _ _).mp hl, e⟩

end
end RegularReciprocity.GroupRingAntiInvolution
end
end
