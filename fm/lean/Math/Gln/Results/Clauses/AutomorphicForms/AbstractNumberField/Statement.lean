import Gln.Results.Clauses.AutomorphicForms.Transfer.Statement
import Gln.Results.Clauses.GaloisRepresentations.Artin.Statement
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.PolesConductorsRootNumbers
import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob cf dualI)
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ InfiniteLFactorInv epsAt Nice Root HasCompletedEulerProduct globalConductorNorm)
open LocalCorrespondence (lf)

section
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) {n : ℕ}

def Carries (π : Cusp k (Fin n)) (ρ : Rep F n) : Prop := ∃ e π', RamanujanSelberg.IsAdelicModelComparison e ∧ AutomorphicRepComparison.IsFiniteVectorModuleOf e ρ π' ∧ IsConj σ π π'
def family (A : Isob k) : TotallyRealAndCMFunctoriality.Fam k := ⟨fun v => finiteParameter (ptV k v) A, realParameter A, complexParameter A⟩
def Has (ψ : Fam F n) (A : Isob k) : Prop := AutomorphicRepComparison.FamPar σ ψ (family A)
def Isobaric (ψ : Fam F n) (u : Set ℝ) : Prop := AutomorphicRepresentation.Automorphic rec (fun rec _ _ _ _ => Rep.Rec rec) ψ u

structure OneRepresentation (h : 0 < n) (π : Cusp k (Fin n)) (ρ : Rep F n) : Prop where
  cuspidal : ρ.Cuspidal
  unitary : ρ.Unitary ↔ π.Unitary
  exponent (x : ℝ) : ρ.HasCentralExponent₃ x ↔ (π.twAbs (-x : ℝ)).Unitary
  component (v c) (τ : LocalCorrespondence.Irr (lf v) n) : AutomorphicRepComparison.ExtendsToCompletion σ v c → (ρ.Loc v τ.π ↔ IsIsomorphicRep (Ld.pull c τ.rp) (π.loc (plE σ v)))
  satake (v a) : ρ.HasSatakeParameters v a ↔ (π.loc (plE σ v)).Sph ∧ AutomorphicTensorProduct.sat (π.loc (plE σ v)) = a
  parameters (φ) : ρ.Rec rec φ ↔ Has σ φ {cf π h}

structure Forms : Prop where
  places (v) : (plE σ v).asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingEquiv σ) ∧ (∃ c, AutomorphicRepComparison.ExtendsToCompletion σ v c) ∧ ∃ M : LocalCorrespondence.LocalFieldModel (lf v), M.pt = WeilDeligneDictionary.ptOf σ v ∧ WeilDeligneDictionary.Ext' σ M
  bijection (n : ℕ) : (0 < n → ∀ π : Cusp k (Fin n), ∃! ρ, Carries σ π ρ) ∧ ∀ ρ : Rep F n, ρ.Cuspidal → ∃! π, Carries σ π ρ
  cuspidal (n : ℕ) (h : 0 < n) (π : Cusp k (Fin n)) (ρ) : Carries σ π ρ → OneRepresentation rec σ h π ρ
  embedding (k' : Fld) [NumberField k'] (σ' : k' ≃+* F) (n : ℕ) (π : Cusp k (Fin n)) (π' ρ) : 0 < n → Carries σ π ρ → (Carries σ' π' ρ ↔ IsConj (σ.trans σ'.symm) π π')
  sums (r : ℕ) (m : Fin r → ℕ) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp k (Fin (m i))) (ρ : ∀ i, Rep F (m i)) (n : ℕ) (ψ : Fam F n) : (∀ i, Carries σ (π i) (ρ i)) → (ψ.Sum rec ρ ↔ Has σ ψ (∑ i, {cf (π i) (h i)}))
  exist (A : Isob k) : ∃ ψ : Fam F (AutomorphicTensorProduct.rank A), Has σ ψ A
  unique (n : ℕ) (ψ : Fam F n) (A) : Has σ ψ A → AutomorphicTensorProduct.rank A = n ∧ (∀ ψ', Has σ ψ' A ↔ ψ.Iso ψ') ∧ (∀ A', Has σ ψ A' → A' = A) ∧
    (A.card = 1 ↔ ∃ ρ : Rep F n, ρ.Cuspidal ∧ ρ.Rec rec ψ)
  isobaric (n : ℕ) (ψ : Fam F n) : (∀ u, (Isobaric rec ψ u ↔ AutomorphicRepresentation.Formal rec ψ u) ∧ (Isobaric rec ψ u ↔ ∃ A, Has σ ψ A ∧ ∀ π ∈ A, ∃ x ∈ u, (π.f.twAbs (-x : ℝ)).Unitary)) ∧
    (Isobaric rec ψ .univ ↔ ∃ A, Has σ ψ A) ∧ (Isobaric rec ψ {0} ↔ ∃ A, Has σ ψ A ∧ AutomorphicTensorProduct.Unit A)

structure LocalFactors (ψ : Fam F n) (A : Isob k) : Prop where
  finite (X : Aux F) (v) : InverseLocalLFactor₂ X ψ (.inl v) = localLFactorInv A (plE σ v) ∧ (X.c = 1 → epsAt ε X ψ (.inl v) = localEpsilonFactor A (plE σ v))
  real (X : Aux F) (w) (w' : RP k) (s) : w.comap σ.toRingHom = w'.1 → InverseLocalLFactor₂ X ψ (.inr w) s = ParameterLFactorInv (l := locR) (realParameter A w') s ∧
    (X.c = 1 → epsAt ε X ψ (.inr w) s = ((realParameter A w').map fun a => realEpsilon a.1 0).prod)
  complex (X : Aux F) (w) (w' : CP k) (s) : w.comap σ.toRingHom = w'.1 → InverseLocalLFactor₂ X ψ (.inr w) s = ((complexParameter A w').map fun a => (Gammaℂ (s + a.2 + (a.1.natAbs : ℂ) / 2))⁻¹).prod ∧
    (X.c = 1 → epsAt ε X ψ (.inr w) s = ((complexParameter A w').map fun a => I ^ a.1.natAbs).prod)
  infinite (X : Aux F) : InfiniteLFactorInv X ψ = inverseArchimedeanLFactor A ∧ (X.c = 1 → ∀ s, ∏ w, epsAt ε X ψ (.inr w) s = epsInf A)
  dual (ψ') : CompletedLFunctionResults.IsDualParameterFamily ψ ψ' ↔ Has σ ψ' (dualI A)
  tensor (n') (ψ' : Fam F n') (B χ Y) : Has σ ψ' B → Has σ χ Y →
    (ψ.IsTensorFamily ψ' χ ↔ (∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A B v) ∧ (∀ w, realParameter Y w = tensorParameterReal A B w) ∧ ∀ w, complexParameter Y w = tensorParameterComplex A B w)

def GlobalFactors (ψ : Fam F n) (A : Isob k) : Prop :=
  AutomorphicTensorProduct.Unit A → (∀ X, CompletedLFunctionResults.globalEpsilon ε X ψ = epsilon A) ∧ IsConductor A (globalConductorNorm ψ) ∧ (0 < n → ∀ T, Nice ε ψ T ↔ T = poles A)

def GaloisRepresentations : Prop := ∀ n : ℕ,
  (∀ r : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ, Continuous r → ∃ (a : GL (Fin n) ℂ) (j : _) (t : Gal k →* LocalLanglandsTheory.Mat n), IsArtin t ∧ WeilDeligneDictionary.IsGaloisRepTransport σ j ((MulAut.conj a).toMonoidHom.comp r) t) ∧
  ∀ (t : Gal k →* LocalLanglandsTheory.Mat n) (h : IsArtin t), (∃ j r, WeilDeligneDictionary.IsGaloisRepTransport σ j r t ∧ Continuous r) ∧
    ∀ j r (ψ : Fam F n) A, WeilDeligneDictionary.IsGaloisRepTransport σ j r t → Has σ ψ A → (ψ.Gal r ↔ Artin.Corresponds h A)
end

def Extensions : Prop := ArchimedeanWeilGroup.FieldModelsExist ∧ WeilDeligneDictionary.ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ => ∀ (A : Isob f) (B : Isob k) (n : ℕ) (ψ : Fam K n), Has σ ψ B →
  (∀ φ : Fam F n, Has s φ A → (φ.Res ψ ↔ Transfer.IsBaseChange h A B)) ∧
  ∀ φ : Fam F (n * Module.finrank F K), Has s φ A → (ψ.Ind φ ↔ Transfer.IsInduction h B A)

section
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

variable {F} in
def Riemann {n : ℕ} (ψ : Fam F n) (T : Multiset ℝ) : Prop := Nice ε ψ T ∧ Root ε ψ ∧ ∀ (X : Aux F) (E : ℂ → ℂ), Differentiable ℂ E →
  (∀ s : ℂ, 1 < s.re → ∃ x, HasCompletedEulerProduct X ψ s x ∧ E s = CompletedLFunctionResults.pol (CompletedLFunctionResults.edge T) s * x) → OrderLeOne E ∧ ∀ s, E s = 0 → s.re = 1 / 2

def Ramanujan : Prop := ∀ n (π : Rep F n), π.Cuspidal → π.Unitary → π.Tempered ∧ (∀ φ, π.Rec rec φ → φ.Tempered) ∧ ∀ v a, π.HasSatakeParameters v a → ∀ z ∈ a, ‖z‖ = 1

def MultiplicityOne : Prop := ∀ n (φ ψ : Fam F n), Isobaric rec φ .univ → Isobaric rec ψ .univ → (∀ᶠ v in cofinite, (φ.fin v).Iso (ψ.fin v)) → φ.Iso ψ

def GrandRiemann : Prop := ∀ n r (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) (ψ : Fam F n), 0 < r → ψ.IsIsobaricSum rec π 0 →
  (∃ T, Riemann ε ψ T ∧ ∀ t, T.count t = {i | CompletedLFunctionResults.IsAbs (π i) t}.ncard) ∧
  ∀ n' r' (m' : Fin r' → ℕ) (π' : ∀ i, Rep F (m' i)) (ψ' : Fam F n') χ, 0 < r' → ψ'.IsIsobaricSum rec π' 0 → ψ.IsTensorFamily ψ' χ →
    Isobaric rec χ {0} ∧ ∃ T, Riemann ε χ T ∧ ∀ t, T.count t = {p : Fin r × Fin r' | CompletedLFunctionResults.Contra (π p.1) (π' p.2) t}.ncard

def Transfers : Prop := ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (n : ℕ) (u : Set ℝ),
  (∀ φ : Fam F n, Isobaric rec φ u → (∃ ψ : Fam K n, φ.Res ψ) ∧ ∀ ψ : Fam K n, φ.Res ψ → Isobaric rec ψ u) ∧
  ∀ ψ : Fam K n, Isobaric rec ψ u → (∃ φ : Fam F (n * Module.finrank F K), ψ.Ind φ) ∧ ∀ φ : Fam F (n * Module.finrank F K), ψ.Ind φ → Isobaric rec φ u

def StrongArtin : Prop := ∀ n : ℕ,
  (∀ r : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ, Continuous r → (∃ ψ : Fam F n, ψ.Gal r) ∧ ∀ ψ : Fam F n, ψ.Gal r → Isobaric rec ψ {0} ∧ (ψ.Cuspidal rec ↔ IsIrreducible r) ∧
    (∀ r' : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ, Continuous r' → (ψ.Gal r' ↔ ∃ a, ∀ g, r g * a = a * r' g)) ∧
    (0 < n → Riemann ε ψ (Multiset.replicate (Module.finrank ℂ (Artin.invariants ((Units.coeHom _).comp r))) 0))) ∧
  ∀ ψ : Fam F n, Isobaric rec ψ {0} → ((∃ r, ψ.Gal r ∧ Continuous r) ↔ ∀ τ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = z → ψ.inf τ x = 1)
end

def AutomorphicFormDictionary (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) : Prop := WeilDeligneDictionary.ForAllNumberFieldModels fun _ _ F _ _ σ => Forms rec σ ∧ GaloisRepresentations σ ∧
  ∀ n (ψ : Fam F n) A, Has σ ψ A → LocalFactors ε σ ψ A ∧ GlobalFactors ε ψ A

def OverEveryField (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) : Prop := ∀ (F : Type) [Field F] [NumberField F],
  Ramanujan rec F ∧ MultiplicityOne rec F ∧ GrandRiemann ε rec F ∧ Transfers rec F ∧ StrongArtin ε rec F

end MainClauses.ArithmeticGeometry.Model

open MainClauses.ArithmeticGeometry.Model in
def MainClauses.ArithmeticGeometry.Models : Prop := MainClauses.ArithmeticGeometry.Words ∧ LocalCorrespondence.LLC ∧ CompletedLFunctionResults.CompletedLDataExist ∧ Extensions ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicFormDictionary ε rec ∧ OverEveryField ε rec
