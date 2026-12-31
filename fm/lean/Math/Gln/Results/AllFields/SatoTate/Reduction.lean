import Gln.Results.AllFields.SatoTate.Statement
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Main
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Main
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main

set_option autoImplicit false

open NumberField Filter

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (plE)
open AutomorphicTensorProduct (Isob CF satI cf)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (HasFrobeniusEigenvalues)
open Transfer (Grp)
open MainClauses.ArithmeticGeometry.Param (Rep)
open Model (Has)
open GeneralLinearForms.MainStatements₂ (PrimeSum Equidistributed)
open GeneralLinearForms.MainStatements₂.Sato2 (HasMean)

structure Base (rec : LocalCorrespondence.Rec) {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) : Prop where
  forms : Model.Forms rec σ
  q (v) : RamanujanSelberg.q (plE σ v) = RamanujanSelberg.q v
  weil (D : Datum) (v p x g m) : D.Weil (embedding σ) v p x g m ↔ D.Weil (inc k) (plE σ v) p x g m
  unr (D : Datum) (n) (ρ : D.Z → Mat n) (v a) : D.Unr (embedding σ) ρ v a ↔ D.Unr (inc k) ρ (plE σ v) a
  frobenius (D : Datum) (v) (z : Grp D k) : IsFrobenius σ v z ↔ Joint.IsFrobenius (plE σ v) z
  frob (n) (ψ : Fam F n) (A a) : Has σ ψ A → (HasFrobeniusEigenvalues ψ a ↔ satI A ∘ plE σ =ᶠ[cofinite] a)
  cuspidal (n) (ψ : Fam F n) (A) : Has σ ψ A → (ψ.Cuspidal rec ↔ ∃ π : CF k, A = {π} ∧ π.f.Unitary)
  sum (n) (ψ : Fam F n) (A) : Has σ ψ A → (∃ (r : ℕ) (m : Fin r → ℕ) (ρ : ∀ i, AutomorphicRepresentation.Rep F (m i)), ψ.Sum rec ρ) ∧ ∀ (r : ℕ) (m : Fin r → ℕ) (ρ : ∀ i, AutomorphicRepresentation.Rep F (m i)), ψ.Sum rec ρ →
    ∃ (h : ∀ i, 0 < m i) (π : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (m i))), (∀ i, Model.Carries σ (π i) (ρ i)) ∧ A = ∑ i, {cf (π i) (h i)}
  parameter (D : Datum) (n) (ψ : Fam F n) (A) (ρ : Rep D k n) : Has σ ψ A → (IsParameter σ ψ ρ ↔ Param.IsParameter A ρ)
  family (D : Datum) (n A) (ρ : Rep D k n) : D.IsLanglands → Param.IsParameter A ρ → ∃ ψ : Fam F n, Has σ ψ A
  untwisted (D : Datum) (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : Grp D k →ₜ* H) : Untwisted σ φ ↔ Joint.Untwisted φ
  part (n) (β : Fam F n) (B a) : Has σ β B → (IsUnitaryPart rec a β ↔ Joint.IsUnitaryPart (a ∘ (plE σ).symm) B)
  partOf (D : Datum) (n ℓ : ℕ) [Fact ℓ.Prime] (ρ : Rep D k n) (ι : PadicAlgCl ℓ ≃+* ℂ) (R θ) : D.IsLanglands → Model.IsTransport σ θ → (IsPartOf rec σ ρ ι R ↔ IsGeometric (R.comp θ.toMonoidHom) ∧
    ∃ A B, MainClauses.ArithmeticGeometry.Matches ι (R.comp θ.toMonoidHom) A ∧ Joint.IsUnitaryPart (satI A) B ∧ Param.IsParameter B ρ)
  means (a : RamanujanSelberg.Pl k → ℂ) : (∀ m, HasMean (a ∘ plE σ) m ↔ HasMean a m) ∧ (∀ m, Joint.HasLogarithmicMean (a ∘ plE σ) m ↔ Joint.HasLogarithmicMean a m) ∧
    ∀ M, PrimeSum (a ∘ plE σ) M ↔ PrimeSum a M
  laws (G : Type) [Group G] [TopologicalSpace G] (g : RamanujanSelberg.Pl k → G) : (Equidistributed (g ∘ plE σ) ↔ Equidistributed g) ∧
    (FontaineMazurTheory.SatoTate.IsEquidistributed (g ∘ plE σ) ↔ FontaineMazurTheory.SatoTate.IsEquidistributed g)

def ForFields (P : LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], P ε rec F
def ForModels (P : LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → ∀ {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F], (k ≃+* F) → Prop) : Prop :=
  ForFields fun ε rec F _ _ => ∀ (k : Fld) [NumberField k] (σ : k ≃+* F), P ε rec σ
def ForGroups (P : LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → Datum → ∀ {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F], (k ≃+* F) → Prop) : Prop :=
  ForModels fun ε rec _ _ _ _ _ σ => ∀ D : Datum, D.IsLanglands → P ε rec D σ

def AllBase : Prop := ForModels fun _ rec _ _ _ _ _ σ => Base rec σ
def AllNormal : Prop := ForModels fun _ rec _ _ F _ _ σ => ∀ n (ψ : Fam F n) A, Has σ ψ A → (IsNormalised rec ψ ↔ Joint.IsNormalised A)
def AllParameters : Prop := ForGroups fun _ rec D _ _ _ _ _ σ => Parameters rec D σ

def St_normal : Prop := AllBase → AllNormal
def St_twists : Prop := AllBase → AllNormal → ForFields fun _ rec F _ _ => Twists rec F
def St_parameters : Prop := AllBase → AllParameters
def St_sums : Prop := AllBase → AllNormal → ForGroups fun ε rec D _ _ _ _ _ σ => Sums ε rec D σ
def St_groups : Prop := AllBase → ForGroups fun _ rec D _ _ _ _ _ σ => Groups rec D σ
def St_algebraic : Prop := AllBase → AllNormal → ForGroups fun _ rec D _ _ _ _ _ σ => Algebraic rec D σ ∧ Cohomology rec D σ
def St_components : Prop := AllBase → AllParameters → ForGroups fun _ rec D _ _ _ _ _ σ => Components rec D σ

theorem glue (b : AllBase) (n : St_normal) (t : St_twists) (p : St_parameters) (s : St_sums) (g : St_groups) (a : St_algebraic) (c : St_components) : ForFields SatoTate :=
  fun x ε r L F _ _ => ⟨globalCorrespondence.2.1, (Field.result.2.2 x ε r L F).1, t b (n b) x ε r L F, fun D h k _ σ =>
    ⟨p b x ε r L F k σ D h, s b (n b) x ε r L F k σ D h, g b x ε r L F k σ D h, (a b (n b) x ε r L F k σ D h).1, (a b (n b) x ε r L F k σ D h).2, c b (p b) x ε r L F k σ D h⟩⟩

end SectionsAndComplements.Close.Gb
