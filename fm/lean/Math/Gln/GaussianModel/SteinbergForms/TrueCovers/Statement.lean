import Gln.GaussianModel.SteinbergForms.TrueCovers.Statement.Exponents

noncomputable section
namespace SteinbergForms.Statement
open NumberField IsDedekindDomain Filter
open SteinbergRankThree.Statement (charAt)
open LanglandsGroupTheory.Statement (tensor symmetric exterior)
open FiniteCoverTheory.Statement (IsWeil IsCompatible)
variable {F : Type} [Field F] [NumberField F]

def OnAlgebra (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) : Prop := ∃ (n : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra F D) (f : Eigenform n F D),
  Admissible n F D ∧ f.IsSteinberg ∧ f.Ramanujan ∧ α = f.satake

def CuspForm.IsSteinberg {n : ℕ} (f : CuspForm n) : Prop := 3 ≤ n ∧ ∃ ℓ, f.Steinberg ℓ

def OnMatrices (α : HeightOneSpectrum (𝓞 ℚ) → Multiset ℂ) : Prop := ∃ (n : ℕ) (f : CuspForm n), f.IsSteinberg ∧ α = f.satake

inductive IsProduct (Form : (HeightOneSpectrum (𝓞 F) → Multiset ℂ) → Prop) : (HeightOneSpectrum (𝓞 F) → Multiset ℂ) → Prop
  | form {α} : Form α → IsProduct Form α
  | object {α} : LanglandsGroupTheory.Statement.IsMotive α ∨ LanglandsGroupTheory.Statement.IsCharacter α ∨ LanglandsGroupTheory.Statement.IsCuspForm α → IsProduct Form α
  | tensor {α β} : IsProduct Form α → IsProduct Form β → IsProduct Form fun v => tensor (α v) (β v)
  | symmetric {α} (m : ℕ) : IsProduct Form α → IsProduct Form fun v => symmetric m (α v)
  | exterior {α} (m : ℕ) : IsProduct Form α → IsProduct Form fun v => exterior m (α v)
  | sum {α β} : IsProduct Form α → IsProduct Form β → IsProduct Form fun v => α v + β v
  | dual {α} : IsProduct Form α → IsProduct Form fun v => (α v).map (·⁻¹)

def EntireRiemann {n : ℕ} (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) : Prop := ∀ χ, ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 F)) in atTop,
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * α v i * (v.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (L s)) ∧
    ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

structure UnconditionalRiemannHypotheses : Prop where
  riemann {n} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {f : Eigenform n F D} :
    Admissible n F D → f.IsSteinberg → f.Ramanujan → EntireRiemann f.α
  tensors {F : Type} [Field F] [NumberField F] {α : HeightOneSpectrum (𝓞 F) → Multiset ℂ} : IsProduct OnAlgebra α → LanglandsGroupTheory.Statement.Riemann α
  galois {n a} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {f : Eigenform n F D} :
    Admissible n F D → f.IsSteinberg → f.Ramanujan → f.IsAlgebraic a → IsWeil f.satake a ∧ IsCompatible f.satake n a

structure TrueOverRationals : Prop where
  riemann {n} {f : CuspForm n} : f.IsSteinberg → EntireRiemann f.α
  tensors {α} : IsProduct OnMatrices α → LanglandsGroupTheory.Statement.Riemann α
  galois {n a} {f : CuspForm n} : f.IsSteinberg → f.IsAlgebraic a → IsWeil f.satake a ∧ IsCompatible f.satake n a

def RationalGivenBaseChangeJacquetLanglands : Prop := Transfer → TrueOverRationals

end SteinbergForms.Statement
