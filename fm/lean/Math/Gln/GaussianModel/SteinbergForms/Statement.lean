import Gln.GaussianModel.SteinbergForms.Statement.Algebra
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.TensorProducts

namespace SteinbergForms.Statement
open NumberField IsDedekindDomain Filter
open SteinbergRankThree.Statement (charAt)
open LanglandsGroupTheory.Statement (tensor symmetric exterior)
open scoped AdeleRing

variable {F : Type} [Field F] [NumberField F]

namespace Eigenform
variable {n : ℕ} {D : Type} [DivisionRing D] [Algebra F D] (f : Eigenform n F D)

def FromCuspForm : Prop := ∃ φ : GL (Fin n) 𝔸[F] → ℂ, RamanujanBound.Statement.IsCuspForm φ ∧ ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (f.α v)

def Riemann : Prop := ∀ χ, ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 F)) in atTop, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * f.α v i * (v.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (L s)) ∧
  ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1 / 2

end Eigenform

inductive IsTensor : (HeightOneSpectrum (𝓞 F) → Multiset ℂ) → Prop
  | form {n} {D : Type} [DivisionRing D] [Algebra F D] {f : Eigenform n F D} : Admissible n F D → f.IsSteinberg → f.Ramanujan → IsTensor f.satake
  | character (χ) : IsTensor fun v => {charAt v χ}
  | tensor {α β} : IsTensor α → IsTensor β → IsTensor fun v => tensor (α v) (β v)
  | symmetric {α} (m : ℕ) : IsTensor α → IsTensor fun v => symmetric m (α v)
  | exterior {α} (m : ℕ) : IsTensor α → IsTensor fun v => exterior m (α v)
  | sum {α β} : IsTensor α → IsTensor β → IsTensor fun v => α v + β v
  | dual {α} : IsTensor α → IsTensor fun v => (α v).map (·⁻¹)

def LogRiemann (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) : Prop := ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 F)) in atTop,
  ∃ (L G : ℂ → ℂ) (poles : Finset ℝ),
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ((α v).map fun z => (1 - z * (v.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹).prod) (L s) ∧
      L s ≠ 0 ∧ HasDerivAt L (L s * G s) s) ∧
    MeromorphicOn G {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → (∀ τ ∈ poles, s ≠ 1 + τ * Complex.I) → AnalyticAt ℂ G s

structure Claims : Prop where
  riemann {n} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {f : Eigenform n F D} :
    Admissible n F D → f.IsSteinberg → f.Ramanujan → f.Riemann
  tensors {F : Type} [Field F] [NumberField F] {α : HeightOneSpectrum (𝓞 F) → Multiset ℂ} : IsTensor α → LogRiemann α
  ramanujan {n} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {f : Eigenform n F D} : f.FromCuspForm → f.Ramanujan

end SteinbergForms.Statement
