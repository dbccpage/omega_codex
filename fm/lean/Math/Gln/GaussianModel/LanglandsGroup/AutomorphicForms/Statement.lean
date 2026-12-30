import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.TensorProducts
import Gln.GaussianModel.Foundations.Statement.Representations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Statement

namespace LanglandsGroupTheory.Statement
open NumberField IsDedekindDomain Filter
open GaussianFoundations.SlidingFunctions (Qbar System Motive IsFrobAt)
open SteinbergRankThree.Statement (charAt IsRational)
open AutomorphicGLn.Statement (RationalCuspForms AllForms AllSatisfyClassicalTheorems)

variable {E : Type} [Field E] [NumberField E]

section
variable (α : HeightOneSpectrum (𝓞 E) → Multiset ℂ)

def IsMotive : Prop := ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (e : k ≃+* E) (ℓ : ℕ) (_ : Fact ℓ.Prime) (S : System k ℓ)
  (ι : ℚ_[ℓ] →+* ℂ) (U : Motive S ι) (w : ℤ), U.HasWeight w ∧ ∀ᶠ v in cofinite, ∀ (𝔭 : HeightOneSpectrum (𝓞 k)) σ,
    𝔭.asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingHom e.toRingHom) → IsFrobAt 𝔭 σ →
      α v = (U.ρ σ).charpoly.roots.map (· / (((v.asIdeal.absNorm : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ))

def IsCharacter : Prop := ∃ χ : IdeleClassGroup (𝓞 E) E →ₜ* Circle, α = fun v => {charAt v χ}

def IsCuspForm : Prop := ∃ f : RankTwoForms.Statement.Eigenform E, α = fun v => {f.α v, f.β v}

def IsSteinberg : Prop := IsTotallyReal E ∧ IsGalois ℚ E ∧ ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra E D), Algebra.IsCentral E D ∧
  Module.finrank E D = 9 ∧ ∃ (f : SteinbergRankThree.Statement.Eigenform E D) (w : _), IsRational w ∧ f.Steinberg w ∧ ¬f.Degenerate ∧
    α = fun v => {f.α v 0, f.α v 1, f.α v 2}

def HasTransfer (Q : RationalCuspForms) (π : Q.Form) : Prop :=
  ∃ (E D : Type) (_ : Field E) (_ : NumberField E) (_ : DivisionRing D) (_ : Algebra E D), IsTotallyReal E ∧ IsGalois ℚ E ∧ Algebra.IsCentral E D ∧
    Module.finrank ℚ E = 3 ∧ Module.finrank E D = 9 ∧ ∃ (f : SteinbergRankThree.Statement.Eigenform E D) (w : _) (χ : ℕ → ℂ), IsRational w ∧ f.Steinberg w ∧
      SteinbergRankThree.Full.Statement.IsCharacter (fun p : HeightOneSpectrum (𝓞 ℚ) => χ p.asIdeal.absNorm) ∧
      SteinbergRankThree.Full.Statement.IsBaseChange (fun p => (Q.α π p).map (χ p * ·)) f.α

def IsRankThree : Prop := ∃ (Q : RationalCuspForms) (F : AllForms), AllSatisfyClassicalTheorems Q F ∧ (∀ π, Q.rank π = 3 → SteinbergRankThree.Full.Statement.RankThreeCuspFormHypotheses Q π) ∧
  ∃ π, HasTransfer Q π ∧ ∀ v (p n : ℕ), p.Prime → v.asIdeal.absNorm = p ^ n → α v = (Q.α π p).map (· ^ n)

def IsObject : Prop := IsMotive α ∨ IsCharacter α ∨ IsCuspForm α ∨ IsSteinberg α ∨ IsRankThree α

end

inductive IsTensor : (HeightOneSpectrum (𝓞 E) → Multiset ℂ) → Prop
  | object {α} : IsObject α → IsTensor α
  | tensor {α β} : IsTensor α → IsTensor β → IsTensor fun v => tensor (α v) (β v)
  | symmetric {α} (m : ℕ) : IsTensor α → IsTensor fun v => symmetric m (α v)
  | exterior {α} (m : ℕ) : IsTensor α → IsTensor fun v => exterior m (α v)
  | sum {α β} : IsTensor α → IsTensor β → IsTensor fun v => α v + β v
  | dual {α} : IsTensor α → IsTensor fun v => (α v).map (·⁻¹)

def TensorProductRiemannHypothesis : Prop := ∀ (E : Type) [Field E] [NumberField E] (α : HeightOneSpectrum (𝓞 E) → Multiset ℂ), IsTensor α → Riemann α

end LanglandsGroupTheory.Statement
