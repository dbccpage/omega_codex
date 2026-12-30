import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Defs
import Gln.GaussianModel.AllRanks.Statement

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open NumberField Complex ComplexConjugate Filter
open GaussianFoundations.Ideles (Place)
open Infinity.Capelli (envelope Takes)

structure Cusp (E : Type) [Field E] [NumberField E] where
  n : ℕ
  pos : 0 < n
  form : FormsOfAllRanks.Statement.Eigenform n E

structure Invariants where
  cond {E : Type} [Field E] [NumberField E] : Cusp E → ℕ
  arch {E : Type} [Field E] [NumberField E] (f : Cusp E) : (E →+* ℂ) → Fin f.n → ℤ × ℂ

variable {E : Type} [Field E] [NumberField E]

def Cusp.trace (f : Cusp E) (v : Place E) : ℂ := ∑ i, f.form.α v i

namespace Invariants

variable (A : Invariants) (f g : Cusp E)

def params (e : E →+* ℂ) : Multiset (ℤ × ℂ) := Finset.univ.val.map (A.arch f e)

def shift (x : InfinitePlace E × Fin f.n × Fin g.n) : ℂ :=
  let a := A.arch f x.1.embedding x.2.1; let b := A.arch g x.1.embedding x.2.2
  (a.2 + conj b.2 + |a.1 - b.1|) / 2

open Classical in
structure IsRankin (β : Place E → Fin f.n × Fin g.n → ℂ) (q : ℕ) (t : ℝ) (Λ : ℂ → ℂ) : Prop where
  unramified : ∀ᶠ v in cofinite, ∀ x, β v x = f.form.α v x.1 * conj (g.form.α v x.2)
  bound (v x) : ‖β v x‖ ≤ v.asIdeal.absNorm
  positive : f = g → ∀ v, ∀ k > 0, ∃ c ≥ (0 : ℝ), ∑ x, β v x ^ k = c
  conductor : 0 < q ∧ q ≤ A.cond f ^ g.n * A.cond g ^ f.n
  eq (s : ℂ) : 1 < s.re → Λ s = (s - t * I) * (s - t * I - 1) * ((q * (discr E).natAbs ^ (f.n * g.n) : ℕ) : ℂ) ^ (s / 2) *
    (∏ x, Gammaℂ (s + A.shift f g x)) * ∏' v : Place E, ∏ x, (1 - β v x / (v.asIdeal.absNorm : ℂ) ^ s)⁻¹
  entire : Differentiable ℂ Λ
  order : ∃ C, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ 2)
  equation (s : ℂ) : ‖Λ (1 - conj s)‖ = ‖Λ s‖
  nonzero : f = g → t = 0 ∧ ∀ s : ℂ, 1 ≤ s.re → Λ s ≠ 0

structure ExponentBoundHypotheses : Prop where
  unitary {E : Type} [Field E] [NumberField E] (f : Cusp E) (e i) : ∃ j, (A.arch f e j).2 = -conj (A.arch f e i).2
  generic {E : Type} [Field E] [NumberField E] (f : Cusp E) (e i) : |(A.arch f e i).2.re| < 1
  coefficient {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (f : Cusp E) (ι) : Module.finrank ℚ E = 2 →
    (∀ w g a b, ((ι : GL (Fin f.n) ℂ ≃ₜ* GL (Fin f.n) (mixedEmbedding.mixedSpace E)) g a b).2 w = g a b) → (∃ N ≠ 0, Infinity.True.ResonantSeries.IsCuspFormOfLevel N f.form.φ) →
    (∀ D ∈ envelope f.n, ∃ ψ, Takes ι D f.form.φ ψ ∧ Grand.Cusp.Decays ψ) → ∀ σ, (∀ e i, |(A.arch f e i).2.re| < 2 * σ) → IsBelow ι σ f.form.φ
  baseChange (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] : Module.finrank K L = 2 → ∀ f : Cusp K, ∃ l : Multiset (Cusp L),
    (∀ᶠ w : Place L in cofinite, w.asIdeal.absNorm.Prime → (l.map (·.trace w)).sum = f.trace (w.under (𝓞 K))) ∧
    (∀ e, l.bind (A.params · e) = A.params f (e.comp (algebraMap K L))) ∧ ∀ g ∈ l, A.cond g ≤ A.cond f ^ 2
  induction (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] : Module.finrank K L = 2 → ∀ g : Cusp L, ∃ l : Multiset (Cusp K),
    (∀ᶠ v : Place K in cofinite, (l.map (·.trace v)).sum = ∑ᶠ (w : Place L) (_ : w.under (𝓞 K) = v ∧ w.asIdeal.absNorm = v.asIdeal.absNorm), g.trace w) ∧
    ∀ e, A.params g e ≤ l.bind (A.params · (e.comp (algebraMap K L)))
  rankinSelberg {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (f g : Cusp E) : ∃ β q t Λ, A.IsRankin f g β q t Λ

end Invariants

def KnownAtInfinity : Prop := ∃ A : Invariants, A.ExponentBoundHypotheses

end FormsAsCovers.Summit.Tempered
