import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ApproximateIsomorphisms
import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

structure Layer {Z : Flow} (ψ : Z → ℝ) (δ : ℝ) (σ : Z) (φ χ : Z → ℝ) : Prop where
  left : IsProfile φ
  right : IsProfile χ
  le : χ ≤ ψ
  thin : Thin δ σ (χ - φ)

structure Box (Ω : Lin) [Tensor Ω] [Complete Ω] [Products Ω] (Z : Flow) (A : Type) where
  ψ : Z → ℝ
  profile : IsProfile ψ
  continuous : Continuous ψ
  pos : 0 < mass ψ
  sites : Set Site
  spare : Set Site
  countable : (sites ∪ spare).Countable
  disjoint : Disjoint sites spare
  K : (Z → ℝ) → Ω.Sub Unit
  on_K (φ) : On sites (K φ)
  K_sup {φ χ} : IsProfile φ → IsProfile χ → K (φ ⊔ χ) = K φ ⊓ K χ
  rk_K {φ} : IsProfile φ → φ ≤ ψ → mass ψ * rk (K φ) = mass ψ - mass φ
  slow : A → Op Ω
  lies_slow (a) : Lies (sites ∪ spare) (slow a)
  keeps {φ} : IsProfile φ → φ ≤ ψ → ∀ a, Keeps (slow a) (K φ)
  fast : Z → A → Op Ω
  lies_fast (σ a) : Lies spare (fast σ a)
  continuous_fast (a) : Continuous (fast · a)
  injective : Function.Injective fast
  values (a) : ∀ ε > 0, ∃ δ > 0, ∀ ⦃σ φ χ⦄, Layer ψ δ σ φ χ → exc (img (slow a - fast σ a) (K φ)) (K χ) ≤ ε * mass (χ - φ)

namespace Box
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} (B : Box Ω Z A)

abbrev IsSpace (W : Ω.Sub Unit) : Prop := On (B.sites ∪ B.spare)ᶜ W

structure IsSub (P : Ω.Sub Unit) : Prop where
  off : On B.spareᶜ P
  keeps (a) : Keeps (B.slow a) P

structure IsMod (P' P : Ω.Sub Unit) : Prop where
  bot : B.IsSub P'
  top : B.IsSub P
  le : P' ≤ P

def len (P' P : Ω.Sub Unit) : ℝ := mass B.ψ * (rk P - rk P')

def part (E : Set Z) : Ω.Sub Unit := B.K (Eᶜ.indicator B.ψ)

structure Splits (e : Op Ω) (P' P : Ω.Sub Unit) : Prop where
  idem : e * e = e
  off : Lies B.spareᶜ e
  le_ker : P' ≤ e.ker
  sup : e.range ⊔ P' = P

structure Graded where
  n : ℕ
  (bot top : ℕ → Ω.Sub Unit)
  isMod (i) : B.IsMod (bot i) (top i)
  chain (i) : top (i + 1) ≤ bot i
  e : ℕ → Op Ω
  orth : OrthogonalIdempotents e
  splits (i) : B.Splits (e i) (bot i) (top i)

namespace Graded
variable {B} (G : B.Graded)

def total : Op Ω := ∑ i ∈ .range G.n, G.e i

def act (a : A) : Op Ω := ∑ i ∈ .range G.n, G.e i * B.slow a * G.e i

def value (τ : Ω.Sub Unit → Ω.Sub Unit → ℝ) : ℝ := ∑ i ∈ .range G.n, τ (G.bot i) (G.top i)

def Alike (s : Finset A) (η : ℝ) (H : B.Graded) : Prop := ∃ θ, Lies B.spareᶜ θ ∧ H.total * θ * G.total = θ ∧
  (‖G.total‖ - ‖θ‖) + (‖H.total‖ - ‖θ‖) + ∑ a ∈ s, ‖θ * G.act a - H.act a * θ‖ ≤ η

end Graded

variable (τ : Ω.Sub Unit → Ω.Sub Unit → ℝ)

structure IsAdditive : Prop where
  add {P'' P' P} : B.IsMod P'' P' → B.IsMod P' P → τ P'' P = τ P'' P' + τ P' P
  iso {P N} : B.IsSub P → B.IsSub N → τ (P ⊓ N) P = τ N (P ⊔ N)

def IsContinuous : Prop := ∀ ε > 0, ∃ s, ∃ η > 0, ∀ G H : B.Graded, G.Alike s η H → |G.value τ - H.value τ| ≤ ε

def HasDensity (f : Z → ℝ) : Prop := ∀ ⦃W φ⦄, B.IsSpace W → IsProfile φ → Continuous φ → φ ≤ B.ψ → τ (W ⊓ B.K φ) W = rk W * ∫ σ, φ σ * f σ

end Box
end FormsAsCovers.Period.Pieces
