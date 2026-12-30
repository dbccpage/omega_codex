import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ}

inductive Built (P : PrimeDepths Λ) (y : ℝ → G.Sub) : ℕ → (ℝ → G.Sub) → Prop
  | letter (n : ℕ) (f : ℕ ↪ ℕ) : Built P y n fun u => (G.rename f).sub (y u)
  | rational (n : ℕ) {R : ℝ → G.Sub} : Rational P atTop R → Built P y n R
  | sup {n : ℕ} {A B : ℝ → G.Sub} : Built P y n A → Built P y n B → Built P y (n + 1) fun u => A u ⊔ B u
  | inf {n : ℕ} {A B : ℝ → G.Sub} : Built P y n A → Built P y n B → Built P y (n + 1) fun u => A u ⊓ B u

variable {P : PrimeDepths Λ} {y A : ℝ → G.Sub} {m n : ℕ}

theorem Built.mono (h : Built P y m A) (le : m ≤ n) : Built P y n A := by
  induction le with
  | refl => exact h
  | step _ ih => simpa only [sup_idem] using ih.sup ih

end FontaineMazurTheory.Monodromy
