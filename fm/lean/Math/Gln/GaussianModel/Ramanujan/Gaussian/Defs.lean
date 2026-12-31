import Gln.GaussianModel.Ramanujan.Gaussian.Variables
import Gln.GaussianModel.Foundations.Galois.Label.Basic
import Gln.GaussianModel.Foundations.Flag.Main
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section

namespace RamanujanBound
open GaussianFoundations GaussianFoundations.Galois MeasureTheory ProbabilityTheory

namespace Gauss
variable {L : Lin}

structure HasWeight [Ranked L] {T : Type*} [MeasurableSpace T] (u : Label L T) (y : GaussianFoundations.Flag (L.Sub Unit)) (f : T → ℝ) : Prop where
  measurable : Measurable f
  step (t : ℝ) : y t = u {x | t ≤ f x}

def normal {E : Type} [Fintype E] (v : E → ℝ) : Measure (E → ℝ) := .pi fun e => gaussianReal 0 (v e).toNNReal

instance {E : Type} [Fintype E] (v : E → ℝ) : IsProbabilityMeasure (normal v) := by unfold normal; infer_instance

structure Chains {Ω ι : Type} [Fintype Ω] [Fintype ι] (P : ι → ℕ → Var Ω) (n : ℕ) : Prop where
  zero (ν) : P ν 0 = ⊥
  le (ν) : ∀ i < n, P ν i ≤ P ν (i + 1)
  indep : (⨆ ν, P ν n).H = ∑ ν, (P ν n).H

variable (L) in
structure Model [Ranked L] (Ω : Type) [Fintype Ω] where
  flag : Var Ω → GaussianFoundations.Flag (L.Sub Unit)
  chains {ι : Type} [Fintype ι] {P : ι → ℕ → Var Ω} {n : ℕ} : Chains P n → ∃ u : Label L (ι × Fin n → ℝ),
    u.law = normal (fun e => (P e.1 (e.2 + 1)).H - (P e.1 e.2).H) ∧
      ∀ k : ι → ℕ, (∀ ν, k ν ≤ n) → HasWeight u (flag (⨆ ν, P ν (k ν))) fun g => ∑ e with e.2.1 < k e.1, g e

variable (L) in
structure ProductModel [Sited L] {ι : Type} [Fintype ι] [DecidableEq ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] extends Model L (∀ i, Ω i) where
  sites : ι → Set Site
  countable (i) : (sites i).Countable
  disjoint : Pairwise fun i j => Disjoint (sites i) (sites j)
  on_flag {P : Var (∀ i, Ω i)} {I : Set ι} : DependsOn P.val I → (flag P).In (On (⋃ i ∈ I, sites i) ·)

end Gauss

class IsGaussian (L : Lin) [Sited L] : Prop where
  product {ι : Type} [Fintype ι] [DecidableEq ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] : Nonempty (Gauss.ProductModel L Ω)

class HasGaussModels (L : Lin) [Ranked L] : Prop where
  model (Ω : Type) [Fintype Ω] [Nonempty Ω] : Nonempty (Gauss.Model L Ω)

end RamanujanBound
