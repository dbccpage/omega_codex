import Gln.Motives.AbelianVarieties.Model.PrimeDivisors
import Gln.GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Lin On rk)
open Filter Topology

abbrev Big := ∀ D : ℕ, Matrix (Fin (D ^ 2)) (Fin (D ^ 2)) Qbar

structure Big.SizeLe (a : Big) (f : AlgebraicPrime → ℝ) : Prop where
  simple : AlgebraicPrime.Simple f
  field : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ ∀ᶠ D in atTop, ∀ i j, a D i j ∈ K
  integral : ∃ S : Finset ℕ, ∀ᶠ D in atTop, ∀ v : AlgebraicPrime, v.p ∉ S → ∀ i j, v.abs (a D i j) ≤ 1
  le (v : AlgebraicPrime) : ∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ i j, v.abs (a D i j) ≤ Real.exp ((D : ℝ) ^ 2 * (f v + ε))

def Big.Admissible (a : Big) : Prop := ∃ f, a.SizeLe f

structure Mx {L : Lin} [GaussianFoundations.World L] (Z : Zones L) where
  ultra : Ultrafilter ℕ
  le_atTop : ↑ultra ≤ (atTop : Filter ℕ)
  sites : Set GaussianFoundations.Site
  countable : sites.Countable
  op : Big → L.Map Unit Unit
  op_one : op 1 = 1
  op_add {a b : Big} : a.Admissible → b.Admissible → op (a + b) = op a + op b
  op_mul {a b : Big} : a.Admissible → b.Admissible → op (a * b) = op a * op b
  op_congr {a b : Big} : a.Admissible → (∀ᶠ D in atTop, a D = b D) → op a = op b
  on_op {a : Big} : a.Admissible → On sites (op a).graph
  mor {a : Big} {f} : a.SizeLe f → (op a).Mor (fun _ => 0) fun _ => Z.div f
  rk_diagonal (s : ∀ D : ℕ, Finset (Fin (D ^ 2))) : Tendsto (fun D : ℕ => ((s D).card : ℝ) / (D : ℝ) ^ 2) ultra
    (𝓝 (rk (op fun D => .diagonal fun i => if i ∈ s D then 1 else 0).range))

end ShtukaTheory.ModelOverPrimes
