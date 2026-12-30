import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SudakovFernique
import Mathlib.InformationTheory.Hamming
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open MeasureTheory Finset
variable {A : Type} [Fintype A] {b : ℕ}

structure IsCode (ω : A → Matrix (Fin b) (Fin b) ℤ) : Prop where
  sq (a i j) : ω a i j ^ 2 = 1
  far : Pairwise fun a a' => b ^ 2 ≤ 16 * #{p : Fin b × Fin b | ω a p.1 p.2 ≠ ω a' p.1 p.2}

def share (S : Set A) : ℝ := S.ncard / Fintype.card A

def lovasz (w : Set A → ℝ) (c : A → ℝ) : ℝ := ∫ t, w {a | t ≤ c a}

structure IsWidth (w : Set A → ℝ) : Prop where
  empty : w ∅ = 0
  compl (S) : w Sᶜ = w S
  submodular (S T) : w (S ∪ T) + w (S ∩ T) ≤ w S + w T

def charge (ω : A → Matrix (Fin b) (Fin b) ℤ) (s : Fin b ⊕ Fin b → ℝ) (a : A) : ℝ := (∑ i, ∑ j, s (.inl i) * ω a i j * s (.inr j)) / b
