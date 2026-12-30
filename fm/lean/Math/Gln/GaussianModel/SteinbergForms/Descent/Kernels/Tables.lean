import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Basic

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Filter Function

variable {Ω : Lin} [Sited Ω] {I Λ : Type} [DecidableEq I] [DecidableEq Λ]

def MultiAffine {E : Type} [AddCommGroup E] [Module ℝ E] (p : (Λ → ℝ) → E) : Prop :=
  ∀ u l s, p (update u l s) = p (update u l 0) + s • (p (update u l 1) - p (update u l 0))

variable (Λ) in
structure Table where
  p : (Λ → ℝ) → ℝ
  deg : (Λ → ℝ) → ℤ
  affine : MultiAffine p
  sign (u) : 0 ≤ (-1) ^ deg u * p u
  same {u l s} : 0 < p u * p (update u l s) → deg (update u l s) = deg u
  falls {u l s} : u l ≤ s → p u * p (update u l s) < 0 → deg (update u l s) = deg u - 1

def Table.h (T : Table Λ) (n : ℤ) (u : Λ → ℝ) : ℝ := if T.deg u = n then |T.p u| else 0

def Table.Only (T : Table Λ) (L : Set Λ) : Prop := ∀ ⦃u u'⦄, (∀ l ∈ L, u l = u' l) → T.p u = T.p u' ∧ T.deg u = T.deg u'

namespace Kernel

def pos (v : ℕ) (j : Λ → ℤ) (l : Λ) : ℝ := j l / v

def vertex (S : Finset Λ) (l : Λ) : ℝ := if l ∈ S then 0 else -1

structure Near [Fintype Λ] (K : Kernel Ω I Λ) (T : Table Λ) (v : ℕ) (R ε : ℝ) : Prop where
  coins : K.coins = ∅
  exact {j} : ‖pos v j‖ ≤ R → ∀ l, K.Exact j l
  near {j} : ‖pos v j‖ ≤ R → ∑ᶠ n, |K.h n j - T.h n (pos v j)| ≤ ε

end Kernel

variable (Ω) in
def Table.Natural [Fintype Λ] (T : Table Λ) : Prop :=
  ∀ (I : Type) [DecidableEq I] (A : Set Site), A.Countable → ∀ R, ∀ ε > 0, ∀ᶠ v in atTop, ∃ K : Kernel Ω I Λ, On Aᶜ K.sub ∧ K.Near T v R ε

end SteinbergForms.Descent
