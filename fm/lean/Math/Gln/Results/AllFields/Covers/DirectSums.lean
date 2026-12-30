import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Statement
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
open MainClauses.ArithmeticGeometry.Param (Iso)

variable {G : Type} {d : ℕ}

theorem iso_split {n s : ℕ} {d : Fin s → ℕ} (S : IsobaricReciprocityDirectSums.Split ℂ n d) {F : G → LocalLanglandsTheory.Mat n} {M : ∀ i, G → LocalLanglandsTheory.Mat (d i)} (h : ∀ g i, F g * S.s i = S.s i * M i g) :
    Iso F fun g => blockDiagonal' fun i => M i g := by
  refine ⟨of fun a b => S.s b.1 a b.2, of fun b a => S.p b.1 b.2 a, ?_, ?_, fun g => ?_⟩
  · rw [← S.sum]
    ext a b
    rw [mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
    rfl
  · ext ⟨i, a⟩ ⟨j, b⟩
    show (S.p i * S.s j) a b = _
    rw [← blockDiagonal'_one]
    by_cases e : i = j
    · subst e
      rw [S.one, blockDiagonal'_apply_eq]
      rfl
    · rw [S.zero i j e, blockDiagonal'_apply_ne _ _ _ e]
      rfl
  · ext a ⟨i, b⟩
    refine (congrFun (congrFun (h g i) a) b).trans (.symm ?_)
    beta_reduce
    rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i (fun l _ ne => Finset.sum_eq_zero fun y _ => by rw [blockDiagonal'_apply_ne _ _ _ ne, mul_zero]) (by simp)]
    exact Finset.sum_congr rfl fun y _ => by rw [blockDiagonal'_apply_eq]; rfl

def rebase {n s : ℕ} {d : Fin s → ℕ} (S : IsobaricReciprocityDirectSums.Split ℂ n d) (g : ∀ i, GL (Fin (d i)) ℂ) : IsobaricReciprocityDirectSums.Split ℂ n d where
  p i := (g i).val * S.p i
  s i := S.s i * (g i)⁻¹.val
  one i := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S.p i), S.one, Matrix.one_mul, Units.mul_inv]
  zero i j e := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S.p i), S.zero i j e, Matrix.zero_mul, Matrix.mul_zero]
  sum := by
    rw [← S.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (g i).val, Units.inv_mul, Matrix.one_mul]

variable [Group G] {τ : G →* GL (Fin d) ℂ}

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_of_val (h : Continuous fun z => (τ z).val) : Continuous τ :=
  Units.continuous_iff.2 ⟨h, (h.comp continuous_inv).congr fun z => congrArg Units.val (map_inv τ z)⟩

end MainClauses.ArithmeticGeometry.AllSums
