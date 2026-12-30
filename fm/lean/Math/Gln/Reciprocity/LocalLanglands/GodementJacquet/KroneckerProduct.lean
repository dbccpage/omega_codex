import Mathlib

open Matrix
open scoped Kronecker

noncomputable section
namespace LocalLanglandsTheory.Product
variable {a b : ℕ}

def kron (a b : ℕ) : unitaryGroup (Fin a) ℂ × unitaryGroup (Fin b) ℂ →* unitaryGroup (Fin (a * b)) ℂ where
  toFun U := ⟨(U.1.val ⊗ₖ U.2.val).submatrix finProdFinEquiv.symm finProdFinEquiv.symm, by
    have h := (kronecker_mem_unitary U.1.2 U.2.2).1
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose, h, submatrix_one_equiv]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' U V := Subtype.ext (by simp [mul_kronecker_mul])

theorem trace_kron (U : unitaryGroup (Fin a) ℂ × unitaryGroup (Fin b) ℂ) : (kron a b U).val.trace = U.1.val.trace * U.2.val.trace :=
  (finProdFinEquiv.symm.sum_comp fun i => (U.1.val ⊗ₖ U.2.val) i i).trans (trace_kronecker _ _)

theorem continuous_kron : Continuous (kron a b) :=
  Continuous.subtype_mk (continuous_matrix fun _ _ =>
    ((continuous_subtype_val.comp continuous_fst).matrix_elem _ _).mul ((continuous_subtype_val.comp continuous_snd).matrix_elem _ _)) _

theorem subsingleton_quotient {G : Type} [Group G] (H : Subgroup G) : Subsingleton (H ⧸ H.subgroupOf H) :=
  ⟨fun x y => Quotient.inductionOn₂' x y fun x y => QuotientGroup.eq.2 (x⁻¹ * y).2⟩

end LocalLanglandsTheory.Product
