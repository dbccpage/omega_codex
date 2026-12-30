import Mathlib.GroupTheory.FiniteAbelian.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)

theorem exists_nsmul_mem_range {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ B] (T : A →ₗ[ℤ] B) :
    ∃ n : ℕ, 0 < n ∧ ∀ (m : ℕ) (w : B) (G : A), 0 < m → T G = m • w → ∃ a, T a = n • w := by
  let Q := B ⧸ LinearMap.range T
  have : Finite (Submodule.torsion ℤ Q) := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  refine ⟨Nat.card (Submodule.torsion ℤ Q), Nat.card_pos, fun m w G hm h => ?_⟩
  have h₁ : (LinearMap.range T).mkQ w ∈ Submodule.torsion ℤ Q := by
    refine ⟨⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hm.ne')⟩, ?_⟩
    change (m : ℤ) • (LinearMap.range T).mkQ w = 0
    rw [← map_smul, natCast_zsmul, ← h]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨G, rfl⟩
  have h₂ : Nat.card (Submodule.torsion ℤ Q) • (LinearMap.range T).mkQ w = 0 :=
    congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, h₁⟩ : Submodule.torsion ℤ Q)))
  rw [← map_nsmul] at h₂
  exact (Submodule.Quotient.mk_eq_zero _).1 h₂

theorem aKernel : AKernel := by
  intro g r N c c' hN
  let T : Mx g ℤ →ₗ[ℤ] Fin r → Mx g ℤ := LinearMap.pi fun i => LinearMap.mulRight ℤ (c i) - LinearMap.mulLeft ℤ (c' i)
  obtain ⟨n, hn, h⟩ := exists_nsmul_mem_range T
  refine ⟨N * n, Nat.mul_pos hN hn, dvd_mul_right _ _, fun G hG => ?_⟩
  choose w hw using hG
  have e : T G = (N * n) • w := funext hw
  obtain ⟨a, ha⟩ := h _ w G (Nat.mul_pos hN hn) e
  have z : T (G + N • -a) = 0 := by rw [map_add, map_nsmul, map_neg, ha, e, mul_smul, smul_neg, add_neg_cancel]
  exact ⟨_, -a, rfl, fun i => sub_eq_zero.1 (congrFun z i)⟩

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
