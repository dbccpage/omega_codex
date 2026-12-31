import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Tactic

namespace RamanujanBound.Sign.Conic

open MvPolynomial

noncomputable section

variable {A : Type} [CommRing A] {M : ℕ} (y : Fin M → A)

abbrev Var (M : ℕ) := Fin (M + 1) ⊕ Fin (M + 1)

def rels : Ideal (MvPolynomial (Var M) A) := .span (.range fun j => X (.inl j.castSucc) * X (.inr j.succ) - C (y j))

def Reduced (d : Var M →₀ ℕ) : Prop := ∀ j : Fin M, d (.inl j.castSucc) = 0 ∨ d (.inr j.succ) = 0

def pair (j : Fin M) : Var M →₀ ℕ := .single (.inl j.castSucc) 1 + .single (.inr j.succ) 1

theorem reduced_induction {P : (Var M →₀ ℕ) → Prop} (reduced : ∀ d, Reduced d → P d) (step : ∀ d j, P d → P (d + pair j)) (d) : P d := by
  induction d using WellFoundedLT.induction with | _ d ih
  by_cases h : Reduced d
  · exact reduced d h
  simp only [Reduced, not_forall, not_or] at h
  obtain ⟨j, a, b⟩ := h
  obtain ⟨d, rfl⟩ := le_iff_exists_add'.1 (show pair j ≤ d from fun s => by simp [pair, Finsupp.single_apply]; grind)
  exact step d j (ih d (lt_add_of_pos_right _ (pos_iff_ne_zero.2 (by simp [pair]))))

theorem monomial_pair (d : Var M →₀ ℕ) (j : Fin M) (a : A) : monomial (d + pair j) a - monomial d (a * y j) ∈ rels y := by
  convert (rels y).mul_mem_left (monomial d a) (Ideal.subset_span ⟨j, rfl⟩)
  simp only [mul_sub, X, C_apply, monomial_mul_monomial, pair, mul_one, add_zero]

theorem isPrime (P : Ideal A) [hP : P.IsPrime] (h : ∀ j, y j ∉ P) :
    (rels y ⊔ P.map C).IsPrime ∧ ∀ d a, monomial d a ∈ rels y ⊔ P.map C → a ∈ P := by
  classical
  let ν (d : Var M →₀ ℕ) : (Fin M → ℤ) × ℤ × ℤ := (fun j => d (.inl j.castSucc) - d (.inr j.succ), d (.inl (.last M)), d (.inr 0))
  let c (d : Var M →₀ ℕ) : A ⧸ P := ∏ j, Ideal.Quotient.mk P (y j) ^ d (.inr j.succ)
  have hc d : c d ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (mt Ideal.Quotient.eq_zero_iff_mem.1 (h j))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MvPolynomial (Var M) A →+* AddMonoidAlgebra (A ⧸ P) ((Fin M → ℤ) × ℤ × ℤ),
      ∀ d a, Ψ (monomial d a) = .single (ν d) (Ideal.Quotient.mk P a * c d) := by
    refine ⟨(AddMonoidAlgebra.lift A _ _ ⟨⟨fun d => .single (ν d.toAdd) (c d.toAdd), by simp [ν, c]; rfl⟩, fun d e => ?_⟩).toRingHom, fun d a => ?_⟩
    · simp only [AddMonoidAlgebra.single_mul_single]; congr 1
      · ext <;> simp [ν]; ring
      · simp [c, pow_add, Finset.prod_mul_distrib]
    · exact (AddMonoidAlgebra.lift_single _ d a).trans (AddMonoidAlgebra.smul_single ..)
  have le : rels y ⊔ P.map C ≤ RingHom.ker Ψ := by
    refine sup_le (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, X, C_apply, monomial_mul_monomial, hΨ]; congr 1
      · ext <;> simp [ν, Finsupp.single_apply]
      · simp [c, Finsupp.single_apply]
    · simp only [Ideal.mem_comap, RingHom.mem_ker, C_apply, hΨ, Ideal.Quotient.eq_zero_iff_mem.2 ha]; simp
  have red (p : MvPolynomial (Var M) A) : ∃ q, p - q ∈ rels y ∧ ∀ d ∈ q.support, Reduced d := by
    induction p using induction_on' with
    | add p p' h h' =>
      obtain ⟨q, a, b⟩ := h
      obtain ⟨q', a', b'⟩ := h'
      exact ⟨q + q', by convert add_mem a a' using 1; ring, fun d m => (Finset.mem_union.1 (support_add m)).elim (b d) (b' d)⟩
    | monomial d a =>
      induction d using reduced_induction generalizing a with
      | reduced d r => exact ⟨monomial d a, by simp, fun e m => Finset.mem_singleton.1 (support_monomial_subset m) ▸ r⟩
      | step d j ih => exact (ih (a * y j)).imp fun q h => ⟨by simpa using add_mem (monomial_pair y d j a) h.1, h.2⟩
  have inj {d e} (r : Reduced d) (r' : Reduced e) (h : ν d = ν e) : d = e := by
    simp only [ν, Prod.mk.injEq, funext_iff, Nat.cast_inj] at h
    ext (i | i)
    · cases i using Fin.lastCases with
      | last => exact h.2.1
      | cast j => have := r j; have := r' j; have := h.1 j; omega
    · cases i using Fin.cases with
      | zero => exact h.2.2
      | succ j => have := r j; have := r' j; have := h.1 j; omega
  have : rels y ⊔ P.map C = RingHom.ker Ψ := le.antisymm fun p hp => by
    obtain ⟨q, m, r⟩ := red p
    rw [← sub_add_cancel p q]
    refine Submodule.add_mem_sup m (mem_map_C_iff.2 fun d => ?_)
    by_cases hd : d ∈ q.support
    swap; · simp [notMem_support_iff.1 hd]
    have z : Ψ q = 0 := by simpa using sub_mem hp (le (Ideal.mem_sup_left m))
    rw [q.as_sum, map_sum] at z
    have z := congrArg (fun f => f.coeff (ν d)) z
    simp only [hΨ, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at z
    rw [Finset.sum_eq_single_of_mem d hd fun e he n => by simp [mt (inj (r e he) (r d hd)) n]] at z
    simpa [hc, Ideal.Quotient.eq_zero_iff_mem] using z
  rw [this]
  exact ⟨RingHom.ker_isPrime Ψ, fun d a m => by simpa [hΨ, hc, Ideal.Quotient.eq_zero_iff_mem] using m⟩

theorem exists_retraction : ∃ r : MvPolynomial (Var M) A →ₐ[A] MvPolynomial (Var M) A, (∀ s ≠ .inl (.last M), r (X s) = X s) ∧
    rels y ⊔ .span {X (.inl (.last M))} = (rels y).comap r := by
  classical
  let r : MvPolynomial (Var M) A →ₐ[A] MvPolynomial (Var M) A := aeval fun s => if s = .inl (.last M) then 0 else X s
  refine ⟨r, by simp +contextual [r], le_antisymm (sup_le (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (by simp [r])) fun p hp => ?_⟩
  · exact Ideal.subset_span ⟨j, by simp [r]⟩
  · have : (Ideal.Quotient.mkₐ A (.span {X (.inl (.last M))})).comp r = Ideal.Quotient.mkₐ A _ :=
      algHom_ext fun s => by by_cases h : s = .inl (.last M) <;> simp [r, h]
    rw [← add_sub_cancel (r p) p]
    exact Submodule.add_mem_sup hp (Ideal.Quotient.eq.1 (DFunLike.congr_fun this p).symm)

end

end RamanujanBound.Sign.Conic
