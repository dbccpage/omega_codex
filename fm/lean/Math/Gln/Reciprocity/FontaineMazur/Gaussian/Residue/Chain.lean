import Mathlib
import Gln.ForMathlib.Probability.SmallCarry

open Function LatticeBox HeightUpperBound

namespace FontaineMazurTheory.Gaussian

variable {c q : ℕ}

def previous (v : Fin c → ℤ) (j : Fin c) : ℤ := (Fin.cons 0 v : Fin (c + 1) → ℤ) j.castSucc

theorem previous_cases (j : Fin c) : (∀ v, previous v j = 0) ∨ ∃ i < j, ∀ v, previous v j = v i := by
  obtain e | ⟨i, e⟩ := j.castSucc.eq_zero_or_eq_succ
  · exact .inl fun v => by rw [previous, e, Fin.cons_zero]
  · refine .inr ⟨i, ?_, fun v => by rw [previous, e, Fin.cons_succ]⟩
    exact Fin.castSucc_lt_castSucc_iff.1 (e ▸ Fin.castSucc_lt_succ)

theorem eq_of_previous {v w : Fin c → ℤ} (h : ∀ j, previous v j = previous w j → v j = w j) : v = w := by
  funext j
  induction j using WellFoundedLT.induction with | _ j ih
  obtain e | ⟨i, lt, e⟩ := previous_cases j <;> refine h j ?_ <;> rw [e, e]
  exact ih i lt

theorem pow_dvd_sum_previous (q : ℤ) (v : Fin c → ℤ) : q ^ c ∣ ∑ j : Fin c, q ^ j.1 * (q * v j - previous v j) := by
  have := (Fin.sum_univ_succ fun j : Fin (c + 1) => q ^ j.1 * (Fin.cons 0 v : Fin (c + 1) → ℤ) j).symm.trans
    (Fin.sum_univ_castSucc _)
  simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ, Fin.val_succ, pow_succ, mul_assoc] at this
  simp [mul_sub, this, previous]

theorem leastResidue_mem {κ : Type} [NeZero q] (x : κ → ZMod q) (k : κ) :
    0 ≤ leastResidue x k ∧ leastResidue x k < q := by
  rw [leastResidue, ZMod.cast_eq_val]
  exact ⟨Int.natCast_nonneg _, mod_cast (x k).val_lt⟩

theorem exists_chains {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι × Fin c) (A : ℕ) {M : ℕ} [NeZero q]
    [NeZero A] (hM : M = q ^ c) : ∃ (T : (κ → ℤ) →+ κ → ℤ) (R : (κ → ℤ) →+ ι → ℤ) (ψ : (ι → ZMod M) → κ → ℤ),
    Injective T ∧ (∀ v z, cubeMod M (R (T v + ψ z)) = z) ∧
    (∀ (x : κ → ZMod A) z k, |(T (leastResidue x) + ψ z) k| ≤ q * A) ∧
    Bijective fun x : (κ → ZMod A) × (ι → ZMod M) => cubeMod (q * A) (T (leastResidue x.1) + ψ x.2) := by
  classical
  subst hM
  have hq : (0 : ℤ) < q := mod_cast NeZero.pos q
  have hA : (0 : ℤ) < A := mod_cast NeZero.pos A
  have expand (z : ZMod (q ^ c)) : ∃ B : Fin c → ℤ, (∀ j, 0 ≤ B j ∧ B j < q) ∧
      ((∑ j : Fin c, q ^ j.1 * B j : ℤ) : ZMod (q ^ c)) = z := by
    obtain ⟨B, eq⟩ := finFunctionFinEquiv.surjective ⟨z.val, z.val_lt⟩
    refine ⟨fun j => (B j).1, fun j => by simp, ?_⟩
    simpa [mul_comm] using congrArg (fun n : Fin (q ^ c) => (n.1 : ZMod (q ^ c))) eq
  choose B mem sum using expand
  obtain ⟨T, hT⟩ : ∃ T : (κ → ℤ) →+ κ → ℤ, ∀ v i j,
      T v (e.symm (i, j)) = q * v (e.symm (i, j)) - previous (fun j => v (e.symm (i, j))) j := by
    refine ⟨.mk' (fun v k => q * v k - previous (fun j => v (e.symm ((e k).1, j))) (e k).2)
      fun v w => funext fun k => ?_, by simp⟩
    obtain h | ⟨_, -, h⟩ := previous_cases (e k).2 <;> simp only [h, Pi.add_apply] <;> ring
  have ext {v w : κ → ℤ} (h : ∀ i, (fun j => v (e.symm (i, j))) = fun j => w (e.symm (i, j))) : v = w :=
    funext (e.symm.surjective.forall.2 fun x => congrFun (h x.1) x.2)
  refine ⟨T, .mk' (fun v i => ∑ j : Fin c, q ^ j.1 * v (e.symm (i, j))) fun v w => funext fun i => by
    simp [mul_add, Finset.sum_add_distrib], fun z k => B (z (e k).1) (e k).2,
    fun v w h => ext fun i => eq_of_previous fun j same => ?_, fun v z => funext fun i => ?_,
    fun x z => e.symm.surjective.forall.2 fun (i, j) => ?_,
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun (x, z) (x', z') h => ?_, ?_⟩⟩
  · simpa [hT, same, NeZero.ne] using congrFun h (e.symm (i, j))
  · change ((∑ j : Fin c, _ : ℤ) : ZMod (q ^ c)) = _
    simp only [Pi.add_apply, hT, e.apply_symm_apply, mul_add, Finset.sum_add_distrib]
    rw [Int.cast_add, sum, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2, zero_add]
    exact_mod_cast pow_dvd_sum_previous q _
  · simp only [Pi.add_apply, hT, e.apply_symm_apply]
    obtain ⟨h₁, h₂⟩ := leastResidue_mem x (e.symm (i, j))
    obtain ⟨h₃, h₄⟩ := mem (z i) j
    obtain h | ⟨j', -, h⟩ := previous_cases j <;> rw [h, abs_le]
    · constructor <;> nlinarith
    · obtain ⟨h₅, h₆⟩ := leastResidue_mem x (e.symm (i, j'))
      constructor <;> nlinarith
  · have key (i j) (same : previous (fun j => leastResidue x (e.symm (i, j))) j =
        previous (fun j => leastResidue x' (e.symm (i, j))) j) :
        q * leastResidue x' (e.symm (i, j)) + B (z' i) j - (q * leastResidue x (e.symm (i, j)) + B (z i) j) = 0 := by
      have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub ((T (leastResidue x) + fun k => B (z (e k).1) (e k).2) _)
        ((T (leastResidue x') + fun k => B (z' (e k).1) (e k).2) _) (q * A)).1 (congrFun h (e.symm (i, j)))
      simp only [Pi.add_apply, hT, e.apply_symm_apply, same, Nat.cast_mul] at dvd
      obtain ⟨h₁, h₂⟩ := leastResidue_mem x (e.symm (i, j))
      obtain ⟨h₃, h₄⟩ := leastResidue_mem x' (e.symm (i, j))
      refine Int.eq_zero_of_abs_lt_dvd (m := q * A) (by convert dvd using 1; ring) (abs_lt.2 ⟨?_, ?_⟩) <;>
        nlinarith [mem (z i) j, mem (z' i) j]
    obtain rfl : x = x' := leastResidue_injective <| ext fun i => eq_of_previous fun j same => by
      apply le_antisymm <;> by_contra! lt <;> nlinarith [key i j same, mem (z i) j, mem (z' i) j]
    refine congrArg _ (funext fun i => ?_)
    rw [← sum (z i), show B (z i) = B (z' i) from funext fun j => by linarith [key i j rfl], sum]
  · simp [Fintype.card_congr e]
    ring

end FontaineMazurTheory.Gaussian
