import Mathlib

namespace GaussianFoundations.Lines.Frobenius
open Polynomial
variable {K : Type*} [Field K] [Infinite K] {n : ℕ}

theorem cast_eq_zero_of_additive (hn : 1 < n) (h : ∀ a : K, (1 + a) ^ n = 1 + a ^ n) : (n : K) = 0 := by
  have : ((1 + X) ^ n : K[X]) = 1 + X ^ n := Polynomial.funext fun a => by simpa using h a
  simpa [coeff_one_add_X_pow, coeff_one, hn.ne] using congrArg (coeff · 1) this

theorem eq_pow_of_additive (hn : 1 < n) (h : ∀ a : K, (1 + a) ^ n = 1 + a ^ n) : ∃ p m : ℕ, p.Prime ∧ CharP K p ∧ n = p ^ m := by
  obtain ⟨p, hc⟩ := CharP.exists K
  have hp : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right fun e => by
    have := (CharP.cast_eq_zero_iff K p n).1 (cast_eq_zero_of_additive hn h)
    simp [e] at this; omega⟩
  suffices ∃ m, n = p ^ m from let ⟨m, e⟩ := this; ⟨p, m, hp.1, hc, e⟩
  replace hn := hn.le
  induction n using Nat.strong_induction_on with | _ n ih =>
  obtain rfl | hn := hn.eq_or_lt
  · exact ⟨0, rfl⟩
  obtain ⟨r, rfl⟩ := (CharP.cast_eq_zero_iff K p n).1 (cast_eq_zero_of_additive hn h)
  have hr : 0 < r := Nat.pos_of_mul_pos_left (zero_lt_one.trans hn)
  obtain ⟨m, rfl⟩ := ih r (lt_mul_left hr hp.1.one_lt) (fun a => frobenius_inj K p <| by
    rw [map_add, map_one, frobenius_def, frobenius_def, ← pow_mul', ← pow_mul', h]) hr
  exact ⟨m + 1, (pow_succ' ..).symm⟩

theorem infinite_range_eval {f : K[X]} (hf : 0 < f.natDegree) : (Set.range f.eval).Infinite := fun h =>
  Set.infinite_univ (α := K) <| (h.preimage' (f := f.eval) fun b _ => by
    simpa [sub_eq_zero, Set.preimage] using finite_setOfPred_isRoot (p := f - C b) fun e => by simp [sub_eq_zero.1 e] at hf).subset (by simp)

end GaussianFoundations.Lines.Frobenius
