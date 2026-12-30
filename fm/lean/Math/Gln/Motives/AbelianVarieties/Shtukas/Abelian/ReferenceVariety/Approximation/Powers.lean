import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.Family
open Filter MvPolynomial

variable {m e : ℕ} {K : Type} [Field K] [Algebra ℚ K] (π : Fin e → K)

def Tame (a : K) : Prop := ∀ᶠ c : ℕ in atTop, ∀ (V : ValuationSubring K) (r), (∀ q, algebraMap ℚ K q ∈ V) ∧ 1 ≤ r ∧
  (∀ j, V.valuation (π j) ≤ r) → V.valuation a ≤ r ^ c

theorem tame_aeval (f : MvPolynomial (Fin e) ℚ) : Tame π (aeval π f) := by
  induction f using MvPolynomial.induction_on with
  | C q => exact .of_forall fun c V r h => by rw [aeval_C]; exact ((V.valuation_le_one_iff _).2 (h.1 q)).trans (one_le_pow₀ h.2.1)
  | add f g a b => exact (a.and b).mono fun c k V r h => by rw [map_add (aeval π)]; exact V.valuation.map_add_le (k.1 V r h) (k.2 V r h)
  | mul_X f j a =>
    obtain ⟨c, a⟩ := a.exists
    refine (eventually_ge_atTop (c + 1)).mono fun d l V r h => le_trans ?_ (pow_le_pow_right₀ h.2.1 l)
    rw [map_mul, map_mul, aeval_X, pow_succ]
    exact mul_le_mul' (a V r h) (h.2.2 j)

variable {π}

theorem tame_of_integral {a : K} (h : (aeval (R := ℚ) π).toRingHom.IsIntegralElem a) : Tame π a := by
  obtain ⟨P, mon, root⟩ := h
  refine ((Finset.range P.natDegree).eventually_all.2 fun i _ => tame_aeval π (P.coeff i)).mono fun c k V r h => not_lt.1 fun lt => ?_
  have one := (one_le_pow₀ h.2.1).trans_lt lt
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mon.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at root
  refine (V.valuation.map_sum_lt (g := V.valuation a ^ P.natDegree) (pow_ne_zero _ (zero_lt_one.trans one).ne') fun i hi => ?_).ne
    ((congrArg V.valuation root).trans (by simp))
  refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ one.le (Finset.mem_range.1 hi))
  rw [map_mul, map_pow, pow_succ']
  exact mul_lt_mul_of_pos_right ((k i hi V r h).trans_lt lt) (pow_pos (zero_lt_one.trans one) _)

theorem exists_power {x : Fin m → K} (int : ∀ k, (aeval (R := ℚ) π).toRingHom.IsIntegralElem (x k)) :
    ∃ D : ℕ, ∀ t : Par e m → K, (∀ j, t (.inl j) = π j ^ D + ∑ k, t (.inr (j, k)) * x k) →
      ∀ k, (aeval (R := ℚ) t).toRingHom.IsIntegralElem (x k) := by
  obtain ⟨c, hc⟩ := (eventually_all.2 fun k => tame_of_integral (int k)).exists
  refine ⟨c + 1, fun t ht k => by_contra fun n => ?_⟩
  let _ := (aeval (R := ℚ) t).toRingHom.toAlgebra
  let S := integralClosure (MvPolynomial (Par e m) ℚ) K
  have : IsIntegrallyClosedIn S.toSubring K := inferInstanceAs (IsIntegrallyClosedIn S K)
  obtain ⟨V, le, n⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := S.toSubring) n
  have mem (f : MvPolynomial (Par e m) ℚ) : aeval t f ∈ V := le (S.algebraMap_mem f)
  have tV (i) : V.valuation (t i) ≤ 1 := (V.valuation_le_one_iff _).2 (by simpa using mem (X i))
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Option (Fin e) => j.elim 1 fun j => V.valuation (π j)
  have b (k) := hc k V _ ⟨fun q => by simpa only [aeval_C] using mem (C q), hj none, fun j => hj (some j)⟩
  refine n ((V.valuation_le_one_iff _).1 ((b k).trans (pow_le_one' ?_ _)))
  cases j with
  | none => rfl
  | some j =>
    refine not_lt.1 fun lt => (pow_lt_pow_right₀ lt c.lt_succ_self).not_ge ?_
    rw [Option.elim_some, ← map_pow, eq_sub_of_add_eq (ht j).symm]
    refine V.valuation.map_sub_le ((tV _).trans (one_le_pow₀ lt.le)) (V.valuation.map_sum_le fun k _ => ?_)
    rw [map_mul]
    exact mul_le_of_le_one_of_le (tV _) (b k)

end ShtukaTheory.Abelian.Reference.Approx.Family
