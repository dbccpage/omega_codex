import Gln.Motives.AbelianVarieties.HilbertIrreducibility.Branches
import Gln.Motives.AbelianVarieties.HilbertIrreducibility.LiouvilleInequality

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.OneParameter
open Polynomial Filter Finset

theorem large_exists {P : AlgebraicPrime → Prop} (h : ∀ᶠ v in large, P v) : ∃ v, P v := by
  obtain ⟨b, h⟩ := large_iff.1 h
  obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes b
  exact ⟨AlgebraicPrime.base p, h _ (by rwa [AlgebraicPrime.base_p (.inr hp)])⟩

theorem exists_natDegree_eval_le (H : Qbar[X][X]) (k : ℕ) : ∃ M, ∀ Q : Qbar[X], Q.natDegree ≤ k → (H.eval Q).natDegree ≤ M := by
  refine ⟨(range (H.natDegree + 1)).sup fun i => (H.coeff i).natDegree + i * k, fun Q l => ?_⟩
  rw [eval_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun i m => le_trans ?_ (le_sup (f := fun i => (H.coeff i).natDegree + i * k) m)
  exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_pow_le_of_le i l) _)

def weight (J : Finset ℕ) (j u : ℕ) : Qbar := ∏ i ∈ J.erase j, ((j : Qbar) - i)⁻¹ * (u - i)

theorem eval_interpolate (J : Finset ℕ) (t : Qbar) {p : Qbar} (p0 : p ≠ 0) (y : ℕ → Qbar) (u : ℕ) :
    (Lagrange.interpolate J (fun i => t + p * i) y).eval (t + p * u) = ∑ j ∈ J, y j * weight J j u := by
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis, eval_prod, Lagrange.basisDivisor,
    eval_sub, eval_X, weight, add_sub_add_left_eq_sub, ← mul_sub p, mul_inv]
  refine sum_congr rfl fun j _ => congrArg _ (prod_congr rfl fun i _ => ?_)
  rw [mul_mul_mul_comm, inv_mul_cancel₀ p0, one_mul]

theorem exists_root {H : Qbar[X][X]} (mo : H.Monic) {t : ℤ} (br : ∀ m, ∃ B, Branches H t (m + 1) B)
    (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] {a : ℤ → Qbar} (mem : ∀ s, a s ∈ K)
    (z : ∀ s : ℤ, H.evalEval (s : Qbar) (a s) = 0) : ∃ Q, H.eval Q = 0 := by
  classical
  obtain ⟨e, tame⟩ := tame_root mo z
  obtain ⟨B, br⟩ := br (e * Module.finrank ℚ K)
  obtain ⟨k, hk⟩ : ∃ k, ∀ P ∈ B, P.natDegree < k := ⟨B.sup natDegree + 1, fun P m => Nat.lt_succ_of_le (le_sup m)⟩
  obtain ⟨M, hM⟩ := exists_natDegree_eval_le H k
  have tame' (u : ℕ) : Tame (fun p : ℕ => (1 + (p : ℝ)) ^ e) fun p => a (t + p * u) := by
    refine (tame.comp fun p : ℕ => t + p * u).mono (c := (1 + |(t : ℝ)| + u) ^ e) (by positivity) fun p => ?_
    rw [← mul_pow]
    gcongr
    push_cast
    have := abs_add_le (t : ℝ) (p * u)
    rw [abs_of_nonneg (a := (p * u : ℝ)) (by positivity)] at this
    have : (0 : ℝ) ≤ (1 + |(t : ℝ)|) * p + u := by positivity
    linarith
  have wK (J j u) : weight J j u ∈ K := prod_mem fun i _ =>
    mul_mem (inv_mem (sub_mem (natCast_mem K _) (natCast_mem K _))) (sub_mem (natCast_mem K _) (natCast_mem K _))
  let T := range (#B * (M + k) + 1)
  have L := T.powerset.eventually_all.2 fun J _ => T.eventually_all.2 fun u _ =>
    (liouville K (fun p => sub_mem (mem _) (sum_mem fun j _ => mul_mem (mem _) (wK J j u)))
      ((tame' u).sub (Tame.sum (s := J) fun j _ => (tame' j).mul_const (weight J j u)))).and
      (J.eventually_all.2 fun j _ => large_abs_le (weight J j u))
  obtain ⟨v, p, int, br, L⟩ := large_exists (large_prime.and (tame.large_le.and (br.and L)))
  have p0 : (v.p : Qbar) ≠ 0 := mod_cast p.ne_zero
  have (u : ℕ) : ∃ P ∈ B, v.abs (a (t + v.p * u) - P.eval ((t : Qbar) + v.p * u)) ≤ v.abs v.p ^ (e * Module.finrank ℚ K + 1) := by
    have le : v.abs (((t + v.p * u : ℤ) : Qbar) - t) ≤ v.abs v.p := by
      simpa using mul_le_of_le_one_right (v.abs.nonneg v.p) (AlgebraicPrime.abs_natCast_le p u)
    obtain ⟨P, m, n⟩ := br _ _ (AlgebraicPrime.abs_intCast_le p _) (int _)
      (le.trans_lt (by simpa using (AlgebraicPrime.abs_intCast_lt_iff p v.p).2 dvd_rfl)) (z (t + v.p * u))
    exact ⟨P, m, by simpa using n.trans (pow_le_pow_left₀ (v.abs.nonneg _) le _)⟩
  choose P PB near using this
  obtain ⟨P₀, m, many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := T) (n := M + k) (fun u _ => PB u) (by simp [T])
  obtain ⟨J, sub, card⟩ := exists_subset_card_eq (s := {u ∈ T | P u = P₀}) (n := k) (by omega)
  have inj : Function.Injective fun i : ℕ => (t : Qbar) + v.p * i := fun i j h => by simpa [p.ne_zero] using h
  let Q := Lagrange.interpolate J (fun i => (t : Qbar) + v.p * i) fun j => a (t + v.p * j)
  have dQ : Q.natDegree ≤ k := natDegree_le_iff_degree_le.2 (card ▸ (Lagrange.degree_interpolate_lt _ inj.injOn).le)
  refine ⟨Q, eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (({u ∈ T | P u = P₀} : Finset ℕ).map ⟨_, inj⟩) (fun x hx => ?_)
    (by have := hM Q dQ; rw [card_map]; omega)⟩
  obtain ⟨u, h, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨L, W⟩ := L J (mem_powerset.2 (sub.trans (filter_subset _ _))) u (mem_filter.1 h).1
  have e₀ : P₀.eval ((t : Qbar) + v.p * u) = ∑ j ∈ J, P₀.eval ((t : Qbar) + v.p * j) * weight J j u := by
    rw [← eval_interpolate J t p0, ← Lagrange.eq_interpolate inj.injOn
      (degree_le_natDegree.trans_lt (by rw [card]; exact mod_cast hk P₀ m))]
  have e₁ := L (AlgebraicPrime.abs_sub_le_trans p ((mem_filter.1 h).2 ▸ near u) (by
    rw [e₀, ← sum_sub_distrib]
    refine sum_induction _ (v.abs · ≤ _) (fun _ _ x y => (AlgebraicPrime.isNonarchimedean p _ _).trans (max_le x y)) (by simp) fun j n => ?_
    rw [← sub_mul, map_mul, v.abs.map_sub]
    exact (mul_le_of_le_one_right (v.abs.nonneg _) (W j n)).trans ((mem_filter.1 (sub n)).2 ▸ near j)))
  rw [← eval_interpolate J t p0, sub_eq_zero] at e₁
  have := z (t + v.p * u)
  rw [e₁, ← eval₂_evalRingHom, ← eval_map] at this
  push_cast at this
  exact (eval_map_apply (evalRingHom _) Q).symm.trans this

theorem exists_no_root {G : Finset Qbar[X][X]} (h : ∀ g ∈ G, g.Monic ∧ Irreducible g ∧ 2 ≤ g.natDegree)
    (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] : ∃ s : ℤ, ∀ a ∈ K, ∀ g ∈ G, g.evalEval (s : Qbar) a ≠ 0 := by
  by_contra! n
  choose a mem z using n
  obtain ⟨t, br⟩ := exists_branches_prod fun g m => ⟨(h g m).1, (h g m).2.1⟩
  obtain ⟨Q, e⟩ := exists_root (monic_prod_of_monic _ _ fun g m => (h g m).1) br K mem fun s => by
    rw [evalEval_prod, prod_eq_zero_iff]; exact z s
  rw [eval_prod, prod_eq_zero_iff] at e
  obtain ⟨g, m, e⟩ := e
  exact (h g m).2.1.not_isRoot_of_natDegree_ne_one (by have := (h g m).2.2; omega) e

end ShtukaTheory.Abelian.Reference.Approx.OneParameter
