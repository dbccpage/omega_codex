import Gln.PadicHodgeTheory.PeriodRings.FontaineTheta

open WittVector
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

open Polynomial

variable {p R}

theorem exists_near_root (P : (PreTilt R p)[X]) (hm : P.Monic) (hd : 0 < P.natDegree) :
    ∃ y, ‖sharp p R C y‖ ^ P.natDegree ≤ max ‖(p : C)‖ ‖sharp p R C (P.eval 0)‖ ∧
      ‖sharp p R C (P.eval y)‖ ≤ ‖(p : C)‖ := by
  obtain ⟨Q, hQ, hQd, hQm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (f := constantCoeff (p := p)) (coeff_surjective 0) P) hm
  have ev (y) : ‖(Q.map (theta p R C)).eval (sharp p R C y) - sharp p R C (P.eval y)‖ ≤ ‖(p : C)‖ := by
    have := norm_theta_sub_sharp (C := C) (Q.eval (teichmuller p y))
    rwa [← WittVector.constantCoeff_apply, ← eval₂_at_apply, ← eval₂_at_apply, ← eval_map,
      ← eval_map, hQ] at this
  set S := Q.map (theta p R C)
  have hS : S.Monic := hQm.map _
  have hc : S.roots.card = P.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQm.natDegree_map, hQd]
  obtain ⟨c, hc1, hc2⟩ := Multiset.exists_min_image norm (s := S.roots) (by
    rw [← Multiset.card_pos, hc]; exact hd)
  have h0 : ‖c‖ ^ P.natDegree ≤ ‖S.eval 0‖ := by
    have := Multiset.pow_card_le_prod (s := S.roots.map nnnormHom) (a := ‖c‖₊) fun _ h => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h
      exact hc2 z hz
    rw [← map_multiset_prod, Multiset.card_map, hc] at this
    rw [← coeff_zero_eq_eval_zero, (IsAlgClosed.splits S).coeff_zero_eq_prod_roots_of_monic hS]
    simpa using NNReal.coe_le_coe.2 this
  have h1 : ‖S.eval 0‖ ≤ max ‖(p : C)‖ ‖sharp p R C (P.eval 0)‖ := by
    have := ev 0
    rw [sharp_zero] at this
    simpa using norm_sub_le_of (c := 0) (r := max ‖(p : C)‖ ‖sharp p R C (P.eval 0)‖)
      (le_max_of_le_left this) (by simp)
  obtain ⟨y, rfl⟩ := exists_sharp (p := p) (R := R) c ((pow_le_one_iff_of_nonneg (norm_nonneg _)
    hd.ne').1 (h0.trans (h1.trans (max_le (IsC.norm_p (R := R)).le (norm_sharp_le _)))))
  exact ⟨y, h0.trans h1, by simpa [(isRoot_of_mem_roots hc1).eq_zero] using ev y⟩

theorem exists_better_root (P : (PreTilt R p)[X]) (hm : P.Monic) (hd : 0 < P.natDegree) (k : ℕ)
    (x : PreTilt R p) (h : ‖sharp p R C (P.eval x)‖ ≤ (‖(p : C)‖ ^ k) ^ P.natDegree) :
    ∃ y, ‖sharp p R C (y - x)‖ ≤ ‖(p : C)‖ ^ k ∧
      ‖sharp p R C (P.eval y)‖ ≤ (‖(p : C)‖ ^ (k + 1)) ^ P.natDegree := by
  have := isDomain_tilt (p := p) (R := R) C
  have hp : ‖(p : C)‖ ≤ 1 := (IsC.norm_p (R := R)).le
  set m := (k + 1) * P.natDegree
  have ht : (taylor x P).Monic := by rwa [Monic, leadingCoeff_taylor]
  have hn : ((taylor x P).map (rt m)).natDegree = P.natDegree := by
    rw [ht.natDegree_map, natDegree_taylor]
  obtain ⟨y, h1, h2⟩ := exists_near_root C ((taylor x P).map (rt m)) (ht.map _) (hn ▸ hd)
  have ev (y) : ‖sharp p R C (((taylor x P).map (rt m)).eval y)‖ ^ p ^ m =
      ‖sharp p R C (P.eval (y ^ p ^ m + x))‖ := by
    conv_lhs => rw [← tiltRoot_pow₃ m y, ← map_pow, eval_map, eval₂_at_apply, ← norm_pow, ← map_pow,
      tiltRoot_pow₃, taylor_eval]
  have hpm : ‖(p : C)‖ ^ p ^ m ≤ (‖(p : C)‖ ^ (k + 1)) ^ P.natDegree := pow_mul ‖(p : C)‖ _ _ ▸
    pow_le_pow_of_le_one (norm_nonneg _) hp (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  refine ⟨y ^ p ^ m + x, ?_, ev y ▸ le_trans (by gcongr) hpm⟩
  rw [add_sub_cancel_right, map_pow, norm_pow,
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne', pow_right_comm, ← hn]
  rcases le_max_iff.1 h1 with h1 | h1 <;> refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
  · rw [hn]
    exact hpm.trans (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_of_le_one (norm_nonneg _) hp k.le_succ) _)
  · rwa [ev, hn, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_add]

include C in
theorem exists_root_tilt (P : Polynomial (PreTilt R p)) (hm : P.Monic) (hd : 0 < P.natDegree) :
    ∃ x, P.IsRoot x := by
  have hp : ‖(p : C)‖ < 1 := IsC.norm_p (R := R)
  choose! f hf using exists_better_root C P hm hd
  let x : ℕ → PreTilt R p := fun k => Nat.rec 0 f k
  have hx (k) : ‖sharp p R C (P.eval (x k))‖ ≤ (‖(p : C)‖ ^ k) ^ P.natDegree := by
    induction k with
    | zero => simpa using norm_sharp_le _
    | succ k ih => exact (hf k _ ih).2
  obtain ⟨y, hy⟩ := exists_tilt_lim x _ (pow_right_anti₀ (norm_nonneg _) hp.le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp) fun k => (hf k _ (hx k)).1
  refine ⟨y, (sharp_eq_zero (C := C)).1 (eq_of_le_pow (p := p) R fun k => ?_)⟩
  obtain ⟨z, hz⟩ := sub_dvd_eval_sub y (x k) P
  rw [sub_zero, ← sub_zero (P.eval y)]
  refine norm_sharp_sub_le_of (y := P.eval (x k)) ?_ ?_
  · rw [hz, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_sharp_le _)).trans (hy k)
  · rw [sub_zero]
    exact (hx k).trans (pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) hp.le) hd.ne')

end PeriodRingTheory
