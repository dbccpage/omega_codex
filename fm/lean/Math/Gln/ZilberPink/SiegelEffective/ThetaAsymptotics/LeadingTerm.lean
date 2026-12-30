import Gln.ZilberPink.SiegelEffective.ThetaAsymptotics.PointwiseCalculus
import Gln.ZilberPink.Siegel.AxSchanuel.ThetaModel.ExponentialSums

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.E
open SiegelZilberPink Matrix Complex Filter Topology SiegelEffective.P Finset
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g : ℕ} {v : SymmetricCoordinateSpace g}

def kk (L : ℝ) (a : Fin g → ℝ) (n : Fin g → ℤ) (i j : Fin g) : ℝ := (a i + L * n i) * (a j + L * n j) - a i * a j

theorem key (hv : v ∈ SiegelReducedSet g) {L : ℝ} (hL : (nn g : ℝ) ^ 4 ≤ L) {a : Fin g → ℝ} (ha : ∀ j, |a j| ≤ 3) (n : Fin g → ℤ) :
    ∃ Z : ℝ, (n ≠ 0 → L ≤ Z) ∧ ∑ i, |(n i : ℝ)| ≤ Z ∧ (∀ j, L * |(n j : ℝ)| * yy v j j ^ 2 ≤ Z ^ 3) ∧
      13 * Z ≤ ∑ i, ∑ j, kk L a n i j * yy v i j ∧ ∀ i j, nn g ^ 2 * |kk L a n i j| ≤ L ^ 2 * Z ∧
        nn g ^ 2 * (|kk L a n i j| * min (yy v i i) (yy v j j) ^ 2) ≤ Z ^ 5 := by
  obtain ⟨ν1, ν2⟩ := nn_real g
  have yp := y_pos hv
  have ys : ∀ i j, yy v i j = yy v j i := fun i j => congrArg im (sym_comm v i j)
  have hq : ∑ i, yy v i i * (n i : ℝ) ^ 2 ≤ nn g * ∑ i, (n i : ℝ) * ∑ j, yy v i j * n j := by
    by_cases h : (fun i => (n i : ℝ)) = 0
    · simp [show ∀ i, (n i : ℝ) = 0 from congrFun h]
    · exact (hv.2.2.1 _ h).le
  obtain ⟨h1, h2, -⟩ := hv
  generalize (nn g : ℝ) = ν at *
  generalize yy v = y at *
  have ν3 : 65536 * ν ≤ ν ^ 2 := by nlinarith
  have ν4 : 7 * ν ^ 2 ≤ L := le_trans (by nlinarith) hL
  have L1 : 1 ≤ L := by linarith
  have n1 : ∀ i, |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := fun i => by
    have := Int.le_self_sq |n i|
    rw [sq_abs] at this
    exact_mod_cast this
  have n2 : ∀ i, (n i : ℝ) ^ 2 ≤ ν * y i i * (n i : ℝ) ^ 2 := fun i => le_mul_of_one_le_left (sq_nonneg _) (h1 i).le
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ν * y i i * (n i : ℝ) ^ 2 := ⟨_, rfl⟩
  have n3 : ∀ i, ν * y i i * (n i : ℝ) ^ 2 ≤ S := fun i =>
    hS ▸ single_le_sum (fun i _ => (sq_nonneg _).trans (n2 i)) (mem_univ i)
  have n4 : ∑ i, |(n i : ℝ)| ≤ S := hS ▸ sum_le_sum fun i _ => (n1 i).trans (n2 i)
  have S0 : 0 ≤ S := (sum_nonneg fun _ _ => abs_nonneg _).trans n4
  have SZ : S ≤ L * S := le_mul_of_one_le_left S0 L1
  have n5 : ∀ i, n i ≠ 0 → L ≤ L * S ∧ y i i ≤ L * S := fun i h => by
    have : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := le_trans (by exact_mod_cast Int.one_le_abs h) (n1 i)
    have b := (le_mul_of_one_le_right (by linarith [h1 i]) this).trans (n3 i)
    exact ⟨le_mul_of_one_le_right (by linarith) ((h1 i).le.trans b), by nlinarith [yp i]⟩
  have n6 : ∀ i, |(n i : ℝ)| ≤ S := fun i => ((n1 i).trans (n2 i)).trans (n3 i)
  have c1 : ∀ i j, |a i * n j| ≤ 3 * (n j : ℝ) ^ 2 := fun i j =>
    (abs_mul _ _).le.trans (mul_le_mul (ha i) (n1 j) (abs_nonneg _) (by norm_num))
  have k1 : ∀ i j, ν ^ 2 * |kk L a n i j| ≤ L ^ 2 * (L * S) := fun i j => by
    have b1 := (n2 i).trans (n3 i)
    have b2 := (n2 j).trans (n3 j)
    have b3 : |(n i : ℝ) * n j| ≤ S := abs_le.2 ⟨by nlinarith [sq_nonneg ((n i : ℝ) + n j)],
      by nlinarith [sq_nonneg ((n i : ℝ) - n j)]⟩
    have b4 : |L * ((n i : ℝ) * n j) + a i * n j + a j * n i| ≤ 7 * (L * S) := (abs_add_three _ _ _).trans (by
      rw [abs_mul L, abs_of_nonneg (by linarith : 0 ≤ L)]
      linarith [c1 i j, c1 j i, mul_le_mul_of_nonneg_left b3 (by linarith : 0 ≤ L)])
    rw [show kk L a n i j = L * (L * ((n i : ℝ) * n j) + a i * n j + a j * n i) by unfold kk; ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ L)]
    calc _ ≤ ν ^ 2 * (L * (7 * (L * S))) := by gcongr
      _ = 7 * ν ^ 2 * (L * (L * S)) := by ring
      _ ≤ L * (L * (L * S)) := by gcongr
      _ = _ := by ring
  refine ⟨L * S, fun h => (Function.ne_iff.1 h).elim fun i h => (n5 i h).1, n4.trans SZ, fun j => ?_, ?_,
    fun i j => ⟨k1 i j, ?_⟩⟩
  · by_cases h : n j = 0
    · simp only [h, Int.cast_zero, abs_zero, mul_zero, zero_mul]; positivity
    · rw [pow_succ' _ 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (n6 j) (by linarith)) (pow_le_pow_left₀ (yp j).le (n5 j h).2 2)
        (sq_nonneg _) (by positivity)
  · have c2 : ∀ i j, -(3 * (ν * y j j * (n j : ℝ) ^ 2)) ≤ a i * n j * y j i := fun i j => neg_le_of_abs_le
      ((abs_mul _ _).le.trans ((mul_le_mul (c1 i j) (h2 j i).le (abs_nonneg _) (by positivity)).trans_eq (by ring)))
    obtain ⟨s, c2, hs⟩ : ∃ s : Fin g → ℝ, (∀ i j, -(3 * s j) ≤ a i * n j * y j i) ∧ ∑ i, s i = S := ⟨_, c2, hS.symm⟩
    refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum (f := fun j => L * (L * (n i * (y i j * n j)) -
      3 * s j - 3 * s i)) fun j _ => ?_)
    · simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
      simp only [mul_assoc, ← mul_sum] at hS
      generalize ∑ i, (n i : ℝ) * ∑ j, y i j * n j = Q at *
      have q1 : S ≤ ν ^ 2 * Q := hS ▸ (mul_le_mul_of_nonneg_left hq (by linarith)).trans_eq (by ring)
      have q2 : 0 ≤ Q := nonneg_of_mul_nonneg_right (S0.trans q1) (by positivity)
      have q3 : ν ^ 2 * S ≤ L * Q := (mul_le_mul_of_nonneg_left q1 (sq_nonneg ν)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hL q2))
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right ν3 S0, mul_le_mul_of_nonneg_right ν2 S0, mul_le_mul_of_nonneg_right ν1 S0]
    · rw [show kk L a n i j * y i j = L * (L * (n i * (y i j * n j)) + a i * n j * y i j + a j * n i * y i j) by
        unfold kk; ring]
      exact mul_le_mul_of_nonneg_left (by linarith [ys i j ▸ c2 i j, c2 j i]) (by linarith)
  · by_cases h : n i = 0 ∧ n j = 0
    · simp only [kk, h.1, h.2, Int.cast_zero, mul_zero, add_zero, sub_self, abs_zero, zero_mul]; positivity
    obtain ⟨b1, b2⟩ : L ≤ L * S ∧ min (y i i) (y j j) ≤ L * S := (not_and_or.1 h).elim
      (fun h => (n5 i h).imp_right (min_le_left _ _).trans) fun h => (n5 j h).imp_right (min_le_right _ _).trans
    have b3 := (lt_min (yp i) (yp j)).le
    calc _ = ν ^ 2 * |kk L a n i j| * min (y i i) (y j j) ^ 2 := by ring
      _ ≤ L ^ 2 * (L * S) * (L * S) ^ 2 := mul_le_mul (k1 i j) (pow_le_pow_left₀ b3 b2 2) (sq_nonneg _) (by positivity)
      _ ≤ (L * S) ^ 2 * (L * S) * (L * S) ^ 2 := by gcongr
      _ = _ := by ring

theorem geo (g : ℕ) : ∃ (Φ : (Fin g → ℤ) → ℝ) (s : ℝ), HasSum Φ s ∧ s ≤ 4 ^ g ∧
    ∀ n, (Real.exp (∑ i, |(n i : ℝ)|))⁻¹ ≤ Φ n := by
  classical
  have h : HasSum (fun k : ℤ => (1 / 2 : ℝ) ^ k.natAbs) (2 + 2 * (1 / 2)) :=
    HasSum.of_nat_of_neg_add_one hasSum_geometric_two (hasSum_geometric_two.mul_right (1 / 2))
  have p : ∀ n : Fin g → ℤ, 0 ≤ ∏ i, (1 / 2 : ℝ) ^ (n i).natAbs := fun n => by positivity
  have b : ∀ s : Finset (Fin g → ℤ), ∑ n ∈ s, ∏ i, (1 / 2 : ℝ) ^ (n i).natAbs ≤ 4 ^ g := fun s =>
    (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
      (fun n hn => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hn) fun n _ _ => p n).trans
      ((prod_univ_sum _ fun _ (k : ℤ) => (1 / 2 : ℝ) ^ k.natAbs).ge.trans ((Finset.prod_le_prod₀ (g := fun _ => 4)
        (fun _ _ => by positivity) fun _ _ => (sum_le_hasSum _ (fun _ _ => by positivity) h).trans (by norm_num)).trans_eq
          (by simp)))
  refine ⟨_, _, (summable_of_sum_le p b).hasSum, Real.tsum_le_of_sum_le p b, fun n => ?_⟩
  rw [Real.exp_sum, ← prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Real.exp_one_pow, ← inv_pow, one_div]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])) _

theorem list_le {f : Fin g → ℂ} {w : Fin g → ℝ} {E : ℝ} (h : ∀ j, ‖f j‖ ≤ w j * E) (l : List (Fin g)) :
    ‖(l.map f).prod‖ ≤ (l.map w).prod * E ^ l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (norm_mul_le_of_le (h j) ih).trans_eq (by ring)

theorem theta_leading_term_dominates : GaussianTailEstimate := by
  intro g Λ a b l hΛ ha hl v hv
  classical
  obtain ⟨ν1, ν2⟩ := nn_real g
  have hL : (nn g : ℝ) ^ 4 ≤ Λ := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans
    (show (nn g : ℝ) ^ 16 ≤ Λ by exact_mod_cast (nn_nat g).2.2.2.trans hΛ)
  have L2 : 2 * (nn g : ℝ) ≤ Λ := le_trans (by nlinarith) ((pow_le_pow_right₀ (by linarith) (show 2 ≤ 4 by norm_num)).trans hL)
  have L0 : (0 : ℝ) < Λ := by linarith
  choose p hp _ using sym_eq (g := g)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin g → ℤ) → SymmetricCoordinateSpace g →L[ℂ] ℂ, ∀ n u, ℓ n u = Real.pi * I * ∑ i, ∑ j, kk Λ a n i j * sym u i j :=
    ⟨fun n => (Real.pi * I : ℂ) • ∑ i, ∑ j, (kk Λ a n i j : ℂ) • ContinuousLinearMap.proj (p i j),
      fun n u => by simp [fun i j => (hp i j u).1]⟩
  obtain ⟨c, hc⟩ : ∃ c : (Fin g → ℤ) → ℂ, ∀ n, c n = (l.map fun j => (Λ * n j : ℂ)).prod *
    exp ((2 * Real.pi * ∑ j, Λ * n j * b j : ℝ) * I) := ⟨_, fun _ => rfl⟩
  have e : ∀ u, sm Λ a b (fun u => (l.map fun j => u j - a j).prod) u / ex ((fun j => (a j : ℂ)) ⬝ᵥ sym u *ᵥ
      (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) = ∑' n, c n * exp (ℓ n u) := fun u => by
    rw [sm, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    have e1 : (fun j => (a j + Λ * n j : ℂ)) ⬝ᵥ sym u *ᵥ (fun j => (a j + Λ * n j : ℂ)) -
        (fun j => (a j : ℂ)) ⬝ᵥ sym u *ᵥ (fun j => (a j : ℂ)) = ∑ i, ∑ j, kk Λ a n i j * sym u i j := by
      simp only [dotProduct, mulVec, mul_sum, ← sum_sub_distrib, kk]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
    have e2 : (fun j => (a j + Λ * n j : ℂ)) ⬝ᵥ (fun j => (b j : ℂ)) = ∑ j, (a j : ℂ) * b j + ∑ j, (Λ * n j * b j : ℂ) := by
      simp only [dotProduct, add_mul, sum_add_distrib]
    simp only [add_sub_cancel_left, ex, hc, hℓ]
    rw [mul_div_assoc, ← Complex.exp_sub, mul_assoc (List.prod _), ← Complex.exp_add, ← e1, e2]
    congr 2
    push_cast
    ring
  simp only [e]
  have W0 : 0 ≤ (l.map fun j => (yy v j j ^ 2)⁻¹).prod := List.prod_nonneg (by
    simp only [List.forall_mem_map]; intros; positivity)
  obtain ⟨Φ, s, hΦ, hs, hn⟩ := geo g
  have nl : ∀ n u (t : ℝ), 0 ≤ t → (∀ i j, nn g ^ 2 * (|kk Λ a n i j| * ‖sym u i j‖) ≤ t) → ‖ℓ n u‖ ≤ t := fun n u t t0 h => by
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (mul_le_mul Real.pi_le_four (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le (n := fun _ => t / nn g ^ 2) _
      fun j _ => (le_div_iff₀' (by positivity)).2 (by rw [norm_mul, norm_real]; exact h i j)) (norm_nonneg _)
      (by norm_num)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_div_assoc, div_le_iff₀' (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by positivity) ν2 2]) t0
  have T : ∀ n, ∃ E, 1 ≤ E ∧ Real.exp ((Λ ^ 2 : ℝ)⁻¹ * ‖ℓ n‖) ≤ E ∧ (∀ Δ, ‖ℓ n Δ‖ ≤ E * nw v Δ) ∧ ∀ t : ℝ, 0 ≤ t → (n = 0 → t = 0) →
      t ≤ Λ → ‖c n‖ * Real.exp (ℓ n v).re * E ≤ (l.map fun j => (yy v j j ^ 2)⁻¹).prod * (Real.exp t)⁻¹ * Φ n := fun n => by
    obtain ⟨Z, z1, z2, z3, z4, z5⟩ := key hv hL ha n
    have Z0 : 0 ≤ Z := (sum_nonneg fun _ _ => abs_nonneg _).trans z2
    have E1 := Real.one_le_exp Z0
    have E2 : Z ≤ Real.exp Z := by linarith [Real.add_one_le_exp Z]
    refine ⟨Real.exp Z ^ 5, one_le_pow₀ E1, (Real.exp_le_exp.2 ((inv_mul_le_iff₀ (by positivity)).2
      ((ℓ n).opNorm_le_bound (by positivity) fun u => nl n u _ (by positivity) fun i j => (mul_assoc _ _ _).ge.trans
        (mul_le_mul (z5 i j).1 ((hp i j u).1.symm ▸ norm_le_pi_norm u _) (norm_nonneg _) (by positivity))))).trans
      (le_self_pow₀ E1 (by norm_num)), fun Δ => nl n Δ _ (mul_nonneg (by positivity) (zero_le_nw v Δ)) fun i j => ?_,
      fun t t0 t1 t2 => ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((z5 i j).2.trans (pow_le_pow_left₀ Z0 E2 5)) (zero_le_nw v Δ))
      rw [mul_assoc, mul_assoc]
      gcongr
      exact sym_le hv Δ i j
    have u1 : ‖c n‖ ≤ (l.map fun j => (yy v j j ^ 2)⁻¹).prod * (Real.exp Z ^ 3) ^ 2 := by
      rw [hc, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      refine (list_le (fun j => (le_inv_mul_iff₀' (pow_pos (y_pos hv j) 2)).2 ?_) l).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ E1) hl) W0)
      rw [norm_mul, norm_natCast, norm_intCast]
      exact (z3 j).trans (pow_le_pow_left₀ Z0 E2 3)
    have u2 : Real.exp (ℓ n v).re ≤ (Real.exp Z ^ 13)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp, hℓ, mul_assoc, re_ofReal_mul, I_mul_re]
      simp only [im_sum, im_ofReal_mul]
      change Real.pi * -∑ i, ∑ j, kk Λ a n i j * yy v i j ≤ -(13 * Z)
      nlinarith [Real.pi_gt_three]
    have u3 : (Real.exp Z)⁻¹ ≤ (Real.exp t)⁻¹ := inv_anti₀ (Real.exp_pos t) (Real.exp_le_exp.2
      (if h : n = 0 then (t1 h).le.trans Z0 else t2.trans (z1 h)))
    calc _ ≤ (l.map fun j => (yy v j j ^ 2)⁻¹).prod * (Real.exp Z ^ 3) ^ 2 * (Real.exp Z ^ 13)⁻¹ * Real.exp Z ^ 5 := by gcongr
      _ = (l.map fun j => (yy v j j ^ 2)⁻¹).prod * (Real.exp Z)⁻¹ * (Real.exp Z)⁻¹ := by field_simp
      _ ≤ _ := by
        gcongr
        exact (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 z2)).trans (hn n)
  choose E t1 t2 t3 t4 using T
  generalize (l.map fun j => (yy v j j ^ 2)⁻¹).prod = W at *
  have l0 : ∀ u, ℓ 0 u = 0 := fun u => by simp [hℓ, kk]
  have fin : W * (Real.exp Λ)⁻¹ * s ≤ W / Λ := by
    rw [mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (Real.exp_pos _)).2 ((le_mul_inv_iff₀ L0).2 ?_)) W0
    have : (4 : ℝ) ^ g ≤ nn g := by exact_mod_cast (nn_nat g).2.1
    nlinarith [Real.quadratic_le_exp_of_nonneg L0.le, mul_le_mul_of_nonneg_right (hs.trans this) L0.le,
      mul_le_mul_of_nonneg_right L2 L0.le]
  have P0 : ∀ n, 0 ≤ W * (Real.exp Λ)⁻¹ * Φ n := fun n => mul_nonneg (by positivity) (le_trans (by positivity) (hn n))
  have nt : ∀ n, ‖c n * exp (ℓ n v)‖ ≤ ‖c n‖ * Real.exp (ℓ n v).re * E n := fun n => by
    rw [norm_mul, norm_exp]; exact le_mul_of_one_le_right (by positivity) (t1 n)
  have t5 := fun n => t4 n 0 le_rfl (fun _ => rfl) L0.le
  obtain ⟨m1, m2⟩ := SiegelZilberPink.AxSchanuelOnArc.analyticAt_exponential_sum _ _ c ℓ v ((Λ ^ 2 : ℝ)⁻¹) (by positivity) (.of_nonneg_of_le (fun _ => by positivity)
    (fun n => le_trans (by rw [Real.exp_add, ← mul_assoc]; gcongr; exact t2 n) (t5 n)) (hΦ.summable.mul_left _))
  refine ⟨m1.sub analyticAt_const, ?_, fun Δ => ?_⟩
  · rw [(Summable.of_norm_bounded (hΦ.summable.mul_left _) fun n => (nt n).trans (t5 n)).tsum_eq_add_tsum_ite 0,
      show c 0 * exp (ℓ 0 v) = if l = [] then 1 else 0 by rw [hc, l0]; cases l <;> simp, add_sub_cancel_left]
    refine (tsum_of_norm_bounded (hΦ.mul_left _) fun n => ?_).trans fin
    split_ifs with h
    exacts [norm_zero.le.trans (P0 n), (nt n).trans (t4 n Λ L0.le (fun e => absurd e h) le_rfl)]
  · rw [fderiv_sub_const]
    refine ((m2 Δ).norm_le_of_bounded ((hΦ.mul_left _).mul_right (nw v Δ)) fun n => ?_).trans
      (mul_le_mul_of_nonneg_right fin (zero_le_nw v Δ))
    by_cases h : n = 0
    · rw [h, l0, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (P0 0) (zero_le_nw v Δ)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (t4 n Λ L0.le (fun e => absurd e h) le_rfl) (zero_le_nw v Δ))
      rw [mul_right_comm, norm_mul, norm_mul, norm_exp, mul_assoc _ (E n)]
      exact mul_le_mul_of_nonneg_left (t3 n Δ) (by positivity)

end SiegelEffective.E
