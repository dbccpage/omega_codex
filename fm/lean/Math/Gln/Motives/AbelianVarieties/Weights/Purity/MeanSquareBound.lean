import Gln.Motives.Weights.Statement

noncomputable section
namespace Weights.Purity
open Weights.Statement Filter Finset Real Asymptotics Topology

theorem card_primes (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    Nat.card {p : Nat.Primes // p.val ≤ x ∧ P p.val} = #{p ∈ Nat.primesLE x | P p} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun p := ⟨p.1.1, mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨p.2.1, p.1.2⟩, p.2.2⟩⟩
      invFun p := ⟨⟨p.1, (Nat.mem_primesLE.1 (mem_filter.1 p.2).1).2⟩,
        (Nat.mem_primesLE.1 (mem_filter.1 p.2).1).1, (mem_filter.1 p.2).2⟩ }

theorem tendsto_rpow_div_primes {t : ℝ} (ht : t < 1) :
    Tendsto (fun x : ℕ => (x : ℝ) ^ t / #(Nat.primesLE x)) atTop (𝓝 0) := by
  have lim := (((isLittleO_log_rpow_atTop (sub_pos.2 ht)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop).const_mul 4
  rw [mul_zero] at lim
  refine squeeze_zero' (.of_forall fun x => by positivity) ?_ lim
  filter_upwards [eventually_ge_atTop 2, (tendsto_atTop_add_const_right _ (1 : ℝ)
    tendsto_natCast_atTop_atTop).eventually (isLittleO_log_id_atTop.bound (c := 1 / 8) (by norm_num))] with x hx hl
  have x2 : (2 : ℝ) ≤ x := mod_cast hx
  have l0 : 0 < log x := log_pos (by linarith)
  rw [id, norm_of_nonneg (r := x + 1) (by linarith), norm_eq_abs] at hl
  have : x / 4 / log x ≤ #(Nat.primesLE x) := by
    rw [Nat.primesLE_card_eq_primeCounting]
    refine le_trans (div_le_div_of_nonneg_right ?_ l0.le) (Chebyshev.pi_ge x)
    nlinarith [le_abs_self (log (x + 1)), log_two_gt_d9]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) this).trans_eq ?_
  simp only [Function.comp, rpow_sub (by positivity : (0 : ℝ) < x), rpow_one]
  field_simp

theorem densityOne_of_count {P : ℕ → Prop} [DecidablePred P] {t C : ℝ} (ht : t < 1)
    (h : ∀ᶠ x : ℕ in atTop, (#{p ∈ Nat.primesLE x | ¬ P p} : ℝ) ≤ C * (x : ℝ) ^ t) :
    DensityOne (fun p : Nat.Primes => p.val) fun p => P p.val := by
  have lim : Tendsto (fun x : ℕ => (#{p ∈ Nat.primesLE x | ¬ P p} : ℝ) / #(Nat.primesLE x)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun x => by positivity) ?_
      (mul_zero C ▸ (tendsto_rpow_div_primes ht).const_mul C)
    filter_upwards [h] with x hx
    rw [← mul_div_assoc]; gcongr
  refine Tendsto.congr' ?_ (sub_zero (1 : ℝ) ▸ lim.const_sub 1)
  filter_upwards [eventually_ge_atTop 2] with x hx
  have all := card_primes (fun _ => True) x
  simp only [and_true, filter_true] at all
  have pos : (0 : ℝ) < #(Nat.primesLE x) := mod_cast card_pos.2 ⟨2, Nat.mem_primesLE.2 ⟨hx, Nat.prime_two⟩⟩
  have e : (#{p ∈ Nat.primesLE x | P p} : ℝ) + #{p ∈ Nat.primesLE x | ¬ P p} = #(Nat.primesLE x) :=
    mod_cast card_filter_add_card_filter_not P
  rw [card_primes, all]
  field_simp
  linarith

theorem densityOne_of_sq {a : ℕ → ℝ} {P : ℕ → Prop} {u θ : ℝ} (u0 : 0 ≤ u) (θ0 : 0 ≤ θ) (hu : u < 1 + 2 * θ)
    (h : (fun x : ℝ => ∑ p ∈ Nat.primesLE ⌊x⌋₊, a p ^ 2 * log p) =O[atTop] fun x => x ^ u)
    (hP : ∀ᶠ p : ℕ in atTop, p.Prime → |a p| ≤ (p : ℝ) ^ θ → P p) :
    DensityOne (fun p : Nat.Primes => p.val) fun p => P p.val := by
  classical
  obtain ⟨C, hC⟩ := (h.comp_tendsto tendsto_natCast_atTop_atTop).bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  refine densityOne_of_count (t := u / (1 + 2 * θ)) (C := N + 2 + 2 * C) ((div_lt_one (by linarith)).2 hu) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with x hx x1
  have x1 : (1 : ℝ) ≤ x := mod_cast x1
  set y := (x : ℝ) ^ (u / (1 + 2 * θ)) with hy
  have y1 : 1 ≤ y := one_le_rpow x1 (by positivity)
  have e : (x : ℝ) ^ u = y * (y ^ θ) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), ← rpow_one_add' (by linarith) (by positivity), hy,
      ← rpow_mul (by linarith)]
    congr 1; push_cast; field_simp
  simp only [Function.comp, Nat.floor_natCast, norm_eq_abs] at hx
  rw [abs_of_nonneg (by positivity : 0 ≤ (x : ℝ) ^ u), e] at hx
  set s := {p ∈ Nat.primesLE x | ¬ P p}
  have h1 : (#s : ℝ) ≤ #(s \ range (N + ⌈y⌉₊)) + (N + ⌈y⌉₊) := by
    have := card_le_card_sdiff_add_card (s := s) (t := range (N + ⌈y⌉₊))
    rw [card_range] at this
    exact_mod_cast this
  have h2 : #(s \ range (N + ⌈y⌉₊)) • ((y ^ θ) ^ 2 * (1 / 2)) ≤ ∑ p ∈ Nat.primesLE x, a p ^ 2 * log p := by
    refine (card_nsmul_le_sum _ _ _ fun p hp => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (filter_subset _ _)) fun p _ _ => by positivity)
    simp only [s, Finset.mem_sdiff, mem_filter, mem_range, not_lt, Nat.mem_primesLE] at hp
    have big := not_le.1 (mt (hN p (by omega) hp.1.1.2) hp.1.2)
    have yp : y ≤ p := Nat.ceil_le.1 (by omega)
    have : log 2 ≤ log p := log_le_log two_pos (mod_cast hp.1.1.2.two_le)
    rw [← sq_abs (a p)]
    gcongr
    · exact (rpow_le_rpow (by linarith) yp θ0).trans big.le
    · linarith [log_two_gt_d9]
  rw [nsmul_eq_mul] at h2
  have h3 : (#(s \ range (N + ⌈y⌉₊)) : ℝ) ≤ 2 * C * y :=
    le_of_mul_le_mul_right (a := (y ^ θ) ^ 2) (by linarith [(le_abs_self _).trans hx]) (by positivity)
  nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y), N.cast_nonneg (α := ℝ)]

theorem isBigO_of_cancels {a : ℕ → ℤ} {θ γ u : ℝ} (h : Cancels a θ γ) (hu : θ + 1 / 2 < u)
    (hγ : γ = 0 ∨ ⌊θ⌋₊ + 1 ≤ u) :
    (fun x : ℝ => ∑ p ∈ Nat.primesLE ⌊x⌋₊, a p * log p) =O[atTop] fun x => x ^ u := by
  obtain ⟨C, h⟩ := h
  have h1 : (fun x : ℝ => x ^ (θ + 1 / 2) * log x ^ C) =O[atTop] fun x => x ^ u := by
    refine ((isBigO_refl (fun x : ℝ => x ^ (θ + 1 / 2)) _).mul
      (isLittleO_log_rpow_rpow_atTop C (sub_pos.2 hu)).isBigO).congr' (by simp) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← rpow_add hx, add_sub_cancel]
  have h2 : (fun x : ℝ => γ * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1)) =O[atTop] fun x => x ^ u := by
    rcases hγ with rfl | hγ
    · simpa using isBigO_zero _ _
    refine (IsBigO.const_mul_left (f := fun x : ℝ => x ^ (⌊θ⌋₊ + 1)) (.of_norm_eventuallyLE ?_)
      (γ / (⌊θ⌋₊ + 1))).congr_left fun x => by ring
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [norm_of_nonneg (by positivity), ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hx (mod_cast hγ)
  simpa using (h.trans h1).add h2

end Weights.Purity
