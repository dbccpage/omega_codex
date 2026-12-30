import Gln.PadicHodgeTheory.DeRham.LocalIdentity.ElementaryModifications
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.TeichmullerGaussNorms

noncomputable section

namespace DeRhamLocal

open WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

structure IsChain (M : ℕ) (C : ℝ) (z : ℕ → ExtendedRobbaInterval p) : Prop where
  glue : ∀ m < M, frob p (z m) = res p (z (m + 1))
  le : ∀ m ≤ M, ‖z m‖ ≤ C

namespace ChainAux

theorem term_le {a b K n k : ℕ} {W τ : ℝ} (hW : 0 ≤ W) (pos : 0 < τ) (ha : K + 1 ≤ p ^ a)
    (hb : (K : ℝ) ≤ ((p : ℝ) ^ b - 1) * τ) (h₀ : 𝐪 ^ n / 𝐪 ^ k * (W ^ rad p) ^ p ^ 0 ≤ 1)
    (h₁ : 𝐪 ^ n / 𝐪 ^ k * (W ^ rad p) ^ p ^ (a + b + 1) ≤ 1) (h : ¬ (k ≤ n ∧ 𝐪 ^ τ * W ^ p ^ a < 1)) :
    𝐪 ^ n / 𝐪 ^ k * (W ^ rad p) ^ p ^ a ≤ 𝐪 ^ K := by
  have q0 := q_pos (p := p)
  have q1 := q_lt_one (p := p)
  have r0 := rad_pos (p := p)
  have w0 : 0 ≤ W ^ rad p := Real.rpow_nonneg hW _
  have A0 : 0 < 𝐪 ^ n / 𝐪 ^ k := by positivity
  rcases not_and_or.1 h with h | h
  · rw [pow_zero, pow_one] at h₀
    have hA : 1 ≤ 𝐪 ^ n / 𝐪 ^ k * 𝐪 := by
      rw [div_mul_eq_mul_div, ← pow_succ, one_le_div (by positivity)]
      exact pow_le_pow_of_le_one q0.le q1.le (not_le.1 h)
    have hw : W ^ rad p ≤ 𝐪 := le_of_mul_le_mul_left (h₀.trans hA) A0
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one w0 (hw.trans q1.le) ha) A0.le).trans ?_
    rw [pow_succ', ← mul_assoc]
    exact (mul_le_mul h₀ (pow_le_pow_left₀ w0 hw K) (by positivity) zero_le_one).trans (one_mul _).le
  · obtain ⟨N, hN⟩ : ∃ N, p ^ (b + 1) = N + 1 :=
      ⟨p ^ (b + 1) - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm⟩
    rw [add_assoc, pow_add, pow_mul, hN, pow_succ', ← mul_assoc] at h₁
    have hY : 1 ≤ (𝐪 ^ τ) ^ rad p * (W ^ rad p) ^ p ^ a := by
      rw [Real.rpow_pow_comm hW, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.one_le_rpow (not_lt.1 h) r0.le
    have hY' := one_le_pow₀ (n := N) hY
    rw [mul_pow] at hY'
    have hQ : ((𝐪 ^ τ) ^ rad p) ^ N ≤ 𝐪 ^ K := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le]
      refine Real.rpow_le_rpow_of_exponent_ge q0 q1.le (hb.trans ?_)
      rw [mul_comm _ τ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ pos.le
      have e : (p : ℝ) ^ b * p = N + 1 := by exact_mod_cast hN
      have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      have e' : (p : ℝ) ^ b = 𝐪 * N + 𝐪 := by field_simp; linarith
      have := mul_le_mul_of_nonneg_right (inv_lt_rad (p := p)).le (Nat.cast_nonneg (α := ℝ) N)
      linarith
    refine le_trans ?_ hQ
    calc _ ≤ 𝐪 ^ n / 𝐪 ^ k * (W ^ rad p) ^ p ^ a * (((𝐪 ^ τ) ^ rad p) ^ N * ((W ^ rad p) ^ p ^ a) ^ N) :=
          le_mul_of_one_le_right (by positivity) hY'
      _ = ((𝐪 ^ τ) ^ rad p) ^ N * (𝐪 ^ n / 𝐪 ^ k * (W ^ rad p) ^ p ^ a * ((W ^ rad p) ^ p ^ a) ^ N) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h₁

theorem exists_isSmall {a k : ℕ} {c : Ainf p} {s : Flat p} (h₀ : ∀ n < k, c.coeff n = 0)
    (h : ∀ n, nrm s * (tc n c / 𝐪 ^ k) ^ p ^ a < 1) :
    ∃ x : Ainf p, IsSmall x ∧ ainfToRobbaField p x = ainfToRobbaField p (teichmuller p s) * fr a k c := by
  obtain ⟨c, rfl⟩ := pow_dvd h₀
  have q0 := q_pos (p := p)
  have lt (n : ℕ) : tc n (teichmuller p s * ((WittVector.frobenius : Ainf p →+* Ainf p) ^ a) c) <
      nrm ((pF p ^ p ^ a) ^ k) := by
    have := h (n + k)
    rw [teichmullerTerm_add_p_pow_mul, div_pow, ← mul_div_assoc, div_lt_one (by positivity), pow_right_comm] at this
    rwa [teichmullerTerm_teichmuller_mul, teichmullerTerm_frobenius_pow, nrm_pow, nrm_pow, tiltNorm_pFlat]
  obtain ⟨x, hx⟩ := teichmuller_dvd fun n => (lt n).le
  refine ⟨x, isSmall_of_forall_lt_one fun n => ?_, ?_⟩
  · have := lt n
    rw [hx, teichmullerTerm_teichmuller_mul] at this
    exact lt_of_mul_lt_mul_left (this.trans_eq (mul_one _).symm) (nrm_nonneg _)
  · have e := congrArg (ainfToRobbaField p) hx
    rw [map_mul, map_mul, map_pow _ _ k, map_pow _ _ k] at e
    rw [fr, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ (ev_p_mul_teichmuller_pFlat_ne_zero _)), ev_p_mul_teichmuller_pFlat, map_mul, map_pow (ev a),
      map_natCast, mul_pow, ev, RingHom.comp_apply]
    linear_combination -(p : ExtendedRobbaField p) ^ k * e

end ChainAux

open ChainAux

theorem IsChain.exists_near {M : ℕ} {C : ℝ} {z : ℕ → ExtendedRobbaInterval p} (h : IsChain M C z) {η : ℝ} (pos : 0 < η) :
    ∃ (a : Ainf p) (k : ℕ) (z' : ℕ → ExtendedRobbaInterval p), ∀ m ≤ M,
      leg m ((p : Ainf p) * teichmuller p (pF p)) ^ k * z' m = leg m a ∧ ‖z m - z' m‖ ≤ η := by
  obtain ⟨a, k, H⟩ := exists_fr_near pos M h.glue
  choose z' hz' using fun m => ((isUnit_leg_p_mul_teichmuller_pFlat (p := p) m).pow k).dvd (a := leg m a)
  exact ⟨a, k, z', fun m hm => ⟨(hz' m).symm, (norm_sub_le_iff (hz' m).symm _ _).2 (H m hm)⟩⟩
theorem IsChain.exists_small {a b K : ℕ} {z : ℕ → ExtendedRobbaInterval p} (h : IsChain (a + b) 1 z) {s : Flat p} {τ : ℝ}
    (pos : 0 < τ) (hs : nrm s ≤ 𝐪 ^ τ) (ha : K + 1 ≤ p ^ a) (hb : (K : ℝ) ≤ ((p : ℝ) ^ b - 1) * τ) :
    ∃ x : Ainf p, IsSmall x ∧ ‖ainfToRobbaField p (teichmuller p s) * res p (z a) - ainfToRobbaField p x‖ ≤ 𝐪 ^ K := by
  have q0 := q_pos (p := p)
  have qK : 𝐪 ^ K ≤ 1 := pow_le_one₀ q0.le q_lt_one.le
  obtain ⟨c, k, H⟩ := exists_fr_near (pow_pos q0 K) (a + b) h.glue
  have h₀ : ‖fr 0 k c‖ ≤ 1 := by
    have := norm_sub_le' ((le_max_left _ _).trans ((norm_robbaInterval_eq_max _).ge.trans (h.le 0 (Nat.zero_le _))))
      ((H 0 (Nat.zero_le _)).1.trans qK)
    rwa [sub_sub_cancel] at this
  have h₁ : ‖fr (a + b + 1) k c‖ ≤ 1 := by
    have := norm_sub_le' ((le_max_right _ _).trans ((norm_robbaInterval_eq_max _).ge.trans (h.le _ le_rfl))) ((H _ le_rfl).2.trans qK)
    rwa [sub_sub_cancel] at this
  rw [norm_fr_le_iff] at h₀ h₁
  let P : ℕ → Prop := fun n => k ≤ n ∧ 𝐪 ^ τ * (tc n c / 𝐪 ^ k) ^ p ^ a < 1
  have nn (n : ℕ) : 0 ≤ tc n c / 𝐪 ^ k := div_nonneg (teichmullerTerm_nonneg _ _) (pow_pos q0 _).le
  have h₂ : ‖fr a k (select (fun n => ¬ P n) c)‖ ≤ 𝐪 ^ K :=
    norm_fr_select_le (pow_pos q0 K).le fun n hn => term_le (nn n) pos ha hb (h₀ n) (h₁ n) hn
  obtain ⟨x, sm, hx⟩ := exists_isSmall (a := a) (k := k) (c := select P c) (s := s)
    (fun n hn => coeff_select_neg (fun hP => absurd hP.1 (not_le.2 hn)) c) fun n => by
      by_cases hn : P n
      · rw [teichmullerTerm_select_pos hn]
        exact (mul_le_mul_of_nonneg_right hs (pow_nonneg (nn n) _)).trans_lt hn.2
      · rw [teichmullerTerm_select_neg hn, zero_div, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
        exact one_pos
  refine ⟨x, sm, ?_⟩
  have e := fr_add a k (select P c) (select (fun n => ¬ P n) c)
  rw [select_add_select_not] at e
  have h₃ := norm_add_le' (H a (Nat.le_add_right a b)).1 h₂
  rw [e, ← sub_sub, sub_add_cancel] at h₃
  rw [hx, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_toRobba_le_one _)).trans h₃
theorem mem_modulus {a : Ainf p} {K : ℕ} (h : ‖ainfToRobbaField p a‖ ≤ 𝐪 ^ K) : a ∈ modulus p K := by
  have q0 := q_pos (p := p)
  rw [norm_toRobba_le_iff] at h
  have h₁ : (p : Ainf p) ^ K ∣ select (fun n => K ≤ n) a :=
    pow_dvd fun n hn => coeff_select_neg (P := fun n => K ≤ n) (not_le.2 hn) a
  have h₂ : teichmuller p (pF p) ∣ select (fun n => ¬ K ≤ n) a := teichmuller_dvd fun n => by
    by_cases hn : K ≤ n
    · rw [teichmullerTerm_select_neg (P := fun n => ¬ K ≤ n) (not_not.2 hn)]; exact nrm_nonneg _
    · rw [teichmullerTerm_select_pos (P := fun n => ¬ K ≤ n) hn, tiltNorm_pFlat]
      have := (h n).trans (pow_le_pow_of_le_one q0.le q_lt_one.le (Nat.succ_le_of_lt (not_le.1 hn)))
      rw [pow_succ] at this
      exact (Real.self_le_rpow_of_le_one (teichmullerTerm_nonneg n a) (nrm_le_one _) rad_lt_one.le).trans
        (le_of_mul_le_mul_left this (pow_pos q0 n))
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  rw [← select_add_select_not (fun n => K ≤ n) a, hx, hy]
  exact Ideal.mem_span_pair.2 ⟨x, y, by ring⟩
theorem chi_surjective : Function.Surjective (chi p) := chi_onto

end DeRhamLocal
