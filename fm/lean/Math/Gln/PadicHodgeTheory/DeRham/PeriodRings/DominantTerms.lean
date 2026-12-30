import Gln.PadicHodgeTheory.DeRham.RobbaRings.Action
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.PadicLogarithm

noncomputable section

namespace DeRhamLocal.PeriodAux

open WittVector Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹
local notation "⟪" x "⟫" => ainfToRobbaField p (teichmuller p x)

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem p_pos : (0 : ℝ) < p := one_pos.trans one_lt_p
theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 p_pos
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ one_lt_p
theorem rad_pos : 0 < rad p := q_pos.trans inv_lt_rad
theorem q_rad_lt_one : 𝐪 ^ rad p < 1 := Real.rpow_lt_one q_pos.le q_lt_one rad_pos
theorem p_ne_zero : (p : ExtendedRobbaField p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

section
variable {K : Type*} [NormedField K]

def Sim (a b : K) : Prop := ‖a - b‖ < ‖b‖

theorem Sim.ne_zero {a b : K} (h : Sim a b) : b ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)

theorem Sim.refl {a : K} (h : a ≠ 0) : Sim a a := by simpa [Sim] using h

theorem Sim.mul_left {a b c : K} (h : Sim a b) (hc : c ≠ 0) : Sim (c * a) (c * b) := by
  unfold Sim at *
  rw [← mul_sub, norm_mul, norm_mul]
  exact mul_lt_mul_of_pos_left h (norm_pos_iff.2 hc)

theorem Sim.of_mul_left {a b c : K} (h : Sim (c * a) (c * b)) : Sim a b := by
  unfold Sim at *
  rw [← mul_sub, norm_mul, norm_mul] at h
  exact lt_of_mul_lt_mul_left h (norm_nonneg _)

variable [IsUltrametricDist K]

theorem Sim.norm_eq {a b : K} (h : Sim a b) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) (ne_of_lt h)
  rwa [sub_add_cancel, max_eq_right (le_of_lt h)] at this

theorem Sim.symm {a b : K} (h : Sim a b) : Sim b a := by
  unfold Sim
  rw [norm_sub_rev, h.norm_eq]; exact h

theorem Sim.trans {a b c : K} (h : Sim a b) (h' : Sim b c) : Sim a c := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt (h'.norm_eq ▸ h) h')

end

theorem frobenius_teich (x : Flat p) : WittVector.frobenius (teichmuller p x) = teichmuller p (x ^ p) := by
  rw [frobenius_eq_map_frobenius, map_teichmuller, frobenius_def]

theorem res_T (x : Flat p) : res p (ainfToRobbaInterval p (teichmuller p x)) = ⟪x⟫ := rfl
theorem frob_T (x : Flat p) : frob p (ainfToRobbaInterval p (teichmuller p x)) = ⟪x ^ p⟫ := by rw [frob_toInterval, frobenius_teich]

theorem norm_res_le (b : ExtendedRobbaInterval p) : ‖res p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_left _ _
theorem norm_frob_le (b : ExtendedRobbaInterval p) : ‖frob p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_right _ _

theorem T_ne_zero {x : Flat p} (h : x ≠ 0) : ⟪x⟫ ≠ 0 :=
  ((isUnit_toInterval_teichmuller h).map (res p)).ne_zero

theorem ne_zero_of_T {x : Flat p} (h : ⟪x⟫ ≠ 0) : x ≠ 0 := by
  rintro rfl
  simp at h

theorem pFlat_ne_zero₄ : pF p ≠ 0 := by
  intro h
  have := tiltNorm_pFlat (p := p)
  rw [nrm_eq_zero.2 h] at this
  exact q_pos.ne this

theorem exists_dom {b : ExtendedRobbaInterval p} (h₁ : res p b ≠ 0) (h₂ : frob p b ≠ 0) : ∃ (k n n' : ℕ) (x x' : Flat p),
    (n = n' → x = x') ∧ Sim ((p * ⟪pF p⟫) ^ k * res p b) (p ^ n * ⟪x⟫) ∧
      Sim ((p * ⟪pF p ^ p⟫) ^ k * frob p b) (p ^ n' * ⟪x' ^ p⟫) := by
  have n₁ := norm_pos_iff.2 h₁
  have n₂ := norm_pos_iff.2 h₂
  obtain ⟨a, k, b', e, le⟩ := exists_fraction_norm_sub_le_robbaInterval b (η := min ‖res p b‖ ‖frob p b‖ / 2) (by positivity)
  have m₁ := min_le_left ‖res p b‖ ‖frob p b‖
  have m₂ := min_le_right ‖res p b‖ ‖frob p b‖
  have s₁ : Sim (res p b') (res p b) := by
    unfold Sim
    rw [norm_sub_rev, ← map_sub]
    linarith [norm_res_le (b - b')]
  have s₂ : Sim (frob p b') (frob p b) := by
    unfold Sim
    rw [norm_sub_rev, ← map_sub]
    linarith [norm_frob_le (b - b')]
  have e₁ : (p * ⟪pF p⟫) ^ k * res p b' = ainfToRobbaField p a := by
    have := congrArg (res p) e
    rw [map_mul, map_pow, map_mul, map_mul, map_natCast, map_natCast, res_T] at this
    exact this
  have e₂ : (p * ⟪pF p ^ p⟫) ^ k * frob p b' = ainfToRobbaField p (WittVector.frobenius a) := by
    have := congrArg (frob p) e
    rw [map_mul, map_pow, map_mul, map_mul, map_natCast, map_natCast, frob_T] at this
    exact this
  have t₁ := s₁.symm.mul_left (pow_ne_zero k (mul_ne_zero p_ne_zero (T_ne_zero pFlat_ne_zero₄)))
  have t₂ := s₂.symm.mul_left (pow_ne_zero k (mul_ne_zero p_ne_zero (T_ne_zero (pow_ne_zero p pFlat_ne_zero₄))))
  rw [e₁] at t₁
  rw [e₂] at t₂
  obtain ⟨n, hn⟩ := exists_dominant (a := a) (fun h => t₁.ne_zero (by rw [h, map_zero]))
  obtain ⟨n', hn'⟩ := exists_dominant (a := WittVector.frobenius a) (fun h => t₂.ne_zero (by rw [h, map_zero]))
  rw [coeff_frobenius_charP, map_pow (rt n')] at hn'
  rw [norm_sub_rev] at hn hn'
  exact ⟨k, n, n', rt n (a.coeff n), rt n' (a.coeff n'), fun h => by rw [h], t₁.trans (Sim.symm hn),
    t₂.trans (Sim.symm hn')⟩

theorem exists_dom_eq {b : ExtendedRobbaInterval p} (h₁ : res p b ≠ 0) (h₂ : frob p b ≠ 0) {y : Flat p}
    (h : ‖frob p b‖ = ‖⟪y⟫‖ * ‖res p b‖) : ∃ (k n : ℕ) (x : Flat p),
    Sim ((p * ⟪pF p⟫) ^ k * res p b) (p ^ n * ⟪x⟫) ∧
      Sim ((p * ⟪pF p ^ p⟫) ^ k * frob p b) (p ^ n * ⟪x ^ p⟫) ∧
        nrm (x ^ p * pF p ^ k) = nrm (x * (pF p ^ p) ^ k * y) := by
  obtain ⟨k, n, n', x, x', hx, s₁, s₂⟩ := exists_dom h₁ h₂
  have key : ‖(p : ExtendedRobbaField p) ^ (n' : ℤ) * ⟪x' ^ p * pF p ^ k⟫‖ = ‖(p : ExtendedRobbaField p) ^ (n : ℤ) * ⟪x * (pF p ^ p) ^ k * y⟫‖ := by
    have e₁ := s₁.norm_eq
    have e₂ := s₂.norm_eq
    rw [zpow_natCast, zpow_natCast, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, norm_mul, norm_mul (_ * _), norm_mul (_ * _), ← e₁, ← e₂,
      map_pow _ _ k, map_pow _ _ k, map_pow _ _ k, map_pow _ _ k]
    simp only [norm_mul, norm_pow, h, mul_pow]
    ring
  have := exponent_eq (mul_ne_zero (ne_zero_of_T (right_ne_zero_of_mul s₂.ne_zero))
    (pow_ne_zero k pFlat_ne_zero₄)) key
  obtain ⟨e, hn⟩ := this
  obtain rfl : n = n' := by exact_mod_cast e.symm
  obtain rfl := hx rfl
  exact ⟨k, n, x, s₁, s₂, hn⟩

theorem isUnit_of_norm {b : ExtendedRobbaInterval p} (h₁ : res p b ≠ 0) (h₂ : frob p b ≠ 0) {y : Flat p}
    (h : ‖frob p b‖ = ‖⟪y⟫‖ * ‖res p b‖) : IsUnit b := by
  obtain ⟨k, n, x, s₁, s₂, -⟩ := exists_dom_eq h₁ h₂ h
  have hp : IsUnit (p : ExtendedRobbaInterval p) := by
    have : IsUnit (p : ℚ_[p]) := IsUnit.mk0 _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    simpa using this.map (algebraMap ℚ_[p] (ExtendedRobbaInterval p))
  have hu : IsUnit ((p : ExtendedRobbaInterval p) ^ n * ainfToRobbaInterval p (teichmuller p x)) :=
    (hp.pow n).mul (isUnit_toInterval_teichmuller (ne_zero_of_T (right_ne_zero_of_mul s₁.ne_zero)))
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨c, -, hc⟩ := exists_inv_mem (S := ⊤) (by simp) (b := ((p : ExtendedRobbaInterval p) * ainfToRobbaInterval p (teichmuller p (pF p))) ^ k * b) hv
    trivial trivial
    (by simp only [map_sub, map_mul, map_pow (res p), map_natCast, res_T]; exact s₁)
    (by simp only [map_sub, map_mul, map_pow (frob p), map_natCast, frob_T]; exact s₂)
  exact IsUnit.of_mul_eq_one (((p : ExtendedRobbaInterval p) * ainfToRobbaInterval p (teichmuller p (pF p))) ^ k * c) (by rw [← hc]; ring)

theorem norm_T_natCast_sub (a : ℕ) : ‖⟪(a : Flat p)⟫ - a‖ < 1 := by
  obtain ⟨b, hb, -⟩ := exists_eq_teichmuller_add (p := p) (a : Ainf p)
  have e : (a : Ainf p).coeff 0 = a := map_natCast (constantCoeff (p := p) (R := Flat p)) a
  rw [e] at hb
  have := congrArg (ainfToRobbaField p) hb
  rw [map_natCast, map_add, map_mul, map_natCast (ainfToRobbaField p) p] at this
  rw [norm_sub_rev, sub_eq_of_eq_add' this, norm_mul, norm_p_B]
  exact (mul_le_of_le_one_right q_pos.le (norm_toRobba_le_one b)).trans_lt q_lt_one

theorem nrm_one : nrm (1 : Flat p) = 1 := flat_isUnit_iff.1 isUnit_one

theorem exists_rat_sim {h : ExtendedRobbaInterval p} (s : Sim (frob p h) (res p h)) :
    ∃ c : ℚ_[p], Sim (res p h) (algebraMap ℚ_[p] (ExtendedRobbaField p) c) := by
  obtain ⟨k, n, x, s₁, s₂, hn⟩ := exists_dom_eq s.ne_zero s.symm.ne_zero (y := 1) (by simp [s.norm_eq])
  have hx : x ≠ 0 := ne_zero_of_T (right_ne_zero_of_mul s₁.ne_zero)
  have hπ : pF p ^ k ≠ 0 := pow_ne_zero k pFlat_ne_zero₄
  have px : 0 < nrm x := (nrm_nonneg x).lt_of_ne' (mt nrm_eq_zero.1 hx)
  have pπ : 0 < nrm (pF p ^ k) := (nrm_nonneg _).lt_of_ne' (mt nrm_eq_zero.1 hπ)
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 + 1 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  have hx' : nrm x = nrm (pF p ^ k) := by
    rw [mul_one, ← pow_mul, mul_comm p k, pow_mul, nrm_mul, nrm_mul, nrm_pow x, nrm_pow (pF p ^ k)] at hn
    generalize nrm x = u at *
    generalize nrm (pF p ^ k) = v at *
    have : u ^ (m + 1) = v ^ (m + 1) := by
      have e : u ^ p = u ^ (m + 1) * u := by rw [← pow_succ, ← hm]
      have e' : v ^ p = v ^ (m + 1) * v := by rw [← pow_succ, ← hm]
      rw [e, e'] at hn
      apply mul_right_cancel₀ (mul_pos px pπ).ne'
      linarith
    exact (pow_left_inj₀ px.le pπ.le (by omega)).1 this
  obtain ⟨z, rfl⟩ := flat_dvd_iff.2 hx'.le
  have hz : nrm z = 1 := by
    rw [nrm_mul] at hx'
    exact mul_left_cancel₀ pπ.ne' (hx'.trans (mul_one _).symm)
  have t₁ : Sim (p ^ k * res p h) (p ^ n * ⟪z⟫) := by
    apply Sim.of_mul_left (c := ⟪pF p⟫ ^ k)
    convert s₁ using 1
    · ring
    · simp only [map_mul, map_pow]; ring
  have t₂ : Sim (p ^ k * frob p h) (p ^ n * ⟪z ^ p⟫) := by
    apply Sim.of_mul_left (c := ⟪pF p ^ p⟫ ^ k)
    convert s₂ using 1
    · ring
    · simp only [map_mul, map_pow]; ring
  have t₃ : Sim ⟪z⟫ ⟪z ^ p⟫ :=
    ((t₁.symm.trans (s.symm.mul_left (pow_ne_zero k p_ne_zero))).trans t₂).of_mul_left
  have t₄ : nrm (z ^ p - z) < 1 := by
    have := norm_teichmuller_sub_lt_iff.1 (show ‖⟪z ^ p⟫ - ⟪z⟫‖ < ‖⟪z ^ p⟫‖ by rw [norm_sub_rev]; exact t₃)
    rwa [nrm_pow, hz, one_pow] at this
  obtain ⟨a, ha⟩ := exists_natCast_near t₄
  have nz : ‖⟪z⟫‖ = 1 := by rw [norm_toRobba_teichmuller, hz, Real.one_rpow]
  have t₅ : Sim ⟪(a : Flat p)⟫ ⟪z⟫ := by
    have := norm_teichmuller_sub_lt_iff.2 (ha.trans_eq hz.symm)
    rwa [norm_sub_rev] at this
  have t₆ : Sim (a : ExtendedRobbaField p) ⟪(a : Flat p)⟫ := by
    unfold Sim
    rw [t₅.norm_eq, nz, norm_sub_rev]
    exact norm_T_natCast_sub a
  refine ⟨p ^ n * a / p ^ k, Sim.of_mul_left (c := (p : ExtendedRobbaField p) ^ k) ?_⟩
  have := t₁.trans ((t₆.trans t₅).symm.mul_left (pow_ne_zero n p_ne_zero))
  convert this using 1
  have := pow_ne_zero k (p_ne_zero (p := p))
  simp only [map_div₀, map_mul, map_pow, map_natCast]
  field_simp

theorem exists_rat_step {h : ExtendedRobbaInterval p} (lt : ‖res p h - frob p h‖ < ‖h‖) :
    ∃ c : ℚ_[p], ‖c‖ = ‖h‖ ∧ ‖h - algebraMap ℚ_[p] (ExtendedRobbaInterval p) c‖ < ‖h‖ := by
  have s : Sim (frob p h) (res p h) := by
    rw [norm_robbaInterval_eq_max] at lt
    rcases lt_max_iff.1 lt with l | l
    · rwa [norm_sub_rev] at l
    · exact Sim.symm l
  obtain ⟨c, hc⟩ := exists_rat_sim s
  have e : ‖h‖ = ‖algebraMap ℚ_[p] (ExtendedRobbaField p) c‖ := by rw [norm_robbaInterval_eq_max, s.norm_eq, max_self, hc.norm_eq]
  refine ⟨c, by rw [e, norm_algebraMap'], ?_⟩
  rw [e, norm_robbaInterval_eq_max, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]
  exact max_lt hc (s.trans hc)

theorem padic_discrete {a b : ℚ_[p]} (h : ‖a‖ < ‖b‖) : ‖a‖ * p ≤ ‖b‖ := by
  have hb : b ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  rw [Padic.norm_eq_zpow_neg_valuation hb] at h ⊢
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one a (-b.valuation - 1)).2 (by rwa [sub_add_cancel])
  rw [zpow_sub_one₀ p_pos.ne', ← div_eq_mul_inv] at this
  exact (le_div_iff₀ p_pos).1 this

theorem exists_rat_near_of_le {δ : ℝ} (m : ℕ) : ∀ h : ExtendedRobbaInterval p, ‖h‖ ≤ δ * p ^ m → ‖res p h - frob p h‖ ≤ δ →
    ∃ c : ℚ_[p], ‖h - algebraMap ℚ_[p] (ExtendedRobbaInterval p) c‖ ≤ δ := by
  induction m with
  | zero => exact fun h le _ => ⟨0, by simpa using le⟩
  | succ m ih =>
    intro h le le'
    rcases le_or_gt ‖h‖ δ with l | l
    · exact ⟨0, by simpa using l⟩
    obtain ⟨c, e, lt⟩ := exists_rat_step (le'.trans_lt l)
    rcases le_or_gt ‖h - algebraMap ℚ_[p] (ExtendedRobbaInterval p) c‖ δ with l' | l'
    · exact ⟨c, l'⟩
    have le'' : ‖res p (h - algebraMap ℚ_[p] (ExtendedRobbaInterval p) c) - frob p (h - algebraMap ℚ_[p] (ExtendedRobbaInterval p) c)‖ ≤ δ := by
      rwa [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_sub_sub_cancel_right]
    obtain ⟨c', e', -⟩ := exists_rat_step (le''.trans_lt l')
    have := padic_discrete (a := c') (b := c) (by rwa [e, e'])
    rw [e, e'] at this
    obtain ⟨d, hd⟩ := ih _ (le_of_mul_le_mul_right (this.trans (le.trans_eq (by ring))) p_pos) le''
    exact ⟨c + d, by rwa [map_add, ← sub_sub]⟩

theorem exists_norm_toInterval_teichmuller_sub_le {η : ℝ} (pos : 0 < η) : ∃ δ > 0, ∀ x y : Flat p, nrm (x - y) ≤ δ →
    ‖ainfToRobbaInterval p (teichmuller p x) - ainfToRobbaInterval p (teichmuller p y)‖ ≤ η := by
  obtain ⟨δ, hδ, h⟩ := exists_teichmuller_near (p := p) pos
  refine ⟨δ, hδ, fun x y le => ?_⟩
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, res_T, res_T, frob_T, frob_T]
  refine max_le (h _ _ le) (h _ _ ?_)
  rw [← sub_pow_char, nrm_pow]
  exact (pow_le_of_le_one (nrm_nonneg _) (nrm_le_one _) (Fact.out : p.Prime).ne_zero).trans le

theorem nrm_pow_sub_one_le (x : Flat p) (n : ℕ) : nrm (x ^ n - 1) ≤ nrm (x - 1) :=
  flat_dvd_iff.1 (sub_one_dvd_pow_sub_one x n)

theorem root_zero₃ (x : Flat p) : rt 0 x = x := by simpa using root_pow₂ 0 x

end DeRhamLocal.PeriodAux
