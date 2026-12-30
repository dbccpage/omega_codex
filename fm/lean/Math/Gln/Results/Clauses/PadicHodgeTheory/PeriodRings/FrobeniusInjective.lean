import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Statement

set_option autoImplicit false

noncomputable section

open PadicHodge
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring.AcrisFrobeniusInjective

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => algebraMap (Ainf p) (AinfP p)
local notation "ϖ" => tm (pb p)

def dividedPowerAinf (x : Ainf p) (n : ℕ) : AinfP p := ι x ^ n * (isUnit_factorial (p := p) n).unit⁻¹.val

theorem fac_dp (x : Ainf p) (n : ℕ) : n ! * dividedPowerAinf x n = ι x ^ n := by
  rw [dividedPowerAinf, mul_left_comm, IsUnit.mul_val_inv, mul_one]

theorem eq_dp {x : Ainf p} {n : ℕ} {y : AinfP p} (h : n ! * y = ι x ^ n) : y = dividedPowerAinf x n :=
  (isUnit_factorial n).mul_left_cancel (h.trans (fac_dp x n).symm)

theorem dp_zero (x : Ainf p) : dividedPowerAinf x 0 = 1 := (eq_dp (by simp)).symm

theorem dp_mul (x w : Ainf p) (n : ℕ) : dividedPowerAinf (x * w) n = (w ^ n) • dividedPowerAinf x n := by
  rw [dividedPowerAinf, dividedPowerAinf, Algebra.smul_def, map_mul, map_pow, mul_pow]; ring

theorem dp_add (x y : Ainf p) (n : ℕ) : dividedPowerAinf (x + y) n = ∑ i ∈ Finset.range (n + 1), dividedPowerAinf x i * dividedPowerAinf y (n - i) := by
  refine (eq_dp ?_).symm
  rw [map_add, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), ← fac_dp, ← fac_dp]
  push_cast; ring

theorem dp_dp (x : Ainf p) (m n : ℕ) : dividedPowerAinf x m * dividedPowerAinf x n = ((m + n).choose m : Ainf p) • dividedPowerAinf x (m + n) := by
  refine ((isUnit_factorial m).mul (isUnit_factorial n)).mul_left_cancel ?_
  have h := fac_dp x (m + n)
  rw [← Nat.add_choose_mul_factorial_mul_factorial, pow_add, ← fac_dp, ← fac_dp, ← Nat.choose_symm_add] at h
  rw [Algebra.smul_def, map_natCast]
  push_cast at h
  linear_combination -h

theorem ex_c (n : ℕ) : ∃ c : Ainf p, n ! * c = p ^ n := by
  obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) n
  exact ⟨algebraMap ℤ_[p] _ c, by simpa using congrArg (algebraMap ℤ_[p] (Ainf p)) hc⟩

theorem flip (T : Submodule (Ainf p) (AinfP p)) {x : Ainf p} (h : ∀ n, dividedPowerAinf x n ∈ T) (n : ℕ) : dividedPowerAinf ((p : Ainf p) - x) n ∈ T := by
  rw [show (p : Ainf p) - x = p + x * (-1) by ring, dp_add]
  refine T.sum_mem fun i _ => ?_
  obtain ⟨c, hc⟩ := ex_c (p := p) i
  have : ι c = dividedPowerAinf p i := eq_dp (by rw [← map_pow, ← hc, map_mul, map_natCast])
  rw [← this, ← Algebra.smul_def, dp_mul]
  exact T.smul_mem _ (T.smul_mem _ (h _))

theorem dp_mem (n : ℕ) : dividedPowerAinf ϖ n ∈ Acris0 p := by
  have := flip (Subalgebra.toSubmodule (Acris0 p)) (x := xi p) (fun n => Algebra.subset_adjoin ⟨_, θ_xi, n, fac_dp _ n⟩) n
  rwa [xi, sub_sub_cancel] at this

theorem mem_span {y : AinfP p} (hy : y ∈ Acris0 p) : y ∈ Submodule.span (Ainf p) (Set.range (dividedPowerAinf ϖ)) := by
  induction hy using Algebra.adjoin_induction with
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one, ← dp_zero ϖ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b =>
    have := Submodule.mul_mem_mul a b
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    simp only [dp_dp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | mem y hy =>
    obtain ⟨x, hx, n, hn⟩ := hy
    obtain ⟨w, rfl⟩ := (xi_dvd x).2 hx
    rw [eq_dp hn, dp_mul]
    exact Submodule.smul_mem _ _ (flip _ (x := ϖ) (fun n => Submodule.subset_span (Set.mem_range_self n)) n)

theorem dec {y : AinfP p} (hy : y ∈ Acris0 p) (N : ℕ) :
    ∃ s ∈ Acris0 p, ∃ a q, N ! * s = ι a ∧ y = s + ι ϖ ^ (N + 1) * q := by
  have := mem_span hy
  clear hy
  induction this using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, 0, 0, by simp, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨s, hs, a, q, e, rfl⟩ := a
    obtain ⟨s', hs', a', q', e', rfl⟩ := b
    exact ⟨s + s', add_mem hs hs', a + a', q + q', by rw [mul_add, e, e', map_add], by ring⟩
  | smul c x _ a =>
    obtain ⟨s, hs, a, q, e, rfl⟩ := a
    exact ⟨ι c * s, mul_mem (Subalgebra.algebraMap_mem _ _) hs, c * a, ι c * q, by rw [mul_left_comm, e, map_mul],
      by rw [Algebra.smul_def]; ring⟩
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rcases le_or_gt n N with h | h
    · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
      exact ⟨_, dp_mem n, c * ϖ ^ n, 0, by rw [hc, map_mul, map_pow, ← fac_dp, map_natCast]; push_cast; ring, by simp⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact ⟨0, zero_mem _, 0, ι ϖ ^ m * (isUnit_factorial (p := p) (N + m + 1)).unit⁻¹.val, by simp, by rw [dividedPowerAinf]; ring⟩

theorem dvd_of_dvd {b a : Ainf p} (hb : c0 b ≠ 0) {n : ℕ} (h : ι b ^ n ∣ ι a) : b ^ n ∣ a := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨c, r, hr⟩ := G.ainfP_exists_p_pow_mul_eq_algebraMap q
  have e : (p : Ainf p) ^ c * a = b ^ n * r := G.algebraMap_ainf_ainfP_injective (by
    simp only [map_mul, map_pow, map_natCast]; rw [hq, ← hr]; ring)
  obtain ⟨w, rfl⟩ := (A_Reg hb).pow_reg c n r ⟨a, e.symm⟩
  exact ⟨w, sub_eq_zero.1 ((A_Reg hb).eq_zero_of_pow_mul_eq_zero₃ c _ (by linear_combination e))⟩

theorem φA_bij : Function.Bijective (φA (p := p)) :=
  ⟨fun a b h => by rw [← ΨΦ 1 a, ← ΨΦ 1 b, ← Φ_eq, ← Φ_eq]; exact congrArg _ h, fun a => ⟨Ψ 1 a, (Φ_eq 1 _).trans (ΦΨ 1 a)⟩⟩

theorem φP_bij : Function.Bijective (extP (φA (p := p))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x h => ?_, fun x => ?_⟩
  · obtain ⟨n, r, e⟩ := G.ainfP_exists_p_pow_mul_eq_algebraMap x
    have := congrArg (extP φA) e
    rw [map_mul, h, mul_zero, ainfExtension_algebraMap, eq_comm, map_eq_zero_iff _ G.algebraMap_ainf_ainfP_injective, map_eq_zero_iff _ φA_bij.1] at this
    rw [this, map_zero] at e
    exact (G.isUnit_p_ainfP.pow n).mul_right_eq_zero.1 e
  · obtain ⟨n, r, e⟩ := G.ainfP_exists_p_pow_mul_eq_algebraMap x
    obtain ⟨r, rfl⟩ := φA_bij.2 r
    obtain ⟨y, hy⟩ := (G.isUnit_p_ainfP.pow n).dvd (a := ι r)
    refine ⟨y, (G.isUnit_p_ainfP.pow n).mul_left_cancel ?_⟩
    rw [e, ← ainfExtension_algebraMap, hy, map_mul, map_pow, map_natCast]

theorem dense (z : Acris p) (k : ℕ) : ∃ s y, z = cc p s + p ^ k * y := by
  obtain ⟨s, hs⟩ := isCpl_cc_span_p.dense z k
  obtain ⟨y, hy⟩ := mem_span_singleton_pow_iff_pow_dvd.1 hs
  rw [map_natCast] at hy
  exact ⟨s, y, by linear_combination hy⟩

theorem phi_inj : Function.Injective (extA (good_φ (p := p))) := by
  have hp := (Fact.out : p.Prime)
  refine (injective_iff_map_eq_zero _).2 fun z hz => C_haus fun k => ?_
  obtain ⟨s, y, rfl⟩ := dense z k
  obtain ⟨c, r, hr⟩ := G.ainfP_exists_p_pow_mul_eq_algebraMap s.1
  obtain ⟨N, hN⟩ : ∃ N, p ^ (c + k + 1) = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos _)).symm⟩
  obtain ⟨d, hd⟩ : p ^ c ∣ N ! := Nat.dvd_factorial (pow_pos hp.pos _)
    (Nat.lt_succ_iff.1 (hN ▸ Nat.pow_lt_pow_right hp.one_lt (by omega) : p ^ c < N + 1))
  obtain ⟨L, hL⟩ : ∃ L, L = p * (N + 1) := ⟨_, rfl⟩
  obtain ⟨y₀, y₁, e⟩ := dense y L
  have h1 : extA good_φ (cc p (s + p ^ k * y₀)) = p ^ (k + L) * -extA good_φ y₁ := by
    rw [e] at hz
    simp only [map_add, map_mul, map_pow, map_natCast] at hz ⊢
    linear_combination hz
  rw [extendAcris_completionMap, ← map_natCast (cc p)] at h1
  obtain ⟨w, hw⟩ := mem_span_singleton_pow_iff_pow_dvd.1 (isCpl_cc_span_p.mem _ (k + L) (mem_span_singleton_pow_iff_pow_dvd.2 ⟨_, h1⟩))
  have h2 : extP φA (s.1 + (p : AinfP p) ^ k * y₀.1) = p ^ (k + L) * w.1 := congrArg Subtype.val hw
  obtain ⟨s₁, -, a, q, e₁, e₂⟩ := dec w.2 L
  obtain ⟨u, hu⟩ := ex_c (p := p) L
  obtain ⟨a', ha⟩ := φA_bij.2 (u * a)
  obtain ⟨q', hq⟩ := φP_bij.2 ((p : AinfP p) ^ (k + L) * ι ϖ * q)
  have h3 : s.1 + p ^ k * y₀.1 = p ^ k * ι a' + ι ϖ ^ (N + 1) * q' := φP_bij.1 (by
    have := congrArg ι hu
    simp only [map_mul, map_pow, map_natCast] at this
    rw [h2, e₂, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ainfExtension_algebraMap, ainfExtension_algebraMap, ha, hq, frobenius_teichmuller_ainf₂, tiltTeichmuller_pow, map_pow,
      ← pow_mul, ← hL, map_mul, ← e₁]
    linear_combination (-(p : AinfP p) ^ k * s₁) * this)
  obtain ⟨s₂, m₂, a₂, q₂, e₃, e₄⟩ := dec (sub_mem y₀.2 ((Acris0 p).algebraMap_mem a')) N
  have h4 : N ! * (s.1 + p ^ k * s₂) = ι (d * r + p ^ k * a₂) := by
    simp only [map_add, map_mul, map_pow, map_natCast]
    rw [← hr, ← e₃, hd]; push_cast; ring
  obtain ⟨b, hb⟩ := dvd_of_dvd (b := ϖ) (by rw [coeffZero_teichmuller]; exact pFlat_ne_zero₇) (n := N + 1) (a := d * r + p ^ k * a₂)
    ⟨N ! * (q' - p ^ k * q₂), by rw [← h4]; linear_combination (N ! : AinfP p) * h3 - (N ! : AinfP p) * p ^ k * e₄⟩
  have h5 : s.1 + p ^ k * s₂ = p ^ (c + k + 1) * (dividedPowerAinf ϖ (N + 1) * ι b) := (isUnit_factorial N).mul_left_cancel (by
    rw [h4, hb, map_mul, map_pow, ← fac_dp, Nat.factorial_succ, ← hN]; push_cast; ring)
  have h6 : s = p ^ k * (p ^ (c + 1) * (⟨_, dp_mem (N + 1)⟩ * ac p b) - ⟨s₂, m₂⟩) := Subtype.ext (by
    change s.1 = p ^ k * (p ^ (c + 1) * (dividedPowerAinf ϖ (N + 1) * ι b) - s₂)
    linear_combination h5)
  rw [h6, map_mul, map_pow, map_natCast, ← mul_add]
  exact dvd_mul_right _ _

end MainClauses.ArithmeticGeometry.Ring.AcrisFrobeniusInjective
