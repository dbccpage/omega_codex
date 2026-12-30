import Gln.PadicHodgeTheory.PeriodRings.Transcendence
import Gln.PadicHodgeTheory.PeriodRings.TiltValuation
import Gln.PadicHodgeTheory.PeriodRings.WittVectorGaussValuation

open WittVector Polynomial NNReal
noncomputable section
namespace PeriodRingTheory

theorem valuation_homogeneous {D : Type} [CommRing D] (w : Valuation D ℝ≥0) {c : ℕ → D} {n : ℕ}
    (hc : ∀ i, w (c i) ≤ 1) {x y : D} (h : w y < w x) :
    w (∑ i ∈ Finset.range n, c i * x ^ i * y ^ (n - i) + x ^ n) = w x ^ n := by
  rw [← map_pow]
  refine w.map_add_eq_of_lt_right (w.map_sum_lt (by simp [(zero_le.trans_lt h).ne']) fun i hi => ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
  rw [add_assoc, Nat.add_sub_cancel_left, map_mul, map_mul, map_pow, map_pow, map_pow, pow_add (w x)]
  have : 0 < w x := zero_le.trans_lt h
  calc _ ≤ 1 * w x ^ i * w y ^ (j + 1) := by gcongr; exact hc i
    _ < _ := by rw [one_mul]; gcongr

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C] (ρ : Set.Ioo (0 : ℝ≥0) 1)

local notation "B" => DeRhamPeriodRingPlus₂ p R
local notation "ι" => iota p R
local notation "ιP" => algebraMap (AinfP p R) (DeRhamPeriodRingPlus₂ p R)
local notation "Λ" => WittGaussValuation.gaussValuation (p := p) (And.left (Exists.choose_spec (exists_tiltValuation p R C)))

def gaussP : Valuation (AinfP p R) ℝ≥0 :=
  (Λ ρ).extendToLocalization (S := .powers (p : Ainf p R))
    (by rintro _ ⟨n, rfl⟩; simp [Ideal.primeCompl, ρ.2.1.ne']) _

theorem gaussP_map (a : Ainf p R) : gaussP C ρ (algebraMap _ (AinfP p R) a) = Λ ρ a :=
  Valuation.extendToLocalization_apply_map_apply ..

theorem gaussP_p : gaussP C ρ (p : AinfP p R) = ρ := by
  simpa using gaussP_map C ρ (p : Ainf p R)

theorem exists_gaussP (d : AinfP p R) : ∃ (j : ℕ) (a : Ainf p R),
    ι a = (p : B) ^ j * ιP d ∧ ∀ ρ, Λ ρ a = ρ.1 ^ j * gaussP C ρ d := by
  obtain ⟨⟨a, _, j, rfl⟩, h⟩ := IsLocalization.surj (.powers (p : Ainf p R)) d
  refine ⟨j, a, ?_, fun ρ => ?_⟩
  · simpa [mul_comm, iota] using congrArg ιP h.symm
  · rw [← gaussP_map, ← h]
    simp [mul_comm, gaussP_p]

theorem gauss_add_mul (a : PreTilt R p) (x : Ainf p R) :
    Λ ρ (teichmuller p a + x * p) = max ‖sharp p R C a‖₊ (ρ * Λ ρ x) := by
  rw [WittGaussValuation.gaussValuation_add_mul, (exists_tiltValuation p R C).choose_spec.2]

theorem gauss_le_one (a : Ainf p R) : Λ ρ a ≤ 1 :=
  WittGaussValuation.gaussSup_le_one (exists_tiltValuation p R C).choose_spec.1 ρ.2.2 a

theorem exists_gaussP_eq {d : AinfP p R} (h : gaussP C ρ d ≠ 0) :
    ∃ (c : C) (n : ℤ), gaussP C ρ d = ‖c‖₊ * ρ.1 ^ n := by
  have key : ∀ N a, ρ.1 ^ N < Λ ρ a → ∃ (c : C) (n : ℕ), Λ ρ a = ‖c‖₊ * ρ.1 ^ n := by
    intro N
    induction N with
    | zero => exact fun a ha => absurd (gauss_le_one C ρ a) ha.not_ge
    | succ N ih =>
      intro a ha
      obtain ⟨b, x, rfl⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul a
      rw [gauss_add_mul] at ha ⊢
      rcases max_choice ‖sharp p R C b‖₊ (ρ * Λ ρ x) with e | e <;> rw [e] at ha ⊢
      · exact ⟨sharp p R C b, 0, by simp⟩
      · obtain ⟨c, n, hc⟩ := ih x (lt_of_mul_lt_mul_left (pow_succ' ρ.1 N ▸ ha) zero_le)
        exact ⟨c, n + 1, by rw [hc]; ring⟩
  obtain ⟨j, a, -, ha⟩ := exists_gaussP C d
  have h0 := ρ.2.1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (x := Λ ρ a) (by rw [ha]; positivity) ρ.2.2
  obtain ⟨c, n, hc⟩ := key N a hN
  refine ⟨c, n - j, ?_⟩
  rw [zpow_sub₀ h0.ne', ← mul_div_assoc, zpow_natCast, zpow_natCast, ← hc, ha]
  field_simp

variable {C ρ} {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p)
include hϖ

local notation "T" => elementT ϖ
local notation "S" => (⨅ m, PolynomialPlusFiltration T m : Subring B)

theorem gaussP_le (hρ : ‖(p : C)‖₊ ≤ ρ) {d : AinfP p R} {k : ℕ} {s : B} (hs : s ∈ S)
    (h : ιP d = p ^ k * s) : gaussP C ρ d ≤ ρ.1 ^ k := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  have : CharZero B := (thetaP p R C).charZero
  have key : ∀ j a, ∀ s ∈ S, ι a = p ^ j * s → Λ ρ a ≤ ρ.1 ^ j := by
    intro j
    induction j with
    | zero => exact fun a _ _ _ => by simpa using gauss_le_one C ρ a
    | succ j ih =>
      intro a s hs h
      obtain ⟨b, y, -, rfl⟩ := exists_eq_add_mul_of_mem_polynomialModFil hϖ (Subring.mem_iInf.1 hs 1)
      have hy : y ∈ S := Subring.mem_iInf.2 fun m => mem_polynomialModFil_of_mul hϖ
        ((add_mem_cancel_left (iota_mem_polynomialModFil ..)).1 (Subring.mem_iInf.1 hs _))
      obtain ⟨c, hc⟩ := exists_iota_eq_p_mul_T_mul hϖ (a := a - p ^ (j + 1) * b)
        (by simpa [thetaP_T_eq_zero hϖ, sub_eq_zero] using congrArg (thetaP p R C) h)
      have h1 := ih c y hy (mul_left_cancel₀ (mul_ne_zero (NeZero.ne (p : B)) (teichmuller_div_p_sub_one_ne_zero hϖ)) (by
        rw [← hc, map_sub, map_mul, map_pow, map_natCast, h]
        ring))
      rw [p_mul_tee_eq_teichmuller_sub_p, ← map_mul, (iota_injective C).eq_iff, sub_eq_iff_eq_add] at hc
      have h2 : Λ ρ (teichmuller p ϖ - p) ≤ ρ := Valuation.map_sub_le _
        (by simpa [(exists_tiltValuation p R C).choose_spec.2, hϖ] using hρ) (by simp)
      rw [hc]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, pow_succ']
        gcongr
      · simpa using mul_le_of_le_one_right' (gauss_le_one C ρ b)
  obtain ⟨j, a, ha, e⟩ := exists_gaussP C d
  have := key (j + k) a s hs (by rw [ha, h, pow_add, mul_assoc])
  rw [e, pow_add] at this
  exact le_of_mul_le_mul_left this (pow_pos ρ.2.1 _)

theorem exists_of_gauss_le (hρ : ‖(p : C)‖₊ = ρ) {j : ℕ} {a : Ainf p R} (h : Λ ρ a ≤ ρ.1 ^ j) :
    ∃ s ∈ S, ι a = p ^ j * s := by
  induction j generalizing a with
  | zero => exact ⟨ι a, Subring.mem_iInf.2 fun _ => iota_mem_polynomialModFil .., by simp⟩
  | succ j ih =>
    obtain ⟨b, x, rfl⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul a
    rw [gauss_add_mul, max_le_iff, pow_succ'] at h
    obtain ⟨s, hs, e⟩ := ih (le_of_mul_le_mul_left h.2 ρ.2.1)
    obtain ⟨c, rfl⟩ := dvd_of_norm_sharp_le (C := C) (x := b) (y := ϖ ^ (j + 1))
      (by rw [map_pow, hϖ, norm_pow, pow_succ']; exact_mod_cast hρ ▸ h.1)
    have e1 : ι (teichmuller p ϖ) = p * (T + 1) := by simp [mul_add, p_mul_tee_eq_teichmuller_sub_p]
    refine ⟨(T + 1) ^ (j + 1) * ι (teichmuller p c) + s, add_mem (Subring.mem_iInf.2 fun _ => mul_mem
      (pow_mem (add_mem (self_mem_polynomialModFil ..) (one_mem _)) _) (iota_mem_polynomialModFil ..)) hs, ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast, e, e1, mul_pow]
    ring

theorem exists_eq_add_pow_mul_of_mem_Acris {x : B} (hx : x ∈ Acris p R) (k : ℕ) :
    ∃ d : AinfP p R, ∃ s ∈ S, ιP d ∈ S ∧ x = ιP d + p ^ k * s := by
  obtain ⟨f, s, hs, rfl⟩ := exists_near_of_mem_Acris hϖ hx k
  have h : ιP (IsLocalization.Away.invSelf (p : Ainf p R)) = qp p R (p : ℚ_[p])⁻¹ :=
    left_inv_eq_right_inv (a := (p : B)) (by
      simpa [mul_comm] using congrArg ιP (IsLocalization.Away.mul_invSelf (p : Ainf p R))) p_mul_inv
  have e : ιP (f.eval₂ (algebraMap _ _) (IsLocalization.Away.invSelf (p : Ainf p R) *
      algebraMap _ _ (teichmuller p ϖ) - 1)) = f.eval₂ ι T := by
    rw [hom_eval₂, map_sub, map_mul, h, map_one]
    rfl
  exact ⟨_, s, hs, e ▸ Subring.mem_iInf.2 fun _ => eval_mem_polynomialModFil .., e ▸ rfl⟩

theorem exists_radius {b : B} (hb : b ∈ Acris p R) (h0 : b ≠ 0) :
    ∃ (r : ℝ) (ρ : Set.Ioo (0 : ℝ≥0) 1) (k : ℕ) (d : AinfP p R), Irrational r ∧
      ρ.1 = ‖(p : C)‖₊ ^ r ∧ ‖(p : C)‖₊ ≤ ρ ∧ ρ.1 ^ k < gaussP C ρ d ∧
      ∃ s ∈ S, b = ιP d + p ^ k * s := by
  have hq0 : 0 < ‖(p : C)‖₊ := nnnorm_pos.2 (NeZero.ne _)
  have hq1 : ‖(p : C)‖₊ < 1 := IsC.norm_p R
  let q : Set.Ioo (0 : ℝ≥0) 1 := ⟨_, hq0, hq1⟩
  choose d s hs _ e using exists_eq_add_pow_mul_of_mem_Acris hϖ hb
  choose j a ha hg using exists_gaussP (p := p) (R := R) C
  obtain ⟨k, hk⟩ : ∃ k, q.1 ^ (j (d k) + k) < Λ q (a (d k)) := by
    by_contra! h
    refine h0 (eq_zero_of_mem_polynomialModFil hϖ fun k m => ?_)
    obtain ⟨s', hs', e'⟩ := exists_of_gauss_le hϖ (ρ := q) rfl (h k)
    have hu : IsUnit ((p : B) ^ (j (d k) + k)) := (IsUnit.of_mul_eq_one _ p_mul_inv).pow _
    have e1 : (p : B) ^ k * qp p R (p : ℚ_[p])⁻¹ ^ k = 1 := by rw [← mul_pow, p_mul_inv, one_pow]
    convert Subring.mem_iInf.1 (add_mem hs' (hs k)) m
    refine hu.mul_left_cancel ?_
    linear_combination p ^ j (d k) * b * e1 + p ^ j (d k) * e k + e' - ha (d k)
  have hc : ContinuousAt (fun r : ℝ => (q.1 ^ r) ^ (j (d k) + k)) 1 :=
    (continuousAt_const.nnrpow continuousAt_id (.inl hq0.ne')).pow _
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt_const (by simpa using hk))
  obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn (show max 0 (1 - δ) < 1 by simp [hδ])
  rw [max_lt_iff] at h1
  have h3 : q.1 ≤ q.1 ^ r := by simpa using rpow_le_rpow_of_exponent_ge hq0 hq1.le h2.le
  let ρ : Set.Ioo (0 : ℝ≥0) 1 := ⟨q.1 ^ r, rpow_pos hq0, rpow_lt_one hq1 h1.1⟩
  refine ⟨r, ρ, k, d k, hr, rfl, h3, ?_, s k, hs k, e k⟩
  have := (h (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h1.2])).trans_le
    (WittGaussValuation.gaussValuation_mono _ (ρ₂ := ρ) h3 _)
  rw [hg, pow_add] at this
  exact lt_of_mul_lt_mul_left this zero_le

theorem exists_gaussP_le (hρ : ‖(p : C)‖₊ ≤ ρ) {z : B} (hz : (iota p R).IsIntegralElem z) :
    ∃ n : ℕ, ∀ (k : ℕ) (d d' : AinfP p R) (s s' : B), ιP d ∈ S → ιP d' ∈ S → s ∈ S → s' ∈ S →
      ιP d + p ^ k * s = z * (ιP d' + p ^ k * s') → gaussP C ρ d' < gaussP C ρ d →
        gaussP C ρ d ^ n ≤ ρ.1 ^ k := by
  obtain ⟨P, hP, h0⟩ := hz
  refine ⟨P.natDegree, fun k d d' s s' hd hd' hs hs' e h => ?_⟩
  let j : Ainf p R →+* S := (iota p R).codRestrict _ fun _ => Subring.mem_iInf.2 fun _ => iota_mem_polynomialModFil ..
  let F (x y : S) : S :=
    ∑ i ∈ Finset.range P.natDegree, j (P.coeff i) * x ^ i * y ^ (P.natDegree - i) + x ^ P.natDegree
  have h1 : F (⟨_, hd⟩ + p ^ k * ⟨s, hs⟩) (⟨_, hd'⟩ + p ^ k * ⟨s', hs'⟩) = 0 := by
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul] at h0
    apply Subtype.ext
    have := congrArg (· * (ιP d' + p ^ k * s') ^ P.natDegree) h0
    simp only [zero_mul, add_mul, Finset.sum_mul] at this
    simp only [F, j]
    push_cast
    rw [e, mul_pow, ← this]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    rw [← pow_mul_pow_sub _ (Finset.mem_range_le hi), RingHom.codRestrict_apply, mul_pow]
    ring
  obtain ⟨t, ht⟩ : (p : S) ^ k ∣ F ⟨_, hd⟩ ⟨_, hd'⟩ := by
    have h2 : Ideal.Quotient.mk (Ideal.span {(p : S) ^ k}) (p ^ k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    generalize (p : S) ^ k = t at h1 h2
    simpa [F, h2, -SubmonoidClass.mk_pow] using congrArg (Ideal.Quotient.mk (Ideal.span {t})) h1
  rw [← valuation_homogeneous _ (c := fun i => algebraMap _ _ (P.coeff i))
    (fun i => (gaussP_map C ρ _).trans_le (gauss_le_one C ρ _)) h]
  refine gaussP_le hϖ hρ t.2 ?_
  simpa [F, j, iota] using congrArg Subtype.val ht

omit hϖ in
theorem exists_near_pow {d : AinfP p R} {s : B} (hd : ιP d ∈ S) (hs : s ∈ S) (N k i : ℕ) :
    ιP (d ^ k * p ^ i) ∈ S ∧
      ∃ t ∈ S, ιP (d ^ k * p ^ i) + p ^ N * t = (ιP d + p ^ N * s) ^ k * p ^ i := by
  obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (⟨_, hd⟩ + p ^ N * ⟨s, hs⟩ : S) ⟨_, hd⟩ k
  have hp := pow_mem (natCast_mem S p) i
  refine ⟨by simpa using mul_mem (pow_mem hd k) hp, s * t * p ^ i,
    mul_mem (mul_mem hs t.2) hp, ?_⟩
  have := congrArg Subtype.val ht
  push_cast at this
  simp only [map_mul, map_pow, map_natCast]
  linear_combination -p ^ i * this

theorem exists_norm_eq_rpow {x z z' : B} (hx : toB p R x ∈ Bcris p R) {i j k : ℕ} (hk : k ≠ 0)
    (h : z * p ^ j = x ^ k * p ^ i) (hz : z * z' = 1) (hi : (iota p R).IsIntegralElem z)
    (hi' : (iota p R).IsIntegralElem z') : ∃ (r : ℝ) (c : C) (n : ℤ), Irrational r ∧
      ‖c‖ = ‖(p : C)‖ ^ (r * (j - i - k * n : ℤ)) := by
  obtain ⟨a, ha, b, hb, b0, e⟩ := exists_frac_of_mem_Bcris C hx
  rw [← map_mul, (IsFractionRing.injective _ _).eq_iff] at e
  obtain ⟨r, ρ, l, d, hr, hρ, hle, hd, s, hs, hbd⟩ := exists_radius hϖ hb b0
  obtain ⟨n, hn⟩ := exists_gaussP_le hϖ hle hi
  obtain ⟨n', hn'⟩ := exists_gaussP_le hϖ hle hi'
  have h0 := ρ.2.1
  have hd0 : 0 < gaussP C ρ d := zero_le.trans_lt hd
  set γ := gaussP C ρ d ^ k * ρ.1 ^ j with hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (x := min (γ ^ n) (γ ^ n')) (by positivity) ρ.2.2
  have hN' : ρ.1 ^ (l + N) < γ ^ n ∧ ρ.1 ^ (l + N) < γ ^ n' :=
    lt_min_iff.1 ((pow_le_pow_of_le_one zero_le ρ.2.2.le (by omega)).trans_lt hN)
  obtain ⟨da, sa, hsa, hda, ea⟩ := exists_eq_add_pow_mul_of_mem_Acris hϖ ha (l + N)
  obtain ⟨db, sb, hsb, hdb, eb⟩ := exists_eq_add_pow_mul_of_mem_Acris hϖ hb (l + N)
  have h1 : gaussP C ρ db = gaussP C ρ d := Valuation.map_eq_of_sub_lt _ ((gaussP_le hϖ hle
    (sub_mem hs (mul_mem (pow_mem (natCast_mem _ p) N) hsb))
      (by rw [map_sub]; linear_combination hbd - eb)).trans_lt hd)
  obtain ⟨hA, ta, hta, eA⟩ := exists_near_pow hda hsa (l + N) k i
  obtain ⟨hB, tb, htb, eB⟩ := exists_near_pow hdb hsb (l + N) k j
  have e1 : a ^ k * p ^ i = z * (b ^ k * p ^ j) := by
    rw [← e, mul_pow]
    linear_combination -b ^ k * h
  rw [ea, eb, ← eA, ← eB] at e1
  have h2 : gaussP C ρ (db ^ k * (p : AinfP p R) ^ j) = γ := by simp [h1, hγ, gaussP_p]
  have h3 : gaussP C ρ (da ^ k * (p : AinfP p R) ^ i) = γ := by
    rcases lt_trichotomy (gaussP C ρ (da ^ k * (p : AinfP p R) ^ i)) γ with h | h | h
    · have := hn' _ _ _ _ _ hB hA htb hta (by rw [e1, ← mul_assoc, mul_comm z', hz, one_mul])
      exact absurd (h2 ▸ this (h2 ▸ h)) hN'.2.not_ge
    · exact h
    · exact absurd ((pow_le_pow_left' h.le n).trans (hn _ _ _ _ _ hA hB hta htb e1 (h2 ▸ h)))
        hN'.1.not_ge
  rw [map_mul, map_pow, map_pow, gaussP_p] at h3
  obtain ⟨c, m, hc⟩ := exists_gaussP_eq C ρ (d := da) fun h => by
    simp [h, hk, hγ, hd0.ne', h0.ne'] at h3
  obtain ⟨c', m', hc'⟩ := exists_gaussP_eq C ρ hd0.ne'
  have hc0 : ‖c'‖₊ ≠ 0 := left_ne_zero_of_mul (hc' ▸ hd0.ne')
  refine ⟨r, (c / c') ^ k, m - m', hr, ?_⟩
  rw [Real.rpow_mul (norm_nonneg _), Real.rpow_intCast]
  have h4 : ‖(c / c') ^ k‖₊ = ρ.1 ^ (j - i - k * (m - m') : ℤ) := by
    rw [hγ, hc, hc', mul_pow, mul_pow] at h3
    rw [nnnorm_pow, nnnorm_div, div_pow, mul_sub, zpow_sub₀ h0.ne', zpow_sub₀ h0.ne',
      zpow_sub₀ h0.ne', zpow_mul', zpow_mul']
    simp only [zpow_natCast]
    field_simp
    linear_combination h3
  simpa [hρ] using congrArg NNReal.toReal h4

end PeriodRingTheory
