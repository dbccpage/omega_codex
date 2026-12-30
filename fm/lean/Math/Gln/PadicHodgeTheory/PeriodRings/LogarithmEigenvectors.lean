import Gln.PadicHodgeTheory.PeriodRings.ApproximateEigenbases
import Gln.PadicHodgeTheory.PeriodRings.NearlyVanishingEigenvectors

open WittVector
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

local notation "B" => BB p R C

theorem norm_sharp_pow_sub_one {η : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1) (m : ℕ) :
    ‖sharp p R C (η ^ m - 1)‖ < 1 := by
  obtain ⟨z, hz⟩ := sub_one_dvd_pow_sub_one η m
  rw [hz, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (norm_sharp_le z)

theorem teichmullerLog_pow₂ {η : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1) (m : ℕ) :
    lg p R C (η ^ m) = m * lg p R C η := by
  induction m with
  | zero => 
    have h1 : ‖sharp p R C (1 - 1)‖ < 1 := by simp [sharp_zero]
    simpa using teichmullerLog_mul h1 h1
  | succ m ih => rw [pow_succ, teichmullerLog_mul (norm_sharp_pow_sub_one h m) h, ih, Nat.cast_succ, add_one_mul]

theorem norm_teichmullerLog_le {η : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1)
    (h' : ‖ιb p R C (teichmuller p η) - 1‖ ≤ ‖(p : B)‖) : ‖lg p R C η‖ ≤ ‖(p : B)‖ := by
  have hp := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
  have hp1 := (norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C)).le
  refine le_of_tendsto' (tendsto_teichmullerLog h).norm fun n => ?_
  rw [norm_inv_p_pow_mul, div_le_iff₀ (pow_pos hp n), ← pow_succ']
  induction n with
  | zero => simpa using h'
  | succ n ih =>
    set x := ιb p R C (teichmuller p η) ^ p ^ n - 1 with hx
    have hxp : ‖x‖ ≤ ‖(p : B)‖ := ih.trans (pow_le_of_le_one hp.le hp1 n.succ_ne_zero)
    have e : ιb p R C (teichmuller p η) ^ p ^ (n + 1) - 1 = (1 + x) ^ p - 1 - p * x + p * x := by
      rw [hx, add_sub_cancel, ← pow_mul, pow_succ, sub_add_cancel]
    rw [e, pow_succ' _ (n + 1)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((norm_one_add_pow_sub (hxp.trans hp1) p).trans ?_) ?_)
    · rw [sq]
      gcongr
    · rw [norm_mul]
      gcongr

theorem eig_iff {h a b : ℕ} {x : B} : Eig h (a - b) x ↔ p ^ b * fr^[h] x = p ^ a * x := by
  rw [Eig, zpow_sub, zpow_natCast, zpow_natCast, mul_comm (_ ^ a), Units.val_mul, mul_assoc,
    Units.eq_inv_mul_iff_mul_eq]
  simp

theorem eig_nat {h a : ℕ} {x : B} : Eig h a x ↔ fr^[h] x = p ^ a * x := by
  simpa using eig_iff (h := h) (a := a) (b := 0) (x := x)

theorem eig_one {x : B} : Eig 1 1 x ↔ fr x = p * x := by
  simpa using eig_nat (h := 1) (a := 1) (x := x)

theorem Eig.of_one {x : B} (hx : Eig 1 1 x) (h : ℕ) : Eig h h x := by
  refine eig_nat.2 ?_
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_natCast, eig_one.1 hx, pow_succ,
      mul_assoc]

theorem tB_pow_dvd_of_eigenvector {h : ℕ} (hh : 0 < h) (N : ℕ) {a : ℤ} {x : B} (hx : Eig h a x)
    (hf : ∀ i < h, jB p R C (fr^[i] x) ∈ fil p R N) : tB p R C ^ N ∣ x := by
  induction N generalizing a x with
  | zero => simp
  | succ N ih =>
    obtain ⟨y, hy, rfl⟩ := hx.exists_eq_cyclotomicPeriod_mul hh fun i hi => fil_anti (by omega) (hf i hi)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih hy fun i hi => mem_fil_of_pow_mul (k := i) ?_)
    have := isDomain_deRhamPlus (p := p) (R := R) C
    have := hf i hi
    rw [iterate_map_mul, eig_nat.1 (eigenvector_cyclotomicPeriod i), mem_fil_iff_cyclotomicPeriod_pow_dvd (C := C), pow_succ', mul_right_comm,
      mul_comm _ (tB p R C), map_mul, mul_dvd_mul_iff_left toDeRham_t_ne_zero] at this
    simpa [mem_fil_iff_cyclotomicPeriod_pow_dvd (C := C)] using this

theorem eq_zero_of_lt {h a b : ℕ} {x : B} (hab : a < b) (hx : p ^ b * fr^[h] x = p ^ a * x) :
    x = 0 :=
  (eig_iff.2 hx).eq_zero (by omega)

theorem isInducing_cyclotomicPeriod_mul : Topology.IsInducing fun x => tB p R C * x :=
  (AddMonoidHomClass.antilipschitz_of_bound (AddMonoidHom.mulLeft (tB p R C))
    (K := ‖tB p R C‖₊⁻¹) fun x => by simp [period_tB_ne_zero]).isInducing (continuous_const_mul _)

variable {h : ℕ} (hh : 0 < h)

include hh

theorem exists_pow_eq_near_tiltValuation (s : PreTilt R p)
    (hs : (exists_tiltValuation p R C).choose (algebraMap _ _ (s ^ p ^ h - s)) < 1) :
    ∃ s', s' ^ p ^ h = s' ∧ (exists_tiltValuation p R C).choose (algebraMap _ _ (s - s')) < 1 := by
  simp only [(exists_tiltValuation p R C).choose_spec.2] at hs ⊢
  exact_mod_cast exists_pow_eq_near hh (by exact_mod_cast hs)

theorem exists_pow_mul_eq_of_frobenius_fixed {x : B} (hx : fr^[h] x = x) : ∃ k w, p ^ k * x = ιb p R C w := by
  obtain ⟨k, w, -, e⟩ := (eig_nat (a := 0).2 (by simpa using hx)).exists_of_zero hh
    (exists_pow_eq_near_tiltValuation hh)
  exact ⟨k, w, e⟩

theorem eventually_eq_pow_mul_of_frobenius_fixed (k : ℕ) :
    ∀ᶠ x : B in nhds 0, fr^[h] x = x → ∃ w, x = p ^ k * ιb p R C w := by
  filter_upwards [Metric.closedBall_mem_nhds 0 (pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) k)] with x hx e
  have e' : (p : B) ^ k * (((pB p _ _ ^ k)⁻¹ : (B)ˣ) * x) = x :=
    Units.mul_inv_cancel_left (pB p _ _ ^ k) x
  obtain ⟨w, -, hw⟩ := exists_of_fixed hh (exists_pow_eq_near_tiltValuation hh)
    (x := ((pB p _ _ ^ k)⁻¹ : (B)ˣ).1 * x)
    (mul_left_cancel₀ ((isUnit_p_gaussCompletion ..).pow k).ne_zero (by rw [← fr_iterate_p_mul, e', e])) (by
      rw [norm_inv_p_pow_mul]
      exact div_le_one_of_le₀ (mem_closedBall_zero_iff.1 hx) (by positivity))
  exact ⟨w, by rw [← e', hw]⟩

end PeriodRingTheory
