import Gln.PadicHodgeTheory.DeRham.RobbaRings.Action
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.PadicLogarithm
import Gln.PadicHodgeTheory.DeRham.PeriodRings.DominantTerms

noncomputable section

namespace DeRhamLocal

open WittVector Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

def lg (x : Flat p) : ExtendedRobbaInterval p := padicBanachLog p (ainfToRobbaInterval p (teichmuller p x))

variable (p) in
def tI : ExtendedRobbaInterval p := lg (epsF p)

namespace PeriodAux

theorem lt_one {x : Flat p} (h : nrm (x - 1) ≤ 𝐪) : ‖ainfToRobbaInterval p (teichmuller p x) - 1‖ < 1 :=
  (norm_toInterval_teichmuller_sub_one_le h).trans_lt q_rad_lt_one

theorem lt_one_B {x : Flat p} (h : nrm (x - 1) ≤ 𝐪) : ‖ainfToRobbaField p (teichmuller p x) - 1‖ < 1 := by
  have := (norm_res_le _).trans_lt (lt_one h)
  rwa [map_sub, map_one] at this

theorem eps_zero : (eps p).1 0 = 1 := by simpa using (eps_prim (p := p) 0).pow_eq_one

theorem nrm_flat_le {y : Perfection (PadicAlgClIntegers₃ p) p} (h : (p : PadicAlgClIntegers₃ p) ∣ y.1 0 - 1) : nrm (flat y - 1) ≤ 𝐪 := by
  have := (nrm_le_iff_coeff (x := flat y - 1) (n := 0)).2 (by
    rw [map_sub, map_one, coeff_flat]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h))
  rwa [pow_zero, pow_one] at this

theorem norm_res_omega : ‖res p (ainfToRobbaInterval p (omega p))‖ = ‖ainfToRobbaField p (teichmuller p (pF p))‖ := by
  apply Sim.norm_eq
  rw [Sim, res_toInterval, omega, map_sub, map_natCast, sub_sub_cancel_left, norm_neg, norm_p_B, norm_toRobba_teichmuller, tiltNorm_pFlat]
  simpa using Real.rpow_lt_rpow_of_exponent_gt (q_pos (p := p)) q_lt_one (rad_lt_one (p := p))

theorem norm_frob_omega : ‖frob p (ainfToRobbaInterval p (omega p))‖ = ‖(p : ExtendedRobbaField p)‖ := by
  rw [← norm_neg (p : ExtendedRobbaField p)]
  apply Sim.norm_eq
  rw [Sim, omega, map_sub, map_sub, map_natCast, map_natCast, frob_T, sub_neg_eq_add, sub_add_cancel, norm_neg,
    norm_p_B, norm_toRobba_teichmuller, nrm_pow, tiltNorm_pFlat, ← Real.rpow_natCast, ← Real.rpow_mul q_pos.le]
  have : 1 < p * rad p := (inv_lt_iff_one_lt_mul₀' p_pos).1 inv_lt_rad
  simpa using Real.rpow_lt_rpow_of_exponent_gt (q_pos (p := p)) q_lt_one this

end PeriodAux

theorem frob_logTeichmuller {x : Flat p} (h : nrm (x - 1) ≤ 𝐪) : frob p (lg x) = p * res p (lg x) := by
  rw [lg, map_padicLog _ continuous_frob (PeriodAux.lt_one h), map_padicLog _ continuous_res (PeriodAux.lt_one h),
    PeriodAux.frob_T, PeriodAux.res_T, map_pow, map_pow, padicBanachLog_pow (PeriodAux.lt_one_B h)]

theorem thetaInterval_logTeichmuller {x : Flat p} (h : nrm (x - 1) ≤ 𝐪) : thetaI p (lg x) = padicBanachLog p (sharp p x) := by
  rw [lg, map_padicLog _ (AddMonoidHomClass.continuous_of_bound (thetaI p) 1 fun b => by simpa using norm_thetaI_le b)
    (PeriodAux.lt_one h), thetaInterval_toInterval, theta_teichmuller]

theorem robbaIntervalMap_logTeichmuller (e : Isom p) {x : Flat p} (h : nrm (x - 1) ≤ 𝐪) : robbaIntervalMap e (lg x) = lg (e.hom x) := by
  rw [lg, map_padicLog _ (continuous_robbaIntervalMap e) (PeriodAux.lt_one h), robbaIntervalMap_toInterval, map_teichmuller, lg]

theorem logTeichmuller_mul₂ {x y : Flat p} (hx : nrm (x - 1) ≤ 𝐪) (hy : nrm (y - 1) ≤ 𝐪) : lg (x * y) = lg x + lg y := by
  rw [lg, map_mul, map_mul, padicBanachLog_mul (PeriodAux.lt_one hx) (PeriodAux.lt_one hy), lg, lg]

theorem tiltNorm_epsFlat_sub_one_le : nrm (epsF p - 1) ≤ 𝐪 :=
  PeriodAux.nrm_flat_le (by simp [PeriodAux.eps_zero])

theorem nrm_flat_sub_one {y : Perfection (PadicAlgClIntegers₃ p) p} (h : (p : PadicAlgClIntegers₃ p) ∣ y.1 0 - 1) : nrm (flat y - 1) ≤ 𝐪 :=
  PeriodAux.nrm_flat_le h

theorem log_flat_eq_smul_period_t {y : Perfection (PadicAlgClIntegers₃ p) p} {κ : ℤ_[p]} (h : ∀ n, y.1 n = (eps p).1 n ^ κ.appr n) :
    lg (flat y) = (κ : ℚ_[p]) • tI p := by
  have hy : nrm (flat y - 1) ≤ 𝐪 := nrm_flat_sub_one (by simp [h 0, PeriodAux.eps_zero])
  refine eq_of_forall_dist_le fun η pos => ?_
  obtain ⟨δ, hδ, h₁⟩ := exists_norm_padicLog_sub_padicLog_le (p := p) (A := ExtendedRobbaInterval p) (PeriodAux.q_rad_lt_one (p := p)) pos
  obtain ⟨δ', hδ', h₂⟩ := PeriodAux.exists_norm_toInterval_teichmuller_sub_le (p := p) hδ
  have tpos : 0 < ‖tI p‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hδ' (div_pos pos tpos)) (PeriodAux.q_lt_one (p := p))
  have near : nrm (flat y - epsF p ^ κ.appr n) ≤ δ' := by
    have : nrm (flat y - epsF p ^ κ.appr n) ≤ 𝐪 ^ p ^ n := by
      rw [nrm_le_iff_coeff, map_sub, map_pow, epsF, coeff_flat, coeff_flat, h n, map_pow, sub_self]
    exact (this.trans (pow_le_pow_of_le_one PeriodAux.q_pos.le PeriodAux.q_lt_one.le
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)).trans (hn.le.trans (min_le_left _ _))
  have a₁ := h₁ _ _ (norm_toInterval_teichmuller_sub_one_le hy)
    (norm_toInterval_teichmuller_sub_one_le ((PeriodAux.nrm_pow_sub_one_le _ _).trans tiltNorm_epsFlat_sub_one_le)) (h₂ _ _ near)
  rw [map_pow, map_pow, padicBanachLog_pow (PeriodAux.lt_one tiltNorm_epsFlat_sub_one_le)] at a₁
  have a₂ : ‖(κ.appr n : ExtendedRobbaInterval p) * tI p - (κ : ℚ_[p]) • tI p‖ ≤ η := by
    have e : (κ : ℚ_[p]) • tI p - (κ.appr n : ExtendedRobbaInterval p) * tI p = ((κ - κ.appr n : ℤ_[p]) : ℚ_[p]) • tI p := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast, sub_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    have le := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (κ.appr_spec n)
    rw [zpow_neg, zpow_natCast, ← inv_pow] at le
    rw [norm_sub_rev, e, norm_smul, PadicInt.padic_norm_e_of_padicInt]
    have := (le_div_iff₀ tpos).1 (le.trans (hn.le.trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans this
  rw [← dist_eq_norm] at a₁ a₂
  exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le a₁ a₂)

theorem smul_period (g : PadicAbsoluteGaloisGroup₃ p) : g • tI p = (1 + cyclotomicCharSubOne g) • tI p := by
  have e : (Isom.gal g).hom (epsF p) =
      flat (Perfection.mapMonoidHom p (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (PadicAlgClIntegers₃ p) g).toMonoidHom (eps p)) :=
    Perfection.ext fun _ => rfl
  rw [smul_eq_robbaIntervalMap, tI, robbaIntervalMap_logTeichmuller _ tiltNorm_epsFlat_sub_one_le, e, log_flat_eq_smul_period_t (κ := chi p g) (smul_eps g), cyclotomicCharSubOne,
    add_sub_cancel, tI]

theorem res_period_ne_zero : res p (tI p) ≠ 0 := by
  intro h
  rw [tI, lg, map_padicLog _ continuous_res (PeriodAux.lt_one tiltNorm_epsFlat_sub_one_le), PeriodAux.res_T] at h
  obtain ⟨δ, hδ, h₁⟩ := exists_teichmuller_near (p := p) (pow_pos (PeriodAux.q_pos (p := p)) 2)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (PeriodAux.q_lt_one (p := p))
  have e : epsF p ^ p ^ n - 1 = (epsF p - 1) ^ p ^ n := by rw [sub_pow_char_pow, one_pow]
  have near : nrm (epsF p ^ p ^ n - 1) ≤ δ := by
    rw [e, nrm_pow]
    exact ((pow_le_pow_left₀ (nrm_nonneg _) tiltNorm_epsFlat_sub_one_le _).trans
      (pow_le_pow_of_le_one PeriodAux.q_pos.le PeriodAux.q_lt_one.le
        (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)).trans hn.le
  have a := h₁ _ _ near
  rw [map_one, map_one] at a
  have b := norm_padicBanachLog (p := p) a
  conv_lhs at b => rw [map_pow, map_pow, padicBanachLog_pow (PeriodAux.lt_one_B tiltNorm_epsFlat_sub_one_le), h, mul_zero, norm_zero]
  have c : teichmuller p (epsF p ^ p ^ n) = teichmuller p 1 :=
    toRobba_injective (by rw [map_one, map_one]; exact sub_eq_zero.1 (norm_eq_zero.1 b.symm))
  have d := congrArg (fun a : Ainf p => a.coeff 0) c
  simp only [teichmuller_coeff_zero] at d
  rw [d, sub_self] at e
  have f := tiltNorm_root_eps_sub_one (p := p) 0
  rw [PeriodAux.root_zero₃, pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero) |>.1 e.symm,
    nrm_eq_zero.2 rfl] at f
  exact (Real.rpow_pos_of_pos PeriodAux.q_pos _).ne f

theorem associated_period_omega : Associated (tI p) (ainfToRobbaInterval p (omega p)) := by
  have θ : thetaI p (tI p) = 0 := by
    have := sharp_root_flat (eps p) 0
    rw [PeriodAux.root_zero₃, PeriodAux.eps_zero, map_one] at this
    rw [tI, thetaInterval_logTeichmuller tiltNorm_epsFlat_sub_one_le, epsF, this, padicBanachLog_one]
  obtain ⟨u, hu⟩ := thetaI_eq_zero_iff.1 θ
  have r := res_period_ne_zero (p := p)
  have f : frob p (tI p) = p * res p (tI p) := frob_logTeichmuller tiltNorm_epsFlat_sub_one_le
  have f' : frob p (tI p) ≠ 0 := f ▸ mul_ne_zero PeriodAux.p_ne_zero r
  rw [hu, map_mul] at r f'
  have e := congrArg norm f
  rw [hu, map_mul, map_mul, norm_mul, norm_mul, norm_mul, PeriodAux.norm_res_omega, PeriodAux.norm_frob_omega] at e
  have := PeriodAux.isUnit_of_norm (right_ne_zero_of_mul r) (right_ne_zero_of_mul f')
    (mul_left_cancel₀ (norm_ne_zero_iff.2 PeriodAux.p_ne_zero) e)
  rw [hu]
  exact associated_mul_unit_left _ _ this

theorem exists_period_bound : ∃ c : ℕ, (∀ x : Flat p, nrm (x - 1) ≤ 𝐪 → ‖lg x‖ ≤ (p : ℝ) ^ c) ∧
    ‖(res p (tI p))⁻¹‖ ≤ (p : ℝ) ^ c ∧ ∀ b : ExtendedRobbaInterval p, ‖b‖ ≤ (p : ℝ) ^ c * ‖tI p * b‖ := by
  obtain ⟨C, hC⟩ := exists_norm_padicLog_le (p := p) (A := ExtendedRobbaInterval p) (PeriodAux.q_rad_lt_one (p := p))
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max C (max ‖(res p (tI p))⁻¹‖ ‖(frob p (tI p))⁻¹‖))
    (PeriodAux.one_lt_p (p := p))
  simp only [max_lt_iff] at hc
  have r := res_period_ne_zero (p := p)
  have f : frob p (tI p) ≠ 0 := by
    rw [tI, frob_logTeichmuller tiltNorm_epsFlat_sub_one_le]
    exact mul_ne_zero PeriodAux.p_ne_zero r
  refine ⟨c, fun x hx => (hC _ (norm_toInterval_teichmuller_sub_one_le hx)).trans hc.1.le, hc.2.1.le, fun b => ?_⟩
  rw [norm_robbaInterval_eq_max b]
  refine max_le ?_ ?_
  · rw [← inv_mul_cancel_left₀ r (res p b), norm_mul, ← map_mul]
    exact mul_le_mul hc.2.1.le (PeriodAux.norm_res_le _) (norm_nonneg _) (by positivity)
  · rw [← inv_mul_cancel_left₀ f (frob p b), norm_mul, ← map_mul]
    exact mul_le_mul hc.2.2.le (PeriodAux.norm_frob_le _) (norm_nonneg _) (by positivity)

theorem isClosed_period_pow_dvd (k : ℕ) : IsClosed {b : ExtendedRobbaInterval p | tI p ^ k ∣ b} := by
  obtain ⟨c, -, -, hc⟩ := exists_period_bound (p := p)
  have bound : ∀ (k : ℕ) (b : ExtendedRobbaInterval p), ‖b‖ ≤ ((p : ℝ) ^ c) ^ k * ‖tI p ^ k * b‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro b
      rw [pow_succ, pow_succ' (tI p), mul_assoc, mul_assoc]
      exact (ih b).trans (mul_le_mul_of_nonneg_left (hc _) (by positivity))
  have anti := AddMonoidHomClass.antilipschitz_of_bound (AddMonoidHom.mulLeft (tI p ^ k))
    (K := ((p : NNReal) ^ c) ^ k) fun b => by simpa using bound k b
  have := anti.isClosed_range (AddMonoidHomClass.uniformContinuous_of_bound _ ‖tI p ^ k‖ fun b => norm_mul_le _ _)
  convert this using 1
  ext b
  exact ⟨fun ⟨d, e⟩ => ⟨d, e.symm⟩, fun ⟨d, e⟩ => ⟨d, e.symm⟩⟩

theorem exists_rat_near {h : ExtendedRobbaInterval p} {δ : ℝ} (pos : 0 < δ) (le : ‖res p h - frob p h‖ ≤ δ) :
    ∃ c : ℚ_[p], ‖h - algebraMap ℚ_[p] (ExtendedRobbaInterval p) c‖ ≤ δ := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (‖h‖ / δ) (PeriodAux.one_lt_p (p := p))
  exact PeriodAux.exists_rat_near_of_le m h ((div_le_iff₀' pos).1 hm.le) le


end DeRhamLocal
