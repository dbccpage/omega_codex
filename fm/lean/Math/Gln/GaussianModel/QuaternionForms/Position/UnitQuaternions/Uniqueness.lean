import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.NewtonianPotential

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set Filter Topology Function Spin
open scoped ENNReal
variable {H K : Subgroup S3} [IsClosed (H : Set S3)] [IsClosed (K : Set S3)] {p q p' q' : S3} {a : ℍ} {r : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Spin.lintegral_ne_top (ne : a ≠ 0) (b : ℍ) : ∫⁻ q, newton H a (b * q.1) ∂haarOn ⊤ ≠ ⊤ := by simp [lintegral_newton, newton_top, ne]

theorem ae_newton_lt_top (ne : a ≠ 0) (b : ℍ) : ∀ᵐ q ∂haarOn ⊤, newton H a (b * q.1) < ⊤ := ae_lt_top (by fun_prop) (lintegral_ne_top ne b)

theorem integrable_newton (ne : a ≠ 0) (b : ℍ) : Integrable (fun q : S3 => (newton H a (b * q.1)).toReal) (haarOn ⊤) :=
  integrable_toReal_of_lintegral_ne_top (Measurable.aemeasurable (by fun_prop)) (lintegral_ne_top ne b)

theorem integral_spinChar_newton (z : 0 ≤ r) (l : r ≤ 1) (n : ℕ) (p : S3) :
    ∫ q, spinChar n (p * q) * (newton H 1 (r • q.1)).toReal ∂haarOn ⊤ = r ^ n * spinCoeff H n p / (n + 1) := by
  have key {r : ℝ} (l : |r| < 1) : ∫ q, spinChar n (p * q) * (newton H 1 (r • q.1)).toReal ∂haarOn ⊤ = r ^ n * spinCoeff H n p / (n + 1) := by
    simp only [toReal_newton (newton_one_ne_top l _), smul_mul_assoc, mul_div_right_comm]
    refine integral_mean (f := fun q => (‖1 - r • q.1‖ ^ 2)⁻¹) (.inv₀ (by fun_prop) fun q => ?_) (fun p => ?_) p
    · simpa [newton_bot] using newton_one_ne_top (H := ⊥) l q
    have := hasSum_integral (H := ⊤) (f := fun q => spinChar n (p * q)) (by fun_prop) l 1
    simp only [one_mul, mul_comm _ (spinChar n (p * _)), integral_spinChar_conv] at this
    rw [this.unique (hasSum_single n fun m k => by simp [k.symm])]; simp; ring
  obtain l | rfl := l.lt_or_eq; · exact key (by rwa [abs_of_nonneg z])
  have near := Ioo_mem_nhdsLT (two_inv_lt_one (α := ℝ))
  have fin : ∀ᵐ q ∂haarOn ⊤, newton H 1 q.1 < ⊤ := by simpa using ae_newton_lt_top (H := H) one_ne_zero 1
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] (1 : ℝ)) (g := fun r => r ^ n * spinCoeff H n p / (n + 1))
    (tendsto_integral_filter_of_dominated_convergence (F := fun (r : ℝ) q => spinChar n (p * q) * (newton H 1 (r • q.1)).toReal) _
      (.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) ?_ (((integrable_newton (H := H) one_ne_zero 1).const_mul 2).const_mul (n + 1)) ?_)
    (Continuous.continuousWithinAt (by fun_prop)) (mem_of_superset near fun r m => key (abs_lt.2 ⟨by linarith [m.1], m.2⟩))
  · filter_upwards [near] with r m
    filter_upwards [fin] with q f
    have := ENNReal.toReal_mono f.ne (newton_smul_smul_le (by simp) 1 r)
    rw [ENNReal.toReal_ofReal_mul _ _ (by linarith [m.1]), one_smul] at this
    grw [norm_mul, Real.norm_eq_abs, abs_spinChar_le, Real.norm_of_nonneg ENNReal.toReal_nonneg, one_mul]
    gcongr; nlinarith [m.1, (newton H 1 (r • q.1)).toReal_nonneg]
  · exact fin.mono fun q f => ((ENNReal.tendsto_toReal (by simpa using f.ne)).comp (continuous_newton_smul 1 q.1).continuousWithinAt).const_mul _

theorem Spin.integrable_conductor (n : ℕ) : Integrable (fun q => (n + 1 - spinChar n q) / ‖1 - q.1‖ ^ 2) (haarOn ⊤) ∧
    ∫ q, (n + 1 - spinChar n q) / ‖1 - q.1‖ ^ 2 ∂haarOn ⊤ = (n : ℝ) := by
  have e n : ∫ q, spinChar n q / ‖1 - q.1‖ ^ 2 ∂haarOn ⊤ = 1 := by
    simpa [newton_bot, div_eq_mul_inv, Nat.cast_add_one_ne_zero] using integral_spinChar_newton (H := ⊥) zero_le_one le_rfl n 1
  have i n := integrable_of_integral_eq_one (e n)
  rw [show (fun q => (n + 1 - spinChar n q) / ‖1 - q.1‖ ^ 2) = fun q => (n + 1) * (spinChar 0 q / ‖1 - q.1‖ ^ 2) - spinChar n q / ‖1 - q.1‖ ^ 2 by
    ext; rw [spinChar_zero]; ring]
  exact ⟨((i 0).const_mul _).sub (i n), by rw [integral_sub ((i 0).const_mul _) (i n), integral_const_mul, e, e]; ring⟩

theorem spin_conductor (n : ℕ) : ∫ q, (n + 1 - spinChar n q) / ‖1 - q.1‖ ^ 2 ∂haarOn ⊤ = (n : ℝ) := (integrable_conductor n).2

theorem spin_conductor' (n : ℕ) : ∫⁻ q, .ofReal (n + 1 - spinChar n q) * newton ⊥ 1 q.1 ∂haarOn ⊤ = n := by
  rw [← ENNReal.ofReal_natCast]
  conv_rhs => rw [← spin_conductor n]
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_conductor n).1 (ae_of_all _ fun q => div_nonneg (sub_nonneg.2 (abs_le.1 (abs_spinChar_le n q)).2) (sq_nonneg _))]
  refine lintegral_congr_ae ((ae_newton_lt_top (H := ⊥) one_ne_zero 1).mono fun q l => ?_)
  beta_reduce
  rw [newton_bot, inv_enorm_sq (by simpa [newton_bot] using l.ne), ← ENNReal.ofReal_mul' (by positivity), div_eq_mul_inv]

theorem Spin.expansion_unique {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {f : ℕ → G → E} {g : G} {C : ℝ}
    (c : ∀ m, Continuous (f m)) (bd : ∀ m x, ‖f m x‖ ≤ C * (m + 1)) (z : 0 < r) (l : r < 1)
    (e : ∀ᶠ n : ℕ in atTop, HasSum (fun m => (r ^ n) ^ m • f m (g ^ n)) 0) (m : ℕ) (k : ℤ) : f m (g ^ k) = 0 := by
  induction m using Nat.strong_induction_on generalizing k with | _ m ih
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one z.le l
  have : Tendsto (fun n : ℕ => f m (g ^ n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => C * (m + 2) * r ^ n / (1 - r ^ n) ^ 2) ?_
      (((t.const_mul _).div ((t.const_sub 1).pow 2) (by simp)).trans (by simp))
    filter_upwards [e, t.eventually_lt_const one_pos] with n h l
    have := remainder (by positivity) l (bd · _) h (m + 1)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i k => by rw [← zpow_natCast g, ih i (by simpa using k), smul_zero], zero_add, zero_sub, norm_neg,
      norm_smul_of_nonneg (by positivity)] at this
    exact le_of_mul_le_mul_left (this.trans_eq (by push_cast; ring)) (by positivity)
  exact eq_of_nhds_neBot (((mapClusterPt_self_zpow_atTop_pow g k).continuousAt_comp (c m).continuousAt).clusterPt.mono this)

theorem spinCoeff_eq_of_newton_eq (z : 0 < r) (l : r < 1)
    (e : ∀ᶠ n : ℕ in atTop, newton H 1 (r ^ n • (p * q ^ n).1) = newton K 1 (r ^ n • (p' * q' ^ n).1)) (m : ℕ) :
    spinCoeff H m p = spinCoeff K m p' := by
  refine sub_eq_zero.1 (.trans (by simp) (expansion_unique (f := fun m (x : S3 × S3) => spinCoeff H m (p * x.1) - spinCoeff K m (p' * x.2))
    (g := (q, q')) (C := 2) (by fun_prop) (fun m x => ?_) z l ?_ m 0))
  · exact (abs_sub ..).trans ((add_le_add (abs_spinCoeff_le ..) (abs_spinCoeff_le ..)).trans (two_mul _).ge)
  filter_upwards [e, eventually_ne_atTop 0] with n e ne
  have l : |r ^ n| < 1 := by simpa [abs_of_pos z] using pow_lt_one₀ z.le l ne
  simpa only [e, sub_self, smul_eq_mul, mul_sub, Prod.pow_mk] using (hasSum_newton H l (p * q ^ n)).sub (hasSum_newton K l (p' * q' ^ n))

theorem newton_eq_of_spinCoeff_eq (e : ∀ m, spinCoeff H m p = spinCoeff K m p') (s : ℝ) : newton H 1 (s • p.1) = newton K 1 (s • p'.1) := by
  have k : EqOn (fun s : ℝ => newton H 1 (s • p.1)) (fun s => newton K 1 (s • p'.1)) (Ioo (-1) 1) := fun s m =>
    have l := abs_lt.2 m
    (newton_of_hasSum l (by simpa only [e] using hasSum_newton K l p')).trans (newton_of_hasSum l (hasSum_newton K l p')).symm
  replace k := k.closure (by fun_prop) (by fun_prop)
  rw [closure_Ioo (by norm_num)] at k
  obtain l | l := le_or_gt |s| 1; · exact k (abs_le.1 l)
  have n : s ≠ 0 := abs_pos.1 (by linarith)
  rw [newton_one_kelvin n, newton_one_kelvin n]
  exact congrArg _ (k (abs_le.1 (by simpa using inv_le_one_of_one_le₀ l.le)))

theorem Spin.newton_one_eq_top : newton H 1 q.1 = ⊤ ↔ H ≠ ⊤ ∧ q ∈ H := by
  obtain rfl | n := eq_or_ne H ⊤; · simp [newton_top]
  rw [newton_comm, newton_eq_top_iff n]; simp [n, -Subtype.exists, Subtype.val_inj]

theorem eq_top_of_spinCoeff (e : ∀ m, spinCoeff H m 1 = spinCoeff ⊤ m 1) : H = ⊤ := by
  simpa only [one_smul, newton_one_eq_top, one_mem, and_true, ne_eq, eq_iff_iff, not_iff_not, iff_true] using congr($(newton_eq_of_spinCoeff_eq e 1) = ⊤)

theorem eq_top_of_newton_pow (z : 0 < r) (l : r < 1) (e : ∀ᶠ n : ℕ in atTop, newton H 1 (r ^ n • (q ^ n).1) = 1) : H = ⊤ :=
  eq_top_of_spinCoeff <| spinCoeff_eq_of_newton_eq (q := q) (q' := 1) z l <| e.mono fun n e => by
    rw [one_mul, e, newton_top_one (by simpa [abs_of_pos z] using pow_le_one₀ z.le l.le)]

theorem eq_top_of_newton_le_one (z : 0 < r) (l : r < 1) (e : newton H 1 (r • 1) ≤ 1) : H = ⊤ := eq_top_of_spinCoeff fun m => by
  obtain rfl | n := eq_or_ne 0 m; · simp
  have := (sum_le_hasSum {0, m} (fun i _ => mul_nonneg (by positivity) (spinCoeff_nonneg i)) (hasSum_newton H (by rwa [abs_of_pos z]) 1)).trans
    (ENNReal.toReal_mono (by simp) e)
  simp [Finset.sum_pair n, spinCoeff_top, n.symm] at this ⊢
  exact (nonpos_of_mul_nonpos_right this (by positivity)).antisymm (spinCoeff_nonneg m)

theorem eq_pin_of_newton_pow (z : 0 < r) (l : r < 1) (e : ∀ᶠ n : ℕ in atTop, newton H 1 (r ^ n • (q ^ n).1) = .ofReal (1 - (r ^ n) ^ 4)⁻¹) :
    ∃ g, H = conjBy g pin := by
  have k := spinCoeff_eq_of_newton_eq (H := H) (K := pin) (p := 1) (p' := 1) (q := q) (q' := 1) z l <| by
    filter_upwards [e, eventually_ne_atTop 0] with n e ne
    rw [one_mul, e, ← newton_pin_one (by simpa [abs_of_pos z] using pow_lt_one₀ z.le l ne)]; simp
  obtain f | ⟨g, rfl⟩ | h | rfl := classification H
  · have := Fintype.ofFinite H
    have N : (1 : ℝ) ≤ Fintype.card H := mod_cast Fintype.card_pos
    obtain ⟨s, b, l⟩ := exists_between (sub_lt_self 1 (by positivity : (0 : ℝ) < (Fintype.card H : ℝ)⁻¹))
    have z : 0 < s := by linarith [inv_le_one_of_one_le₀ N]
    have p := sub_pos.2 l
    have m : 1 - s ≤ 1 - s ^ 4 := by linarith [pow_le_of_le_one z.le l.le (n := 4) (by simp)]
    have : ENNReal.ofReal ((Fintype.card H : ℝ)⁻¹ * ((1 - s) ^ 2)⁻¹) ≤ newton H 1 (s • (1 : S3).1) := by
      grw [newton_finite, ← Finset.single_le_sum (by simp) (Finset.mem_univ 1), ENNReal.ofReal_mul (by simp), enorm_sq, smul_mul_assoc,
        ← Metric.unitSphere.coe_mul, norm_one_sub_sq, ENNReal.ofReal_inv_le, ENNReal.ofReal_inv_le]
      simp [sub_sq]
    rw [newton_eq_of_spinCoeff_eq k, Metric.unitSphere.coe_one, newton_pin_one (by rwa [abs_of_pos z]), ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 (by linarith))] at this
    replace := (mul_inv_le_iff₀ (by positivity)).1 (this.trans (inv_anti₀ p m))
    rw [sq, inv_mul_cancel_left₀ p.ne'] at this; linarith
  · simpa [spinCoeff_conjBy, spinCoeff_circle, spinCoeff_pin] using k 2
  · exact h
  · simpa [spinCoeff_top, spinCoeff_pin] using k 4

theorem newton_source (ne : r ≠ 0) (e : ∀ᵐ g ∂haarOn ⊤, newton H (r • g.1) p.1 = newton K (r • g.1) q.1) : H = K ∧ p⁻¹ * q ∈ H := by
  wlog z : 0 < r generalizing r
  · exact this (neg_ne_zero.2 ne) (((measurePreserving_mul_left _ (-1)).quasiMeasurePreserving.ae e).mono (by simp)) (by grind)
  replace e : ∀ᵐ g ∂haarOn ⊤, newton H 1 (r • (g * p).1) = newton K 1 (r • (g * q).1) :=
    ((Measure.measurePreserving_inv _).quasiMeasurePreserving.ae e).mono fun g e => by
      rwa [← one_smul ℝ p.1, ← one_smul ℝ q.1, newton_swap, newton_swap, inv_inv, one_smul] at e
  wlog l : r ≤ 1 generalizing r
  · exact this (inv_ne_zero ne) (by positivity) (e.mono fun g e => by simp only [newton_one_kelvin (inv_ne_zero ne), inv_inv, e])
      (inv_le_one_of_one_le₀ (by linarith))
  have key (H : Subgroup S3) [IsClosed (H : Set S3)] (p b n) :
      ∫ g, spinChar n (b * g) * (newton H 1 (r • (g * p).1)).toReal ∂haarOn ⊤ = r ^ n * spinCoeff H n (p⁻¹ * b) / (n + 1) := by
    rw [← integral_spinChar_newton z.le l, ← integral_mul_right_eq_self _ p⁻¹]
    simp only [← mul_assoc, inv_mul_cancel_right, spinChar_mul_comm n _ p⁻¹]
  have k b : H ≠ ⊤ ∧ p⁻¹ * b ∈ H ↔ K ≠ ⊤ ∧ q⁻¹ * b ∈ K := by
    rw [← newton_one_eq_top, ← newton_one_eq_top, ← one_smul ℝ (p⁻¹ * b).1, newton_eq_of_spinCoeff_eq (K := K) (p' := q⁻¹ * b) fun n => ?_, one_smul]
    simpa [ne, Nat.cast_add_one_ne_zero] using (key H p b n).symm.trans ((integral_congr_ae (e.mono fun g e => by simp only [e])).trans (key K q b n))
  have a := k p; have b := k q
  simp only [inv_mul_cancel, one_mem, and_true] at a b
  obtain rfl | n := eq_or_ne H ⊤; · simpa [eq_comm] using b
  refine ⟨Subgroup.ext fun h => ?_, (b.2 (a.1 n).1).2⟩
  simpa [n, (a.1 n).1, ← mul_assoc, K.mul_mem_cancel_left (a.1 n).2] using k (p * h)

end QuaternionForms
