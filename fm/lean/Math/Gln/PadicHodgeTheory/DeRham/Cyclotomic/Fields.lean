import Gln.PadicHodgeTheory.DeRham.PeriodRings.CyclotomicPeriod
import Gln.PadicHodgeTheory.DeRham.Cyclotomic.LaurentPolynomials

noncomputable section

namespace DeRhamLocal

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def CyclotomicTeichmullerInterval (n : ℕ) : ExtendedRobbaInterval p := ainfToRobbaInterval p (WittVector.teichmuller p (rt n (epsF p)))

variable (p) in
def CyclotomicTeichmullerRobba (n : ℕ) : ExtendedRobbaField p := res p (CyclotomicTeichmullerInterval p n)

variable (p) in
def CyclotomicLayerField₂ (n : ℕ) : Subalgebra ℚ_[p] (ExtendedRobbaField p) := (Algebra.adjoin ℚ_[p] {CyclotomicTeichmullerRobba p n, (CyclotomicTeichmullerRobba p n - 1)⁻¹}).topologicalClosure

variable (p) in
def CyclotomicLimitField : Subalgebra ℚ_[p] (ExtendedRobbaField p) :=
  (Algebra.adjoin ℚ_[p] (insert (CyclotomicTeichmullerRobba p 1 - 1)⁻¹ (Set.range (CyclotomicTeichmullerRobba p)))).topologicalClosure

variable (p) in
def LamInf : Subalgebra ℚ_[p] (ExtendedRobbaInterval p) :=
  (Algebra.adjoin ℚ_[p] (insert (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) (Set.range (CyclotomicTeichmullerInterval p)))).topologicalClosure

variable (p) in
def Lam (n : ℕ) : Subalgebra ℚ_[p] (ExtendedRobbaInterval p) := (CyclotomicLayerField₂ p (n + 1)).comap (res p) ⊓ (CyclotomicLayerField₂ p n).comap (frob p)

namespace CycloAux

theorem frobenius_teich (x : Flat p) :
    WittVector.frobenius (WittVector.teichmuller p x) = WittVector.teichmuller p (x ^ p) := by
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def]

theorem exists_teich_sub_one (x : Flat p) :
    ∃ b : Ainf p, WittVector.teichmuller p x - 1 - WittVector.teichmuller p (x - 1) = p * b := by
  obtain ⟨b, hb, -⟩ := exists_eq_teichmuller_add (WittVector.teichmuller p x - 1)
  have e : (WittVector.teichmuller p x - 1).coeff 0 = x - 1 := by
    have := map_sub (WittVector.constantCoeff (p := p)) (WittVector.teichmuller p x) 1
    simpa using this
  rw [e] at hb
  exact ⟨b, sub_eq_of_eq_add' hb⟩

theorem norm_toRobba_p_mul_le (b : Ainf p) : ‖ainfToRobbaField p (p * b)‖ ≤ 𝐪 := by
  rw [map_mul, map_natCast, norm_mul, norm_p_B]
  exact mul_le_of_le_one_right q_pos.le (norm_toRobba_le_one b)

theorem den_ge (n : ℕ) : (1 : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ n := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))

theorem norm_teich_pi (n : ℕ) : ‖ainfToRobbaField p (WittVector.teichmuller p (rt (n + 1) (epsF p) - 1))‖ =
    𝐪 ^ (rad p / (((p : ℝ) - 1) * (p : ℝ) ^ n)) := by
  rw [norm_toRobba_teichmuller, tiltNorm_root_eps_sub_one, ← Real.rpow_mul q_pos.le]
  congr 1
  have h1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.2 one_lt_p.ne'
  have h0 : (p : ℝ) ≠ 0 := (lt_trans one_pos one_lt_p).ne'
  field_simp
  ring

theorem q_lt_rpow (n : ℕ) : 𝐪 < 𝐪 ^ (rad p / (((p : ℝ) - 1) * (p : ℝ) ^ n)) := by
  have h := den_ge (p := p) n
  have := Real.rpow_lt_rpow_of_exponent_gt (q_pos (p := p)) q_lt_one
    ((div_lt_one (lt_of_lt_of_le one_pos h)).2 ((rad_lt_one (p := p)).trans_le h))
  rwa [Real.rpow_one] at this

theorem rpow_lt_one (n : ℕ) : 𝐪 ^ (rad p / (((p : ℝ) - 1) * (p : ℝ) ^ n)) < 1 :=
  Real.rpow_lt_one q_pos.le q_lt_one (div_pos (q_pos.trans inv_lt_rad) (lt_of_lt_of_le one_pos (den_ge n)))

theorem irrational_exp (n : ℕ) : Irrational (rad p / (((p : ℝ) - 1) * (p : ℝ) ^ n)) := by
  have h := den_ge (p := p) n
  have e : ((((p : ℤ) - 1) * (p : ℤ) ^ n : ℤ) : ℝ) = ((p : ℝ) - 1) * (p : ℝ) ^ n := by push_cast; rfl
  rw [← e] at h ⊢
  exact rad_irrational.div_intCast (by rintro h0; rw [h0] at h; norm_num at h)

theorem cyclotomicTeichmullerRobba_mem_layerField (n : ℕ) : CyclotomicTeichmullerRobba p n ∈ CyclotomicLayerField₂ p n :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))

theorem isClosed_cyclotomicLayerField (n : ℕ) : IsClosed (CyclotomicLayerField₂ p n : Set (ExtendedRobbaField p)) := Subalgebra.isClosed_topologicalClosure _

theorem coeff_smul_eps (g : PadicAbsoluteGaloisGroup₃ p) (m : ℕ) : PreTilt.coeff m (flatMap g (epsF p)) =
    Ideal.Quotient.mk _ ((eps p).1 m ^ (chi p g : ℤ_[p]).appr m) := by
  have := coeff_tiltMap (modMap p (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (PadicAlgClIntegers₃ p) g)) m (epsF p)
  rw [← smul_eps]
  refine this.trans ?_
  rw [epsF, coeff_flat]
  rfl

theorem smul_cyclotomicTeichmullerInterval (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) :
    g • CyclotomicTeichmullerInterval p n = ainfToRobbaInterval p (WittVector.teichmuller p (rt n (flatMap g (epsF p)))) := by
  rw [smul_eq_robbaIntervalMap, CyclotomicTeichmullerInterval, robbaIntervalMap_toInterval, WittVector.map_teichmuller, map_root₂]
  rfl

theorem res_smul (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : res p (g • b) = g • res p b := res_robbaIntervalMap _ b

theorem tendsto_pow_cyclotomicTeichmullerInterval (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) {N : ℕ → ℕ}
    (hN : ∀ k, (chi p g : ℤ_[p]) - N k ∈ Ideal.span {(p : ℤ_[p]) ^ k}) :
    Tendsto (fun k => CyclotomicTeichmullerInterval p n ^ N k) atTop (𝓝 (g • CyclotomicTeichmullerInterval p n)) := by
  rw [Metric.tendsto_atTop]
  intro η pos
  obtain ⟨δ, δ0, hδ⟩ := exists_teichmuller_near (p := p) (half_pos pos)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one δ0 (q_lt_one (p := p))
  refine ⟨m + n, fun k hk => ?_⟩
  have c : nrm (rt n (epsF p) ^ N k - rt n (flatMap g (epsF p))) ≤ 𝐪 ^ p ^ m := by
    rw [nrm_le_iff_coeff, map_sub, map_pow, coeff_root₂, coeff_root₂, coeff_smul_eps, epsF, coeff_flat, ← map_pow,
      sub_eq_zero]
    congr 1
    have := PadicInt.zmod_congr_of_sub_mem_span (m + n) _ _ _
      (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hk) (hN k)) (PadicInt.appr_spec _ _)
    exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 this) (eps_prim (m + n)).pow_eq_one
  have c1 : nrm (rt n (epsF p) ^ N k - rt n (flatMap g (epsF p))) ≤ δ :=
    c.trans ((pow_le_pow_of_le_one q_pos.le q_lt_one.le
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans hm.le)
  rw [dist_eq_norm, smul_cyclotomicTeichmullerInterval, CyclotomicTeichmullerInterval, ← map_pow, ← map_pow, norm_robbaInterval_eq_max, map_sub, map_sub, res_toInterval, res_toInterval, frob_toInterval,
    frob_toInterval, frobenius_teich, frobenius_teich]
  refine lt_of_le_of_lt (max_le (hδ _ _ c1) (hδ _ _ ?_)) (half_lt_self pos)
  rw [← sub_pow_char, nrm_pow]
  exact (pow_le_of_le_one (nrm_nonneg _) (nrm_le_one _) (Fact.out : p.Prime).ne_zero).trans c1

end CycloAux

open CycloAux

theorem EI_succ_pow_p_eq (n : ℕ) : CyclotomicTeichmullerInterval p (n + 1) ^ p = CyclotomicTeichmullerInterval p n := by
  rw [CyclotomicTeichmullerInterval, ← map_pow, ← map_pow, root_succ_pow₃, CyclotomicTeichmullerInterval]
theorem frob_cyclotomicTeichmullerInterval (n : ℕ) : frob p (CyclotomicTeichmullerInterval p (n + 1)) = CyclotomicTeichmullerRobba p n := by
  rw [CyclotomicTeichmullerInterval, frob_toInterval, frobenius_teich, root_succ_pow₃]; rfl
theorem norm_cyclotomicTeichmullerRobba_sub_one (n : ℕ) : ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ = 𝐪 ^ (rad p / (((p : ℝ) - 1) * (p : ℝ) ^ n)) := by
  obtain ⟨b, hb⟩ := exists_teich_sub_one (rt (n + 1) (epsF p))
  rw [← norm_teich_pi]
  apply norm_eq_of_sub_lt
  rw [norm_teich_pi, CyclotomicTeichmullerRobba, CyclotomicTeichmullerInterval, res_toInterval, ← map_one (ainfToRobbaField p), ← map_sub, ← map_sub, hb]
  exact (norm_toRobba_p_mul_le b).trans_lt (q_lt_rpow n)
theorem isUnit_cyclotomicTeichmullerInterval_sub_one (n : ℕ) : IsUnit (CyclotomicTeichmullerInterval p (n + 2) - 1) := by
  obtain ⟨b, hb⟩ := exists_teich_sub_one (rt (n + 2) (epsF p))
  have ne : rt (n + 2) (epsF p) - 1 ≠ 0 := by
    rw [Ne, ← nrm_eq_zero, tiltNorm_root_eps_sub_one]
    exact (Real.rpow_pos_of_pos q_pos _).ne'
  obtain ⟨v, hv⟩ := (isUnit_toInterval_teichmuller ne).exists_right_inv
  have e : CyclotomicTeichmullerInterval p (n + 2) - 1 - ainfToRobbaInterval p (WittVector.teichmuller p (rt (n + 2) (epsF p) - 1)) = ainfToRobbaInterval p (p * b) := by
    rw [← hb, map_sub (ainfToRobbaInterval p), map_sub (ainfToRobbaInterval p), map_one (ainfToRobbaInterval p), CyclotomicTeichmullerInterval]
  obtain ⟨c, -, hc⟩ := exists_inv_mem (S := ⊤) (b := CyclotomicTeichmullerInterval p (n + 2) - 1) isClosed_univ hv trivial trivial
    (by
      rw [e, res_toInterval, res_toInterval, norm_teich_pi]
      exact (norm_toRobba_p_mul_le b).trans_lt (q_lt_rpow _))
    (by
      rw [e, frob_toInterval, frob_toInterval, frobenius_teich, sub_pow_char, root_succ_pow₃, one_pow, norm_teich_pi, map_mul,
        map_natCast]
      exact (norm_toRobba_p_mul_le _).trans_lt (q_lt_rpow _))
  exact IsUnit.of_mul_eq_one c hc
theorem norm_laurent_term_le (n : ℕ) (s : Finset ℤ) (c : ℤ → ℚ_[p]) {i : ℤ} (h : i ∈ s) :
    ‖c i • (CyclotomicTeichmullerRobba p (n + 1) - 1) ^ i‖ ≤ ‖∑ k ∈ s, c k • (CyclotomicTeichmullerRobba p (n + 1) - 1) ^ k‖ :=
  norm_term_le (irrational_exp n) (norm_cyclotomicTeichmullerRobba_sub_one n) s c h
theorem exists_norm_eq_of_mem_cyclotomicLayerField {n : ℕ} {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLayerField₂ p (n + 1)) (ne : a ≠ 0) :
    ∃ m i : ℤ, ‖a‖ = 𝐪 ^ m * ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ ^ i := by
  obtain ⟨c, j, c0, lt⟩ := exists_dominant_closure (irrational_exp n) (norm_cyclotomicTeichmullerRobba_sub_one n) h ne
  exact ⟨_, j, (norm_eq_of_sub_lt lt).trans (norm_term c0 j)⟩
theorem inv_mem_cyclotomicLayerField {n : ℕ} {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLayerField₂ p (n + 1)) : a⁻¹ ∈ CyclotomicLayerField₂ p (n + 1) :=
  inv_mem_closure (irrational_exp n) (norm_cyclotomicTeichmullerRobba_sub_one n) h

namespace CycloAux

theorem cyclotomicTeichmullerRobba_succ_pow (n : ℕ) : CyclotomicTeichmullerRobba p (n + 1) ^ p = CyclotomicTeichmullerRobba p n := by rw [CyclotomicTeichmullerRobba, ← map_pow, EI_succ_pow_p_eq, CyclotomicTeichmullerRobba]

theorem cyclotomicTeichmullerInterval_add_pow (n k : ℕ) : CyclotomicTeichmullerInterval p (n + k) ^ p ^ k = CyclotomicTeichmullerInterval p n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, EI_succ_pow_p_eq, ih]

theorem EB_succ_sub_one_ne_zero (n : ℕ) : CyclotomicTeichmullerRobba p (n + 1) - 1 ≠ 0 := by
  rw [← norm_pos_iff, norm_cyclotomicTeichmullerRobba_sub_one]; exact Real.rpow_pos_of_pos q_pos _

theorem EB_mem_cyclotomicLevel_succ (n : ℕ) : CyclotomicTeichmullerRobba p n ∈ CyclotomicLayerField₂ p (n + 1) := by
  rw [← cyclotomicTeichmullerRobba_succ_pow]; exact pow_mem (cyclotomicTeichmullerRobba_mem_layerField _) _

theorem norm_cyclotomicTeichmullerRobba_sub_one_lt (n : ℕ) : ‖CyclotomicTeichmullerRobba p n - 1‖ < 1 := by
  rw [← cyclotomicTeichmullerRobba_succ_pow]
  refine (norm_pow_sub_one_le (norm_toRobba_le_one _) _).trans_lt ?_
  exact (norm_cyclotomicTeichmullerRobba_sub_one n).trans_lt (rpow_lt_one n)

theorem norm_cyclotomicTeichmullerInterval_sub_one_lt (n : ℕ) : ‖CyclotomicTeichmullerInterval p n - 1‖ < 1 := by
  rw [← EI_succ_pow_p_eq]
  refine (norm_pow_sub_one_le (x := CyclotomicTeichmullerInterval p (n + 1)) (norm_toInterval_le_one _) _).trans_lt ?_
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, map_one, map_one, frob_cyclotomicTeichmullerInterval]
  exact max_lt (norm_cyclotomicTeichmullerRobba_sub_one_lt _) (norm_cyclotomicTeichmullerRobba_sub_one_lt _)

end CycloAux

theorem cyclotomicLevel_le_succ (n : ℕ) : CyclotomicLayerField₂ p (n + 1) ≤ CyclotomicLayerField₂ p (n + 2) := by
  refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) (isClosed_cyclotomicLayerField _)
  rintro _ (rfl | rfl)
  · exact EB_mem_cyclotomicLevel_succ _
  · exact inv_mem_cyclotomicLayerField (sub_mem (EB_mem_cyclotomicLevel_succ _) (one_mem _))
theorem cyclotomicLevel_le_cyclotomicLimit (n : ℕ) : CyclotomicLayerField₂ p (n + 1) ≤ CyclotomicLimitField p := by
  refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) (Subalgebra.isClosed_topologicalClosure _)
  have hE : CyclotomicTeichmullerRobba p (n + 1) ∈ CyclotomicLimitField p :=
    Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inr ⟨_, rfl⟩))
  have hT : (CyclotomicTeichmullerRobba p 1 - 1)⁻¹ ∈ CyclotomicLimitField p := Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inl rfl))
  rintro _ (rfl | rfl)
  · exact hE
  · have e : CyclotomicTeichmullerRobba p (n + 1) ^ p ^ n = CyclotomicTeichmullerRobba p 1 := by rw [add_comm, CyclotomicTeichmullerRobba, ← map_pow, cyclotomicTeichmullerInterval_add_pow, CyclotomicTeichmullerRobba]
    have g := geom_sum_mul (CyclotomicTeichmullerRobba p (n + 1)) (p ^ n)
    rw [e] at g
    have h0 : CyclotomicTeichmullerRobba p 1 - 1 ≠ 0 := EB_succ_sub_one_ne_zero 0
    have : (CyclotomicTeichmullerRobba p (n + 1) - 1)⁻¹ = (∑ i ∈ Finset.range (p ^ n), CyclotomicTeichmullerRobba p (n + 1) ^ i) * (CyclotomicTeichmullerRobba p 1 - 1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ h0, ← g, mul_comm, mul_inv_cancel_right₀ (EB_succ_sub_one_ne_zero n)]
    rw [this]
    exact mul_mem (sum_mem fun i _ => pow_mem hE i) hT
theorem exists_mem_cyclotomicLayerField_norm_sub_le {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLimitField p) {η : ℝ} (pos : 0 < η) :
    ∃ n, ∃ b ∈ CyclotomicLayerField₂ p (n + 1), ‖a - b‖ ≤ η := by
  obtain ⟨b, hb, lt⟩ := Metric.mem_closure_iff.1 h η pos
  have mono : Monotone fun n => CyclotomicLayerField₂ p (n + 1) := monotone_nat_of_le_succ cyclotomicLevel_le_succ
  have : ∃ n, b ∈ CyclotomicLayerField₂ p (n + 1) := by
    clear lt
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨n, rfl⟩
      · exact ⟨0, inv_mem_cyclotomicLayerField (sub_mem (cyclotomicTeichmullerRobba_mem_layerField _) (one_mem _))⟩
      · exact ⟨n, EB_mem_cyclotomicLevel_succ n⟩
    | algebraMap r => exact ⟨0, algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨max m n, add_mem (mono (le_max_left _ _) hm) (mono (le_max_right _ _) hn)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨max m n, mul_mem (mono (le_max_left _ _) hm) (mono (le_max_right _ _) hn)⟩
  obtain ⟨n, hn⟩ := this
  exact ⟨n, b, hn, by rw [← dist_eq_norm]; exact lt.le⟩
theorem tendsto_pow_appr_cyclotomicTeichmullerInterval (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) :
    Tendsto (fun k => CyclotomicTeichmullerInterval p n ^ (chi p g : ℤ_[p]).appr k) atTop (𝓝 (g • CyclotomicTeichmullerInterval p n)) :=
  tendsto_pow_cyclotomicTeichmullerInterval g n fun k => PadicInt.appr_spec k _
theorem smul_mem_cyclotomicLayerField (g : PadicAbsoluteGaloisGroup₃ p) {n : ℕ} {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLayerField₂ p (n + 1)) : g • a ∈ CyclotomicLayerField₂ p (n + 1) := by
  have hE : robbaMap (.gal g) (CyclotomicTeichmullerRobba p (n + 1)) ∈ CyclotomicLayerField₂ p (n + 1) := by
    have lim := (continuous_res.tendsto _).comp (tendsto_pow_appr_cyclotomicTeichmullerInterval g (n + 1))
    rw [res_smul] at lim
    refine (isClosed_cyclotomicLayerField _).mem_of_tendsto lim (Eventually.of_forall fun k => ?_)
    rw [Function.comp_apply, map_pow]
    exact pow_mem (cyclotomicTeichmullerRobba_mem_layerField _) _
  refine Subalgebra.topologicalClosure_minimal (t := (CyclotomicLayerField₂ p (n + 1)).comap (robbaMap (.gal g))) (Algebra.adjoin_le ?_)
    ((isClosed_cyclotomicLayerField _).preimage (continuous_robbaMap _)) h
  rintro _ (rfl | rfl)
  · exact hE
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, map_inv₀, map_sub, map_one]
    exact inv_mem_cyclotomicLayerField (sub_mem hE (one_mem _))
theorem smul_mem_cyclotomicLimit (g : PadicAbsoluteGaloisGroup₃ p) {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLimitField p) : g • a ∈ CyclotomicLimitField p := by
  refine Subalgebra.topologicalClosure_minimal (t := (CyclotomicLimitField p).comap (robbaMap (.gal g))) (Algebra.adjoin_le ?_)
    ((Subalgebra.isClosed_topologicalClosure _).preimage (continuous_robbaMap _)) h
  rintro _ (rfl | ⟨n, rfl⟩)
  · exact cyclotomicLevel_le_cyclotomicLimit 0 (smul_mem_cyclotomicLayerField g (inv_mem_cyclotomicLayerField (sub_mem (cyclotomicTeichmullerRobba_mem_layerField _) (one_mem _))))
  · exact cyclotomicLevel_le_cyclotomicLimit n (smul_mem_cyclotomicLayerField g (EB_mem_cyclotomicLevel_succ n))
theorem smul_eq_of_mem_cyclotomicLimit {g : PadicAbsoluteGaloisGroup₃ p} (hg : g ∈ (chi p).ker) {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLimitField p) : g • a = a := by
  have hE : ∀ n, robbaMap (.gal g) (CyclotomicTeichmullerRobba p n) = CyclotomicTeichmullerRobba p n := fun n => by
    rw [← smul_eq_robbaMap, CyclotomicTeichmullerRobba, ← res_smul, smul_cyclotomicTeichmullerInterval, ← smul_flat_def, smul_epsFlat_eq_iff.2 hg, CyclotomicTeichmullerInterval]
  refine Subalgebra.topologicalClosure_minimal (t := AlgHom.equalizer (robbaMap (.gal g)) (AlgHom.id _ _))
    (Algebra.adjoin_le ?_) (isClosed_eq (continuous_robbaMap _) continuous_id) h
  rintro _ (rfl | ⟨n, rfl⟩)
  · rw [SetLike.mem_coe, AlgHom.mem_equalizer, map_inv₀, map_sub, map_one, hE]; rfl
  · exact hE n
theorem norm_smul_sub_le (g : PadicAbsoluteGaloisGroup₃ p) {n : ℕ} {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLayerField₂ p (n + 1)) :
    ‖g • a - a‖ * ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ ≤ ‖g • CyclotomicTeichmullerRobba p (n + 1) - CyclotomicTeichmullerRobba p (n + 1)‖ * ‖a‖ :=
  norm_map_sub_le (irrational_exp n) (norm_cyclotomicTeichmullerRobba_sub_one n) (robbaMap (.gal g)) (norm_robbaMap _) (continuous_robbaMap _) h
theorem exists_smul_cyclotomicTeichmullerInterval_pow_eq {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (h : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (n : ℕ) {i : ℕ} (cop : ¬ p ∣ i) :
    ∃ v ∈ Lam p (n + 1), IsUnit v ∧ ‖res p v‖ = 1 ∧ ‖frob p v‖ = 1 ∧
      γ • CyclotomicTeichmullerInterval p (n + 2 + k) ^ i = (1 + (CyclotomicTeichmullerInterval p (n + 2) - 1) * v) * CyclotomicTeichmullerInterval p (n + 2 + k) ^ i := by
  have hp : p.Prime := Fact.out
  have h' : ‖(chi p γ : ℤ_[p]) - 1‖ = 𝐪 ^ k := h
  obtain ⟨u, hu⟩ : (p : ℤ_[p]) ^ k ∣ (chi p γ : ℤ_[p]) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, h']; simp
  have nu : ‖u‖ = 1 := by
    rw [hu, norm_mul, norm_pow, PadicInt.norm_p] at h'
    exact (mul_eq_left₀ (pow_pos q_pos k).ne').1 h'
  have ni : ‖(i : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 (hp.coprime_iff_not_dvd.2 cop)
  have lim := (tendsto_pow_cyclotomicTeichmullerInterval γ (n + 2 + k) (N := fun j => 1 + p ^ k * u.appr j) fun j => by
    have e : (chi p γ : ℤ_[p]) - ((1 + p ^ k * u.appr j : ℕ) : ℤ_[p]) = p ^ k * (u - u.appr j) := by
      push_cast; linear_combination hu
    rw [e]; exact Ideal.mul_mem_left _ _ (PadicInt.appr_spec j u)).pow i
  rw [← smul_pow'] at lim
  obtain ⟨T', hT⟩ := (isUnit_cyclotomicTeichmullerInterval_sub_one (p := p) n).exists_right_inv
  have uE : IsUnit (CyclotomicTeichmullerInterval p (n + 2 + k)) := by
    have := isUnit_one_sub_of_norm_lt_one ((norm_sub_rev _ _).trans_lt (norm_cyclotomicTeichmullerInterval_sub_one_lt (p := p) (n + 2 + k)))
    rwa [sub_sub_cancel] at this
  obtain ⟨E', hE⟩ := (uE.pow i).exists_right_inv
  have lim' := ((lim.const_mul E').sub_const 1).const_mul T'
  set v := T' * (E' * γ • CyclotomicTeichmullerInterval p (n + 2 + k) ^ i - 1) with hv
  have e : ∀ j, T' * (E' * (CyclotomicTeichmullerInterval p (n + 2 + k) ^ (1 + p ^ k * u.appr j)) ^ i - 1) =
      ∑ l ∈ Finset.range (u.appr j * i), CyclotomicTeichmullerInterval p (n + 2) ^ l := fun j => by
    have g := geom_sum_mul (CyclotomicTeichmullerInterval p (n + 2)) (u.appr j * i)
    rw [pow_add, pow_one, pow_mul, cyclotomicTeichmullerInterval_add_pow, mul_pow, ← pow_mul, ← mul_assoc E', mul_comm E', hE, one_mul, ← g,
      mul_comm T', mul_assoc, hT, mul_one]
  simp only [e] at lim'
  have closed : IsClosed (Lam p (n + 1) : Set (ExtendedRobbaInterval p)) :=
    ((isClosed_cyclotomicLayerField _).preimage continuous_res).inter ((isClosed_cyclotomicLayerField _).preimage continuous_frob)
  have mem : CyclotomicTeichmullerInterval p (n + 2) ∈ Lam p (n + 1) := ⟨cyclotomicTeichmullerRobba_mem_layerField _, by
    rw [SetLike.mem_coe]
    change frob p (CyclotomicTeichmullerInterval p (n + 2)) ∈ CyclotomicLayerField₂ p (n + 1)
    rw [frob_cyclotomicTeichmullerInterval]; exact cyclotomicTeichmullerRobba_mem_layerField _⟩
  set c : ℚ_[p] := ((u * i : ℤ_[p]) : ℚ_[p]) with hc
  have nc : ‖c‖ = 1 := by rw [hc, ← PadicInt.norm_def, norm_mul, nu, ni, one_mul]
  have near : ‖v - algebraMap ℚ_[p] (ExtendedRobbaInterval p) c‖ ≤ max ‖CyclotomicTeichmullerInterval p (n + 2) - 1‖ 𝐪 := by
    refine le_of_tendsto (lim'.sub_const _).norm (eventually_atTop.2 ⟨1, fun j hj => ?_⟩)
    have e2 : ∑ l ∈ Finset.range (u.appr j * i), CyclotomicTeichmullerInterval p (n + 2) ^ l - algebraMap ℚ_[p] (ExtendedRobbaInterval p) c =
        ∑ l ∈ Finset.range (u.appr j * i), (CyclotomicTeichmullerInterval p (n + 2) ^ l - 1) +
          algebraMap ℚ_[p] (ExtendedRobbaInterval p) ((-((u - u.appr j) * i) : ℤ_[p]) : ℚ_[p]) := by
      simp [hc]; ring
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun l _ =>
        norm_pow_sub_one_le (norm_toInterval_le_one _) l
    · rw [norm_algebraMap', ← PadicInt.norm_def, norm_neg, norm_mul, ni, mul_one]
      have := (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).2
        (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hj) (PadicInt.appr_spec j u))
      simpa using this
  have lt := near.trans_lt (max_lt (norm_cyclotomicTeichmullerInterval_sub_one_lt _) q_lt_one)
  rw [norm_robbaInterval_eq_max, max_lt_iff] at lt
  have r1 : ‖res p (algebraMap ℚ_[p] (ExtendedRobbaInterval p) c)‖ = 1 := by rw [AlgHom.commutes, norm_algebraMap', nc]
  have r2 : ‖frob p (algebraMap ℚ_[p] (ExtendedRobbaInterval p) c)‖ = 1 := by rw [AlgHom.commutes, norm_algebraMap', nc]
  have c0 : c ≠ 0 := by rw [← norm_pos_iff, nc]; exact one_pos
  obtain ⟨w, -, hw⟩ := exists_inv_mem (S := ⊤) (b := v) (u := algebraMap ℚ_[p] (ExtendedRobbaInterval p) c)
    (v := algebraMap ℚ_[p] (ExtendedRobbaInterval p) c⁻¹) isClosed_univ (by rw [← map_mul, mul_inv_cancel₀ c0, map_one])
    trivial trivial (lt.1.trans_eq r1.symm) (lt.2.trans_eq r2.symm)
  rw [map_sub, map_sub] at lt
  refine ⟨v, closed.mem_of_tendsto lim' (Eventually.of_forall fun j => sum_mem fun l _ => pow_mem mem l),
    IsUnit.of_mul_eq_one w hw, (norm_eq_of_sub_lt (lt.1.trans_eq r1.symm)).trans r1,
    (norm_eq_of_sub_lt (lt.2.trans_eq r2.symm)).trans r2, ?_⟩
  rw [hv, ← mul_assoc, hT, one_mul, add_sub_cancel, mul_right_comm, mul_comm E', hE, one_mul]
theorem res_period_eq_padicBanachLog (n : ℕ) : res p (tI p) = p ^ n * padicBanachLog p (CyclotomicTeichmullerRobba p n) := by
  have e : ainfToRobbaInterval p (WittVector.teichmuller p (epsF p)) = CyclotomicTeichmullerInterval p n ^ p ^ n := by
    rw [CyclotomicTeichmullerInterval, ← map_pow, ← map_pow, root_pow₂]
  rw [tI, lg, e, padicBanachLog_pow (norm_cyclotomicTeichmullerInterval_sub_one_lt n), map_mul, map_natCast,
    map_padicLog (res p) continuous_res (norm_cyclotomicTeichmullerInterval_sub_one_lt n), Nat.cast_pow, CyclotomicTeichmullerRobba]
theorem res_period_mem_cyclotomicLayerField (n : ℕ) : res p (tI p) ∈ CyclotomicLayerField₂ p (n + 1) := by
  rw [res_period_eq_padicBanachLog (n + 1)]
  refine mul_mem (pow_mem (natCast_mem _ _) _) ((isClosed_cyclotomicLayerField _).mem_of_tendsto
    (tendsto_logSeq (norm_cyclotomicTeichmullerRobba_sub_one_lt _)) (Eventually.of_forall fun k => ?_))
  exact Subalgebra.smul_mem _ (sub_mem (pow_mem (cyclotomicTeichmullerRobba_mem_layerField _) _) (one_mem _)) _

end DeRhamLocal
