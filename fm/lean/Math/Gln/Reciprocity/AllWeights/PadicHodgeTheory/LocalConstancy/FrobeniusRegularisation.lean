import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FrobeniusFixedRing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.PadicExponential

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "⟦" x "⟧ₜ" => WittVector.teichmuller p x

variable (p) in
def Bplus : Subalgebra ℚ_[p] (ExtendedRobbaInterval p) := (Algebra.adjoin ℚ_[p] (Set.range (ainfToRobbaInterval p))).topologicalClosure

namespace RegularAux

open WittVector ActionAux

theorem closed : IsClosed (Bplus p : Set (ExtendedRobbaInterval p)) := Subalgebra.isClosed_topologicalClosure _

theorem map_ainf_mem_bplus (a : Ainf p) : ainfToRobbaInterval p a ∈ Bplus p :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨a, rfl⟩)

theorem p_pow_mul (l : ℕ) (b : ExtendedRobbaInterval p) : (p : ExtendedRobbaInterval p) ^ l * (((p : ℚ_[p]) ^ l)⁻¹ • b) = b := by
  rw [← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaInterval p)), ← map_pow, ← Algebra.smul_def,
    smul_inv_smul₀ (pow_ne_zero l LogAux.p_ne)]

theorem isUnit_p : IsUnit (p : ExtendedRobbaInterval p) := by
  rw [← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaInterval p))]
  exact (Ne.isUnit LogAux.p_ne).map _

theorem exists_of_mem {b : ExtendedRobbaInterval p} (h : b ∈ Algebra.adjoin ℚ_[p] (Set.range (ainfToRobbaInterval p))) :
    ∃ (l : ℕ) (a : Ainf p), (p : ExtendedRobbaInterval p) ^ l * b = ainfToRobbaInterval p a := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨0, a, by rw [pow_zero, one_mul]⟩
  | algebraMap c =>
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := (‖c‖ + 1)⁻¹) (by positivity) (q_lt_one (p := p))
    have hc : ‖(p : ℚ_[p]) ^ k * c‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p]
      calc _ ≤ (‖c‖ + 1)⁻¹ * (‖c‖ + 1) :=
            mul_le_mul hk.le (by linarith) (norm_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = (p : ℚ_[p]) ^ k * c := ⟨⟨_, hc⟩, rfl⟩
    exact ⟨k, zW p z, by rw [jI_zW_eq_algebraMap, hz, map_mul, map_pow, map_natCast]⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, a, ha⟩ := hx
    obtain ⟨l, b, hb⟩ := hy
    refine ⟨k + l, p ^ l * a + p ^ k * b, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← ha, ← hb]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨k, a, ha⟩ := hx
    obtain ⟨l, b, hb⟩ := hy
    refine ⟨k + l, a * b, ?_⟩
    rw [map_mul, ← ha, ← hb]
    ring

theorem term_frob (a : Ainf p) (n : ℕ) :
    nrm (rt n ((frobenius a).coeff n)) ^ rad p = (nrm (rt n (a.coeff n)) ^ rad p) ^ p := by
  rw [coeff_frobenius_charP, map_pow, nrm_pow, Real.rpow_pow_comm (nrm_nonneg _)]

theorem norm_frobenius_le (a : Ainf p) : ‖ainfToRobbaField p (frobenius a)‖ ≤ ‖ainfToRobbaField p a‖ := by
  refine (norm_toRobba_le_iff _ _).2 fun n => le_trans ?_ ((norm_toRobba_le_iff a _).1 le_rfl n)
  rw [term_frob]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (Real.rpow_nonneg (nrm_nonneg _) _)
    (Real.rpow_le_one (nrm_nonneg _) (nrm_le_one _) PeriodAux.rad_pos.le) (Fact.out : p.Prime).ne_zero)
    (pow_pos q_pos n).le

theorem teichmuller_dvd {f : Flat p} {a : Ainf p} (h : ∀ n, f ∣ rt n (a.coeff n)) : ⟦f⟧ₜ ∣ a := by
  refine TiltAux.dvd_of_step (π := (p : Ainf p)) (K := fun a => ∀ n, f ∣ rt n (a.coeff n)) (fun a ha => ?_) h
  obtain ⟨c, hc, hc'⟩ := exists_eq_teichmuller_add a
  obtain ⟨z, hz⟩ := ha 0
  rw [TiltAux.root_zero₅] at hz
  refine ⟨⟦z⟧ₜ, c, fun n => ?_, by rw [← map_mul, ← hz]; exact hc⟩
  rw [hc', GaussAux.root_root_one_eq_root_succ]
  exact ha (n + 1)

theorem exists_split {f : Flat p} (hf : f ≠ 0) (a : Ainf p) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖ainfToRobbaField p (frobenius a)‖ ≤ (nrm f ^ rad p) ^ p * c) : ∃ a₁ a₂ : Ainf p, a = ⟦f⟧ₜ * a₁ + a₂ ∧
      ‖ainfToRobbaField p a₂‖ ≤ nrm f ^ rad p * c ∧ ‖ainfToRobbaField p (frobenius a₂)‖ ≤ (nrm f ^ rad p) ^ p * c := by
  classical
  have r0 := PeriodAux.rad_pos (p := p)
  have p0 := (Fact.out : p.Prime).ne_zero
  have v0 : 0 < nrm f ^ rad p :=
    Real.rpow_pos_of_pos ((nrm_nonneg f).lt_of_ne' fun e => hf (nrm_eq_zero.1 e)) _
  let P : ℕ → Prop := fun n => f ∣ rt n (a.coeff n)
  obtain ⟨a₁, h₁⟩ : ⟦f⟧ₜ ∣ select P a := teichmuller_dvd fun n => by
    simp only [select, coeff_mk]
    split_ifs with H
    · exact H
    · rw [map_zero]; exact dvd_zero f
  have co : ∀ n, (select (fun i => ¬P i) a).coeff n = 0 ∨
      ((select (fun i => ¬P i) a).coeff n = a.coeff n ∧ nrm f ≤ nrm (rt n (a.coeff n))) := fun n => by
    by_cases H : P n
    · exact .inl (if_neg (not_not.2 H))
    · exact .inr ⟨if_pos H, (not_le.1 fun le => H (flat_dvd_iff.2 le)).le⟩
  have h' := fun n => (norm_toRobba_le_iff _ _).1 h n
  simp only [term_frob] at h'
  refine ⟨a₁, select (fun i => ¬P i) a, by rw [← h₁, select_add_select_not],
    (norm_toRobba_le_iff _ _).2 fun n => ?_, (norm_toRobba_le_iff _ _).2 fun n => ?_⟩
  · rcases co n with e | ⟨e, le⟩
    · rw [e, map_zero, TiltAux.nrm_zero, Real.zero_rpow r0.ne', mul_zero]
      positivity
    · rw [e]
      have le' := Real.rpow_le_rpow (nrm_nonneg f) le r0.le
      have hn := h' n
      have qn := pow_pos (q_pos (p := p)) n
      generalize nrm (rt n (a.coeff n)) ^ rad p = u at le' hn ⊢
      generalize nrm f ^ rad p = v at le' hn v0 ⊢
      generalize 𝐪 ^ n = w at qn hn ⊢
      rw [← pow_sub_one_mul p0 u, ← pow_sub_one_mul p0 v] at hn
      have u0 := v0.trans_le le'
      refine le_of_mul_le_mul_left ?_ (pow_pos v0 (p - 1))
      calc v ^ (p - 1) * (w * u) ≤ u ^ (p - 1) * (w * u) := by gcongr
        _ = w * (u ^ (p - 1) * u) := by ring
        _ ≤ _ := hn
        _ = _ := by ring
  · rw [term_frob]
    rcases co n with e | ⟨e, -⟩
    · rw [e, map_zero, TiltAux.nrm_zero, Real.zero_rpow r0.ne', zero_pow p0, mul_zero]
      positivity
    · rw [e]; exact h' n

theorem exists_near_frac {a : Ainf p} {k : ℕ} {y : ExtendedRobbaInterval p} (h : ainfToRobbaInterval p (piA p) ^ k * y = ainfToRobbaInterval p a) :
    ∃ s ∈ Bplus p, ‖y - s‖ ≤ ‖frob p y‖ := by
  have hf : pF p ^ k ≠ 0 := pow_ne_zero k pFlat_ne_zero
  have qk := pow_pos (q_pos (p := p)) k
  have v0 : 0 < nrm (pF p ^ k) ^ rad p :=
    Real.rpow_pos_of_pos ((nrm_nonneg _).lt_of_ne' fun e => hf (nrm_eq_zero.1 e)) _
  rw [map_mul, map_natCast, mul_pow, ← map_pow, ← map_pow] at h
  generalize pF p ^ k = f at hf v0 h
  have nr : ∀ z : ExtendedRobbaInterval p, ‖res p (p ^ k * ainfToRobbaInterval p ⟦f⟧ₜ * z)‖ = nrm f ^ rad p * (𝐪 ^ k * ‖res p z‖) := fun z => by
    rw [map_mul, map_mul, map_pow, map_natCast, res_toInterval, norm_mul, norm_mul, norm_pow, norm_p_B, norm_toRobba_teichmuller]
    ring
  have nf : ∀ z : ExtendedRobbaInterval p, ‖frob p (p ^ k * ainfToRobbaInterval p ⟦f⟧ₜ * z)‖ = (nrm f ^ rad p) ^ p * (𝐪 ^ k * ‖frob p z‖) := fun z => by
    rw [map_mul, map_mul, map_pow, map_natCast, frob_toInterval, frobenius_teich, norm_mul, norm_mul, norm_pow, norm_p_B,
      norm_toRobba_teichmuller, nrm_pow, Real.rpow_pow_comm (nrm_nonneg _)]
    ring
  obtain ⟨a₁, a₂, e, h₁, h₂⟩ := exists_split hf a (c := 𝐪 ^ k * ‖frob p y‖) (by positivity)
    (by rw [← nf, h, frob_toInterval])
  refine ⟨((p : ℚ_[p]) ^ k)⁻¹ • ainfToRobbaInterval p a₁, (Bplus p).smul_mem (map_ainf_mem_bplus a₁) _, ?_⟩
  have e' : (p : ExtendedRobbaInterval p) ^ k * ainfToRobbaInterval p ⟦f⟧ₜ * (y - ((p : ℚ_[p]) ^ k)⁻¹ • ainfToRobbaInterval p a₁) = ainfToRobbaInterval p a₂ := by
    rw [mul_sub, h, mul_right_comm, p_pow_mul, e, map_add, map_mul]
    ring
  rw [← res_toInterval, ← e', nr] at h₁
  rw [← frob_toInterval, ← e', nf] at h₂
  rw [norm_robbaInterval_eq_max]
  exact max_le (le_of_mul_le_mul_left (le_of_mul_le_mul_left h₁ v0) qk)
    (le_of_mul_le_mul_left (le_of_mul_le_mul_left h₂ (pow_pos v0 p)) qk)

theorem exists_near (y : ExtendedRobbaInterval p) {η : ℝ} (pos : 0 < η) : ∃ s ∈ Bplus p, ‖y - s‖ ≤ ‖frob p y‖ + η := by
  obtain ⟨a, k, y', h, near⟩ := denseI y (η / 2) (half_pos pos)
  obtain ⟨s, hs, le⟩ := exists_near_frac h
  refine ⟨s, hs, ?_⟩
  have h₁ := norm_add_le (y - y') (y' - s)
  have h₂ := norm_sub_le (frob p y) (frob p (y - y'))
  have h₃ := PeriodAux.norm_frob_le (y - y')
  rw [sub_add_sub_cancel] at h₁
  rw [← map_sub, sub_sub_cancel] at h₂
  linarith

theorem exists_frob_eq {s : ExtendedRobbaInterval p} (h : s ∈ Algebra.adjoin ℚ_[p] (Set.range (ainfToRobbaInterval p))) :
    ∃ s₀ ∈ Bplus p, frob p s₀ = res p s := by
  have : Algebra.adjoin ℚ_[p] (Set.range (ainfToRobbaInterval p)) ≤ ((Bplus p).map (frob p)).comap (res p) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := (frobenius_bijective p (Flat p)).2 a
    exact ⟨ainfToRobbaInterval p c, map_ainf_mem_bplus c, rfl⟩
  exact this h

end RegularAux

open RegularAux

theorem mem_Bplus {k : ℕ} {b : ExtendedRobbaInterval p} (h : frob p b = p ^ (k + 1) * res p b) : b ∈ Bplus p := by
  have q0 := ActionAux.q_pos (p := p)
  have q1 := ActionAux.q_lt_one (p := p)
  have ne : (Algebra.adjoin ℚ_[p] (Set.range (ainfToRobbaInterval p)) : Set (ExtendedRobbaInterval p)).Nonempty := ⟨0, zero_mem _⟩
  have eq : Metric.infDist b (Bplus p : Set (ExtendedRobbaInterval p)) =
      Metric.infDist b (Algebra.adjoin ℚ_[p] (Set.range (ainfToRobbaInterval p)) : Set (ExtendedRobbaInterval p)) := Metric.infDist_closure
  refine (closed.mem_iff_infDist_zero ⟨0, zero_mem _⟩).2 (Metric.infDist_nonneg.eq_or_lt.resolve_right fun D => ?_).symm
  obtain ⟨s, hs, lt⟩ := (Metric.infDist_lt_iff ne).1 (eq.symm.trans_lt ((lt_div_iff₀ q0).2 (mul_lt_of_lt_one_right D q1)))
  obtain ⟨s₀, h₀, e⟩ := exists_frob_eq hs
  rw [lt_div_iff₀' q0, dist_eq_norm] at lt
  obtain ⟨s₁, h₁, le⟩ := exists_near (b - (p : ExtendedRobbaInterval p) ^ (k + 1) * s₀) (half_pos (sub_pos.2 lt))
  have h₂ : Metric.infDist b (Bplus p : Set (ExtendedRobbaInterval p)) ≤ dist b ((p : ExtendedRobbaInterval p) ^ (k + 1) * s₀ + s₁) :=
    Metric.infDist_le_dist_of_mem (add_mem (mul_mem (pow_mem (natCast_mem (Bplus p) p) _) h₀) h₁)
  have h₃ : ‖frob p (b - (p : ExtendedRobbaInterval p) ^ (k + 1) * s₀)‖ ≤ 𝐪 * ‖b - s‖ := by
    rw [map_sub, map_mul, map_pow, map_natCast, h, e, ← mul_sub, ← map_sub, norm_mul, norm_pow, norm_p_B]
    exact mul_le_mul (pow_le_of_le_one q0.le q1.le k.succ_ne_zero) (PeriodAux.norm_res_le _) (norm_nonneg _) q0.le
  rw [dist_eq_norm, ← sub_sub] at h₂
  linarith

theorem norm_res_eq {b : ExtendedRobbaInterval p} (h : b ∈ Bplus p) : ‖res p b‖ = ‖b‖ := by
  have : ‖frob p b‖ ≤ ‖res p b‖ := by
    refine closure_minimal (t := {b | ‖frob p b‖ ≤ ‖res p b‖}) (fun b hb => ?_)
      (isClosed_le continuous_frob.norm continuous_res.norm) h
    obtain ⟨l, a, e⟩ := exists_of_mem hb
    have le := norm_frobenius_le a
    rw [← frob_toInterval, ← res_toInterval, ← e] at le
    simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p_B] at le
    exact le_of_mul_le_mul_left le (pow_pos ActionAux.q_pos l)
  rw [norm_robbaInterval_eq_max, max_eq_left this]

theorem exists_near_Bplus {b : ExtendedRobbaInterval p} (h : b ∈ Bplus p) {η : ℝ} (pos : 0 < η) :
    ∃ (l : ℕ) (a : Ainf p), ‖b - ((p : ℚ_[p]) ^ l)⁻¹ • ainfToRobbaInterval p a‖ ≤ η := by
  obtain ⟨c, hc, d⟩ := Metric.mem_closure_iff.1 h η pos
  obtain ⟨l, a, e⟩ := exists_of_mem hc
  refine ⟨l, a, ?_⟩
  rw [← (isUnit_p.pow l).mul_left_cancel (e.trans (p_pow_mul l _).symm), ← dist_eq_norm]
  exact d.le

theorem smul_mem_Bplus (g : PadicAbsoluteGaloisGroup₃ p) {b : ExtendedRobbaInterval p} (h : b ∈ Bplus p) : g • b ∈ Bplus p := by
  have : Bplus p ≤ (Bplus p).comap (robbaIntervalMap (.gal g)) := by
    refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) (closed.preimage (continuous_robbaIntervalMap _))
    rintro _ ⟨a, rfl⟩
    change robbaIntervalMap _ _ ∈ Bplus p
    rw [robbaIntervalMap_toInterval]
    exact map_ainf_mem_bplus _
  exact this h

theorem exists_frob_Bplus : ∃ φ : Bplus p →+* Bplus p, ∀ b, res p (φ b) = frob p b := by
  have : CompleteSpace (Bplus p) := closed.completeSpace_coe
  let j : Ainf p →+* Bplus p := (ainfToRobbaInterval p).codRestrict (Bplus p) map_ainf_mem_bplus
  have unit : IsUnit (p : Bplus p) := by
    rw [← map_natCast (algebraMap ℚ_[p] (Bplus p))]
    exact (Ne.isUnit LogAux.p_ne).map _
  have dense : ActionAux.DenseFrac j p := fun b η pos => by
    obtain ⟨l, a, le⟩ := exists_near_Bplus b.2 pos
    refine ⟨a, l, ((p : ℚ_[p]) ^ l)⁻¹ • j a, ?_, le⟩
    rw [map_natCast]
    exact Subtype.ext (p_pow_mul l (ainfToRobbaInterval p a))
  obtain ⟨φ, le, hφ⟩ := dense.exists_extend (by rwa [map_natCast]) (j.comp WittVector.frobenius)
    (by rwa [map_natCast]) fun a k b c hb hc => by
      have h₁ := congrArg ((frob p).comp (Bplus p).val) hb
      have h₂ := congrArg ((res p).comp (Bplus p).val) hc
      rw [map_natCast, map_mul, map_pow, map_natCast] at h₁ h₂
      have e : res p c = frob p b := mul_left_cancel₀ (pow_ne_zero k PeriodAux.p_ne_zero) (h₂.trans h₁.symm)
      change ‖(c : ExtendedRobbaInterval p)‖ ≤ ‖(b : ExtendedRobbaInterval p)‖
      rw [← norm_res_eq c.2, e]
      exact PeriodAux.norm_frob_le _
  refine ⟨φ, dense.ext (by rwa [map_natCast]) (F := ((res p).comp (Bplus p).val : Bplus p →+* ExtendedRobbaField p).comp φ)
    (G := ((frob p).comp (Bplus p).val : Bplus p →+* ExtendedRobbaField p))
    ((continuous_res.comp continuous_subtype_val).comp (ActionAux.continuous_of_norm_le φ le))
    (continuous_frob.comp continuous_subtype_val) fun a => ?_⟩
  rw [RingHom.comp_apply, hφ]
  rfl

theorem exists_cyclotomicPeriod_mul_eq : ∃ n : ℕ, ∃ u ∈ Bplus p, tI p * u = ainfToRobbaInterval p (⟦epsF p⟧ₜ ^ p ^ n - 1) := by
  have lt := PeriodAux.lt_one (tiltNorm_epsFlat_sub_one_le (p := p))
  obtain ⟨n, hn⟩ := LogAux.exists_small (p := p) (A := ExtendedRobbaInterval p) lt
  obtain ⟨u, hu, e⟩ := exists_padicLog_mul_eq_sub_one (hn _ le_rfl) closed (pow_mem (map_ainf_mem_bplus _) _)
  refine ⟨n, ((p ^ n : ℕ) : ExtendedRobbaInterval p) * u, mul_mem (natCast_mem _ _) hu, ?_⟩
  rw [map_sub, map_pow, map_one, ← e, padicBanachLog_pow lt, tI, DeRhamLocal.lg]
  ring

theorem mem_pow_of_norm_le {a : Ainf p} {k : ℕ} (h : ‖ainfToRobbaInterval p a‖ ≤ 𝐪 ^ k) : a ∈ Ideal.span {(p : Ainf p), ⟦pF p⟧ₜ} ^ k := by
  have q0 := ActionAux.q_pos (p := p)
  have h' := (norm_toRobba_le_iff a _).1 ((PeriodAux.norm_res_le (ainfToRobbaInterval p a)).trans h)
  have m₁ : (p : Ainf p) ∈ Ideal.span {(p : Ainf p), ⟦pF p⟧ₜ} := Ideal.subset_span (.inl rfl)
  have m₂ : ⟦pF p⟧ₜ ∈ Ideal.span {(p : Ainf p), ⟦pF p⟧ₜ} := Ideal.subset_span (.inr rfl)
  obtain ⟨b, e, -⟩ := ActionAux.exists_expansion a k
  rw [e]
  refine add_mem (sum_mem fun n hn => ?_) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow m₁ k))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hn).le
  have le := h' n
  rw [pow_add] at le
  obtain ⟨z, hz⟩ : pF p ^ m ∣ rt n (a.coeff n) := flat_dvd_iff.2 (by
    rw [nrm_pow, tiltNorm_pFlat]
    exact (Real.self_le_rpow_of_le_one (nrm_nonneg _) (nrm_le_one _) rad_lt_one.le).trans
      (le_of_mul_le_mul_left le (pow_pos q0 n)))
  rw [hz, map_mul, map_pow, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow m₁ n) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow m₂ m))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
