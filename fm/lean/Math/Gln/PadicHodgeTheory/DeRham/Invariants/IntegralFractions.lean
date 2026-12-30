import Gln.PadicHodgeTheory.DeRham.Invariants.AxSenTate
import Gln.PadicHodgeTheory.DeRham.Invariants.UnitsAndDeterminants

noncomputable section

namespace DeRhamLocal.IntegralAux

open WittVector Filter Topology HilbertAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def AI₀ : Subring (ExtendedRobbaInterval p) :=
  (Subring.closure (insert (Ring.inverse (ainfToRobbaInterval p (teichmuller p (pF p)))) (Set.range (ainfToRobbaInterval p)))).topologicalClosure

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ one_lt_p
theorem norm_res_le (b : ExtendedRobbaInterval p) : ‖res p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_left _ _
theorem norm_frob_le (b : ExtendedRobbaInterval p) : ‖frob p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_right _ _

theorem isClosed_integralIntervalSubring₂ : IsClosed (AI₀ p : Set (ExtendedRobbaInterval p)) := Subring.isClosed_topologicalClosure _

theorem toInterval_mem_integralIntervalSubring₂ (a : Ainf p) : ainfToRobbaInterval p a ∈ AI₀ p :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨a, rfl⟩))

theorem pFlat_ne_zero₃ : pF p ≠ 0 := by rw [Ne, ← nrm_eq_zero, tiltNorm_pFlat]; exact q_pos.ne'

theorem teich_mul_inverse {x : Flat p} (ne : x ≠ 0) :
    ainfToRobbaInterval p (teichmuller p x) * Ring.inverse (ainfToRobbaInterval p (teichmuller p x)) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_toInterval_teichmuller ne)

theorem inverse_teichmuller_mem_integralIntervalSubring₂ (x : Flat p) : Ring.inverse (ainfToRobbaInterval p (teichmuller p x)) ∈ AI₀ p := by
  rcases eq_or_ne x 0 with rfl | ne
  · rw [teichmuller_zero, map_zero, Ring.inverse_zero]
    exact zero_mem _
  have pos : 0 < nrm x := (nrm_nonneg x).lt_of_ne' (mt nrm_eq_zero.1 ne)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
  obtain ⟨w, hw⟩ : x ∣ pF p ^ m := flat_dvd_iff.2 (by rw [nrm_pow, tiltNorm_pFlat]; exact hm.le)
  have mem : Ring.inverse (ainfToRobbaInterval p (teichmuller p (pF p))) ∈ AI₀ p :=
    Subring.le_topologicalClosure _ (Subring.subset_closure (.inl rfl))
  have e : ainfToRobbaInterval p (teichmuller p x) * (ainfToRobbaInterval p (teichmuller p w) * Ring.inverse (ainfToRobbaInterval p (teichmuller p (pF p))) ^ m)
      = 1 := by
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hw, map_pow, map_pow, ← mul_pow, teich_mul_inverse pFlat_ne_zero₃, one_pow]
  rw [left_inv_eq_right_inv ((mul_comm _ _).trans (teich_mul_inverse ne)) e]
  exact mul_mem (toInterval_mem_integralIntervalSubring₂ _) (pow_mem mem m)

variable (p) in
def frac : Subring (ExtendedRobbaInterval p) where
  carrier := {b | ∃ u ≠ 0, ∃ a, ainfToRobbaInterval p (teichmuller p u) * b = ainfToRobbaInterval p a}
  zero_mem' := ⟨1, one_ne_zero, 0, by rw [mul_zero, map_zero]⟩
  one_mem' := ⟨1, one_ne_zero, _, mul_one _⟩
  add_mem' := by
    rintro b b' ⟨u, hu, a, e⟩ ⟨u', hu', a', e'⟩
    refine ⟨u * u', mul_ne_zero hu hu', teichmuller p u' * a + teichmuller p u * a', ?_⟩
    simp only [map_mul, map_add]
    rw [← e, ← e']
    ring
  neg_mem' := by
    rintro b ⟨u, hu, a, e⟩
    exact ⟨u, hu, -a, by rw [mul_neg, e, map_neg]⟩
  mul_mem' := by
    rintro b b' ⟨u, hu, a, e⟩ ⟨u', hu', a', e'⟩
    refine ⟨u * u', mul_ne_zero hu hu', a * a', ?_⟩
    simp only [map_mul]
    rw [← e, ← e']
    ring

theorem mem_integralIntervalSubring_of_mem_frac {b : ExtendedRobbaInterval p} (h : b ∈ frac p) : b ∈ AI₀ p := by
  obtain ⟨u, hu, a, e⟩ := h
  have : b = ainfToRobbaInterval p a * Ring.inverse (ainfToRobbaInterval p (teichmuller p u)) := by
    rw [← e, mul_right_comm, teich_mul_inverse hu, one_mul]
  rw [this]
  exact mul_mem (toInterval_mem_integralIntervalSubring₂ a) (inverse_teichmuller_mem_integralIntervalSubring₂ u)

theorem mem_closure_frac {b : ExtendedRobbaInterval p} (h : b ∈ AI₀ p) : b ∈ closure (frac p : Set (ExtendedRobbaInterval p)) := by
  refine closure_mono (fun x hx => ?_) h
  refine (Subring.closure_le (t := frac p)).2 ?_ hx
  rintro _ (rfl | ⟨a, rfl⟩)
  · exact ⟨_, pFlat_ne_zero₃, 1, by rw [teich_mul_inverse pFlat_ne_zero₃, map_one]⟩
  · exact ⟨1, one_ne_zero, a, by rw [map_one, map_one, one_mul]⟩

theorem mem_of_frac {S : Set (ExtendedRobbaInterval p)} (closed : IsClosed S) (h : ∀ b ∈ frac p, b ∈ S) {b : ExtendedRobbaInterval p}
    (hb : b ∈ AI₀ p) : b ∈ S := closure_minimal h closed (mem_closure_frac hb)

theorem smul_mem_integralIntervalSubring₂ (g : PadicAbsoluteGaloisGroup₃ p) {b : ExtendedRobbaInterval p} (h : b ∈ AI₀ p) : g • b ∈ AI₀ p := by
  refine mem_of_frac (isClosed_integralIntervalSubring₂.preimage (continuous_robbaIntervalMap (.gal g))) ?_ h
  rintro b ⟨u, hu, a, e⟩
  refine mem_integralIntervalSubring_of_mem_frac ⟨g • u, fun z => hu ?_, WittVector.map (Isom.gal g).hom a, ?_⟩
  · rwa [← nrm_eq_zero, nrm_smul, nrm_eq_zero] at z
  · rw [← smul_toInterval_teichmuller₂, smul_eq_robbaIntervalMap, ← map_mul, e, robbaIntervalMap_toInterval]

theorem norm_toRobba_pow_le_frobenius (a : Ainf p) : ‖ainfToRobbaField p a‖ ^ p ≤ ‖ainfToRobbaField p (frobenius a)‖ := by
  have ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have key := (norm_toRobba_le_iff (frobenius a) _).1 le_rfl
  rw [← Real.rpow_inv_natCast_pow (norm_nonneg (ainfToRobbaField p (frobenius a))) ne]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_toRobba_le_iff a _).2 fun n => ?_) p
  refine le_of_pow_le_pow_left₀ ne (Real.rpow_nonneg (norm_nonneg _) _) ?_
  rw [Real.rpow_inv_natCast_pow (norm_nonneg _) ne]
  refine le_trans ?_ (key n)
  rw [coeff_frobenius_charP, map_pow, nrm_pow, mul_pow, Real.rpow_pow_comm (nrm_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (pow_nonneg (nrm_nonneg _) _) _)
  exact pow_le_of_le_one (pow_nonneg q_pos.le _) (pow_le_one₀ q_pos.le q_lt_one.le) ne

theorem jB_teichmuller_ne_zero {u : Flat p} (ne : u ≠ 0) : ainfToRobbaField p (teichmuller p u) ≠ 0 :=
  ((isUnit_toInterval_teichmuller ne).map (res p)).ne_zero

theorem norm_res_pow_le {b : ExtendedRobbaInterval p} (h : b ∈ AI₀ p) : ‖res p b‖ ^ p ≤ ‖frob p b‖ := by
  refine mem_of_frac (S := {b | ‖res p b‖ ^ p ≤ ‖frob p b‖})
    (isClosed_le (continuous_res.norm.pow p) continuous_frob.norm) ?_ h
  rintro b ⟨u, hu, a, e⟩
  have := norm_toRobba_pow_le_frobenius a
  rw [← res_toInterval, ← frob_toInterval, ← e, map_mul, map_mul, res_toInterval, frob_toInterval, frobenius_teichmuller, map_pow, map_pow,
    norm_mul, norm_mul, mul_pow, norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (jB_teichmuller_ne_zero hu)) p)

theorem isClosed_image : IsClosed (frob p '' (AI₀ p : Set (ExtendedRobbaInterval p))) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.1 hy
  choose c hc e using hx
  have cau : CauchySeq c := by
    refine Metric.cauchySeq_iff.2 fun η pos => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 lim.cauchySeq _ (lt_min pos (pow_pos pos p))
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [dist_eq_norm, ← e, ← e, ← map_sub, lt_min_iff] at this
    rw [dist_eq_norm, norm_robbaInterval_eq_max, max_lt_iff]
    exact ⟨lt_of_pow_lt_pow_left₀ p pos.le ((norm_res_pow_le (sub_mem (hc m) (hc n))).trans_lt this.2), this.1⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨z, isClosed_integralIntervalSubring₂.mem_of_tendsto hz (.of_forall hc), tendsto_nhds_unique ?_ lim⟩
  exact ((continuous_frob.tendsto z).comp hz).congr e

theorem exists_frob_eq {b : ExtendedRobbaInterval p} (h : b ∈ AI₀ p) : ∃ c ∈ AI₀ p, frob p c = res p b := by
  refine mem_of_frac (isClosed_image.preimage continuous_res) ?_ h
  rintro b ⟨u, hu, a, e⟩
  have r : ∀ x : Flat p, rt 1 x ^ p = x := fun x => by simpa only [pow_one] using root_pow₂ 1 x
  have ne : rt 1 u ≠ 0 := fun z => hu (by rw [← r u, z, zero_pow (Fact.out : p.Prime).ne_zero])
  have fa : frobenius (WittVector.map (rt 1) a) = a := by
    ext1 n
    rw [coeff_frobenius_charP, map_coeff, r]
  refine ⟨_, mul_mem (toInterval_mem_integralIntervalSubring₂ (WittVector.map (rt 1) a)) (inverse_teichmuller_mem_integralIntervalSubring₂ (rt 1 u)), ?_⟩
  have e₁ := congrArg (frob p) (teich_mul_inverse ne)
  have e₂ := congrArg (res p) e
  rw [map_mul, map_one, frob_toInterval, frobenius_teichmuller, r] at e₁
  rw [map_mul, res_toInterval, res_toInterval] at e₂
  rw [map_mul, frob_toInterval, fa, ← e₂, mul_right_comm, e₁, one_mul]

end DeRhamLocal.IntegralAux
