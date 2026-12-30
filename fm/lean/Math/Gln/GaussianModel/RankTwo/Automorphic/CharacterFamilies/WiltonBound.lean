import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.Parseval
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.SmoothWeights

noncomputable section
namespace Automorphic.Family
open NumberField Finset Module ComplexConjugate mixedEmbedding
open Real (exp log)
open scoped Classical ContDiff
variable {F : Type} [Field F] [NumberField F] {b : Ideal (𝓞 F) → ℂ} {𝔞 𝔪 : Ideal (𝓞 F)} {φ : (InfinitePlace F → ℂ) → ℂ} {B T x : ℝ}

theorem abs_le_of_bump (h : bump x ≠ 0) : |x| ≤ 1 :=
  (sq_le_one_iff_abs_le_one x).1 (le_of_not_ge fun l => h (expNegInvGlue.zero_of_nonpos (sub_nonpos.2 l)))

theorem of_term_ne_zero (one : 1 ≤ B) (h : term b B T x 𝔪 ≠ 0) : 𝔪 ≠ ⊥ ∧ |x - log 𝔪.absNorm| ≤ 1 := by
  refine ⟨fun e => by simp [term, e] at h, .trans ?_ (abs_le_of_bump (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h)))⟩
  grw [abs_mul, ← le_abs_self B, ← one, one_mul]

theorem finsum_dilate (n : 𝔞 ≠ ⊥) (a : Ideal (𝓞 F) → ℂ) (z : ℂ) (𝔫) : ∑ᶠ (𝔪) (_ : 𝔞 * 𝔪 = 𝔫), a 𝔪 * z = dilate 𝔞 a 𝔫 * z := by
  by_cases d : 𝔞 ∣ 𝔫
  · obtain ⟨𝔪, rfl⟩ := d; simp only [mul_right_inj' n, finsum_cond_eq_left, dilate_mul n]
  · simp [dilate_of_not_dvd d, show ∀ 𝔪, 𝔞 * 𝔪 ≠ 𝔫 from fun _ e => d ⟨_, e.symm⟩]

theorem wiltonBound_box (h : WiltonBound b) (n : 𝔞 ≠ ⊥) (C : ℝ) : ∃ M ≥ 0, ∀ t ≥ 0, ∃ W : 𝓞 F → ℂ, (∀ μ ∈ box F C t, W μ = 1) ∧ ∀ θ : AddChar (𝓞 F) Circle,
    ‖∑ μ ∈ box F (C + 1) t, conj (dilate 𝔞 (fun 𝔪 => b 𝔪 / √(𝔪.absNorm : ℝ)) (.span {μ}) * W μ) * θ μ‖ ≤ M := by
  have k : IsCompact (⋂ w : InfinitePlace F, normAtPlace w ⁻¹' .Icc (exp (-C)) (exp C)) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_iInter fun w => isClosed_Icc.preimage (continuous_normAtPlace w))
      (isBounded_iff_forall_norm_le.2 ⟨exp C, fun u m => (norm_eq_sup'_normAtPlace u).trans_le (sup'_le _ _ fun w _ => (Set.mem_iInter.1 m w).2)⟩)
  obtain ⟨W, c, k, s, e⟩ := exists_cutoff (f := fun _ => (1 : ℂ)) k
    (isOpen_iInter_of_finite fun w => (isOpen_Ioo (a := exp (-(C + 1))) (b := exp (C + 1))).preimage (continuous_normAtPlace w))
    (Set.iInter_mono fun w => Set.preimage_mono (Set.Icc_subset_Ioo (by simp) (by simp))) fun _ _ => contDiffAt_const
  replace s (u m) := Set.mem_iInter.1 (s (a := u) m)
  obtain ⟨M, h⟩ := h 𝔞 n W c k fun u m => mixedEmbedding.norm_ne_zero_iff.2 fun w => ((Real.exp_pos _).trans (s u m w).1).ne'
  refine ⟨M, (norm_nonneg _).trans (h 1 le_rfl 1), fun t p => ?_⟩
  have size (μ : 𝓞 F) (w) : normAtPlace w ((exp t)⁻¹ • mixedEmbedding F μ) = (exp t)⁻¹ * w μ := by
    rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos (by positivity)]
  refine ⟨fun μ => W ((exp t)⁻¹ • mixedEmbedding F μ), fun μ m => e _ (by simpa only [Set.mem_iInter, Set.mem_preimage, size] using mem_box'.1 m),
    fun θ => .trans ?_ (h _ (Real.one_le_exp p) θ⁻¹)⟩
  simp only [mul_assoc, finsum_dilate n]
  rw [finsum_eq_sum_of_support_subset (s := box F (C + 1) t) _ fun μ z => mem_box'.2 fun w => size μ w ▸
    Set.Ioo_subset_Icc_self (s _ (subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul z))) w), ← Complex.norm_conj, map_sum]
  simp only [map_mul, Complex.conj_conj, AddChar.inv_apply', Circle.coe_inv_eq_conj, mul_assoc, le_rfl]

def entry (φ : (InfinitePlace F → ℂ) → ℂ) (𝔞 : Ideal (𝓞 F)) (a : Ideal (𝓞 F) → ℂ) (ν μ : 𝓞 F) : ℂ :=
  conj (dilate 𝔞 a (.span {μ})) * φ (emb μ / emb ν)

theorem norm_emb_eq (μ : 𝓞 F) (w) : ‖emb μ w‖ = w μ := w.norm_embedding_eq _

theorem log_absNorm_mul (a : 𝔞 ≠ ⊥) (m : 𝔪 ≠ ⊥) : log (𝔞 * 𝔪).absNorm = log 𝔞.absNorm + log 𝔪.absNorm := by
  rw [map_mul, Nat.cast_mul, Real.log_mul (absNorm_pos a).ne' (absNorm_pos m).ne']

theorem IsKernel.mem_box (h : IsKernel φ) (n : 𝔞 ≠ ⊥) (b) (C : ℝ) : ∃ D ≥ C, ∀ t T, ∀ B ≥ 1, ∀ ν ∈ box F C t, ∀ μ,
    entry φ 𝔞 (term b B T (finrank ℚ F * t)) ν μ ≠ 0 → μ ∈ box F D t := by
  obtain ⟨R, r⟩ := h.support
  refine ⟨max C (|log 𝔞.absNorm| + 1 + finrank ℚ F * |R + C|), le_max_left .., fun t T B one ν m μ z => box_mono (le_max_right ..) ?_⟩
  have a := (map_ne_zero _).1 (left_ne_zero_of_mul z)
  obtain ⟨𝔪, e⟩ : 𝔞 ∣ .span {μ} := by_contra fun d => a (dilate_of_not_dvd d _)
  rw [e, dilate_mul n] at a
  obtain ⟨k, l⟩ := of_term_ne_zero one a
  obtain ⟨v, m⟩ := Family.mem_box.1 m
  have u : μ ≠ 0 := mt Ideal.span_singleton_eq_bot.2 (e ▸ mul_ne_zero n k)
  refine mem_box_of (abs_nonneg _) u (fun w o => ?_) ?_
  · have := r _ (right_ne_zero_of_mul z) w o
    rw [Pi.div_apply, norm_div, norm_emb_eq, norm_emb_eq, Real.log_div (by simpa) (by simpa)] at this
    exact (abs_sub_le ..).trans ((add_le_add this (m w)).trans (le_abs_self _))
  · grw [e, log_absNorm_mul n k, add_sub_assoc, abs_add_le, abs_sub_comm, l]

theorem IsKernel.bilinear (h : IsKernel φ) (wil : WiltonBound b) : ∃ N : ℕ, ∀ 𝔞 ≠ ⊥, ∀ C, ∃ D ≥ C, ∃ M ≥ 0, ∀ t ≥ 0, ∀ B ≥ 1, ∀ T ≥ B,
    (∀ ν ∈ box F C t, ∀ μ, entry φ 𝔞 (term b B T (finrank ℚ F * t)) ν μ ≠ 0 → μ ∈ box F D t) ∧
    ∀ {ι : Type} (s : Finset ι) (ν : ι → 𝓞 F), Set.InjOn ν s → (∀ i ∈ s, ν i ∈ box F C t) →
      Bilinear s ν (box F D t) (ball F (2 * exp (D + t))) (fun i => entry φ 𝔞 (term b B T (finrank ℚ F * t)) (ν i)) (M * T ^ N) := by
  obtain ⟨N, ex⟩ := expands_profile (Bool → InfinitePlace F → ℂ)
  refine ⟨N, fun 𝔞 n C => ?_⟩
  obtain ⟨D, le, supp⟩ := h.mem_box n b C
  replace le : C ≤ D + 1 := by linarith
  obtain ⟨M, p, wil⟩ := wiltonBound_box wil n D
  let pos (u : Bool → InfinitePlace F → ℂ) := log (∏ w, ‖u true w‖ ^ w.mult) - log 𝔞.absNorm
  obtain ⟨L, q, ex⟩ := ex (K := {u | ∀ j w, ‖u j w‖ ∈ Set.Icc (exp (-(D + 1))) (exp (D + 1))}) (U := {u | ∀ j w, u j w ≠ 0})
    (Φ := fun u => φ (u true / u false)) (f := pos) (ρ := fun s => bump s)
    (isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => Metric.isCompact_of_isClosed_isBounded
      (isClosed_Icc.preimage continuous_norm) (isBounded_iff_forall_norm_le.2 ⟨_, fun _ m => m.2⟩))
    (by simp only [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun w => isOpen_ne_fun (by fun_prop) (by fun_prop))
    (fun u m j w => norm_pos_iff.1 ((Real.exp_pos _).trans_le (m j w).1))
    (fun u m => (h.smooth fun w => div_ne_zero (m true w) (m false w)).comp u (contDiffAt_pi.2 fun w =>
      (contDiff_apply_apply ℝ ℂ true w).contDiffAt.mul ((contDiff_apply_apply ℝ ℂ false w).contDiffAt.inv (m false w))))
    (fun u m => .sub (.log (contDiffAt_prod fun w _ => ((contDiff_apply_apply ℝ ℂ true w).contDiffAt.norm ℂ (m true w)).pow _)
      (prod_ne_zero_iff.2 fun w _ => by simp [m true w])) contDiffAt_const)
    (Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (by fun_prop)))
    (.of_support_subset_isCompact isCompact_Icc fun s z => abs_le.1 (abs_le_of_bump (Complex.ofReal_ne_zero.1 z)))
  refine ⟨D + 1, le, L * M, by positivity, fun t z B one T lt => ⟨fun ν m μ k => box_mono (by simp) (supp t T B one ν m μ k), fun s ν inj m f g => ?_⟩⟩
  obtain ⟨W, eq, wil⟩ := wil t z
  let e (j : Bool) : 𝓞 F →+ Bool → InfinitePlace F → ℂ := (AddMonoidHom.single (fun _ => _) j).comp ((exp t)⁻¹ • emb.toAddMonoidHom)
  let β (μ) := conj (dilate 𝔞 (fun 𝔪 => b 𝔪 / √(𝔪.absNorm : ℝ)) (.span {μ}) * W μ)
  have := ex B one T lt (s ×ˢ box F (D + 1) t) (fun i => e false (ν i.1) + e true i.2) (fun i => f i.1 * g (i.2 - ν i.1) * β i.2)
    (M * (∑ i ∈ s, ‖f i‖ ^ 2 + ∑ h ∈ ball F (2 * exp (D + 1 + t)), ‖g h‖ ^ 2)) (fun i k j w => ?_) fun θ => ?_
  · refine .trans ?_ (this.trans_eq (by ring))
    refine .trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (Complex.norm_exp_ofReal_mul_I (T * (finrank ℚ F * t))).le)
    rw [← norm_mul, sum_mul, sum_product]
    refine (congrArg Norm.norm (sum_congr rfl fun i k => sum_congr rfl fun μ l => ?_)).le
    trans f i * g (μ - ν i) * (entry φ 𝔞 (term b B T (finrank ℚ F * t)) (ν i) μ * conj (W μ))
    · by_cases o : entry φ 𝔞 (term b B T (finrank ℚ F * t)) (ν i) μ = 0
      exacts [by simp [o], by simp [eq μ (supp t T B one _ (m i k) μ o)]]
    obtain d | ⟨𝔪, d⟩ := em' (𝔞 ∣ .span {μ})
    · simp [entry, β, dilate_of_not_dvd d]
    have o : 𝔪 ≠ ⊥ := right_ne_zero_of_mul (d ▸ mt Ideal.span_singleton_eq_bot.1 (Family.mem_box.1 l).1)
    have a : (e false (ν i) + e true μ) true / (e false (ν i) + e true μ) false = emb μ / emb (ν i) := by ext; simp [e, mul_div_mul_left]
    have c : pos (e false (ν i) + e true μ) = -(finrank ℚ F * t - log 𝔪.absNorm) := by
      have (w : InfinitePlace F) : ‖(e false (ν i) + e true μ) true w‖ = (exp t)⁻¹ * w μ := by simp [e, norm_emb_eq]
      simp only [pos, this, mul_pow, prod_mul_distrib, prod_place, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, d]
      rw [Real.log_mul (by positivity) (absNorm_pos (mul_ne_zero n o)).ne', log_absNorm_mul n o]; simp; ring
    simp only [a, c, entry, β, d, dilate_mul n, term, profile, mul_neg, bump, neg_sq, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    rw [show -((-T * log 𝔪.absNorm : ℝ) * Complex.I) = T * Complex.I * (-(finrank ℚ F * t - log 𝔪.absNorm) : ℝ) + (T * (finrank ℚ F * t) : ℝ) * Complex.I by
      push_cast; ring, Complex.exp_add]
    ring
  · cases j
    · simpa [e, norm_emb_eq] using mem_box'.1 (box_mono le (m _ (mem_product.1 k).1)) w
    · simpa [e, norm_emb_eq] using mem_box'.1 (mem_product.1 k).2 w
  have := bilinear_of_chars (U := box F (D + 1) t) (M := M) (β := fun μ => β μ * θ (e true μ)) inj
    (fun i k μ l => sub_mem_ball (mem_filter.1 l).1 (mem_filter.1 (box_mono le (m i k))).1)
    (fun η => by simpa [β, mul_assoc] using wil (θ.compAddMonoidHom (e true) * η)) (fun i => f i * θ (e false (ν i))) g
  simp only [norm_mul, Circle.norm_coe, mul_one] at this
  rw [sum_product]; convert this using 4
  rw [θ.map_add_eq_mul, Circle.coe_mul]; ring

end Automorphic.Family
