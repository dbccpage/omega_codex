import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Size

noncomputable section
namespace Maass.Adic
open Filter GaussianFoundations NumberField Module

variable {τ : Scale} {ι κ : τ → Type} {F : Type} [Field F] [NumberField F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

theorem exists_spot : ∃ w : Spot ℚ, ∃ c > (0 : ℝ), ∀ (x : ℚ) r, w.abs x ≤ Real.exp (c * r) ↔ ‖(x : ℚ_[ℓ])‖ ≤ Real.exp r := by
  obtain ⟨p, e⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨ℓ, hℓ.out⟩
  have v : (p.valuation ℚ).IsEquiv (Rat.padicValuation ℓ) := by
    convert Rat.HeightOneSpectrum.valuation_equiv_padicValuation p; rw [e]
  have : (Rat.AbsoluteValue.padic ℓ).IsEquiv (HeightOneSpectrum.adicAbv ℚ p) := fun x y => by
    rw [HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def, NNReal.coe_le_coe,
      (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal p)).le_iff_le, v x y]
    have : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
    by_cases a : x = 0; · simp [a, padicNorm.nonneg]
    by_cases b : y = 0 <;> simp [a, b, Rat.padicValuation, -zpow_neg, this]
    positivity
  obtain ⟨c, z, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 this
  refine ⟨p, c, z, fun x r => ?_⟩
  rw [mul_comm, Real.exp_mul, Spot.abs, ← e, Real.rpow_le_rpow_iff (apply_nonneg ..) (Real.exp_nonneg _) z]; simp

theorem exists_approx (τ : Scale) (r : ℝ) : ∃ φ : τ → ℚ_[ℓ] → ℚ, (∀ i, φ i 0 = 0) ∧
    (∀ {ι κ : τ → Type} (a : ∀ i, Matrix (ι i) (κ i) ℚ_[ℓ]), Admissible fun i => (a i).map (φ i)) ∧
      ∀ i x, ‖x‖ ≤ Real.exp (r * τ.N i) → ‖φ i x - x‖ ≤ Real.exp (-r * τ.N i) := by
  have p := hℓ.out.pos
  have (n : ℕ) (x : ℚ_[ℓ]) : ∃ y : ℕ, y ≤ ℓ ^ (n + n) ∧ (x = 0 → y = 0) ∧ (‖x‖ ≤ ℓ ^ n → ‖(ℓ : ℚ_[ℓ])⁻¹ ^ n * y - x‖ ≤ (ℓ ^ n : ℝ)⁻¹) := by
    by_cases z : x = 0; · exact ⟨0, by simp [z]⟩
    by_cases h : ‖x‖ ≤ ℓ ^ n; swap; · exact ⟨0, by simp [h]⟩
    obtain ⟨y, e⟩ : ∃ y : ℤ_[ℓ], y = ℓ ^ n * x := ⟨⟨ℓ ^ n * x, by grw [norm_mul, h]; simp [p.ne']⟩, rfl⟩
    refine ⟨y.appr (n + n), (y.appr_lt _).le, by simp [z], fun _ => ?_⟩
    calc _ = ‖(ℓ : ℚ_[ℓ])⁻¹ ^ n * (y - y.appr (n + n) : ℤ_[ℓ])‖ := by rw [norm_sub_rev]; congr 1; simp [mul_sub, e, p.ne']
      _ ≤ _ := by grw [norm_mul, ← PadicInt.norm_def, (PadicInt.norm_le_pow_iff_mem_span_pow ..).2 (y.appr_spec _), zpow_neg, zpow_natCast]; simp [pow_add, p.ne']
  choose y l z e using this
  obtain ⟨j, h⟩ := pow_unbounded_of_one_lt (Real.exp r) (Nat.one_lt_cast.2 hℓ.out.one_lt)
  refine ⟨fun i x => (ℓ : ℚ)⁻¹ ^ (j * τ.N i) * y (j * τ.N i) x, by simp [z], fun a => ?_, fun i x b => ?_⟩
  · refine (Admissible.pow (ℓ : ℚ)⁻¹ (n := fun i => j * τ.N i) (C := j) (by simp)).smul (a := fun i => (a i).map fun x => (y (j * τ.N i) x : ℚ))
      (Below.of_isIntegral (C := Real.log (ℓ ^ (j + j))) (.of_forall fun i u v => ⟨isIntegral_natCast _, ?_⟩)).admissible
    rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by positivity), ← pow_mul, add_mul, ← Int.cast_natCast, house_intCast]
    exact_mod_cast l ..
  · have : Real.exp (r * τ.N i) ≤ ℓ ^ (j * τ.N i) := by grw [mul_comm r, Real.exp_nat_mul, pow_mul, h]
    push_cast; grw [e _ x (b.trans this), neg_mul, Real.exp_neg, this]

private theorem exists_denominator (D : Spot F →₀ ℝ) : ∃ n : ℕ, n ≠ 0 ∧ ∀ p, HeightOneSpectrum.adicAbv F p n ≤ Real.exp (-D (some p)) := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, by simp⟩
  | add D E h h' =>
    obtain ⟨n, z, h⟩ := h; obtain ⟨n', z', h'⟩ := h'
    exact ⟨n * n', mul_ne_zero z z', fun p => by grw [Nat.cast_mul, map_mul, h, h', Finsupp.add_apply, neg_add, Real.exp_add]⟩
  | single v c =>
    obtain _ | q := v; · exact ⟨1, by simp⟩
    have : HeightOneSpectrum.adicAbv F q (algebraMap (𝓞 F) F q.asIdeal.absNorm) < 1 := (q.adicAbv_coe_lt_one_iff ..).2 q.asIdeal.absNorm_mem
    obtain ⟨j, h⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-c)) this
    refine ⟨q.asIdeal.absNorm ^ j, by simp [Ideal.absNorm_eq_zero_iff, q.ne_bot], fun p => ?_⟩
    obtain rfl | n := eq_or_ne p q
    exacts [by simpa using h.le, (HeightOneSpectrum.adicAbv_natCast_le_one ..).trans (by simp [n])]

private theorem admissible_trace {a : ∀ i, Matrix (ι i) (κ i) F} (h : Admissible a) : Admissible fun i => (a i).map (Algebra.trace ℚ F) := by
  obtain ⟨D, d⟩ := id h
  obtain ⟨n, z, l⟩ := exists_denominator D
  obtain ⟨E, e⟩ := (Admissible.pow (n : F) (n := τ.N) (C := 1) (by simp)).smul h
  refine ((Admissible.pow (n : ℚ)⁻¹ (n := τ.N) (C := 1) (by simp)).smul (a := fun i => (a i).map fun x => Algebra.trace ℚ F ((n : ℚ) ^ τ.N i • x))
    (Below.of_isIntegral (C := 1 + |E none|) ?_).admissible).congr (.of_forall fun i => by ext; simp [z])
  filter_upwards [d, e, (Scale.Poly.const (finrank ℚ F)).le_exp one_pos] with i d e f u v
  rw [Matrix.map_apply, Algebra.smul_def, map_pow, map_natCast]
  constructor
  · obtain ⟨y, m⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (n ^ τ.N i * a i u v) fun p => by
      rw [← WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal p), ← NNReal.coe_le_one, ← HeightOneSpectrum.adicAbv_def]
      grw [map_mul, map_pow, l, show HeightOneSpectrum.adicAbv F p _ ≤ _ from d p u v]
      simp [← Real.exp_nat_mul, ← Real.exp_add, mul_comm]
    exact Algebra.isIntegral_trace (m ▸ y.2)
  · have : house (n ^ τ.N i * a i u v) ≤ Real.exp (|E none| * τ.N i) := by
      obtain o | o := le_total (house (n ^ τ.N i * a i u v)) 1
      exacts [o.trans (Real.one_le_exp (by positivity)), (le_self_pow₀ o finrank_pos.ne').trans ((e none u v).trans (by grw [← le_abs_self]))]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).2 fun φ => ?_
    rw [canonicalEmbedding.apply_at, Subsingleton.elim φ (algebraMap ℚ ℂ), trace_eq_sum_embeddings, add_mul, Real.exp_add]
    exact (norm_sum_le_of_le _ fun (s : F →ₐ[ℚ] ℂ) _ => (norm_embedding_le_house _ s.toRingHom).trans this).trans (by grw [← f]; simp)

theorem Admissible.coord {a : ∀ i, Matrix (ι i) (κ i) F} (h : Admissible a) (φ : F →ₗ[ℚ] ℚ) : Admissible fun i => (a i).map φ := by
  obtain ⟨c, rfl⟩ := ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).surjective φ
  exact admissible_trace (h.const_smul c)

end Maass.Adic
