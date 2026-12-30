import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.Defs

noncomputable section
namespace Automorphic.Family
open NumberField NumberField.Units dirichletUnitTheorem Finset ComplexConjugate MeasureTheory Classical
open scoped ContDiff FourierTransform SchwartzMap Convolution ComplexOrder Real

theorem exists_definite : ∃ g : 𝓢(ℝ, ℂ), HasCompactSupport g ∧ g 0 = 1 ∧ ∀ t, 0 ≤ 𝓕 g t := by
  let b : ContDiffBump (0 : ℝ) := default
  have pos : 0 < ∫ x, b x * b x := (b.continuous.mul b.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    b.hasCompactSupport.mul_left (fun _ => mul_self_nonneg _) (by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)])
  let f (x : ℝ) : ℂ := (b x / √(∫ x, b x * b x) : ℝ)
  let f' (x : ℝ) := conj (f (-x))
  have s : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (b.contDiff.div_const _)
  have k : HasCompactSupport f := b.hasCompactSupport.mono fun x h e => h (by simp [f, e])
  have s' : Continuous f' := by have := s.continuous; fun_prop
  have k' : HasCompactSupport f' := (k.comp_homeomorph (.neg ℝ)).comp_left (map_zero conj)
  refine ⟨(k.convolution (μ := volume) (.mul ℝ ℂ) k').toSchwartzMap (k.contDiff_convolution_left _ s s'.locallyIntegrable),
    k.convolution (μ := volume) (.mul ℝ ℂ) k', ?_, fun t => ?_⟩
  · change ∫ x, f x * f' (0 - x) = 1
    simp only [f', f, zero_sub, neg_neg, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt pos.le]
    rw [integral_complex_ofReal, integral_div, div_self pos.ne']; rfl
  have : 𝓕 f' t = conj (𝓕 f t) := by
    simp only [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    rw [← integral_neg_eq_self]; simp [f', ← Complex.exp_conj, map_ofNat]
  change 0 ≤ 𝓕 (f ⋆[.mul ℂ ℂ] f') t
  rw [Real.fourier_mul_convolution_eq (s.continuous.integrable_of_hasCompactSupport k) (s'.integrable_of_hasCompactSupport k'), this]
  exact mul_star_self_nonneg _

variable {g : 𝓢(ℝ, ℂ)}

theorem poisson_shift (k : HasCompactSupport g) (τ x : ℝ) :
    ∑' n : ℤ, g (x + n) * conj (𝐞 τ ^ n : ℂ) = ∑' m : ℤ, 𝓕 g (m + τ) * 𝐞 ((m + τ) * x) := by
  have s : ContDiff ℝ ∞ fun x : ℝ => Complex.exp ((-2 * π * x * τ : ℝ) * .I) * g x :=
    ((Complex.ofRealCLM.contDiff.comp (f := fun x => -2 * π * x * τ) (by fun_prop)).mul contDiff_const).cexp.mul (g.smooth _)
  obtain ⟨f, e⟩ : ∃ f : 𝓢(ℝ, ℂ), ∀ x, f x = Complex.exp ((-2 * π * x * τ : ℝ) * .I) * g x := ⟨HasCompactSupport.toSchwartzMap k.mul_left s, fun _ => rfl⟩
  have := congr($(f.tsum_eq_tsum_fourier x) * 𝐞 (τ * x))
  simp only [← tsum_mul_right] at this
  convert this using 3 with n m
  · simp only [e, Real.fourierChar_apply, ← Complex.exp_int_mul, ← Complex.exp_conj, mul_comm _ (g _), mul_assoc (g _), ← Complex.exp_add]
    congr 2; simp [map_ofNat]; ring
  rw [mul_assoc]; congr 1
  · simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, e, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr! 4; push_cast; ring
  · simp only [Real.fourierChar_apply, fourier_coe_apply, ← Complex.exp_add]; congr 1; push_cast; ring

theorem poisson_line (k : HasCompactSupport g) (A : ℕ) : ∃ C, ∀ M ≥ (1 : ℝ), ∀ z : Circle, ∃ s : Finset ℝ, (∀ t ∈ s, 1 + |t| < M ∧ 𝐞 t = z) ∧
    ∀ x, ‖∑ t ∈ s, 𝓕 g t * 𝐞 (t * x) - ∑' n : ℤ, g (x + n) * conj (z ^ n : ℂ)‖ ≤ C / M ^ A := by
  obtain ⟨C, h⟩ : ∃ C, ∀ t, (1 + |t|) ^ (A + 2) * ‖𝓕 g t‖ ≤ C := ⟨_, fun t => by
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (A + 2, 0)) le_rfl le_rfl (𝓕 g) t⟩
  have p : 0 ≤ C := le_trans (by positivity) (h 0)
  obtain ⟨d, sd, hd⟩ : ∃ d : ℤ → ℝ, Summable d ∧ ∀ (m : ℤ) (τ : ℝ), |τ| ≤ 1 → 1 / (1 + |m + τ|) ^ 2 ≤ d m := by
    refine ⟨_, (Real.summable_one_div_int_pow.2 one_lt_two).update 0 1, fun m τ l => ?_⟩
    rw [Function.update_apply]; split_ifs with z
    · exact div_le_one_of_le₀ (one_le_pow₀ (by simp)) (by positivity)
    · rw [← sq_abs (m : ℝ)]; gcongr; grind
  refine ⟨C * ∑' m, d m, fun M l z => ?_⟩
  obtain ⟨τ, b, rfl⟩ : ∃ τ, |τ| ≤ 1 ∧ 𝐞 τ = z := ⟨Complex.arg z / (2 * π), by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_one Real.two_pi_pos]; linarith [Complex.abs_arg_le_pi z, Real.pi_pos], by
    rw [Real.fourierChar_apply', mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  obtain ⟨s, mem⟩ : ∃ s : Finset ℤ, ∀ m, m ∈ s ↔ 1 + |m + τ| < M := ⟨{m ∈ Icc ⌈-M⌉ ⌊M⌋ | 1 + |(m : ℤ) + τ| < M}, fun m => by
    simp only [mem_filter, mem_Icc, Int.ceil_le, Int.le_floor]; grind⟩
  refine ⟨s.image fun m : ℤ => m + τ, forall_mem_image.2 fun m i => ⟨(mem m).1 i, by simp [Real.fourierChar_apply', mul_add, Circle.exp_two_pi_mul_int]⟩, fun x => ?_⟩
  have le (m : ℤ) : ‖(↑s : Set ℤ)ᶜ.indicator (fun m => 𝓕 g (m + τ) * 𝐞 ((m + τ) * x)) m‖ ≤ C * d m / M ^ A := by
    grw [← hd m τ b]; rw [Set.indicator_apply]; split_ifs with i
    · have : M ≤ 1 + |m + τ| := by simpa [mem] using i
      rw [norm_mul, Circle.norm_coe, mul_one, mul_one_div, div_div, le_div_iff₀' (by positivity)]
      grw [this, ← h (m + τ)]; apply le_of_eq; ring
    · rw [norm_zero]; positivity
  have t := (sd.hasSum.mul_left C).div_const (M ^ A)
  rw [sum_image (by simp [Set.InjOn]), poisson_shift k, ← (s.summable_compl_iff.1
    (summable_subtype_iff_indicator.2 (t.summable.of_norm_bounded le))).sum_add_tsum_compl (s := s) (f := fun m : ℤ => 𝓕 g (m + τ) * 𝐞 ((m + τ) * x)),
    sub_add_cancel_left, norm_neg]
  exact (congrArg norm (_root_.tsum_subtype ..)).trans_le (tsum_of_norm_bounded t le)

theorem norm_prod_sub_le {ι : Type} {a b : ι → ℂ} {C D : ℝ} (l : 1 ≤ D) (h : ∀ i, ‖b i‖ ≤ C) (k : ∀ i, ‖a i - b i‖ ≤ C / D) (s : Finset ι) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (3 * C) ^ #s / D := by
  induction s using Finset.cons_induction with
  | empty => simp; linarith
  | cons i s n ih =>
    have p := (norm_nonneg _).trans (h i)
    have u : ‖a i‖ ≤ 2 * C := by linarith [norm_sub_norm_le (a i) (b i), h i, k i, div_le_self p l]
    have v : ‖∏ i ∈ s, b i‖ ≤ (3 * C) ^ #s := by rw [norm_prod, ← prod_const]; gcongr with j; linarith [h j]
    rw [prod_cons, prod_cons, card_cons, ← sub_add_sub_cancel _ (a i * ∏ i ∈ s, b i), ← mul_sub, ← sub_mul]
    grw [norm_add_le, norm_mul, norm_mul, u, v, ih, k]; apply le_of_eq; ring

theorem fourierChar_sum {ι : Type} (s : Finset ι) (x : ι → ℝ) : 𝐞 (∑ i ∈ s, x i) = ∏ i ∈ s, 𝐞 (x i) := by
  induction s using Finset.cons_induction <;> simp [*, AddChar.map_add_eq_mul]

theorem coe_circle_prod {ι : Type} (s : Finset ι) (z : ι → Circle) : (∏ i ∈ s, z i : Circle) = ∏ i ∈ s, (z i : ℂ) := map_prod Circle.coeHom ..

theorem poisson_lattice (k : HasCompactSupport g) (r A : ℕ) : ∃ C, ∀ M ≥ (1 : ℝ), ∀ z : Fin r → Circle, ∃ s : Finset (Fin r → ℝ),
    (∀ t ∈ s, ‖t‖ ≤ M ∧ ∀ i, 𝐞 (t i) = z i) ∧ ∀ x, ∃ S, HasSum (fun n : Fin r → ℤ => ∏ i, g (x i + n i) * conj (z i ^ n i : ℂ)) S ∧
      ‖∑ t ∈ s, (∏ i, 𝓕 g (t i)) * 𝐞 (t ⬝ᵥ x) - S‖ ≤ C / M ^ A := by
  obtain ⟨C, h⟩ := poisson_line k A
  have b (z : Circle) (x) : ‖∑' n : ℤ, g (x + n) * conj (z ^ n : ℂ)‖ ≤ C := by
    obtain ⟨s, m, h⟩ := h 1 le_rfl z
    simpa [eq_empty_of_forall_notMem fun t i => (m t i).1.not_ge (by simp)] using h x
  refine ⟨(3 * C) ^ r, fun M l z => ?_⟩
  choose s m h using fun i => h M l (z i)
  refine ⟨Fintype.piFinset s, fun t i => ?_, fun x => ⟨∏ i, ∑' n : ℤ, g (x i + n) * conj (z i ^ n : ℂ), ?_, ?_⟩⟩
  · have (j : Fin r) := m j _ (Fintype.mem_piFinset.1 i j)
    exact ⟨(pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => by linarith [(this j).1, Real.norm_eq_abs (t j)], fun j => (this j).2⟩
  · have (i : Fin r) : ∃ N : Finset ℤ, ∀ n ∉ N, g (x i + n) * conj (z i ^ n : ℂ) = 0 := by
      obtain ⟨R, -, e⟩ := k.exists_pos_le_norm
      refine ⟨Icc ⌈-R - x i⌉ ⌊R - x i⌋, fun n o => mul_eq_zero_of_left (e _ ?_) _⟩
      simp only [mem_Icc, Int.ceil_le, Int.le_floor, Real.norm_eq_abs] at o ⊢; grind
    choose N e using this
    simp only [fun i => tsum_eq_sum (L := .unconditional _) (e i), prod_univ_sum]
    refine hasSum_sum_of_ne_finset_zero fun n o => ?_
    obtain ⟨i, o⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 o)
    exact prod_eq_zero (mem_univ i) (e i _ o)
  · simpa only [prod_univ_sum, prod_mul_distrib, dotProduct, fourierChar_sum, coe_circle_prod, card_fin] using
      norm_prod_sub_le (one_le_pow₀ l) (fun i => b (z i) (x i)) (fun i => h i (x i)) univ

variable {F : Type} [Field F] [NumberField F]

variable (F) in
def toCoords : (InfinitePlace F → ℝ) →ₗ[ℝ] Fin (rank F) → ℝ :=
  ((basisUnitLattice F).ofZLatticeBasis ℝ _).equivFun.toLinearMap ∘ₗ .pi fun w => (w.1.mult : ℝ) • .proj w.1

def coords (z : InfinitePlace F → ℂ) : Fin (rank F) → ℝ := toCoords F fun w => Real.log ‖z w‖

theorem norm_emb_apply (a : 𝓞 F) (w) : ‖emb a w‖ = w a := w.norm_embedding_eq _

theorem coords_unit (ζ : torsion F) (k : Fin (rank F) → ℤ) : coords (emb (ζ * ∏ i, fundSystem F i ^ k i : (𝓞 F)ˣ).1) = fun i => (k i : ℝ) := by
  simp only [coords, norm_emb_apply]
  rw [toCoords, LinearMap.comp_apply, LinearEquiv.coe_coe, ← LinearEquiv.eq_symm_apply]
  change logEmbedding F (.ofMul (ζ * ∏ i, fundSystem F i ^ k i)) = _
  simp only [ofMul_mul, map_add, logEmbedding_eq_zero_iff.2 ζ.2, ofMul_prod, map_sum, ofMul_zpow, map_zsmul, logEmbedding_fundSystem]
  simp [Int.cast_smul_eq_zsmul]

variable (F) in
theorem poisson_units (k : HasCompactSupport g) (p : ∀ t, 0 ≤ 𝓕 g t) (A : ℕ) : ∃ (C : ℝ) (w : _ → ℝ), 0 ≤ w ∧ ∀ M ≥ (1 : ℝ), ∀ ρ : (𝓞 F)ˣ →* Circle,
    ∃ s : Finset (Fin (rank F) → ℝ), (∀ t ∈ s, ‖t‖ ≤ M ∧ ∀ u, ρ u = 𝐞 (t ⬝ᵥ coords (emb u.1))) ∧ ∀ x, ∃ S,
      HasSum (fun u : (𝓞 F)ˣ => (∏ i, g (x i + coords (emb u.1) i)) * conj (ρ u : ℂ)) S ∧ ‖∑ t ∈ s, w t * (𝐞 (t ⬝ᵥ x) : ℂ) - S‖ ≤ C / M ^ A := by
  obtain ⟨C, h⟩ := poisson_lattice k (rank F) A
  have := Fintype.ofFinite (torsion F)
  refine ⟨Fintype.card (torsion F) * |C|, fun t => Fintype.card (torsion F) * ∏ i, ‖𝓕 g (t i)‖, fun t => by dsimp; positivity, fun M l ρ => ?_⟩
  obtain ⟨s, m, h⟩ := h M l fun i => ρ (fundSystem F i)
  choose S sum le using h
  have sum (x) : HasSum (fun u : (𝓞 F)ˣ => (∏ i, g (x i + coords (emb u.1) i)) * conj (ρ u : ℂ)) (conj (∑ ζ : torsion F, (ρ ζ : ℂ)) * S x) := by
    let e := Equiv.ofBijective (fun k : torsion F × (Fin (rank F) → ℤ) => k.1 * ∏ i, fundSystem F i ^ k.2 i)
      ((Function.bijective_iff_existsUnique _).2 fun u => by simpa only [eq_comm] using exist_unique_eq_mul_prod F u)
    have a := hasSum_fintype fun ζ : torsion F => conj (ρ ζ : ℂ)
    have b := summable_mul_of_summable_norm a.summable.norm (sum x).summable.norm
    have c := HasSum.mul a (sum x) b
    rw [← e.hasSum_iff, map_sum]
    refine c.congr_fun fun k => ?_
    simp only [Function.comp, e, Equiv.ofBijective_apply, coords_unit]
    simp [coe_circle_prod, prod_mul_distrib]; ring
  by_cases t : ∀ ζ : torsion F, ρ ζ = 1
  · refine ⟨s, fun v i => ⟨(m v i).1, fun u => ?_⟩, fun x => ⟨_, sum x, ?_⟩⟩
    · obtain ⟨⟨ζ, k⟩, rfl, -⟩ := exist_unique_eq_mul_prod F u
      rw [coords_unit]
      simp only [map_mul, t, map_prod, map_zpow, ← (m v i).2, dotProduct, fourierChar_sum, one_mul, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul']
    · simp only [t, Circle.coe_one, sum_const, card_univ, nsmul_one, map_natCast]; push_cast
      simp only [fun t => Complex.norm_of_nonneg' (p t), mul_assoc, ← mul_sum, ← mul_sub, norm_mul, Complex.norm_natCast, mul_div_assoc]
      grw [le, ← le_abs_self]
  refine ⟨∅, by simp, fun x => ⟨_, sum x, ?_⟩⟩
  rw [show ∑ ζ : torsion F, (ρ ζ : ℂ) = 0 from
    sum_hom_units_eq_zero (Circle.coeHom.comp (ρ.comp (torsion F).subtype)) fun e => t fun ζ => Circle.ext congr($e ζ)]
  simp; positivity

end Automorphic.Family
