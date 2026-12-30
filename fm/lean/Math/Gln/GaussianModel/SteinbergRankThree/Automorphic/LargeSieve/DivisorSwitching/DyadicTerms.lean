import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.DivisorSwitching.SmallModuli
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.CongruentIdeals
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Fourier
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.DifferenceKernel

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Switch

open NumberField Finset ComplexConjugate MeasureTheory Poisson
open Complex (I)
open Real (log exp)
open scoped Classical ContDiff Real

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {ε X R : ℝ} {Γ : Finset F} {γ : F}

abbrev Vec (F : Type) [Field F] := InfinitePlace F → ℝ

def logs (γ : F) : Vec F := fun w => log (w γ)

theorem exists_radius {E : Type} [NormedAddCommGroup E] {f : E → ℂ} (h : HasCompactSupport f) : ∃ R ≥ (1 : ℝ), ∀ x, f x ≠ 0 → ‖x‖ ≤ R :=
  have ⟨R, l⟩ := h.isCompact.isBounded.exists_norm_le
  ⟨max R 1, le_max_right .., fun x n => le_max_of_le_left (l x (subset_tsupport _ n))⟩

def Covers (X R : ℝ) (Γ : Finset F) : Prop := ∀ 𝔪 ∈ ideals F X, ∀ 𝔫 ∈ ideals F X, ∀ 𝔮 γ, Links 𝔮 𝔪 𝔫 γ → ‖logs γ‖ ≤ R → γ ∈ Γ

def terms (Z X : ℝ) (Γ : Finset F) := ideals F Z ×ˢ ideals F X ×ˢ ideals F X ×ˢ Γ

def coef (a b : Ideal (𝓞 F) → ℂ) (i : Ideal (𝓞 F) × Ideal (𝓞 F) × Ideal (𝓞 F) × F) : ℂ :=
  if Links i.1 i.2.1 i.2.2.1 i.2.2.2 then a i.2.1 / √i.2.1.absNorm * conj (b i.2.2.1 / √i.2.2.1.absNorm) else 0

theorem Covers.pairBy (h : Covers X R Γ) {K : F → ℂ} (s : ∀ γ, K γ ≠ 0 → ‖logs γ‖ ≤ R) (a b 𝔥) :
    pairBy K X a b 𝔥 = ∑ i ∈ ideals F X ×ˢ ideals F X ×ˢ Γ, coef a b (𝔥, i) * K i.2.2 := by
  simp only [sum_product]
  refine sum_congr rfl fun 𝔪 m => sum_congr rfl fun 𝔫 n => ?_
  rw [tsum_eq_sum (s := Γ) fun γ o => ite_eq_right_iff.2 fun l => not_not.1 fun z => o (h 𝔪 m 𝔫 n _ γ l (s γ z)), mul_sum]
  simp only [coef, mul_ite, ite_mul, mul_zero, zero_mul]

theorem ne_zero_of_coef {Z i} {a b} (m : i ∈ terms Z X Γ) (h : coef a b i ≠ 0) : i.2.2.2 ≠ 0 :=
  (ite_ne_right_iff.1 h).1.ne_zero (mem_ideals.1 (mem_product.1 (mem_product.1 m).2).1).1

def narrow (B : (ι → ℝ) → ℂ) (η ζ x : ι → ℝ) : ℂ := B (x / η) * cis (ζ ⬝ᵥ (x / η))

section

variable {B : (ι → ℝ) → ℂ} {η : ι → ℝ} (h : ∀ w, η w ∈ Set.Ioc 0 1)

include h

theorem prod_mem : ∏ w, η w ∈ Set.Ioc 0 1 := ⟨prod_pos fun w _ => (h w).1, prod_le_one₀ (fun w _ => (h w).1.le) fun w _ => (h w).2⟩

theorem of_narrow (s : ∀ x, B x ≠ 0 → ‖x‖ ≤ R) {ζ x} (n : narrow B η ζ x ≠ 0) : ‖x‖ ≤ R :=
  le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => le_trans (by
    simpa [abs_of_pos (h w).1] using le_div_self (abs_nonneg (x w)) (h w).1 (h w).2) (norm_le_pi_norm (x / η) w)) (s _ (left_ne_zero_of_mul n))

theorem test_narrow (t : IsTest B) (ζ) : IsTest (narrow B η ζ) := by
  obtain ⟨R, -, s⟩ := exists_radius t.compact
  refine ⟨?_, .of_support_subset_isCompact (isCompact_closedBall 0 R) fun x n => mem_closedBall_zero_iff.2 (of_narrow h s n)⟩
  have := t.smooth
  have : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold narrow cis dotProduct; simp only [Pi.div_def]; fun_prop

theorem transform_narrow (t : IsTest B) (ζ ξ) : Poisson.transform (narrow B η ζ) ξ = (∏ w, η w) • Poisson.transform B (η * ξ - ζ) := by
  have := (test_narrow h t ζ).smooth.continuous
  have p := (prod_mem h).1
  conv_lhs => rw [Poisson.transform, ← Real.smul_map_diagonal_volume_pi (D := η) (by simpa using p.ne')]
  rw [integral_smul_measure, integral_map (LinearMap.continuous_of_finiteDimensional _).aemeasurable (by fun_prop), Matrix.det_diagonal,
    abs_of_pos p, ENNReal.toReal_ofReal p.le, Poisson.transform]
  congr with x
  rw [show Matrix.toLin' (.diagonal η) x = η * x from funext (Matrix.mulVec_diagonal η x), narrow,
    show η * x / η = x from funext fun w => mul_div_cancel_left₀ _ (h w).1.ne', mul_assoc, ← cis_add, sub_dotProduct,
    show ξ ⬝ᵥ (η * x) = (η * ξ) ⬝ᵥ x from sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring]
  ring_nf

end

variable [IsTotallyReal F]

theorem hat_narrow {B : Vec F → ℂ} (test : IsTest B) (N : ℕ) : ∃ C ≥ 0, ∃ A : ℕ, ∀ η : Vec F, (∀ w, η w ∈ Set.Ioc 0 1) → ∀ ζ ψ t,
    ‖hat (narrow B η ζ) ψ t‖ ≤ C * (1 + ‖ζ‖) ^ A * ((∏ w, η w) / (1 + (∏ w, η w) * archSize ψ t) ^ N) := by
  obtain ⟨C, c, le⟩ := transform_le test N
  refine ⟨C * 2 ^ N, by positivity, Fintype.card (InfinitePlace F) * N, fun η h ζ ψ t => ?_⟩
  have p := (prod_mem h).1
  rw [hat_eq, transform_narrow h test, archSize_eq_size, norm_smul, Real.norm_of_nonneg p.le]
  generalize (ψ.t - fun _ => t) = ξ
  have := size_pos ξ
  have a : (∏ w, η w) * size ξ ≤ size (η * ξ) := by
    rw [size, size, ← prod_mul_distrib]
    gcongr with w
    · intro w _; have := (h w).1; positivity
    rw [Pi.mul_apply, abs_mul, abs_of_pos (h w).1]; linarith [(h w).2]
  have b : size (η * ξ) ≤ size (η * ξ - ζ) * (1 + ‖ζ‖) ^ Fintype.card (InfinitePlace F) := by
    rw [size, size, ← card_univ, ← prod_const, ← prod_mul_distrib]
    gcongr with w
    have : |ζ w| ≤ _ := norm_le_pi_norm ζ w
    rw [Pi.sub_apply]; nlinarith [abs_sub_abs_le_abs_sub ((η * ξ) w) (ζ w), abs_nonneg ((η * ξ) w - ζ w), norm_nonneg ζ]
  have o := le_size (η * ξ) Units.dirichletUnitTheorem.w₀
  grw [← abs_nonneg] at o
  grw [le, ← show (1 + (∏ w, η w) * size ξ) / (2 * (1 + ‖ζ‖) ^ Fintype.card (InfinitePlace F)) ≤ size (η * ξ - ζ) from (div_le_iff₀ (by positivity)).2 (by linarith)]
  rw [div_pow, mul_pow, pow_mul]; field_simp; rfl

def sgn (γ : F) : Vec F := fun w => (w.embedding γ).re / w γ

theorem coe_re (γ : F) (w : InfinitePlace F) : (w.embedding γ).re = w.embedding γ :=
  Complex.conj_eq_iff_re.1 (RingHom.congr_fun (InfinitePlace.isReal_iff.1 (IsTotallyReal.isReal w)) γ)

theorem place_eq (γ : F) (w : InfinitePlace F) : w γ = |(w.embedding γ).re| := by
  rw [← w.norm_embedding_eq, ← Real.norm_eq_abs, ← Complex.norm_real, coe_re]

theorem sgn_cases (h : γ ≠ 0) (w) : (sgn γ w = 1 ∨ sgn γ w = -1) ∧ |w γ - sgn γ w| = w (γ - 1) := by
  have p := (InfinitePlace.pos_iff (w := w)).2 h
  simp only [sgn, place_eq, abs_pos] at p ⊢
  obtain e | e := abs_choice (w.embedding γ).re <;> simp [e, p, neg_add_eq_sub, abs_sub_comm]

theorem sum_signs {κ : Type} {s : Finset κ} {β : κ → ℂ} {g : κ → F} {M : ℝ} (n : ∀ i ∈ s, β i ≠ 0 → g i ≠ 0)
    (h : ∀ e, (∀ w, e w = 0 ∨ e w = 1) → ‖∑ i ∈ s, β i * sign e (g i)‖ ≤ M) (ξ) :
    ‖∑ i ∈ s, β i * cis (ξ ⬝ᵥ sgn (g i))‖ ≤ 2 ^ Fintype.card (InfinitePlace F) * M := by
  let c (w) (e : Bool) : ℂ := if e then Real.sin (ξ w) * I else Real.cos (ξ w)
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_sum_le_of_le (univ : Finset (InfinitePlace F → Bool)) fun e _ =>
    norm_mul_le_of_le (a₁ := ∏ w, c w (e w)) (r₁ := 1) ?_ (h (fun w => if e w then 1 else 0) (by grind))).trans (by simp))
  · simp only [mul_sum, mul_left_comm _ (β _)]
    rw [sum_comm]
    refine sum_congr rfl fun i m => ?_
    by_cases z : β i = 0; simp [z]
    simp only [← mul_sum, sign, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun w (e : Bool) => c w e * (w.embedding (g i) / w (g i)) ^ (if e then 1 else 0 : ℤ), cis, dotProduct,
      Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    congr with w
    rw [← coe_re, ← Complex.ofReal_div, ← sgn]
    obtain e | e := (sgn_cases (n i m z) w).1 <;> rw [Complex.exp_mul_I, e] <;> simp [c, add_comm]
  rw [norm_prod]
  refine prod_le_one₀ (by simp) fun w _ => ?_
  cases e w <;> simp [c, -Complex.ofReal_sin, -Complex.ofReal_cos, Real.abs_sin_le_one, Real.abs_cos_le_one]

def point (η : Vec F) (γ : F) (r : ℝ) : Vec F × Vec F × Vec F × ℝ := (logs γ / η, η, (1 - sgn γ) / η, r)

def gap (η : Vec F) (γ : F) : Vec F := fun w => (w γ - sgn γ w) / η w

theorem abs_le_exp {x : ℝ} (h : |x| ≤ R) : |x| ≤ exp R * |exp x - 1| := by
  grw [← h]
  obtain p | p := le_total 0 x
  · grw [← Real.one_le_exp (abs_nonneg x), ← le_abs_self (exp x - 1), abs_of_nonneg p]; linarith [Real.add_one_le_exp x]
  · grw [← neg_le_abs (exp x - 1), abs_of_nonpos p, neg_sub, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; linarith [Real.add_one_le_exp (-x)]

theorem exists_fixed {k : Vec F → ℂ} {W : Vec F × ℝ → ℂ} (hk : IsTest k) (hW : IsTest W) : ∃ B G, IsTest B ∧ IsTest G ∧
    ∀ η : Vec F, (∀ w, η w ∈ Set.Ioc 0 1) → ∀ γ ≠ 0, ∀ r, k (logs γ) * W (gap η γ, r) = B (logs γ / η) * G (point η γ r) := by
  obtain ⟨R, -, sk⟩ := exists_radius hk.compact
  obtain ⟨S, one, sW⟩ := exists_radius hW.compact
  obtain ⟨D, smooth, slope⟩ : ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ ∀ x, x * D x = exp x - 1 := by
    have : ContDiff ℝ ∞ (dslope Complex.exp 0) := (Differentiable.contDiff <| differentiableOn_univ.1 <|
      (Complex.differentiableOn_dslope Filter.univ_mem).2 Complex.differentiable_exp.differentiableOn).restrict_scalars ℝ
    exact ⟨_, Complex.reCLM.contDiff.comp (this.comp Complex.ofRealCLM.contDiff), fun x => by
      simpa [Complex.exp_ofReal_re] using congrArg Complex.re (sub_smul_dslope Complex.exp 0 x)⟩
  obtain ⟨B, b, b', -, eB⟩ := Automorphic.Family.exists_cutoff (isCompact_closedBall (0 : Vec F) (exp R * S + 2 * S)) isOpen_univ
    (Set.subset_univ _) (f := fun _ => (1 : ℂ)) fun _ _ => contDiffAt_const
  obtain ⟨E, e, e', -, eE⟩ := Automorphic.Family.exists_cutoff (isCompact_closedBall (0 : Vec F × Vec F × Vec F × ℝ) (exp R * S + 2 * S)) isOpen_univ
    (Set.subset_univ _) (f := fun _ => (1 : ℂ)) fun _ _ => contDiffAt_const
  have := hk.smooth; have := hW.smooth
  refine ⟨B, fun p => E p * (k (p.2.1 * p.1) * W (fun w => p.1 w * D (p.2.1 w * p.1 w) + p.2.2.1 w, p.2.2.2)), ⟨b, b'⟩, ⟨by fun_prop, e'.mul_right⟩, fun η h γ n r => ?_⟩
  have ex (w) : exp (logs γ w) = w γ := Real.exp_log (InfinitePlace.pos_iff.2 n)
  have can (w) : η w * (logs γ w / η w) = logs γ w := mul_div_cancel₀ _ (h w).1.ne'
  suffices k (logs γ) * W (gap η γ, r) = B (logs γ / η) * (E (point η γ r) * (k (logs γ) * W (gap η γ, r))) by
    refine this.trans ?_
    dsimp only
    congr 4
    · exact (funext can).symm
    congr with w
    simp only [point, gap, Pi.div_apply, can, div_mul_eq_mul_div, slope, ex, Pi.sub_apply, Pi.one_apply]; ring
  by_cases z : k (logs γ) * W (gap η γ, r) = 0; simp [z]
  have x (w) : |logs γ w| ≤ R := (norm_le_pi_norm _ w).trans (sk _ (left_ne_zero_of_mul z))
  obtain ⟨g, l⟩ := norm_prod_le_iff.1 (sW _ (right_ne_zero_of_mul z))
  replace g (w) : |gap η γ w| ≤ S := (norm_le_pi_norm _ w).trans g
  have y (w : InfinitePlace F) : |(w γ - 1) / η w| ≤ S := by
    grw [← g w, gap, abs_div, abs_div]
    gcongr ?_ / _
    have := apply_nonneg w γ
    obtain e | e := (sgn_cases n w).1 <;> grind
  have p : 0 ≤ exp R * S := by positivity
  have le : ‖point η γ r‖ ≤ exp R * S + 2 * S := by
    simp only [point, norm_prod_le_iff, pi_norm_le_iff_of_nonempty, Real.norm_eq_abs, Pi.div_apply] at l ⊢
    refine ⟨fun w => le_add_of_le_of_nonneg ?_ (by positivity), fun w => by linarith [abs_of_pos (h w).1, (h w).2], fun w => ?_, by linarith⟩
    · grw [← y w, abs_div, abs_div, abs_le_exp (x w), ex, mul_div_assoc]
    grw [show (1 - sgn γ) w / η w = gap η γ w - (w γ - 1) / η w by simp [gap]; ring, abs_sub, g, y]; linarith
  rw [eE _ (mem_closedBall_zero_iff.2 le), eB (logs γ / η) (mem_closedBall_zero_iff.2 ((norm_fst_le _).trans le)), one_mul, one_mul]

omit [IsTotallyReal F] in
theorem exists_dot (L : Vec F →ₗ[ℝ] ℝ) : ∃ ξ, ∀ x, L x = ξ ⬝ᵥ x :=
  ⟨_, fun x => (L.pi_apply_eq_sum_univ x).trans (dotProduct_comm ..)⟩

omit [IsTotallyReal F] in
theorem linearForm_point_decomposition (L : (Vec F × Vec F × Vec F × ℝ) →L[ℝ] ℝ) (η : Vec F) : ∃ (c u : ℝ) (ζ ξ : Vec F), |u| ≤ ‖L‖ ∧ ‖ζ‖ ≤ ‖L‖ ∧
    ∀ γ r, L (point η γ r) = c + u * r + ζ ⬝ᵥ (logs γ / η) + ξ ⬝ᵥ sgn γ := by
  obtain ⟨ζ, z⟩ := exists_dot (L.toLinearMap ∘ₗ .inl ..)
  obtain ⟨ξ, x⟩ := exists_dot (L.toLinearMap ∘ₗ .inr .. ∘ₗ .inr .. ∘ₗ .inl .. ∘ₗ .mulRight ℝ (-η⁻¹))
  refine ⟨L (0, η, η⁻¹, 0), L (0, 0, 0, 1), ζ, ξ, by simpa using L.le_opNorm (0, 0, 0, 1), (pi_norm_le_iff_of_nonempty _).2 fun w => ?_, fun γ r => ?_⟩
  · have := z (Pi.single w 1)
    simp at this
    simpa [this, Pi.norm_single] using L.le_opNorm (Pi.single w 1, 0)
  rw [← z, ← x, mul_comm, ← smul_eq_mul, ← map_smul]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ← map_add L]
  congr 1; ext <;> simp [point]; ring

theorem piece [HasHybrid F] [HasExpansion F] [HasSigned F] {k : Vec F → ℂ} {W : Vec F × ℝ → ℂ} (hk : IsTest k) (hW : IsTest W) (p : 0 < ε) (l : ε ≤ 1) (N : ℕ) :
    ∃ C R, ∀ Z > 0, ∀ {X a b T Γ}, Means N Z X a b T → Covers X R Γ → ∀ η : Vec F, (∀ w, η w ∈ Set.Ioc 0 1) →
      ∀ (θ : Ideal (𝓞 F) → ℂ) (r : Ideal (𝓞 F) → ℝ), (∀ 𝔥, ‖θ 𝔥‖ ≤ 1) →
        ‖∑ i ∈ terms ((∏ w, η w) * Z) X Γ, θ i.1 * coef a b i * (k (logs i.2.2.2) * W (gap η i.2.2.2, log i.2.2.1.absNorm + r i.1))‖ ≤ C * ((Z ^ ε) ^ 2 * T) := by
  obtain ⟨B, G, hB, hG, eq⟩ := exists_fixed hk hW
  obtain ⟨R, -, supp⟩ := exists_radius hB.compact
  obtain ⟨C, hC, sum⟩ := sum_moduli F p l N
  obtain ⟨D, hD, A, decay⟩ := hat_narrow hB (N + 2)
  obtain ⟨E, expand⟩ := Automorphic.Fourth.expand_test hG.smooth hG.compact (A + N)
  refine ⟨E * (2 ^ Fintype.card (InfinitePlace F) * C * D * 8 ^ (A + N)), R, fun Z z X a b T Γ means cover η h θ r one => ?_⟩
  rw [mul_assoc E]
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun i m => ?_)) (expand (terms ((∏ w, η w) * Z) X Γ)
    (fun i => point η i.2.2.2 (log i.2.2.1.absNorm + r i.1)) (fun i => θ i.1 * coef a b i * B (logs i.2.2.2 / η)) _ fun L => ?_)
  · by_cases n : coef a b i = 0; simp [n]
    rw [eq η h _ (ne_zero_of_coef m n), ← mul_assoc]
  obtain ⟨c, u, ζ, ξ, hu, hζ, split⟩ := linearForm_point_decomposition ((2 * π) • L) η
  have := means.nonneg
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun i _ => ?_)) ((sum_signs (s := terms ((∏ w, η w) * Z) X Γ) (g := (·.2.2.2))
    (β := fun i => coef a b i * (θ i.1 * cis (c + u * r i.1) * cis (u * log i.2.2.1.absNorm) * narrow B η ζ (logs i.2.2.2)))
    (M := C * (D * (1 + ‖ζ‖) ^ A) * (Z ^ ε) ^ 2 * (1 + |u|) ^ N * T) (fun i m n => ne_zero_of_coef m (left_ne_zero_of_mul n)) (fun e par => ?_) ξ).trans ?_)
  · change _ * cis (((2 * π) • L) _) = _
    simp only [split, mul_add, cis_add, narrow]; ring
  · grw [← sum Z z means _ (prod_mem h) _ (by positivity) (test_narrow h hB ζ) (decay η h ζ) e par u]
    rw [terms, sum_product]
    refine norm_sum_le_of_le _ fun 𝔥 _ => le_of_eq_of_le ?_ (mul_le_of_le_one_left (a := ‖θ 𝔥 * cis (c + u * r 𝔥)‖) (norm_nonneg _) (by simpa using one 𝔥))
    rw [← norm_mul, cover.pairBy fun γ n => by exact of_narrow h supp (right_ne_zero_of_mul n), mul_sum]
    congr! 2 with i
    simp only [coef, shift]
    split_ifs; swap; simp
    simp only [map_div₀, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, cis]
    unfold logs; push_cast; ring_nf
  have le : 1 + ‖(2 * π) • L‖ ≤ 8 * (1 + ‖L‖) := by
    grw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, Real.pi_le_four]; linarith
  grw [hu, hζ, le, le]
  simp only [mul_pow, pow_add]; linarith

end SteinbergRankThree.Analysis.Sieve.Switch
