import Gln.GaussianModel.Foundations.Zeros.Margin.FourierVanishing

noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped ContDiff Real FourierTransform

variable {Γ : Set ℝ} {F : ℂ → ℂ} {φ : ℝ → ℝ} {C D δ σ : ℝ}

def strip : Set ℂ := {t | |t.im| ≤ 1}

def Sparse (Γ : Set ℝ) : Prop := ∃ m : ℝ → ℝ, 0 ≤ m ∧ (Summable fun t => m t / (1 + t ^ 2)) ∧ ∀ t ∈ Γ, 1 ≤ m t

theorem Sparse.symm (h : Sparse Γ) : Sparse {t | t ∈ Γ ∨ -t ∈ Γ} := by
  obtain ⟨m, h0, hs, h1⟩ := h
  refine ⟨fun t => m t + m (-t), fun t => add_nonneg (h0 t) (h0 (-t)), ?_, fun t ht => ht.elim
    (fun h => le_add_of_le_of_nonneg (h1 _ h) (h0 (-t))) fun h => le_add_of_nonneg_of_le (h0 t) (h1 _ h)⟩
  simpa [add_div] using hs.add (hs.comp_injective neg_injective)

def Killed (Γ : Set ℝ) (δ : ℝ) : Prop :=
  ∃ (B : ℂ → ℂ) (C : ℝ), DifferentiableOn ℂ B strip ∧ (∀ t ∈ strip, ‖B t‖ ≤ C) ∧ (∀ γ ∈ Γ, B γ = 0) ∧
    ∀ t ∈ strip, 1 / 4 ≤ t.im → ‖1 - B t‖ ≤ δ * (1 + t.re ^ 2)

theorem lorentz {u : ℂ} (h : |u.im| ≤ 2) :
    u ^ 2 + 8 ≠ 0 ∧ ‖1 + -8 / (u ^ 2 + 8)‖ ≤ 1 ∧ ‖-8 / (u ^ 2 + 8)‖ ≤ 8 / (1 + u.re ^ 2) := by
  rw [abs_le] at h
  have h1 : u.re ^ 2 - 4 ≤ (u ^ 2).re := by simp only [sq, Complex.mul_re]; nlinarith
  generalize u ^ 2 = v at *
  have h2 : 1 + u.re ^ 2 ≤ ‖v + 8‖ := le_trans (by simp; linarith) (Complex.re_le_norm _)
  have h3 : v + 8 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h2)
  refine ⟨h3, ?_, by simp only [norm_div, norm_neg, Complex.norm_ofNat]; gcongr⟩
  rw [one_add_div h3, add_neg_cancel_right, norm_div]
  refine div_le_one_of_le₀ (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  simp [Complex.normSq_apply]; nlinarith

theorem killed_of_summable (h : Summable fun γ : Γ => 1 / (1 + γ.1 ^ 2)) :
    Killed Γ (16 * ∑' γ : Γ, 1 / (1 + γ.1 ^ 2)) := by
  classical
  let k (γ : Γ) (t : ℂ) : ℂ := -8 / ((t - γ.1) ^ 2 + 8)
  have L (γ : Γ) {t : ℂ} (ht : |t.im| ≤ 2) := lorentz (u := t - γ.1) (by simpa)
  have two {t} (ht : t ∈ strip) : |t.im| < 2 := lt_of_le_of_lt ht one_lt_two
  have hk (γ : Γ) {t : ℂ} (ht : |t.im| ≤ 2) : ‖k γ t‖ ≤ 16 * (1 + t.re ^ 2) * (1 / (1 + γ.1 ^ 2)) := by
    refine (L γ ht).2.2.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), Complex.sub_re, Complex.ofReal_re]
    nlinarith [sq_nonneg (2 * t.re - γ), sq_nonneg (t.re * (t.re - γ))]
  have hp {t} (ht : t ∈ strip) := (multipliable_one_add_of_summable
    ((h.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => hk γ (two ht).le)).hasProd
  have hb {t} (ht : t ∈ strip) (s : Finset Γ) : ‖∏ γ ∈ s, (1 + k γ t)‖ ≤ 1 ∧
      ‖1 - ∏ γ ∈ s, (1 + k γ t)‖ ≤ ∑ γ ∈ s, ‖k γ t‖ := by
    induction s using Finset.induction with
    | empty => simp
    | insert γ s hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      refine ⟨(norm_mul_le_of_le (L γ (two ht).le).2.1 ih.1).trans (by simp), ?_⟩
      rw [one_add_mul, ← sub_sub]
      exact (norm_sub_le_of_le ih.2 (norm_mul_le_of_le le_rfl ih.1)).trans (by linarith)
  refine ⟨fun t => ∏' γ, (1 + k γ t), 1, fun t ht => ?_, fun t ht => le_of_tendsto' (Tendsto.norm (hp ht))
    fun s => (hb ht s).1, fun γ hγ => tprod_of_exists_eq_zero ⟨⟨γ, hγ⟩, by simp [k]⟩, fun t ht _ =>
      le_of_tendsto' (Tendsto.const_sub 1 (hp ht)).norm fun s => (hb ht s).2.trans ?_⟩
  · let K := {s : ℂ | |s.im| < 2} ∩ {s | s.re ^ 2 < t.re ^ 2 + 1}
    have hK : IsOpen K := (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
    have hd (γ) : DifferentiableOn ℂ (k γ) K := .div (by fun_prop) (by fun_prop) fun s hs => (L γ hs.1.le).1
    have := (h.mul_left (16 * (1 + (t.re ^ 2 + 1)))).hasProdLocallyUniformlyOn_one_add hK
      (.of_forall fun γ s hs => (hk γ hs.1.le).trans (by gcongr _ * (_ + ?_) * _; exact hs.2.le))
      fun γ => (hd γ).continuousOn
    exact ((TendstoLocallyUniformlyOn.differentiableOn this (.of_forall fun s =>
      .fun_finsetProd fun γ _ => (hd γ).const_add 1) hK).differentiableAt
        (hK.mem_nhds ⟨two ht, by simp⟩)).differentiableWithinAt
  · refine (Finset.sum_le_sum fun γ _ => hk γ (two ht).le).trans ?_
    rw [← Finset.mul_sum, mul_right_comm]; gcongr
    exact h.sum_le_tsum s fun _ _ => by positivity

theorem Killed.mono {Γ' δ'} (h : Killed Γ δ) (hΓ : Γ' ⊆ Γ) (hδ : δ ≤ δ') : Killed Γ' δ' := by
  obtain ⟨B, C, h1, h2, h3, h4⟩ := h
  exact ⟨B, C, h1, h2, fun γ h => h3 γ (hΓ h), fun t a b => (h4 t a b).trans (by gcongr)⟩

theorem Killed.insert {δ'} (h : Killed Γ δ) (hδ : δ < δ') (γ : ℝ) : Killed (insert γ Γ) δ' := by
  obtain ⟨B, C, h1, h2, h3, h4⟩ := h
  obtain ⟨L, L0, hL⟩ := ((eventually_ge_atTop 0).and
    ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_lt_const (u := δ' - δ) (by simpa))).exists
  let e (t : ℂ) := Complex.exp (4 * L * (t - γ) * I)
  have he {t : ℂ} {s} (h : -(4 * L * t.im) ≤ s) : ‖e t‖ ≤ Real.exp s := by simpa [e, Complex.norm_exp] using h
  refine ⟨fun t => B t - B t * e t, C + C * Real.exp (4 * L), h1.sub (h1.mul (by fun_prop)), fun t ht =>
    norm_sub_le_of_le (h2 t ht) (norm_mul_le_of_le (h2 t ht) (he (by nlinarith [neg_le_of_abs_le (a := t.im) ht]))), ?_,
    fun t ht h => ?_⟩
  · rintro _ (rfl | h)
    · simp [e]
    · simp [h3 _ h]
  · rw [← sub_add]
    refine (norm_add_le_of_le (h4 t ht h) (norm_mul_le_of_le (h2 t ht) (he (s := -L) (by nlinarith)))).trans ?_
    nlinarith [sq_nonneg t.re]

theorem Sparse.killed (h : Sparse Γ) (hδ : 0 < δ) : Killed Γ δ := by
  classical
  obtain ⟨m, h0, hs, h1⟩ := h
  obtain ⟨s, hl⟩ := ((tendsto_tsum_compl_atTop_zero fun t => m t / (1 + t ^ 2)).eventually_lt_const
    (u := δ / 32) (by positivity)).exists
  have le (γ : ↥(Γ \ s)) : 1 / (1 + γ.1 ^ 2) ≤ m γ / (1 + γ.1 ^ 2) := by gcongr; exact h1 _ γ.2.1
  have sm := (hs.subtype (· ∈ Γ \ s)).of_nonneg_of_le (fun _ => by positivity) le
  have high : Killed (Γ \ s) (δ / 2) := (killed_of_summable sm).mono le_rfl <| by
    have := (sm.tsum_le_tsum_of_inj (g := fun t : {x // x ∉ s} => m t / (1 + t.1 ^ 2)) (fun γ => ⟨γ.1, γ.2.2⟩)
      (fun _ _ h => Subtype.ext (by simpa using h)) (fun t _ => div_nonneg (h0 t) (by positivity)) le
      (hs.subtype _)).trans_lt hl
    linarith
  have all (u : Finset ℝ) : ∀ δ' > δ / 2, Killed (u ∪ Γ \ s) δ' := by
    induction u using Finset.induction with
    | empty => exact fun _ h => high.mono (by simp) h.le
    | insert γ u _ ih =>
      intro δ' h
      obtain ⟨d, a, b⟩ := exists_between h
      simpa [insert_union] using (ih d a).insert b γ
  exact (all s δ (by linarith)).mono (by simp) le_rfl

theorem integrable_line (hF : DifferentiableOn ℂ F strip) (hσ : |σ| ≤ 1)
    (h : ∀ t : ℂ, t.im = σ → (1 + t.re ^ 2) * ‖F t‖ ≤ D) :
    (Integrable fun x : ℝ => F (x + σ * I)) ∧ ‖∫ x : ℝ, F (x + σ * I)‖ ≤ π * D := by
  have b (x : ℝ) : ‖F (x + σ * I)‖ ≤ (1 + x ^ 2)⁻¹ * D := by
    rw [le_inv_mul_iff₀ (by positivity)]; simpa using h (x + σ * I) (by simp)
  have i := integrable_inv_one_add_sq.mul_const D
  exact ⟨i.mono' (hF.continuousOn.comp_continuous (by fun_prop) fun _ => by simpa [strip]).aestronglyMeasurable
    (.of_forall b), (norm_integral_le_of_norm_le i (.of_forall b)).trans (by simp [integral_mul_const])⟩

theorem integral_line (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C)
    (hσ : |σ| ≤ 1) : ∫ x : ℝ, F x = ∫ x : ℝ, F (x + σ * I) := by
  have lim {s : ℝ} (hs : |s| ≤ 1) := intervalIntegral_tendsto_integral
    (integrable_line hF hs fun t ht => h t (by simpa [strip, ht])).1 tendsto_neg_atTop_atBot tendsto_id
  have mem {y : ℝ} (hy : y ∈ uIcc 0 σ) : |y| ≤ 1 := le_trans (by simpa using abs_sub_left_of_mem_uIcc hy) hσ
  have side (g : ℝ → ℝ) (hg : ∀ T, g T ^ 2 = T ^ 2) :
      Tendsto (fun T => ∫ y in (0 : ℝ)..σ, F (g T + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => intervalIntegral.norm_integral_le_of_norm_le_const (C := C / (1 + T ^ 2))
      fun y hy => ?_) ?_
    · rw [le_div_iff₀' (by positivity)]
      simpa [hg] using h (g T + y * I) (by simpa [strip] using mem (uIoc_subset_uIcc hy))
    · simpa using ((tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)).const_div_atTop C).mul_const |σ|
  have := (((lim (s := 0) (by simp)).sub (lim hσ)).add ((side id fun _ => rfl).const_smul I)).sub
    ((side Neg.neg neg_sq).const_smul I)
  simpa [sub_eq_zero] using tendsto_nhds_unique this (tendsto_const_nhds.congr fun T =>
    (Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨-T, 0⟩ ⟨T, σ⟩ (hF.mono fun t ht => mem ht.2)).symm)

def inv (F : ℂ → ℂ) (x : ℝ) : ℂ := ∫ t : ℝ, F t * Complex.exp (-(t * x * I))

theorem norm_inv_le (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C) (hσ : |σ| ≤ 1)
    (hD : ∀ t : ℂ, t.im = σ → (1 + t.re ^ 2) * ‖F t‖ ≤ D) (x : ℝ) : ‖inv F x‖ ≤ π * (D * Real.exp (σ * x)) := by
  have hd : DifferentiableOn ℂ (fun t => F t * Complex.exp (-(t * x * I))) strip := hF.mul (by fun_prop)
  have e (t : ℂ) : (1 + t.re ^ 2) * ‖F t * Complex.exp (-(t * x * I))‖ =
      (1 + t.re ^ 2) * ‖F t‖ * Real.exp (t.im * x) := by simp [Complex.norm_exp, mul_assoc]
  rw [inv, integral_line hd (C := C * Real.exp |x|) (fun t ht => ?_) hσ]
  · exact (integrable_line hd hσ fun t ht => by rw [e, ht]; gcongr; exact hD t ht).2
  · rw [e]
    exact mul_le_mul_of_nonneg (h t ht) (Real.exp_le_exp.2 ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht))) (by positivity) (by positivity)

theorem integrable_real (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C) :
    Integrable fun x : ℝ => F x := by
  simpa using (integrable_line hF (σ := 0) (by simp) fun t ht => h t (by simp [strip, ht])).1

theorem inversion (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C) :
    Integrable (inv F) ∧ ∀ γ : ℝ, ∫ x, inv F x * Complex.exp (γ * x * I) = 2 * π * F γ := by
  have hi := integrable_real hF h
  have e : 𝓕 (fun x : ℝ => F x) = fun v => inv F (2 * π * v) := by
    ext v
    rw [Real.fourier_real_eq_integral_exp_smul, inv]
    congr 1; ext t; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  have hc : Continuous (inv F) := continuous_of_dominated (fun _ => hi.1.mul (by fun_prop))
    (fun x => .of_forall fun t => by simp [Complex.norm_exp]) hi.norm (.of_forall fun _ => by fun_prop)
  have i : Integrable (inv F) := integrable_of_decay (π * C) 1 one_pos hc.aestronglyMeasurable fun x => by
    have b (s : ℝ) (hs : |s| ≤ 1) := norm_inv_le hF h hs (fun t ht => h t (by simpa [strip, ht])) x
    rcases le_total x 0 with hx | hx
    · simpa [abs_of_nonpos hx, mul_assoc] using b 1 (by simp)
    · simpa [abs_of_nonneg hx, mul_assoc] using b (-1) (by simp)
  refine ⟨i, fun γ => ?_⟩
  have := hi.fourierInv_fourier_eq (e ▸ i.comp_mul_left' (by positivity)) (v := γ)
    (hF.continuousOn.comp_continuous Complex.continuous_ofReal (by simp [strip])).continuousAt
  have s := Measure.integral_comp_mul_left (fun x => inv F x * Complex.exp (γ * x * I)) (2 * π)
  rw [abs_of_pos (by positivity), eq_inv_smul_iff₀ (by positivity), Complex.real_smul] at s
  rw [← this, ← s, e, Real.fourierInv_eq']
  congr 1
  · simp
  congr 1; ext v; rw [smul_eq_mul, mul_comm]; congr 3; simp; ring

def Below (b w : ℝ → ℝ) : Prop := ∀ x, |b x| ≤ w x ∧ ∀ h, |h| ≤ 1 → |b (x + h) - b x| ≤ |h| * w x

theorem Below.min {b v w : ℝ → ℝ} (h : Below b v) (h' : Below b w) : Below b fun x => min (v x) (w x) :=
  fun x => ⟨le_min (h x).1 (h' x).1, fun y hy => by
    rw [mul_min_of_nonneg _ _ (abs_nonneg y)]; exact le_min ((h x).2 y hy) ((h' x).2 y hy)⟩

theorem norm_exp_sub_one {t : ℂ} (ht : t ∈ strip) {h : ℝ} (hh : |h| ≤ 1) :
    ‖Complex.exp (-(t * h * I)) - 1‖ ≤ 8 * |h| * (1 + t.re ^ 2) := by
  have ht : |t.im| ≤ 1 := ht
  have a : ‖-(t * h * I)‖ ≤ 2 * (1 + t.re ^ 2) * |h| := by
    simp only [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; gcongr
    nlinarith [t.norm_le_abs_re_add_abs_im, sq_abs t.re, sq_nonneg (|t.re| - 1)]
  rcases le_total ‖-(t * h * I)‖ 1 with b | b
  · linarith [Complex.norm_exp_sub_one_le b, norm_nonneg (-(t * h * I))]
  · have : ‖Complex.exp (-(t * h * I))‖ ≤ Real.exp 1 := by
      simpa [Complex.norm_exp] using (le_abs_self (t.im * h)).trans
        ((abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg h) ht).trans hh))
    linarith [norm_sub_le_of_le this norm_one.le, Real.exp_one_lt_three]

theorem drop_sq {t : ℂ} (h : (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ C) : (1 + t.re ^ 2) * ‖F t‖ ≤ C :=
  le_trans (by gcongr; nlinarith [sq_nonneg t.re]) h

theorem below_inv (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ C) (hσ : |σ| ≤ 1)
    (hD : ∀ t ∈ strip, t.im = σ → (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ D / 4) :
    Below (fun x => (inv F x).re / (2 * π)) fun x => D * Real.exp (σ * x) := by
  have mem {t : ℂ} (ht : t.im = σ) : t ∈ strip := by simpa [strip, ht]
  have re {z : ℂ} {a b : ℝ} (h : ‖z‖ ≤ π * a) (e : 0 ≤ a → a ≤ 2 * b) : |z.re / (2 * π)| ≤ b := by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
    nlinarith [z.abs_re_le_norm, Real.pi_pos, e (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) Real.pi_pos)]
  refine fun x => ⟨re (norm_inv_le hF (fun t ht => drop_sq (h t ht)) hσ (fun t ht => drop_sq (hD t (mem ht) ht)) x)
    fun _ => by linarith, fun y hy => ?_⟩
  let F' (t : ℂ) := F t * (Complex.exp (-(t * y * I)) - 1)
  have b {t c} (ht : t ∈ strip) (h : (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ c) : (1 + t.re ^ 2) * ‖F' t‖ ≤ 8 * |y| * c := calc
    _ ≤ (1 + t.re ^ 2) * (‖F t‖ * (8 * |y| * (1 + t.re ^ 2))) := by
      gcongr; exact norm_mul_le_of_le le_rfl (norm_exp_sub_one ht hy)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h (abs_nonneg y)]
  have i (x : ℝ) : Integrable fun t : ℝ => F t * Complex.exp (-(t * x * I)) :=
    (integrable_real hF fun t ht => drop_sq (h t ht)).mul_bdd (c := 1) (by fun_prop) (by simp [Complex.norm_exp])
  have e : inv F (x + y) - inv F x = inv F' x := by
    rw [inv, inv, ← integral_sub (i _) (i _), inv]
    congr 1; ext t
    simp only [F', Complex.ofReal_add, mul_add, add_mul, neg_add, Complex.exp_add]; ring
  simp only [← sub_div, ← Complex.sub_re, e]
  exact re (norm_inv_le (F := F') (hF.mul (by fun_prop)) (fun t ht => b ht (h t ht)) hσ
    (fun t ht => b (mem ht) (hD t (mem ht) ht)) x) fun _ => by linarith

theorem integrable_test (h : Continuous φ) (hs : HasCompactSupport φ) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable fun x => φ x * g x :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (hs.comp_left (g := Complex.ofReal) rfl).mul_right

theorem fourier_deriv_eq_neg_mul (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (t : ℂ) : ft (deriv φ) t = -(ft φ t * (t * I)) := by
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => (φ x : ℂ)) (u' := fun x => ↑(deriv φ x))
    (v := fun x => Complex.exp (t * x * I)) (v' := fun x => Complex.exp (t * x * I) * (t * I))
    (fun x _ => (h.differentiable (by simp) x).hasDerivAt.ofReal_comp)
    (fun x _ => by simpa using (((hasDerivAt_id x).ofReal_comp.const_mul t).mul_const I).cexp)
    (integrable_test h.continuous hs (by fun_prop))
    (integrable_test (h.continuous_deriv (by simp)) hs.deriv (by fun_prop)) (integrable_test h.continuous hs (by fun_prop))
  simp only [← mul_assoc (φ _ : ℂ), integral_mul_const] at this
  simp only [ft, this, neg_neg]

theorem fourier_rapid_decay_on_strip (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (n : ℕ) :
    ∃ C > 0, ∀ t ∈ strip, (1 + t.re ^ 2) ^ n * ‖ft φ t‖ ≤ C := by
  induction n generalizing φ with
  | zero =>
    have := h.continuous
    refine ⟨(∫ x, |φ x| * Real.exp |x|) + 1, by positivity, fun t ht => ?_⟩
    rw [pow_zero, one_mul]
    refine le_add_of_le_of_nonneg (norm_integral_le_of_norm_le (Continuous.integrable_of_hasCompactSupport
      (by fun_prop) hs.abs.mul_right) (.of_forall fun x => ?_)) zero_le_one
    rw [norm_term]; gcongr
    exact (le_abs_self _).trans (by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) ht)
  | succ n ih =>
    have h' := (contDiff_infty_iff_deriv.1 h).2
    obtain ⟨A, A0, hA⟩ := ih h hs
    obtain ⟨B, B0, hB⟩ := ih (contDiff_infty_iff_deriv.1 h').2 hs.deriv.deriv
    refine ⟨A + B, by positivity, fun t ht => le_trans ?_ (add_le_add (hA t ht) (hB t ht))⟩
    calc _ ≤ (1 + t.re ^ 2) ^ n * (1 + ‖t‖ ^ 2) * ‖ft φ t‖ := by
          rw [pow_succ]; gcongr _ * (_ + ?_) * _; exact sq_le_sq.2 (by simpa using t.abs_re_le_norm)
      _ = _ := by simp [fourier_deriv_eq_neg_mul h' hs.deriv, fourier_deriv_eq_neg_mul h hs]; ring

theorem differentiable_fourierTransform (h : Continuous φ) (hs : HasCompactSupport φ) : Differentiable ℂ (ft φ) := fun _ =>
  differentiableAt_fourierTransform one_pos h.measurable (Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.abs.mul_right)

theorem Sparse.dense (hΓ : Sparse Γ) (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hδ : 0 < δ) :
    ∃ C ≥ 0, ∃ b, Below b (wt δ C) ∧ Principal Γ fun x => φ x - b x := by
  obtain ⟨A, A0, hA⟩ := fourier_rapid_decay_on_strip h hs 3
  obtain ⟨A', A0', hA'⟩ := fourier_rapid_decay_on_strip h hs 2
  obtain ⟨B, C, h1, h2, h3, h4⟩ := hΓ.symm.killed (δ := δ / 4 / A) (by positivity)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h2 0 (by simp [strip]))
  let F (t : ℂ) := ft φ t * (1 - B t)
  have hF : DifferentiableOn ℂ F strip := (differentiable_fourierTransform h.continuous hs).differentiableOn.mul (h1.const_sub 1)
  have hC (t) (ht : t ∈ strip) : (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ A' * (1 + C) := by
    rw [norm_mul, ← mul_assoc]; gcongr; exacts [hA' t ht, norm_sub_le_of_le norm_one.le (h2 t ht)]
  have small {s : ℝ} (a : |s| ≤ 1) (b : 1 / 4 ≤ s) := below_inv (D := δ) hF hC a fun t ht e => calc
    _ ≤ (1 + t.re ^ 2) ^ 2 * (‖ft φ t‖ * (δ / 4 / A * (1 + t.re ^ 2))) := by
      rw [norm_mul]; gcongr; exact h4 t ht (e ▸ b)
    _ = (1 + t.re ^ 2) ^ 3 * ‖ft φ t‖ * (δ / 4 / A) := by ring
    _ ≤ A * (δ / 4 / A) := by gcongr; exact hA t ht
    _ = δ / 4 := by field_simp
  obtain ⟨i, e⟩ := inversion hF fun t ht => drop_sq (hC t ht)
  have iφ : Integrable φ := h.continuous.integrable_of_hasCompactSupport hs
  have ib : Integrable fun x => (inv F x).re / (2 * π) := i.re.div_const _
  refine ⟨4 * (A' * (1 + C)), by positivity, _, ((small (by norm_num) (by norm_num)).min
    (small (by norm_num) le_rfl)).min (below_inv hF hC (by norm_num) fun t ht _ => by linarith [hC t ht]),
    iφ.sub ib, fun {γ} hγ => ?_⟩
  have j (γ : ℝ) : Integrable fun x : ℝ => inv F x * Complex.exp (γ * x * I) :=
    i.mul_bdd (c := 1) (by fun_prop) (by simp [Complex.norm_exp])
  have key : ft (fun x => (inv F x).re / (2 * π)) γ = (2 * π * F γ + conj (2 * π * F ↑(-γ))) / (4 * π) := by
    rw [← e, ← e, ← integral_conj, ← integral_add (j γ)
      (by exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (j _)), ← integral_div, ft]
    congr 1; ext x
    simp [Complex.re_eq_add_conj, ← Complex.exp_conj]; ring
  rw [fourier_sub_real iφ ib, key]
  simp only [F, h3 γ (.inl hγ), h3 (-γ) (.inr (by simpa))]
  simp [fourier_neg_eq_conj, map_ofNat]; field_simp; ring

end GaussianFoundations.Zeros.Margins
