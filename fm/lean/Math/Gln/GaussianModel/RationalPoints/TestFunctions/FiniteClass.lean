import Gln.GaussianModel.RationalPoints.TestFunctions.BlaschkePaleyWiener
import Gln.GaussianModel.RationalPoints.TestFunctions.PrincipalProfiles

noncomputable section
namespace GaussianFoundations.Points.Tests
open Filter Topology MeasureTheory Set ComplexConjugate Zeros
open Margins (strip inv)
open Complex (I)
open scoped Real
variable {Z : Flow} {F : ℂ → ℂ} {p : Z → ℂ} {C A : ℝ}

theorem norm_inv_le (d : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C) (x : ℝ) :
    ‖inv F x‖ ≤ π * (C * Real.exp (-|x|)) := by
  have b (s : ℝ) (l : |s| ≤ 1) := Margins.norm_inv_le d h l (fun t e => h t (by simpa [strip, e])) x
  rcases le_total x 0 with l | l
  · simpa [abs_of_nonpos l] using b 1 (by simp)
  · simpa [abs_of_nonneg l] using b (-1) (by simp)

theorem below_inv {n : ℕ} (d : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) ^ (n + 1) * ‖F t‖ ≤ C) {c : ℂ} (u : ‖c‖ = 1) :
    Below n (fun z => (inv F (Z.pos z) * c).re) fun z => 8 ^ n * (π * (C * Real.exp (-|Z.pos z|))) := by
  induction n generalizing F C with
  | zero => exact fun z => by grw [Complex.abs_re_le_norm]; simpa [u] using norm_inv_le d (by simpa using h) _
  | succ n ih =>
    have k (t) (m : t ∈ strip) : (1 + t.re ^ 2) * ‖F t‖ ≤ C := le_trans (by gcongr; exact le_self_pow₀ (by simp [sq_nonneg]) (by simp)) (h t m)
    refine ⟨fun z => ?_, fun z l => (ih (F := fun t => F t * (Complex.exp (-(t * Z.pos z * I)) - 1)) (C := 8 * size z * C)
      (d.mul (by fun_prop)) fun t m => ?_).congr (fun x => ?_) fun x => le_of_eq (by simp; ring)⟩
    · beta_reduce; grw [Complex.abs_re_le_norm, norm_mul, u, mul_one, ← norm_inv_le d k]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))
    · have := size_nonneg z
      grw [norm_mul, Margins.norm_exp_sub_one m l, abs_pos_le_size, ← h t m]; exact le_of_eq (by ring)
    have i (x : ℝ) : Integrable fun t : ℝ => F t * Complex.exp (-(t * x * I)) :=
      (Margins.integrable_real d k).mul_bdd (c := 1) (by fun_prop) (by simp [Complex.norm_exp])
    rw [diff, ← Complex.sub_re, ← sub_mul, inv, inv, ← integral_sub (i _) (i _), inv]
    congr 3; ext t
    simp only [Z.pos_mul, Complex.ofReal_add, mul_add, add_mul, neg_add, Complex.exp_add]; ring

def invTransformMulPoly (F : ℂ → ℂ) (p : Z → ℂ) (z : Z) : ℝ := (2 * π)⁻¹ * (Real.exp (-(1 / 2) * Z.pos z) * (inv F (Z.pos z) * p z).re)

theorem exp_mul_exp_abs (z : Z) : Real.exp (-(1 / 2) * Z.pos z) * Real.exp (-|Z.pos z|) = decay z := by rw [← Real.exp_add, decay]; ring_nf

theorem abs_wave_le_mul_decay (d : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C) (b : ∀ z, ‖p z‖ ≤ A) (z) :
    |invTransformMulPoly F p z| ≤ C * A / 2 * decay z := by
  grw [invTransformMulPoly, abs_mul, abs_of_pos (by positivity), abs_mul, Real.abs_exp, Complex.abs_re_le_norm, norm_mul_le_of_le (norm_inv_le d h _) (b z), ← exp_mul_exp_abs]
  exact le_of_eq (by field_simp)

namespace Rapid
variable (h : Rapid F) (m : p ∈ polys Z)
include h m

theorem integral_invTransform_mul_exp_mul (t : ℝ) : (Integrable fun z => inv F (Z.pos z) * Complex.exp (t * Z.pos z * I) * p z) ∧
    ∫ z, inv F (Z.pos z) * Complex.exp (t * Z.pos z * I) * p z = 2 * π * F t * ∫ g, p g ∂haar Z := by
  obtain ⟨C, b⟩ := h.le 1; obtain ⟨A, a⟩ := polys.bdd m
  obtain ⟨i, e⟩ := Margins.inversion (C := C) h.1 (by simpa using b)
  exact ⟨((integrable_comp_pos i).mul_bdd (c := 1) (by fun_prop) (by simp [Complex.norm_exp])).mul_bdd (polys.continuous m).aestronglyMeasurable (.of_forall a),
    e t ▸ integral_pos_mul (fun x => inv F x * Complex.exp (t * x * I)) (polys.real_mul m)⟩

theorem rough : Rough (invTransformMulPoly F p) := by
  obtain ⟨C, b⟩ := h.le 1; obtain ⟨A, a⟩ := polys.bdd m
  have l := abs_wave_le_mul_decay (C := C) h.1 (by simpa using b) a
  exact ⟨(AEStronglyMeasurable.mul (by fun_prop) (Complex.continuous_re.comp_aestronglyMeasurable
    (by simpa using (h.integral_invTransform_mul_exp_mul m 0).1.1))).const_mul _, _, by simpa using (abs_nonneg _).trans (l 1), l⟩

theorem test (lie : Z.Lie) : Test (invTransformMulPoly F p) := by
  have t (c : ℂ) (u : ‖c‖ = 1) : Test fun z => Real.exp (-(1 / 2) * Z.pos z) * (inv F (Z.pos z) * c).re := ⟨fun n => by
    obtain ⟨C, b⟩ := h.le (n + 1); obtain ⟨A, -, a⟩ := exists_below_exp (Z := Z) n
    exact ⟨A * 8 ^ n * π * C, (a (by norm_num) (below_inv h.1 b u)).mono fun z => le_of_eq (by
      rw [Pi.smul_apply, smul_eq_mul, ← exp_mul_exp_abs]; ring)⟩⟩
  convert (((t 1 (by simp)).mul_poly lie m).sub ((t I (by simp)).mul_poly lie (SMulMemClass.smul_mem I m))).smul (2 * π)⁻¹
  ext z; simp [invTransformMulPoly]; ring

theorem hat_invTransformMulPoly (σ : URep Z) (t : ℝ) :
    σ.hat (1 / 2 + t * I) (invTransformMulPoly F p) = (2⁻¹ : ℂ) • (F t • σ.mean p + conj (F (-t : ℝ)) • σ.mean (star p)) := by
  ext i j
  obtain ⟨a, e⟩ := h.integral_invTransform_mul_exp_mul (mul_mem m (σ.entry_mem i j)) t
  obtain ⟨a', e'⟩ := h.integral_invTransform_mul_exp_mul (mul_mem m (star_mem (σ.entry_mem i j))) (-t)
  have s := integral_add a (Complex.conjCLE.toContinuousLinearMap.integrable_comp a')
  rw [ContinuousLinearMap.integral_comp_comm _ a', e, e'] at s
  refine .trans ?_ ((congrArg ((4 * π : ℂ)⁻¹ * ·) s).trans ?_)
  · rw [← integral_const_mul, σ.hat_apply]
    congr 1; ext z
    have : Complex.exp ((1 / 2 + t * I) * Z.pos z) = Complex.exp (t * Z.pos z * I) / Complex.exp (-(1 / 2) * Z.pos z) := by rw [← Complex.exp_sub]; ring_nf
    simp only [invTransformMulPoly, Complex.ofReal_mul, Complex.re_eq_add_conj, this]
    simp [← Complex.exp_conj]; field_simp; ring
  · simp [URep.mean_apply, ← integral_conj, map_ofNat]; field_simp; ring

end Rapid

open Classical in
theorem mean_char {χ : Z → ℂ} (h : χ ∈ Irr Z) {σ : URep Z} (i : σ.Irreducible) : σ.mean (χ 1 • star χ) = if σ.char = χ then 1 else 0 := by
  ext a b
  simp only [URep.mean_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, mul_comm (star χ _)]
  split_ifs with e
  · simp [← e, i.integral_entry_char, Matrix.one_apply, i.dim_pos.ne']
  · obtain ⟨ρ, k, rfl⟩ := h; simp [i.integral_entry_char_ne k e]

end GaussianFoundations.Points.Tests

namespace GaussianFoundations.Zeros.Spectrum
open Filter Topology MeasureTheory Set Points Tests
open Complex (I)
variable {Z : Flow} {S : Spectrum Z} {f g ψ : Z → ℝ} {ε : ℝ}

theorem exists_unit (S : Spectrum Z) (s : Finset ((Z → ℂ) × ℝ)) (c : ∀ p ∈ s, (star p.1, -p.2) ∈ s) :
    ∃ f, Rough f ∧ (Z.Lie → Test f) ∧ (∀ z, Z.pos z < 0 → f z = 0) ∧ ∀ σ : URep Z, σ.Irreducible → ∀ t : ℝ,
      ((σ.char, t) ∈ s → σ.hat (1 / 2 + t * I) f = 1) ∧ ((σ.char, t) ∉ s → S.m σ.char t ≠ 0 → σ.hat (1 / 2 + t * I) f = 0) := by
  classical
  have sp (χ) : Margins.Sparse {t | (χ, t) ∈ s ∨ S.m χ t ≠ 0} := ⟨fun t => if (χ, t) ∈ s then 1 else S.m χ t,
    fun t => ite_nonneg zero_le_one (S.zero_le_m χ t), (S.summable χ).congr_cofinite
      (((Prod.mk_right_injective χ).tendsto_cofinite.eventually s.eventually_cofinite_notMem).mono fun t n => by simp [n]),
    fun t m => by beta_reduce; split_ifs with n; exacts [le_rfl, S.one_le (m.resolve_left n)]⟩
  choose F r v e using fun p : (Z → ℂ) × ℝ => exists_peak (sp p.1) p.2
  let P (χ : Z → ℂ) := if χ ∈ Irr Z then χ 1 • star χ else 0
  have m (χ) : P χ ∈ polys Z := ite_mem.2 ⟨fun ⟨σ, _, e⟩ => SMulMemClass.smul_mem _ (star_mem (e ▸ σ.char_mem)), fun _ => zero_mem _⟩
  have st (χ) : star (P χ) = P (star χ) := by
    have : star χ ∈ Irr Z ↔ χ ∈ Irr Z := ⟨fun h => star_star χ ▸ Irr.star h, Irr.star⟩
    simp [P, this, apply_ite star]
  refine ⟨∑ p ∈ s, invTransformMulPoly (F p) (P p.1), .sum fun p _ => (r p).rough (m _), fun lie => .sum fun p _ => (r p).test (m _) lie,
    fun z n => by simp [invTransformMulPoly, v _ _ n], fun σ i t => ?_⟩
  suffices (σ.char, t) ∈ s ∨ S.m σ.char t ≠ 0 → σ.hat (1 / 2 + t * I) (∑ p ∈ s, invTransformMulPoly (F p) (P p.1)) = if (σ.char, t) ∈ s then 1 else 0 from
    ⟨fun h => by rw [this (.inl h)]; simp [h], fun n h => by rw [this (.inr h)]; simp [n]⟩
  intro h
  have mean (χ) : σ.mean (P χ) = if σ.char = χ then 1 else 0 := by
    by_cases n : χ ∈ Irr Z
    · simpa [P, n] using mean_char n i
    · ext; simp [P, n, URep.mean_apply, show σ.char ≠ χ from fun e => n ⟨σ, i, e⟩]
  have c' : (star σ.char, -t) ∈ s ↔ (σ.char, t) ∈ s := ⟨fun h => by simpa using c _ h, c _⟩
  have a (p) : F p t • σ.mean (P p.1) = if (σ.char, t) = p then 1 else 0 := by
    by_cases q : σ.char = p.1
    · simp [mean, q, e p t (q ▸ h), Prod.ext_iff]
    · simp [mean, q, Prod.ext_iff]
  have b (p) : (starRingEnd ℂ) (F p (-t : ℝ)) • σ.mean (star (P p.1)) = if (star σ.char, -t) = p then 1 else 0 := by
    by_cases q : star σ.char = p.1
    · rw [e p (-t) (q ▸ h.imp c'.2 (S.conj _ _).trans_ne)]; simp [st, mean, ← q, Prod.ext_iff, apply_ite (starRingEnd ℂ)]
    · simp [st, mean, q, Prod.ext_iff, show σ.char ≠ star p.1 from fun e => q (by simp [e])]
  rw [σ.hat_sum_rough t fun p => (r p).rough (m _)]
  simp only [(r _).hat_invTransformMulPoly (m _), a, b, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, c']; module

theorem exists_test_one (S : Spectrum Z) [S.Growth] (s : Finset ((Z → ℂ) × ℝ)) (c : ∀ p ∈ s, (star p.1, -p.2) ∈ s) : ∃ f, Test f ∧
    ∀ σ : URep Z, σ.Irreducible → ∀ t : ℝ, ((σ.char, t) ∈ s → σ.hat (1 / 2 + t * I) f = 1) ∧
      ((σ.char, t) ∉ s → S.m σ.char t ≠ 0 → σ.hat (1 / 2 + t * I) f = 0) :=
  let ⟨f, _, t, _, h⟩ := S.exists_unit s c; ⟨f, t (Growth.lie S), h⟩

theorem exists_test_eq (S : Spectrum Z) [S.Growth] (s : Finset ((Z → ℂ) × ℝ)) (c : ∀ p ∈ s, (star p.1, -p.2) ∈ s) (u : Finset Z) (a : Z → ℝ) :
    ∃ f, Test f ∧ ∀ σ : URep Z, σ.Irreducible → ∀ t : ℝ, ((σ.char, t) ∈ s → σ.hat (1 / 2 + t * I) f = ∑ z ∈ u, a z • σ.twist t z) ∧
      ((σ.char, t) ∉ s → S.m σ.char t ≠ 0 → σ.hat (1 / 2 + t * I) f = 0) := by
  obtain ⟨f, h, e⟩ := S.exists_test_one s c
  have k (z) := (h.shift z).smul (a z / √(Z.exp z))
  refine ⟨_, .sum (s := u) fun z _ => k z, fun σ i t => ?_⟩
  simp only [σ.hat_sum_rough t fun z => (k z).rough, σ.hat_smul, σ.hat_shift_rough t h, smul_smul, div_mul_cancel₀ _ (sqrt_exp_pos _).ne']
  exact ⟨fun m => by simp only [(e σ i t).1 m, one_mul], fun m n => by rw [(e σ i t).2 m n]; simp⟩

theorem exists_finTest_of_mem (lie : Z.Lie) (h : f ∈ flowTestFunctions Z) (pos : 0 < ε) : ∃ g, S.FinTest g ∧ ∀ z, |g z - f z| ≤ ε * decay z := by
  induction h using flowTestFunctions.induction generalizing ε with
  | add _ _ _ _ a b =>
    obtain ⟨_, h, a⟩ := a (half_pos pos); obtain ⟨_, k, b⟩ := b (half_pos pos)
    exact ⟨_, h.add k, fun z => by grw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, abs_add_le, a, b]; linarith⟩
  | gen φ p d k m =>
    obtain ⟨X, x⟩ := polys.finite (polys.re m); obtain ⟨A, a⟩ := polys.bdd (polys.re m)
    obtain ⟨θ, d', k', e⟩ : ∃ θ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ (fun z => φ (Z.pos z) * (p z).re) = Margins.line θ p :=
      ⟨fun x => Real.exp (1 / 2 * x) * φ x, by fun_prop, k.mul_left, by ext; simp [Margins.line, Real.exp_neg]⟩
    obtain ⟨C, _, c⟩ := Margins.fourier_rapid_decay_on_strip d' k' 2
    obtain ⟨δ, q, l⟩ := exists_pos_mul_lt pos (C * A / 2)
    obtain ⟨s, B, z, dB, b⟩ := exists_blaschke_tail (Margins.sparse S X).symm q
    have r := (rapid_fourier_translate d' k' 0).mul (dB.const_sub 1) fun t m => norm_sub_le_of_le le_rfl (b t m).1
    simp only [Complex.ofReal_zero, sub_zero] at r
    have t := Test.of_mem lie (Margins.line_mem d' k' m); have t' := r.test (polys.re m) lie
    rw [e]
    refine ⟨_, ⟨t.sub t', ((X.finite_toSet.prod (s.finite_toSet.union s.finite_toSet.neg)).preimage Subtype.val_injective.injOn).subset
      fun (π : S.Zero) n => by_contra fun o => n ?_⟩, fun z => ?_⟩
    · rw [cls_sub t t', Pi.sub_apply, cls, cls, r.hat_invTransformMulPoly (polys.re m), Margins.hat_line m,
        show star (fun z => ((p z).re : ℂ)) = fun z => ((p z).re : ℂ) by ext; simp]
      by_cases i : π.char ∈ X
      · have : π.t ∈ Margins.ordinates S X := ⟨_, i, π.m_pos.ne'⟩
        rw [z π.t (.inl this) fun h => o ⟨i, .inl h⟩, z (-π.t) (.inr (by simpa)) fun h => o ⟨i, .inr h⟩]
        simp [Margins.fourier_neg_eq_conj]; module
      · simp [x _ π.irreducible (by simpa)]
    · rw [Pi.sub_apply, sub_sub_cancel_left, abs_neg]
      refine (abs_wave_le_mul_decay (C := δ * C) r.1 (fun t m => ?_) a z).trans (mul_le_mul_of_nonneg_right (by linarith) (decay_pos z).le)
      grw [norm_mul, (b t m).2, ← c t m]; exact le_of_eq (by ring)

theorem exists_finTest_near (lie : Z.Lie) (c : Continuous f) (k : HasCompactSupport f) (pos : 0 < ε) :
    ∃ g, S.FinTest g ∧ ∀ z, |g z - f z| ≤ ε * decay z := by
  obtain ⟨r, b⟩ := k.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  have sub : tsupport f ⊆ Z.pos ⁻¹' Metric.ball 0 (r + 1) := fun z m => mem_ball_zero_iff.2 (by linarith [b z m])
  obtain ⟨B, m, s, l⟩ := flowTestFunctions.dense c k Metric.isOpen_ball sub (ε := ε / 2 / Real.exp (2 * (r + 1))) (by positivity)
  obtain ⟨g, h, a⟩ := exists_finTest_of_mem (S := S) lie m (half_pos pos)
  refine ⟨g, h, fun z => ?_⟩
  suffices |B z - f z| ≤ ε / 2 * decay z by linarith [a z, abs_sub_le (g z) (B z) (f z)]
  have := decay_pos z
  by_cases n : z ∈ Z.pos ⁻¹' Metric.ball 0 (r + 1)
  · grw [abs_of_nonneg (sub_nonneg.2 (l z).1), (l z).2, add_sub_cancel_left, div_le_iff₀' (by positivity), mul_left_comm,
      ← Slowly.decay.near (y := 1) (by simpa using (mem_ball_zero_iff.1 n).le)]
    simp
  · rw [image_eq_zero_of_notMem_tsupport (mt (@s z) n), image_eq_zero_of_notMem_tsupport (mt (@sub z) n), sub_self, abs_zero]; positivity

theorem exists_finTest_below (lie : Z.Lie) (h : Test f) (k : HasCompactSupport f) (n) (pos : 0 < ε) :
    ∃ g, S.FinTest g ∧ Below n (g - f) (ε • decay) := by
  obtain ⟨A, a⟩ := h.below (n + 1); obtain ⟨C, -, c⟩ := h.exists_below_conv k n
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt pos (C + A)
  obtain ⟨β, m⟩ := exists_mollifier lie p
  obtain ⟨g, t, b⟩ := exists_finTest_near (S := S) lie m.smooth.continuous m.compact p
  have u := h.conv_rough k t.test.rough
  have := h.continuous
  have i {g} (t : Test g) (x) : Integrable fun y => f (x * y⁻¹) * g y := t.integrable.bdd_mul (by fun_prop) (.of_forall fun _ => (h.flat 0).choose_spec _)
  refine ⟨conv f g, ⟨u, t.finite.subset fun π n e => n (by simp [cls_conv h.rough t.test.rough u.rough, e])⟩,
    ((c (Slowly.decay.smul p.le) (t.test.sub m.smooth.test).rough.1 b).add (m.right a)).congr (fun x => ?_) fun x => ?_⟩
  · simp [conv, mul_sub, integral_sub (i t.test x) (i m.smooth.test x)]
  · simp; nlinarith [decay_pos x]

variable [S.Growth]

theorem exists_finTest_tendsto (h : Test f) : ∃ F : ℕ → Z → ℝ, (∀ n, S.FinTest (F n)) ∧ Converges atTop F f := by
  have c := h.converges_cutoff
  choose F t b using fun n : ℕ => exists_finTest_below (S := S) (Growth.lie S) (c.1 n) (flowTestFunctions.compact (cutoff_mem n)).mul_left n (Nat.one_div_pos_of_nat (n := n))
  have : Converges atTop (fun n => F n - f * cutoff n) 0 := ⟨fun n => (t n).test.sub (c.1 n), .zero, fun n => ⟨1, (eventually_ge_atTop n).mono fun i l =>
    (antitone_nat_of_succ_le (f := (Below · _ _)) (fun _ => Below.pred) l (b i)).mono fun x =>
      mul_le_mul_of_nonneg_right (div_le_self zero_le_one (by simp)) (decay_pos x).le⟩,
    fun z => squeeze_zero_norm (fun n => (b n).le z) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (decay z))⟩
  exact ⟨F, t, by simpa using this.add c⟩

theorem exists_divisor_tendsto (h : Smooth ψ) : ∃ F : ℕ → Z → ℝ, (∀ n, S.Divisor (F n)) ∧ Converges atTop F ψ := by
  obtain ⟨F, t, c⟩ := exists_finTest_tendsto (S := S) h.test
  obtain ⟨R, c', r⟩ := exists_principal_tendsto (S := S) c.sub_lim
  exact ⟨fun n => F n + R n, fun n => ⟨(t n).add (r n).2.1.fin, h.nonneg.trans fun z => neg_le_sub_iff_le_add.1 (neg_le_of_abs_le ((r n).2.2 z))⟩,
    by simpa using c.add c'⟩

theorem exists_divisor_near {U : Set Z} (n : U ∈ 𝓝 1) (pos : 0 < ε) : ∃ ψ, S.Divisor ψ ∧ Z.adj ψ = ψ ∧
    Rules.mass ψ = 1 ∧ Rules.comass ψ = 1 ∧ ∫ z in Uᶜ, ψ z * (1 + Z.exp z) ≤ ε := by
  obtain ⟨β, s, -, sub, a, -, m⟩ := exists_smooth_diagonal (Growth.lie S) n
  obtain ⟨F, d, c⟩ := exists_divisor_tendsto (S := S) s
  replace d (n) := (d n).add (d n).adj
  replace c := c.add c.adj
  rw [a, ← two_smul ℝ] at c
  have t := c.tendsto_mass
  rw [Rules.mass_smul, m, mul_one] at t
  replace c := c.smul (t.inv₀ two_ne_zero)
  rw [inv_smul_smul₀ two_ne_zero] at c
  obtain ⟨i, p, l⟩ := ((t.eventually_const_lt two_pos).and (c.tendsto_degrees.eventually_le_const pos)).exists
  have e (r : ℝ) : Z.adj (r • (F i + Z.adj (F i))) = r • (F i + Z.adj (F i)) := by
    change transpose (r • (F i + transpose _)) = r • (F i + transpose _); simp [add_comm]
  have one := Rules.mass_smul.trans (inv_mul_cancel₀ p.ne')
  have j := (c.sub_lim.1 i).rough.abs.integrable_degrees
  have q (z) := (add_pos one_pos (Z.exp_pos z)).le
  refine ⟨_, (d i).smul (inv_pos.2 p).le, e _, one, by rw [← Rules.mass_adj, e, one], le_trans ?_
    ((setIntegral_le_integral (s := Uᶜ) j (.of_forall fun z => mul_nonneg (abs_nonneg _) (q z))).trans l)⟩
  refine integral_mono_ae (c.1 i).rough.integrable_degrees.restrict j.restrict (ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.2 sub)
    (ae_restrict_of_forall_mem (isClosed_tsupport β).measurableSet.compl fun z n => mul_le_mul_of_nonneg_right ?_ (q z)))
  rw [Pi.sub_apply, image_eq_zero_of_notMem_tsupport n, sub_zero]; exact le_abs_self _

end GaussianFoundations.Zeros.Spectrum
