import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Cylinder
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Filter Topology Set Real MeasureTheory
open Complex (I)
open scoped ComplexConjugate

variable {d : ℝ} {N : ℕ} {G H A B : ℂ → ℂ × ℂ → ℂ} (ℓ : ℂ × ℂ →L[ℝ] ℝ)

def cell (s : ℂ) (z : ℂ × ℂ) : Fin 2 → Fin 2 → ℂ := ![![s.exp * z.1, s.exp * z.1 * z.2 - (-s).exp], ![s.exp, s.exp * z.2]]

theorem le_cell (s z) : (‖s.exp * z.1‖ ≤ ‖cell s z‖ ∧ ‖s.exp * z.1 * z.2 - (-s).exp‖ ≤ ‖cell s z‖) ∧ ‖s.exp‖ ≤ ‖cell s z‖ ∧ ‖s.exp * z.2‖ ≤ ‖cell s z‖ :=
  have h a b := (norm_le_pi_norm (cell s z a) b).trans (norm_le_pi_norm (cell s z) a); ⟨⟨h 0 0, h 0 1⟩, h 1 0, h 1 1⟩

def bell (d : ℝ) (x : ℂ) : ℝ := (1 + ‖x‖) ^ (-(2 + d))

theorem bell_pos (x) : 0 < bell d x := by unfold bell; positivity

theorem integrable_bell (p : 0 < d) : Integrable (bell d) := integrable_one_add_norm (by simpa [Complex.finrank_real_complex])

theorem lintegral_affine {f : ℂ → ENNReal} (m : Measurable f) (a b : ℂ) : ∫⁻ x, .ofReal (‖a‖ ^ 2) * f (a * x - b) ≤ ∫⁻ x, f x := by
  obtain rfl | ne := eq_or_ne a 0; · simp
  have det : (Algebra.lmul ℝ ℂ a).det = ‖a‖ ^ 2 := (Algebra.norm_complex_apply a).trans (Complex.sq_norm a).symm
  have := lintegral_map (μ := volume) (f := fun x => f (x - b)) (by fun_prop) (Algebra.lmul ℝ ℂ a).continuous_of_finiteDimensional.measurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [det]; positivity), lintegral_smul_measure, lintegral_sub_right_eq_self, det] at this
  erw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← this, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; simp [ne]

theorem exists_cell (p : 0 < d) : ∃ C ≠ ⊤, ∀ s : ℂ, ∫⁻ z, .ofReal (‖s.exp‖ ^ 2 * (1 + ‖cell s z‖) ^ (-(2 + 2 * d))) ≤ C := by
  let f (x : ℂ) := ENNReal.ofReal (3 * bell d x)
  have m : Measurable f := by unfold f bell; fun_prop
  have fin : ∫⁻ x, f x ≠ ⊤ := ((integrable_bell p).const_mul 3).lintegral_lt_top.ne
  let g (c a b : ℂ) (z : ℂ × ℂ) := .ofReal (‖c‖ ^ 2) * f (c * z.1 - 0) * (.ofReal (‖a‖ ^ 2) * f (a * z.2 - b))
  have int c (a : ℂ → ℂ) b : ∫⁻ z, g c (a z.1) b z ≤ (∫⁻ x, f x) * ∫⁻ x, f x := (lintegral_prod_le _).trans <|
    (lintegral_mono fun x => (lintegral_const_mul (.ofReal (‖c‖ ^ 2) * f (c * x - 0)) (by fun_prop)).trans_le (mul_le_mul_right (lintegral_affine m (a x) b) _)).trans
      (by grw [lintegral_mul_const' _ _ fin, lintegral_affine m])
  refine ⟨3 * ((∫⁻ x, f x) * ∫⁻ x, f x), by finiteness, fun s => le_trans (lintegral_mono (g := fun z =>
    g s.exp (s.exp * z.1) (-s).exp z + (g s.exp (s.exp * z.2) (-s).exp z.swap + g s.exp s.exp 0 z)) fun z => ?_) ?_⟩
  swap
  · grw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), int _ (s.exp * ·), int _ fun _ => s.exp,
      show ∫⁻ z : ℂ × ℂ, g s.exp (s.exp * z.2) (-s).exp z.swap ≤ _ from (lintegral_prod_swap _).trans_le (int _ (s.exp * ·) _)]; apply le_of_eq; ring
  obtain ⟨⟨la, lb⟩, -, ld⟩ := le_cell s z
  have pR : 0 < 1 + ‖cell s z‖ := by positivity
  have low {x : ℂ} (l : ‖x‖ ≤ ‖cell s z‖) : (1 + ‖cell s z‖) ^ (-d) / (1 + ‖x‖) ^ 2 ≤ bell d x := by
    rw [bell, neg_add_rev, ← sub_eq_add_neg, rpow_sub (by positivity), rpow_two]
    exact div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by positivity)
  have key {a b : ℂ} {w : ℂ × ℂ} (x : ‖s.exp * w.1‖ ≤ ‖cell s z‖) (y : ‖a * w.2 - b‖ ≤ ‖cell s z‖) (h : (1 + ‖s.exp * w.1‖) * (1 + ‖a * w.2 - b‖) ≤ 3 * ‖a‖ * (1 + ‖cell s z‖)) :
      .ofReal (‖s.exp‖ ^ 2 * (1 + ‖cell s z‖) ^ (-(2 + 2 * d))) ≤ g s.exp a b w := by
    have := bell_pos (d := d) (s.exp * w.1)
    simp (disch := positivity) only [g, f, sub_zero, ← ENNReal.ofReal_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    grw [← low y, ← low x, show -(2 + 2 * d) = -d + -d - 2 by ring, rpow_sub pR, rpow_add pR, rpow_two]
    have := pow_le_pow_left₀ (by positivity) h 2
    field_simp; linarith
  obtain a | a := le_total 2⁻¹ ‖s.exp * z.1‖
  · exact le_add_right (key la lb (by gcongr; linarith))
  obtain b | b := le_total 2⁻¹ ‖s.exp * z.2‖
  · rw [mul_right_comm] at lb; exact le_add_left (le_add_right (key (w := z.swap) ld lb (by dsimp; gcongr; linarith)))
  refine le_add_left (le_add_left (key la (by rwa [sub_zero]) ?_))
  have : 1 ≤ 2⁻¹ * 2⁻¹ + ‖s.exp‖ * ‖cell s z‖ := le_of_eq_of_le ((norm_one (α := ℂ)).symm.trans (congrArg _ (by rw [Complex.exp_neg]; field_simp; ring)))
    (norm_sub_le_of_le (norm_mul_le_of_le a b) (norm_mul_le_of_le (a₁ := s.exp) le_rfl lb))
  grw [sub_zero, a, b]; linarith [norm_nonneg s.exp]

variable (d G) in
structure Light : Prop where
  cont : Continuous G.uncurry
  le (σ) : ∃ C ≥ 0, ∀ s z, σ ≤ s.re → ‖G s z‖ ≤ C * (exp (-d * s.re) * (bell d z.1 * bell d z.2))

theorem light_of_le (p : 0 < d) (c : Continuous G.uncurry) {C} (pC : 0 ≤ C) (h : ∀ s z, ‖G s z‖ ≤ C * (‖s.exp‖ ^ 2 * (1 + ‖cell s z‖) ^ (-(2 + d)))) : Light d G := by
  refine ⟨c, fun σ => ⟨C / (4 + exp (-σ)) ^ (-(2 + d)), by positivity, fun s z le => ?_⟩⟩
  have big : exp s.re * ((1 + ‖z.1‖) * (1 + ‖z.2‖)) / (4 + exp (-σ)) ≤ 1 + ‖cell s z‖ := (div_le_iff₀ (by positivity)).2 <| by
    obtain ⟨⟨a, b⟩, c, d⟩ := le_cell s z
    replace b := (norm_sub_norm_le ..).trans b
    simp only [norm_mul, Complex.norm_exp, Complex.neg_re] at a b c d
    linarith [exp_le_exp.2 (neg_le_neg le), show 0 ≤ ‖cell s z‖ * exp (-σ) by positivity]
  grw [h, rpow_le_rpow_of_nonpos (by positivity) big (by linarith), div_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity), ← exp_mul, show -d * s.re = s.re + s.re + s.re * -(2 + d) by ring, exp_add, exp_add, Complex.norm_exp, bell, bell]
  apply le_of_eq; ring

def LightDerivatives (d : ℝ) : ℕ → (ℂ → ℂ × ℂ → ℂ) → Prop
  | 0, G => Light d G
  | N + 1, G => Light d G ∧ ∃ A B, LightDerivatives d N A ∧ LightDerivatives d N B ∧ ∀ z, Has (G · z) (A · z) (B · z)

namespace LightDerivatives

theorem light (h : LightDerivatives d N G) : Light d G := by cases N; exacts [h, h.1]

theorem pred (h : LightDerivatives d (N + 1) G) : LightDerivatives d N G := by
  induction N generalizing G with
  | zero => exact h.1
  | succ N i => obtain ⟨l, A, B, a, b, h⟩ := h; exact ⟨l, A, B, i a, i b, h⟩

theorem add (h : LightDerivatives d N G) (k : LightDerivatives d N H) : LightDerivatives d N (G + H) := by
  have base {G H} (h : Light d G) (k : Light d H) : Light d (G + H) := ⟨h.1.add k.1, fun σ => let ⟨_, p, a⟩ := h.le σ; let ⟨_, q, b⟩ := k.le σ
    ⟨_, add_nonneg p q, fun s z l => (norm_add_le_of_le (a s z l) (b s z l)).trans_eq (add_mul ..).symm⟩⟩
  induction N generalizing G H with
  | zero => exact base h k
  | succ N i =>
    obtain ⟨⟨l, _, _, a, b, h⟩, l', _, _, a', b', h'⟩ := And.intro h k
    exact ⟨base l l', _, _, i a a', i b b', fun z s v => ((h z s v).add (h' z s v)).congr_deriv (by dsimp; ring)⟩

theorem mul (h : LightDerivatives d N G) {b : ℂ × ℂ → ℂ} (c : Continuous b) {K} (le : ∀ z, ‖b z‖ ≤ K) {α β : ℝ} (neg : α + β ≤ 0) :
    LightDerivatives d N fun s z => b z * ((α * s).exp * conj (β * s).exp) * G s z := by
  have base {G b K} (h : Light d G) (c : Continuous b) (le : ∀ z, ‖(b z : ℂ)‖ ≤ K) : Light d fun s z => b z * ((α * s).exp * conj (β * s).exp) * G s z :=
    ⟨.mul (by fun_prop) h.1, fun σ => let ⟨C, p, a⟩ := h.le σ; ⟨K * exp ((α + β) * σ) * C, by have := (norm_nonneg _).trans (le 0); positivity, fun s z l =>
      (norm_mul_le_of_le (norm_mul_le_of_le (le z) (by simp [Complex.norm_exp, ← exp_add]; nlinarith)) (a s z l)).trans_eq (mul_assoc ..).symm⟩⟩
  induction N generalizing G b K with
  | zero => exact base h c le
  | succ N i =>
    have ⟨l, _, _, x, y, der⟩ := h
    have more (γ : ℂ) := i h.pred (c.const_mul γ) fun z => norm_mul_le_of_le le_rfl (le z)
    have e (γ : ℂ) := has_of_deriv fun s => ((hasDerivAt_id s).const_mul γ).cexp
    exact ⟨base l c le, _, _, (more α).add (i x c le), (more β).add (i y c le), fun z =>
      (((has_of_deriv (hasDerivAt_const · (b z))).mul ((e α).mul (e β).star)).mul (der z)).congr fun s => by simp; constructor <;> ring_nf <;> simp⟩

end LightDerivatives

def unitaryCharacter₂ (z : ℂ × ℂ) : ℂ := (ℓ z * I).exp

@[simp] theorem norm_unitaryCharacter (z) : ‖unitaryCharacter₂ ℓ z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[fun_prop] theorem continuous_unitaryCharacter : Continuous (unitaryCharacter₂ ℓ) := by unfold unitaryCharacter₂; fun_prop

def hat (G : ℂ → ℂ × ℂ → ℂ) (s : ℂ) : ℂ := ∫ z, unitaryCharacter₂ ℓ z * G s z

namespace Light
variable (h : Light d G) (p : 0 < d)
include h p

theorem dominated (s) : ∃ b, Integrable b ∧ ∀ᶠ t in 𝓝 s, ∀ z, ‖unitaryCharacter₂ ℓ z * G t z‖ ≤ b z := by
  obtain ⟨C, pC, le⟩ := h.le (s.re - 1)
  refine ⟨_, (((integrable_bell p).mul_prod (integrable_bell p)).const_mul (exp (-d * (s.re - 1)))).const_mul C,
    ((Complex.continuous_re.tendsto s).eventually_const_le (sub_one_lt _)).mono fun t l z => ?_⟩
  have := mul_pos (bell_pos (d := d) z.1) (bell_pos (d := d) z.2)
  grw [norm_mul, norm_unitaryCharacter, one_mul, le t z l, mul_le_mul_of_nonpos_left l (neg_nonpos.2 p.le)]

omit p in
theorem measurable (s) : AEStronglyMeasurable fun z => unitaryCharacter₂ ℓ z * G s z := ((continuous_unitaryCharacter ℓ).mul (h.cont.uncurry_left s)).aestronglyMeasurable

theorem integrable (s) : Integrable fun z => unitaryCharacter₂ ℓ z * G s z := let ⟨_, i, l⟩ := h.dominated ℓ p s; i.mono' (h.measurable ℓ s) (.of_forall l.self_of_nhds)

theorem continuous : Continuous (hat ℓ G) := continuous_iff_continuousAt.2 fun s => let ⟨_, i, l⟩ := h.dominated ℓ p s
  continuousAt_of_dominated (.of_forall (h.measurable ℓ)) (l.mono fun _ => .of_forall) i (.of_forall fun z => ((h.cont.uncurry_right z).const_mul _).continuousAt)

theorem tendsto : Tendsto (hat ℓ G) (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨C, -, le⟩ := h.le 0
  refine squeeze_zero_norm' ((tendsto_comap.eventually_ge_atTop 0).mono fun s l => norm_integral_le_of_norm_le
    ((((integrable_bell p).mul_prod (integrable_bell p)).const_mul (exp (-d * s.re))).const_mul C) (.of_forall fun z => by simpa using le s z l)) ?_
  simp only [integral_const_mul]
  simpa using ((tendsto_exp_atBot.comp ((tendsto_comap (f := Complex.re)).const_mul_atTop_of_neg (neg_lt_zero.2 p))).mul_const _).const_mul C

theorem has (a : Light d A) (b : Light d B) (der : ∀ z, Has (G · z) (A · z) (B · z)) : Has (hat ℓ G) (hat ℓ A) (hat ℓ B) := fun s v => by
  obtain ⟨⟨f, i, x⟩, g, j, y⟩ := And.intro (a.dominated ℓ p (s + (0 : ℝ) * v)) (b.dominated ℓ p (s + (0 : ℝ) * v))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (t : ℝ) z => unitaryCharacter₂ ℓ z * G (s + t * v) z)
    (F' := fun t z => v * (unitaryCharacter₂ ℓ z * A (s + t * v) z) + conj v * (unitaryCharacter₂ ℓ z * B (s + t * v) z))
    (Continuous.tendsto (f := fun t : ℝ => s + t * v) (by fun_prop) 0 (x.and y)) (.of_forall fun _ => h.measurable ℓ _) (h.integrable ℓ p _)
    (((a.measurable ℓ _).const_mul _).add ((b.measurable ℓ _).const_mul _))
    (.of_forall fun z t l => norm_add_le_of_le (norm_mul_le_of_le le_rfl (l.1 z)) (norm_mul_le_of_le le_rfl (l.2 z))) ((i.const_mul _).add (j.const_mul _))
    (.of_forall fun z t _ => (((der z).line s v t).const_mul _).congr_deriv (by ring))).2.congr_deriv ?_
  rw [integral_add ((a.integrable ℓ p _).const_mul _) ((b.integrable ℓ p _).const_mul _)]; simp [integral_const_mul, hat]

theorem parts (a : Light d A) (b : Light d B) (w : ℂ × ℂ) (der : ∀ s z, Has (fun t => G s (z + t • w)) (fun t => A s (z + t • w)) fun t => B s (z + t • w)) (s) :
    hat ℓ A s = -(ℓ w * I + ℓ (I • w)) / 2 * hat ℓ G s ∧ hat ℓ B s = -(ℓ w * I - ℓ (I • w)) / 2 * hat ℓ G s := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
  have key (v : ℂ) : v * hat ℓ A s + conj v * hat ℓ B s = -(ℓ (v • w) * I * hat ℓ G s) := by
    have x := (a.integrable ℓ p s).const_mul v; have y := (b.integrable ℓ p s).const_mul (conj v)
    simp only [hat, ← integral_const_mul, ← integral_add x y]
    refine .trans ?_ <| (integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume) (B := .mul ℝ ℂ) (f := unitaryCharacter₂ ℓ) (g := G s) (v := v • w)
      (f' := fun z => ℓ (v • w) * I * unitaryCharacter₂ ℓ z) (g' := fun z => v * A s z + conj v * B s z) (by simpa [mul_assoc] using (h.integrable ℓ p s).const_mul (ℓ (v • w) * I))
      ((x.add y).congr (.of_forall fun z => by dsimp; ring)) (h.integrable ℓ p s) (fun z _ => ?_) fun z _ => ?_).trans (by simp [mul_assoc])
    · congr 1; ext; dsimp; ring
    · convert (((Complex.ofRealCLM ∘L ℓ).hasFDerivAt (x := z)).mul_const I).cexp.hasLineDerivAt (v • w) using 1; exacts [rfl, by simp [unitaryCharacter₂]; ring]
    · simpa [HasLineDerivAt, mul_smul] using der s z 0 v
  have x := key 1; have y := key I; have := Complex.I_sq
  simp only [map_one, one_smul, Complex.conj_I] at x y
  constructor <;> grind

theorem eq_zero {s} (zero : ∀ ℓ, hat ℓ G s = 0) (z) : G s z = 0 := by
  have e := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℂ ℂ
  have : FourierTransform.fourier (G s ∘ WithLp.ofLp (p := 2)) = 0 := funext fun w => (fourier_eq' ..).trans <|
    .trans rfl ((e.integral_comp' _).trans (zero ((-2 * π) • (innerSL ℝ).flip w ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toContinuousLinearMap)))
  have inv := ((h.cont.uncurry_left s).comp (WithLp.prod_continuous_ofLp 2 ℂ ℂ)).fourierInv_fourier_eq
    (e.integrable_comp_of_integrable (by simpa [unitaryCharacter₂] using h.integrable 0 p s)) (this ▸ integrable_zero ..)
  simpa [this, fourierInv_eq] using (congrFun inv (.toLp 2 z)).symm

end Light

end FormsAsCovers.Summit.Tempered.Coef
