import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.MellinTransform
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.IdeleHaarMeasure

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped SchwartzMap Classical Matrix
variable {F : Type} [Field F] [NumberField F] (χ : Class F →ₜ* Circle) {θ θ' u m : Class F → ℂ} {μ s : ℂ} {M τ : ℝ} {A : ℕ}

def HasMean (u : Class F → ℂ) (μ : ℂ) : Prop := ∀ f : ℝ → ℂ, Integrable f →
  Integrable (fun c => u c * f (pos c)) ∧ ∫ c, u c * f (pos c) = μ * ∫ t, f t

theorem integral_comp_pos {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (i : Integrable f) : ∫ c : Class F, f (pos c) = ∫ t, f t := by
  have P : MeasurePreserving (pos (K := F)) := Facts.measurePreserving_pos
  rw [← integral_map P.aemeasurable (P.map_eq ▸ i.1), P.map_eq]

theorem exists_hasMean (n : Measurable u) (b : ∀ c, ‖u c‖ ≤ M) (e : ∀ t c, u (real F t * c) = u c) : ∃ μ, HasMean u μ ∧ ‖μ‖ ≤ M := by
  have P : MeasurePreserving (pos (K := F)) := Facts.measurePreserving_pos
  have k {f : ℝ → ℂ} (i : Integrable f) : Integrable fun c => u c * f (pos c) :=
    (P.integrable_comp_of_integrable i).bdd_mul n.aestronglyMeasurable (.of_forall b)
  obtain ⟨g, j, one, abs⟩ : ∃ g : ℝ → ℂ, Integrable g ∧ ∫ t, g t = 1 ∧ ∫ t, ‖g t‖ = 1 := ⟨(Set.Icc 0 1).indicator fun _ => 1,
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc, by simp, by simp [norm_indicator_eq_indicator_norm]⟩
  refine ⟨∫ c, u c * g (pos c), fun f i => ⟨k i, ?_⟩, ?_⟩
  · have a := (P.prod (.id volume)).integrable_comp_of_integrable ((measurePreserving_prod_add volume volume).integrable_comp_of_integrable (i.mul_prod j))
    have h := integral_integral_swap (f := fun c t => u c * (f (pos c) * g (pos c + t))) (a.bdd_mul (n.comp measurable_fst).aestronglyMeasurable (.of_forall fun _ => b _))
    have a' := (P.prod (.id volume)).integrable_comp_of_integrable ((measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (j.mul_prod i.comp_neg))
    have h' := integral_integral_swap (f := fun c t => u c * (g (pos c) * f (-(t - pos c)))) (a'.bdd_mul (n.comp measurable_fst).aestronglyMeasurable (.of_forall fun _ => b _))
    simp only [← mul_assoc, integral_const_mul, integral_add_left_eq_self g, one, mul_one, neg_sub, integral_sub_left_eq_self f, integral_mul_const] at h h'
    rw [h, h']; congr with t
    rw [eq_comm, ← integral_mul_left_eq_self _ (real F t)]
    simp [e, add_comm, mul_right_comm]
  refine (norm_integral_le_of_norm_le ((P.integrable_comp_of_integrable j.norm).const_mul M) (.of_forall fun c => by grw [norm_mul, b]; rfl)).trans ?_
  rw [integral_const_mul, Function.comp_def, integral_comp_pos j.norm, abs, mul_one]

theorem HasMean.inv (h : HasMean u μ) : HasMean (fun c => u c⁻¹) μ := fun f i => by
  obtain ⟨a, b⟩ := h _ i.comp_neg
  rw [← integral_inv_eq_self, integral_neg_eq_self] at b
  exact ⟨by simpa using a.comp_inv, by simpa using b⟩

theorem HasMean.eq_one (h : HasMean u μ) (n : μ ≠ 0) {d z} (e : ∀ c, u (d * c) = z * u c) : z = 1 := by
  have i : Integrable ((Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : ℂ)) := continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have a := (h _ i).2
  rw [← integral_mul_left_eq_self _ d] at a
  simp only [e, pos_mul, mul_assoc] at a
  rw [integral_const_mul, (h _ (i.comp_add_left (pos d))).2, integral_add_left_eq_self] at a
  simpa [n] using a

theorem HasMean.pole (h : HasMean (fun c => m c * power χ (τ * I) c) μ) (p : 0 < s.re) :
    IntegrableOn (fun c => m c * power χ s c) {c | 0 < pos c} ∧ ∫ c in {c | 0 < pos c}, m c * power χ s c = μ / (s - τ * I) := by
  have l : (-(s - τ * I)).re < 0 := by simpa
  have o : MeasurableSet {c : Class F | 0 < pos c} := continuous_pos.measurable measurableSet_Ioi
  have k := h _ ((integrableOn_exp_mul_complex_Ioi l 0).integrable_indicator measurableSet_Ioi)
  have e (c) : m c * power χ (τ * I) c * (Set.Ioi (0 : ℝ)).indicator (fun t => Complex.exp (-(s - τ * I) * t)) (pos c) =
      {c | 0 < pos c}.indicator (fun c => m c * power χ s c) c := by
    by_cases q : 0 < pos c <;> simp [q, power_apply, mul_assoc, ← Complex.exp_add]
    left; congr 1; ring
  simp only [e, integrable_indicator_iff o, integral_indicator o, integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi l, neg_div_neg_eq] at k
  simpa [div_eq_mul_inv] using k

def half (θ : Class F → ℂ) (s : ℂ) : ℂ := ∫ c in {c | pos c < 0}, θ c * power χ (s - 1) c

theorem half_majorant (b : ∀ c, ‖θ c‖ ≤ M * Real.exp (A * pos c)) {δ : ℝ} (l : s.re - 1 + δ ≤ A) :
    ∀ᵐ c ∂volume.restrict {c | pos c < 0}, ∀ z : ℂ, z.re ≤ s.re → ‖θ c * power χ (z - 1) c‖ ≤ M * Real.exp (-δ * |pos c|) := by
  have : 0 ≤ M := by simpa using (norm_nonneg _).trans (b 1)
  filter_upwards [ae_restrict_mem (s := {c : Class F | pos c < 0}) (continuous_pos.measurable measurableSet_Iio)] with c h z k
  grw [norm_mul, norm_power, b, mul_assoc, ← Real.exp_add, abs_of_neg h, Complex.sub_re, Complex.one_re]
  gcongr; nlinarith

theorem norm_half_le (b : ∀ c, ‖θ c‖ ≤ M * Real.exp (A * pos c)) (l : s.re ≤ A) : ‖half χ θ s‖ ≤ M * ∫ c : Class F, Real.exp (-1 * |pos c|) :=
  (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs_pos F one_pos).const_mul M).restrict ((half_majorant χ (s := s) (δ := 1) b (by linarith)).mono fun _ h => h s le_rfl)).trans <| by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_exp_neg_mul_abs_pos F one_pos) (.of_forall fun _ => Real.exp_nonneg _)) (by simpa using (norm_nonneg _).trans (b 1))

theorem half_regular (n : Measurable θ) (b : ∀ A : ℕ, ∃ M, ∀ c, ‖θ c‖ ≤ M * Real.exp (A * pos c)) (s) :
    IntegrableOn (fun c => θ c * power χ (s - 1) c) {c | pos c < 0} ∧ DifferentiableAt ℂ (half χ θ) s := by
  obtain ⟨A, a⟩ := exists_nat_ge (s.re + 2)
  obtain ⟨M, b⟩ := b A
  have : 0 ≤ M := by simpa using (norm_nonneg _).trans (b 1)
  have t := ((integrable_exp_neg_mul_abs_pos F one_pos).const_mul M).restrict (s := {c | pos c < 0})
  have m (z) : Measurable fun c => θ c * power χ (z - 1) c := n.mul (continuous_power ..).measurable
  have i := t.mono' (m s).aestronglyMeasurable ((half_majorant χ (s := s) (δ := 1) b (by linarith)).mono fun _ h => h s le_rfl)
  refine ⟨i, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z c => θ c * power χ (z - 1) c * -(pos c : ℂ))
    ((Complex.continuous_re.tendsto s).eventually_le_const (lt_add_one _)) (.of_forall fun z => (m z).aestronglyMeasurable) i
    ((m s).mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable ?_ t (.of_forall fun c z _ => ?_)).2.differentiableAt⟩
  · filter_upwards [half_majorant χ (s := s + 1) (δ := 2) b (by simpa)] with c h z l
    have : ‖-(pos c : ℂ)‖ ≤ Real.exp |pos c| := le_trans (by simp) (Real.add_one_le_exp _)
    grw [norm_mul, h z l, this, mul_assoc, ← Real.exp_add]; exact le_of_eq (by congr 2; ring)
  exact (((((hasDerivAt_id' z).sub_const 1).fun_neg.mul_const (pos c : ℂ)).cexp.const_mul (χ c : ℂ)).const_mul (θ c)).congr_deriv (by rw [power_apply]; ring)

theorem integral_halves {p q : ℂ} (i : IntegrableOn (fun c => θ c * power χ (s - 1) c) {c | pos c < 0})
    (j : IntegrableOn (fun c => θ' c * power χ⁻¹ (1 - s - 1) c) {c | pos c < 0}) (h : HasMean (fun c => m c * power χ (τ * I) c) μ) (l : 1 < s.re)
    (e : ∀ c, θ c = Complex.exp (-pos c) * (θ' c⁻¹ - p * m c) + q * m c) :
    poles τ s * ∫ c, θ c * power χ (s - 1) c = poles τ s * (half χ θ s + half χ⁻¹ θ' (1 - s)) + μ * (q * (s - τ * I) - p * (s - τ * I - 1)) := by
  have o : MeasurableSet {c : Class F | 0 < pos c} := continuous_pos.measurable measurableSet_Ioi
  have P := Measure.measurePreserving_inv (volume : Measure (Class F))
  have f : Inv.inv ⁻¹' {c : Class F | pos c < 0} = {c | 0 < pos c} := by ext; simp
  have j' := (P.integrableOn_comp_preimage measurableEmbedding_inv).2 j
  have k : _ = half χ⁻¹ θ' (1 - s) := P.setIntegral_preimage_emb measurableEmbedding_inv ..
  rw [f] at j' k
  obtain ⟨a, a'⟩ := h.pole χ (s := s) (by linarith)
  obtain ⟨b, b'⟩ := h.pole χ (s := s - 1) (by simpa)
  have e (c) : θ c * power χ (s - 1) c = θ' c⁻¹ * power χ⁻¹ (1 - s - 1) c⁻¹ + (q * (m c * power χ (s - 1) c) - p * (m c * power χ s c)) := by
    have x : power χ⁻¹ (1 - s - 1) c⁻¹ = power χ s c := by
      rw [power_apply, power_apply, show χ⁻¹ c⁻¹ = (χ c⁻¹)⁻¹ from rfl]; simp
    have y : power χ s c = power χ (s - 1) c * Complex.exp (-pos c) := by
      rw [power_apply, power_apply, mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [e, x, y]; ring
  have r := (b.const_mul q).sub (a.const_mul p)
  have w : ∫ c, θ c * power χ (s - 1) c = half χ θ s + ∫ c in {c | 0 < pos c}, θ c * power χ (s - 1) c := by
    rw [half, ← setIntegral_union (t := {c | 0 < pos c}) (Set.disjoint_left.2 fun c h k => lt_asymm h.out k) o i (by simp only [e]; exact j'.add r), Measure.restrict_eq_self_of_ae_mem]
    exact (Facts.measurePreserving_pos.quasiMeasurePreserving.ae (Measure.ae_ne volume 0)).mono fun _ => Ne.lt_or_gt
  rw [w]; simp only [e]
  rw [integral_add (by exact j') (by exact r), integral_sub (b.const_mul q) (a.const_mul p), integral_const_mul, integral_const_mul, k, a', b', poles, sub_right_comm s 1]
  have : s - τ * I ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have : s - τ * I - 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simpa)
  field_simp; ring

end Automorphic.Rankin
