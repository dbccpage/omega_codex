import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.GaussianModelDigits
import Gln.GaussianModel.Foundations.Motives.Readings.Fano

noncomputable section
namespace RankTwoForms.Planes.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Filter Topology Finset MeasureTheory ProbabilityTheory Real
open Maass.Legs.Patterns (tail tail_eq continuous_tail exc_le_chebyshev)
open scoped Classical

theorem tail_le {t : ℝ} (p : 0 ≤ t) : tail t ≤ exp (-(t ^ 2 / 2)) :=
  (measure_ge_le_exp_mul_mgf (X := fun x => x) t p (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)).trans_eq (by
    rw [mgf_fun_id_gaussianReal, ← exp_add]; simp; ring)

theorem le_tail {t : ℝ} (p : 0 ≤ t) : exp (-((t + 1) ^ 2 / 2 + 2)) ≤ tail t := by
  have i := integrable_gaussianPDFReal 0 1
  rw [tail_eq]
  refine le_trans ?_ (setIntegral_mono_set (s := .Icc t (t + 1)) i.integrableOn (.of_forall (gaussianPDFReal_nonneg 0 1)) (.of_forall fun _ h => h.1))
  refine le_trans (by simp) (setIntegral_ge_of_const_le_real (c := exp (-((t + 1) ^ 2 / 2 + 2))) measurableSet_Icc (by simp) (fun x h => ?_) i.integrableOn)
  rw [gaussianPDFReal, neg_add_rev, exp_add, exp_neg]; simp only [NNReal.coe_one, mul_one, sub_zero]
  gcongr
  · exact ((sqrt_le_left (y := 2 + 1) (by norm_num)).2 (by linarith [pi_le_four])).trans (add_one_le_exp 2)
  · nlinarith [h.1, h.2]

theorem exists_scale {ε M d : ℝ} (p : 0 < ε) (pM : 0 < M) (pd : 0 < d) : ∃ s > 0, exp (-((M + d) * s ^ 2 / 2)) ≤ ε * tail (M * s / √M) := by
  obtain ⟨s, ps, big⟩ := ((eventually_gt_atTop 0).and <| (tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_right _ (-√M) <|
    tendsto_id.const_mul_atTop (half_pos pd)).eventually_ge_atTop (3 - log ε)).exists
  refine ⟨s, ps, ?_⟩
  grw [mul_div_right_comm M, div_sqrt, ← le_tail (by positivity), ← exp_log p, ← exp_add]; gcongr 1
  dsimp at big; linear_combination big + s ^ 2 / 2 * sq_sqrt pM.le

variable {L : Lin} [World L] (R : SitedCharts L 2 ℕ) {α : Type} {k k' : (ℕ → Fin 2) → α} {n : ℕ}

instance instFactLtOfNat : Fact (1 < 2) := ⟨one_lt_two⟩

theorem rk_of_law {y : L.SubspaceFlag} {v : ℝ} (p : 0 < v) (h : y.law = gaussianReal 0 v.toNNReal) (t) : rk (y t) = tail (t / √v) := by
  have e := gaussianReal_map_mul_const (μ := 0) (v := 1) √v
  rw [← law_Ici, h.trans (.trans (by congr <;> [simp; (ext; simp [p.le])]) e.symm),
    map_measureReal_apply (by fun_prop) measurableSet_Ici, Set.preimage_mul_const_Ici₀ _ (sqrt_pos.2 p), tail]

theorem rk_flag (h : Reads k n) (p : 0 < n) (t) : rk (R.flag k t) = tail (t / √n) := rk_of_law (by positivity) (by simp [R.law_flag h]) t

theorem condEntropy_le_card [AddCommGroup α] (h : Finitary k) (h' : Finitary k') {A : Finset α} (m : ∀ x, k x - k' x ∈ A) :
    condEntropy k k' ≤ #A / log 2 := by
  have := condEntropy_le (a := fun x => (⟨_, m x⟩ : A)) ((h.pair h').of_factors fun x y e => by simp_all) h' (w := fun _ => 1) (by simp)
  refine le_trans (le_of_eq ?_) (this.trans (by gcongr <;> simp))
  simp only [condEntropy]; congr! 7; simp +contextual

theorem eventually_near (E : R.Entropic) (C : ℕ) (t : ℝ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ {α : Type} [AddCommGroup α] {k k' : _ → α} (A : Finset α),
    Reads k n → Reads k' n → #A ≤ C → (∀ x, k x - k' x ∈ A) → dist (R.flag k (t * √n)) (R.flag k' (t * √n)) ≤ δ := by
  have c : Continuous fun h => tail t - tail (t + h) + h ^ 2 := by fun_prop
  obtain ⟨h, q, l⟩ := ((c.tendsto' 0 0 (by simp)).eventually_lt_const (half_pos p)).exists_gt
  filter_upwards [eventually_gt_atTop 0, ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos q q)).eventually_ge_atTop
    (√(C / log 2) + √(C / log 2))] with n pn big α _ k k' A r r' card m
  have d : d2 (R.flag k) (R.flag k') ≤ h * h * √n := by
    grw [E r r', condEntropy_le_card r.1 r'.1 m, condEntropy_le_card r'.1 r.1 (A := A.image (-·)) fun x => mem_image.2 ⟨_, m x, by simp⟩, card_image_le, card]
    exact big
  have s : 0 < √n := by positivity
  have lt : t * √n < (t + h) * √n := by gcongr; simpa
  have a := exc_le_chebyshev (R.flag k) (R.flag k') lt
  have b := excess_of_ge₂ ((R.flag k).antitone lt.le)
  have e := dist_eq_two_mul_excess (R.flag k (t * √n)) (R.flag k' (t * √n))
  simp only [rk_flag R r pn, rk_flag R r' pn, mul_div_cancel_right₀ _ s.ne'] at b e
  replace a := a.trans (pow_le_pow_left₀ (b := h) (div_nonneg (d2_nonneg ..) (sub_pos.2 lt).le) ((div_le_iff₀ (sub_pos.2 lt)).2 (by linarith)) 2)
  linarith [excess_triangle₄ (R.flag k (t * √n)) (R.flag k ((t + h) * √n)) (R.flag k' (t * √n))]

end RankTwoForms.Planes.Marks
