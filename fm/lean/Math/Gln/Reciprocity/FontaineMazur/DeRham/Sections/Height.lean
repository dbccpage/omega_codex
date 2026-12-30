import Gln.Reciprocity.FontaineMazur.DeRham.Sections.StepDivisorHeight

noncomputable section

open Filter hiding map_top
open MeasureTheory Real Set Topology MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham

open Cover Bundle

open Weil (block)

variable {K : Type} [Group K] [SheetGroup K] [Fintype K] {Q : Form K} {Λ : DepthSpace} {E W B : Bundle Λ}
  {P : PrimeDepths Λ} {law : FrobeniusLaw K} {V : Cover.Places P law} {S : (Pt K → ℝ) → E.Sub} {N : ℝ → ℝ}
  {a d γ u r : ℝ} {δ : Λ} {y : K → RealFiltration W.Sub} {H : K → ℝ}

def sectionsHeight (d γ u r : ℝ) (y : K → RealFiltration W.Sub) (H : K → ℝ) : ℝ :=
  (exp (u + r) - exp u) * (-d * 𝔼 κ, (y κ).mean + sheetConductor γ r / 2 * 𝔼 κ, ‖y κ‖ ^ 2) + r * 𝔼 κ, H κ

theorem exp_add_sub_exp_le (u r : ℝ) : exp (u + r) - exp u ≤ r * exp (u + r) := by
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (-r)) (exp_pos (u + r)).le
  rw [← exp_add, add_neg_cancel_right] at this
  linarith

theorem tendsto_base (h : IsPrecurve V d S) {F : ℕ → ℝ → ℝ} (F₀ : ∀ n, 0 ≤ F n) (le : ∀ n, F n ≤ N)
    (conv : Weil.Converges F atTop N) : Tendsto (fun n => S (base (F n))) atTop (𝓝 (S (base N))) :=
  h.tendsto (conv.eventually_regular.mono fun n hn => isDivisor_base (F₀ n) hn.integrable)
    (isDivisor_base ((F₀ 0).trans (le 0)) conv.regular.integrable)
    (conv.tendsto_integral_abs.congr fun n => (deg_base (K := K) fun u => |F n u - N u|).symm)

variable [IsSpace W]

theorem mean_mem_of_mem {y : RealFiltration W.Sub} (hy : y ∈ Icc (const (-a)) (const 0)) : y.mean ∈ Icc (-a) 0 := by
  simpa only [mem_Icc, mean_const', IsSpace.dim_eq, mul_one] using And.intro (mean_mono hy.1) (mean_mono hy.2)

theorem norm_sq_le_of_mem {y : RealFiltration W.Sub} (hy : y ∈ Icc (const (-a)) (const 0)) : ‖y‖ ^ 2 ≤ a ^ 2 := by
  have : IsProbabilityMeasure y.law := y.isProbabilityMeasure_law IsSpace.dim_eq
  rw [← integral_sq_law]
  refine (integral_mono_ae y.memLp_law.integrable_sq (integrable_const (a ^ 2)) ?_).trans_eq (by simp)
  filter_upwards [ae_le_of_const_le hy.1, ae_le_of_le_const hy.2] with b h₁ h₂
  nlinarith

theorem expect_mean_mem (hy : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) : 𝔼 κ, (y κ).mean ∈ Icc (-a) 0 :=
  ⟨Finset.le_expect Finset.univ_nonempty fun κ _ => (mean_mem_of_mem (hy κ)).1,
    Finset.expect_le Finset.univ_nonempty fun κ _ => (mean_mem_of_mem (hy κ)).2⟩

theorem sectionsHeight_le {γ' : ℝ} (hd : 0 ≤ d) (hγ : 0 ≤ γ') (le : γ ≤ γ') (pos : 0 < r) (short : r ≤ 1)
    (hy : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) : sectionsHeight d γ u r y H ≤
      r * exp (u + r) * (d * a + sheetConductor γ' r / 2 * a ^ 2) + r * 𝔼 κ, H κ := by
  obtain ⟨m₁, m₂⟩ := expect_mean_mem hy
  have ha : 0 ≤ a := by linarith
  have := sheetConductor_pos hγ pos short
  refine add_le_add (mul_le_mul_of_nonneg (exp_add_sub_exp_le u r) (add_le_add (by nlinarith) ?_)
    (sub_nonneg.2 (exp_le_exp.2 (by linarith))) (by positivity)) le_rfl
  exact mul_le_mul (by unfold sheetConductor; linarith)
    (Finset.expect_le Finset.univ_nonempty fun κ _ => norm_sq_le_of_mem (hy κ))
    (Finset.expect_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem mul_sheetConductor_le (hγ : 0 ≤ γ) (pos : 0 < r) (short : r ≤ 1) :
    r * sheetConductor γ r ≤ γ + edgeConstant + 1 := by
  have := (abs_lt.1 (abs_log_mul_self_lt r pos short)).1
  unfold sheetConductor
  nlinarith [edgeConstant_pos]

variable (t : Tensor E W B) (h : IsCurve V Q d S) (hQ : Q.ConductorLE γ) (hγ : 0 ≤ γ) (pos : 0 < r)
  (hy : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) (ht : ∀ κ, HtLE (y κ) (H κ))
include h hQ hγ pos hy ht

theorem exists_degGE_conditions (short : r ≤ 1) (hN : Weil.IsTest N) (N₀ : 0 ≤ N)
    (apart : ∀ v ∈ Ico u (u + r), N v = 0) (room : Weil.deg N + a * r < d) :
    ∃ c : K → ℝ, ∑ κ, c κ = (sectionsHeight d γ u r y H + Weil.form N (block u (u + r)) * 𝔼 κ, (y κ).mean) / d ∧
      ∀ κ, (t.left (S (base N)) ⊓ condition t S (cell (Ico u (u + r)) κ) (y κ)).DegGE ((S (base N)).deg - c κ) := by
  have := h.isNeutral
  have hd := h.pos
  have ha : 0 ≤ a := by linarith [(expect_mean_mem hy).1, (expect_mean_mem hy).2]
  have ur : u ≤ u + r := by linarith
  have div : IsDivisor (base N : Pt K → ℝ) := (isTestDivisor_base hN N₀).isDivisor
  set c₁ := (d * (exp (u + r) - exp u) - Weil.form N (block u (u + r))) / Fintype.card K / d
  set c₂ := (exp (u + r) - exp u) * sheetConductor γ r / 2 / Fintype.card K / d
  have hc : 0 ≤ c₂ := by
    have := sheetConductor_pos hγ pos short
    have := sub_nonneg.2 (exp_le_exp.2 ur)
    positivity
  refine ⟨fun κ => -c₁ * (y κ).mean + c₂ * ‖y κ‖ ^ 2 + r / Fintype.card K / d * H κ, ?_, fun κ => ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sectionsHeight, Fintype.expect_eq_sum_div_card, c₁, c₂]
    ring
  have ruler := isRuler_add_orders h.toIsPrecurve div (cell_isDivisor u (u + r) κ) ha
    (admissible_add_cell ha ur (admissible_base hN.regular.integrable (by linarith)) κ)
  rw [left_inf_condition t h.toIsPrecurve (cell_isDivisor ..) div fun x => (em _).imp (apart x.u) cell_of_notMem]
  refine (ruler.degGE_obeying t (c₀ := -(S (base N)).deg) (c₁ := c₁) (hy κ) (ht κ) hc fun s hs => ?_).mono
    (le_of_eq (by rw [cell_deg ur]; ring))
  exact (degGE_base_add_cell h hQ hγ hN N₀ hs.1 pos short (by nlinarith [hs.2]) κ).mono
    (le_of_eq (by simp only [c₁, c₂]; ring))

theorem degGE_sections (short : r ≤ 1) (room : a * r < d) (hδ : 0 ≤ δ) :
    (sections t S (Ico u (u + r)) y).DegGE (sheetContact t S δ (Ico u (u + r)) y - sectionsHeight d γ u r y H / d) := by
  have := h.isNeutral
  have := t.isNeutral
  obtain ⟨c, sum, hc⟩ := exists_degGE_conditions (u := u) t h hQ hγ pos hy ht short .zero le_rfl (fun _ _ => rfl)
    (by simpa using room)
  have zero : Weil.form 0 (block u (u + r)) = 0 := by simpa using Weil.form_smul_left 0 0 (block u (u + r))
  simp only [base_zero, h.map_zero, map_top, top_inf_eq, IsNeutral.deg_top, zero_sub, zero, zero_mul, add_zero] at hc sum
  refine ⟨finDeg_finsetInf fun κ _ => (hc κ).1, le_trans ?_ (sum_deg_add_jointContact_le hδ fun κ => (hc κ).1)⟩
  rw [← sum, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  exact add_le_add (Finset.sum_le_sum fun κ _ => (hc κ).2) le_rfl

theorem degGE_sections_of_isLoss {ϖ : Λ} {𝔡 c : ℝ} {loss : (K → RealFiltration W.Sub) → ℝ}
    (hl : IsLoss t S d ϖ 𝔡 loss) (short : r ≤ 1 / 2) (room : a * r < d) (apart : ϖ ⊓ δ = 0)
    (int : IntervalIntegrable (fun v => loss ((exp v).toNNReal • y) / exp v) volume u (u + r))
    (le : ∀ v ∈ Icc u (u + r), size ϖ * (loss ((exp v).toNNReal • y) / exp v) ≤ c) :
    (sections t S (Ico u (u + r)) y).DegGE
      (sheetContact t S δ (Ico u (u + r)) y - (sectionsHeight d (γ - 𝔡 * size ϖ) u r y H + r * c) / d) := by
  have ha : 0 ≤ a := by linarith [(expect_mean_mem hy).1, (expect_mean_mem hy).2]
  obtain ⟨b, hb⟩ := exists_gt (max 0 (2 * 𝔡 * a * exp (u + r)))
  rw [max_lt_iff] at hb
  have apart' : (b • ϖ) ⊓ δ = 0 := by simpa using Depth.smul_inf_smul_eq_zero apart hb.1.le zero_le_one
  refine (degGE_sections (δ := b • ϖ + δ) t h hQ hγ pos hy ht (by linarith) room
    (add_nonneg (apart' ▸ inf_le_left) (apart ▸ inf_le_right))).mono ?_
  have eq := hl ha hy pos short room hb.2
  have bound := intervalIntegral.integral_mono_on (by linarith) (int.const_mul (size ϖ)) intervalIntegrable_const le
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) int,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_exp] at eq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at bound
  rw [show sheetContact t S (b • ϖ + δ) (Ico u (u + r)) y = sheetContact t S (b • ϖ) (Ico u (u + r)) y +
    sheetContact t S δ (Ico u (u + r)) y from jointContact_add _ apart']
  refine le_of_mul_le_mul_left ?_ h.pos
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.pos.ne', mul_div_cancel₀ _ h.pos.ne']
  unfold sectionsHeight sheetConductor
  linear_combination bound - eq

theorem degGE_sections_of_monotone {ϖ : Λ} {𝔡 v : ℝ} {loss : (K → RealFiltration W.Sub) → ℝ}
    (hl : IsLoss t S d ϖ 𝔡 loss) (short : r ≤ 1 / 2) (room : a * r < d) (hϖ : 0 ≤ ϖ)
    (mono : Monotone fun v => loss ((exp v).toNNReal • y) / exp v) (le : u + r ≤ v) :
    (sections t S (Ico u (u + r)) y).DegGE
      (-((sectionsHeight d (γ - 𝔡 * size ϖ) u r y H + r * (size ϖ * (loss ((exp v).toNNReal • y) / exp v))) / d)) := by
  simpa only [sheetContact, jointContact_zero, zero_sub] using
    degGE_sections_of_isLoss (u := u) t h hQ hγ pos hy ht hl short room (inf_eq_right.2 hϖ) mono.intervalIntegrable
      fun w hw => mul_le_mul_of_nonneg_left (mono (hw.2.trans le)) (size_nonneg hϖ)

theorem degGE_left_inf_sections (short : r ≤ 1) (hN : Weil.Regular N) (N₀ : 0 ≤ N)
    (apart : ∀ v ∈ Ico u (u + r), N v = 0) (room : Weil.deg N + a * r < d) :
    (t.left (S (base N)) ⊓ sections t S (Ico u (u + r)) y).DegGE (-((BaseCurve.exactHeight d N +
      (sectionsHeight d γ u r y H + Weil.form N (block u (u + r)) * 𝔼 κ, (y κ).mean)) / d)) := by
  have ha : 0 ≤ a := by linarith [(expect_mean_mem hy).1, (expect_mean_mem hy).2]
  obtain ⟨F, hF, conv⟩ := hN.exists_test_below N₀
  have lim := (t.continuous_left.tendsto _).comp
    (tendsto_base h.toIsPrecurve (fun n => (hF n).2.1) (fun n => (hF n).2.2) conv)
  refine Sub.DegGE.of_tendsto (lim.inf_nhds tendsto_const_nhds)
    (((((conv.tendsto_deg.const_sub d).mul conv.tendsto_wt).add conv.tendsto_Q).add
      (((conv.tendsto_form (.const (.block u (u + r)))).mul_const _).const_add _)).div_const d).neg ?_
  filter_upwards [(conv.tendsto_deg.add_const (a * r)).eventually (gt_mem_nhds room)] with n room
  obtain ⟨test, F₀, le⟩ := hF n
  obtain ⟨c, sum, hc⟩ := exists_degGE_conditions t h hQ hγ pos hy ht short test F₀
    (fun v hv => le_antisymm ((le v).trans_eq (apart v hv)) (F₀ v)) room
  obtain ⟨fin, deg⟩ := h.degGE_base test.regular F₀ (by nlinarith)
  have eq : (t.left (S (base (F n)))).deg = (S (base (F n))).deg := by
    rw [t.deg_left fin]; simp [IsSpace.dim_eq (W := W)]
  rw [← eq] at hc
  refine ((independentIn_sheets t h.toIsPrecurve ha (by linarith) hy (isTestDivisor_base test F₀).isDivisor
    (admissible_base test.regular.integrable (by linarith))).degGE_inf (t.finDeg_left fin) hc .univ).mono ?_
  rw [eq, sum]
  unfold BaseCurve.exactHeight at deg
  linear_combination deg

end FontaineMazurTheory.DeRham
