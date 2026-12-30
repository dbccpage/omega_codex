import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Readings.BarycentreFibres

noncomputable section

open Finset Real Filter Topology CatZeroCone EuclideanCone
open scoped RealInnerProductSpace NNReal

namespace FontaineMazurTheory.Traces

theorem tendsto_weight_window {w : ℝ} (hw : 0 ≤ w) : Tendsto (fun X => weight (window w X)) atTop (𝓝 w) := by
  obtain ⟨C, hC⟩ := Window.abs_weight_sub_le
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨Λ, two, large⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (tendsto_inv_atTop_zero.eventually (gt_mem_nhds pos))).exists
  exact (eventually_ge_atTop _).mono fun X hX => (hC two hX hw).trans_lt large

namespace Model

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {M : Model} {σ : ∀ p, M.Place p → Equiv.Perm Ω}
  {x x' y : M.Point Ω} {e θ θ' P P' b μ t c : ℝ}

theorem integral_window_add_width {w w' X : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') (hX : 0 ≤ X) (f) :
    M.integral (window (w + w') X) f = M.integral (window w X) f + M.integral (window w' (exp w * X)) f := by
  simp only [integral, window, sum_filter]
  rw [sum_Ico_consecutive _ (Nat.ceil_mono (le_mul_of_one_le_left hX (one_le_exp hw)))
    (Nat.ceil_mono (le_mul_of_one_le_left (by positivity) (one_le_exp hw'))), add_comm, exp_add, mul_assoc]

theorem markTerms_le_add (s : Finset ℕ) (A : ℝ) (y y' : M.Point Ω) :
    M.markTerms σ x s A y ≤ M.markTerms σ x s A y' + weight s * (‖x‖ * dist y y') := by
  rw [← sub_le_iff_le_add', markTerms, markTerms, ← integral_sub]
  exact M.integral_le fun p _ v => (le_abs_self _).trans
    ((Points.Pairing.abs_pair_sub_le_left ..).trans (by simp))

theorem Bezout.mono (h : M.Bezout σ e θ P x x') (pos : 0 < θ') (le : θ' ≤ θ) (hP : P ≤ P') :
    M.Bezout σ e θ' P' x x' := fun b μ hb hμ acute => by
  filter_upwards [h hb (hP.trans hμ) acute, eventually_gt_atTop 0] with X hX X0
  refine hX.trans (M.integral_mono fun p hp v => ?_)
  have := (mem_window.1 hp).1.pos
  exact M.pair_anti v (by positivity) (by gcongr) _ _

theorem Bezout.long (h : M.Bezout σ e θ P x y) (hb : 0 < b) (hP : 0 < P) {L : ℕ} (hμ : P * exp (L / 4) ≤ μ)
    (acute : ∀ p : ℕ, p.Prime → P ≤ 2 * p → p ≤ 2 * μ → ∀ v, -e ≤ ⟪y, M.relabel (σ p v) x⟫) :
    ∀ᶠ X in atTop,
      -(L * e) ≤ M.markTerms σ y (window (L / 4) (X / μ)) (θ * b * X) (M.eta σ x (1 / 4) b X) := by
  have pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  induction L with
  | zero => simp [markTerms, window, integral]
  | succ L ih =>
    have le : P * exp (L / 4) ≤ μ := le_trans (by gcongr; simp) hμ
    have far : P ≤ μ / exp (L / 4) := (le_div_iff₀ (exp_pos _)).2 le
    have below : μ / exp (L / 4) ≤ μ := div_le_self pos.le (one_le_exp (by positivity))
    filter_upwards [ih le, eventually_gt_atTop 0,
      h hb far fun p hp ge le => acute p hp (far.trans ge) (by linarith)] with X first X0 last
    rw [show X / (μ / exp (L / 4)) = exp (L / 4) * (X / μ) by field_simp] at last
    unfold markTerms at *
    rw [Nat.cast_succ, add_div, integral_window_add_width (by positivity) (by positivity) (by positivity)]
    linarith

theorem Bezout.le_inner (h : M.Bezout σ e θ P x y) (hθ : 0 < θ) (hb : 0 < b) (hP : 0 < P) {L : ℕ}
    (hμ : P * exp (L / 4) ≤ μ) (long : ‖x‖ ^ 2 ≤ L * e * θ)
    (acute : ∀ p : ℕ, p.Prime → P ≤ 2 * p → p ≤ 2 * μ → ∀ v, -e ≤ ⟪y, M.relabel (σ p v) x⟫) :
    ∀ᶠ X in atTop, -(5 * (L * e)) ≤ ⟪M.eta σ x (1 / 4) b X, M.eta σ y (L / 4) (θ * b * μ) (X / μ)⟫ := by
  have pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  filter_upwards [h.long hb hP hμ acute, eventually_gt_atTop 0] with X terms X0
  have test := (M.isBarycentre_eta σ y (L / 4) (b := θ * b * μ) (X := X / μ) (by positivity)
    (by positivity)).gain_le ((M.isBarycentre_eta σ x (1 / 4) hb X0).heightLE (c := ‖x‖) (by simp))
  rw [show θ * b * μ * (X / μ) = θ * b * X by field_simp] at test
  have := Window.weight_nonneg (window (1 / 4) X)
  have small : b * X * ((weight (window (1 / 4) X) * ‖x‖) ^ 2 / 4) / (θ * b * X) ≤ 4 * (L * e) := by
    grw [mul_pow, Window.weight_le_four (by norm_num) X0, long]
    exact le_of_eq (by field_simp)
  linarith [terms.trans test]

variable (M σ) in
def IsGraded (c t : ℝ) (x : M.Point Ω) : Prop :=
  ∀ ⦃w m : ℝ⦄, 0 < w → w / c < m → ∀ᶠ X in atTop, ∀ b > 0, ‖M.eta σ x w b X‖ ^ 2 ≤ m ^ 2 * (c * t)

theorem IsGraded.eventually (h : M.IsGraded σ c t x) (hc : 0 < c) {w : ℝ} (hw : 0 < w) (he : 0 < e)
    {a : ℝ≥0} (ha : (a : ℝ) = c / w) : ∀ᶠ X in atTop, ∀ b > 0, ‖a • M.eta σ x w b X‖ ^ 2 ≤ c * t + e ∧
      |M.mass (a • M.eta σ x w b X) - c * M.mass x| ≤ e := by
  obtain ⟨m, lt, small⟩ := (ContinuousAt.eventually_lt (x₀ := w / c) (f := fun m => (a : ℝ) ^ 2 * (m ^ 2 * (c * t)))
    (g := fun _ => c * t + e) (by fun_prop) (by fun_prop) (by rw [ha]; field_simp; linarith)).exists_gt
  have mass := ((tendsto_weight_window hw.le).mul_const (M.mass x)).const_mul (a : ℝ)
  rw [show a * (w * M.mass x) = c * M.mass x by rw [ha]; field_simp] at mass
  filter_upwards [h hw lt, eventually_gt_atTop 0, Metric.tendsto_nhds.1 mass e he] with X norm X0 mass b hb
  refine ⟨?_, ?_⟩
  · grw [EuclideanCone.norm_smul, mul_pow, norm b hb, small]
  · simpa [(M.isBarycentre_eta σ x w hb X0).mass_eq, Real.dist_eq] using mass.le

theorem near_of_acute {B Y : M.Point Ω} {D : ℝ} (card : log (Nat.card Ω) ≤ 2 * D)
    (hB : ‖B‖ ^ 2 ≤ D + e ∧ |M.mass B - -D| ≤ e) (hY : ‖Y‖ ^ 2 ≤ D + e ∧ |M.mass Y - D| ≤ e)
    (acute : -(80 * e) ≤ ⟪B, Y⟫) : dist B (Y ∔ M.neg Ω) ^ 2 ≤ 166 * e ∧ D - 165 * e ≤ ‖B‖ ^ 2 := by
  have law := dist_sq_eq B (Y ∔ M.neg Ω)
  rw [← EuclideanCone.inner_self (Y ∔ _)] at law
  simp only [M.inner_coneAdd_neg, M.coneAdd_neg_inner, M.mass_coneAdd, M.mass_neg] at law
  rw [EuclideanCone.inner_self] at law
  constructor <;> linarith [hB.1, hY.1, (abs_le.1 hB.2).2, (abs_le.1 hY.2).1, sq_nonneg (dist B (Y ∔ M.neg Ω))]

theorem le_of_cancels {L : ℕ} (hc : 1 ≤ c) (he : 0 < e) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hP : 1 ≤ P) (hμ : P ≤ μ)
    (hL : 0 < L) (long : t ≤ L * e * θ ^ 2) (card : log (Nat.card Ω) ≤ 2 * (c * t))
    (normx : ‖x‖ ^ 2 ≤ t) (normx' : ‖x'‖ ^ 2 ≤ t) (massx : M.mass x = -t) (massy : M.mass y = t)
    (gradedx : M.IsGraded σ c t x) (gradedy : M.IsGraded σ c t y)
    (hy : M.Bezout σ e θ P x y) (hx' : M.Bezout σ e θ P x x') (cancels : M.Cancels σ e (μ ^ 2) x x')
    (acute : ∀ p : ℕ, p.Prime → P ≤ 2 * p → p ≤ 2 * (μ * (P * exp (L / 4))) → ∀ v,
      -e ≤ ⟪y, M.relabel (σ p v) x⟫ ∧ -e ≤ ⟪x', M.relabel (σ p v) x⟫) : t ≤ 12000 * c ^ 2 * e := by
  have c0 : 0 < c := by linarith
  have P0 : 0 < P := by linarith
  have μ0 : 0 < μ := by linarith
  have sq : θ ^ 2 ≤ θ := by nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, P * exp (L / 4) = Q := ⟨_, rfl⟩
  rw [hQ] at acute
  have Q1 : 1 ≤ Q := hQ ▸ one_le_mul_of_one_le_of_one_le hP (one_le_exp (by positivity))
  have Q0 : 0 < Q := by linarith
  have hQμ : Q ≤ μ * Q := by nlinarith
  have lower {a : ℝ} (ha : 0 < a) : Tendsto (· / a) atTop atTop := tendsto_id.atTop_div_const ha
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = c / (1 / 4) := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a : ℝ≥0, (a : ℝ) = c / (L / 4) := ⟨⟨_, by positivity⟩, rfl⟩
  have E0 : 0 < c ^ 2 * e := by positivity
  have b0 : 0 < μ / θ := by positivity
  have short := gradedx.eventually c0 (by norm_num) E0 ha
  refine (eventually_const (f := (atTop : Filter ℝ))).1 ?_
  filter_upwards [short, (lower μ0).eventually short,
    (lower (mul_pos μ0 Q0)).eventually (gradedy.eventually c0 (by positivity) E0 ha'),
    hy.le_inner hθ one_pos P0 (hQ.le.trans hQμ) (by grw [normx, long, sq]) fun p hp ge le v => (acute p hp ge le v).1,
    (lower μ0).eventually ((hy.mono (by positivity) sq le_rfl).le_inner (by positivity) b0 P0 hQ.le
      (normx.trans long) fun p hp ge le v => (acute p hp ge (by linarith) v).1),
    (lower μ0).eventually (hx' b0 hμ fun p hp ge le v => (acute p hp (hμ.trans ge) (by nlinarith) v).2),
    cancels one_pos, (lower (pow_pos μ0 2)).eventually
      ((tendsto_weight_window (w := 1 / 4) (by norm_num)).eventually (ge_mem_nhds (show _ < (1 : ℝ) by norm_num)))]
    with X short₁ short₂ shortY acute₁ acute₂ terms cancel light
  rw [show θ ^ 2 * (μ / θ) * Q = θ * 1 * (μ * Q) by field_simp, div_div] at acute₂
  rw [show θ * (μ / θ) * (X / μ) = 1 * X by field_simp, div_div, ← pow_two] at terms
  specialize short₁ 1 one_pos
  specialize short₂ _ b0
  specialize shortY (θ * 1 * (μ * Q)) (by positivity)
  rw [massx, mul_neg] at short₁ short₂
  rw [massy] at shortY
  generalize M.eta σ x (1 / 4) 1 X = η₁, M.eta σ x (1 / 4) (μ / θ) (X / μ) = η₂,
    M.eta σ y (L / 4) (θ * 1 * (μ * Q)) (X / (μ * Q)) = Y at *
  have scaled {η : M.Point Ω} (h : -(5 * (L * e)) ≤ ⟪η, Y⟫) : -(80 * (c ^ 2 * e)) ≤ ⟪a • η, a' • Y⟫ := by
    grw [CatZeroCone.inner_smul_left, EuclideanCone.inner_smul_right, ← h, ha, ha']
    exact le_of_eq (by field_simp; norm_num)
  obtain ⟨near₁, norm⟩ := near_of_acute card short₁ shortY (scaled acute₁)
  obtain ⟨near₂, -⟩ := near_of_acute card short₂ shortY (scaled acute₂)
  have near : dist (a • η₂) (a • η₁) ^ 2 ≤ 664 * (c ^ 2 * e) := by
    grw [dist_triangle_right _ _ (a' • Y ∔ M.neg Ω), add_sq_le]
    linarith
  rw [EuclideanCone.dist_smul_smul, ha] at near
  rw [EuclideanCone.norm_smul, ha] at norm
  have moved := markTerms_le_add (σ := σ) (x := x') (window (1 / 4) (X / μ ^ 2)) (1 * X) η₂ η₁
  have := EuclideanCone.norm_nonneg x'
  grw [light] at moved
  have norm : t ≤ 165 * (c * e) + 16 * c * ‖η₁‖ ^ 2 := le_of_mul_le_mul_left (by linarith) c0
  have small : ‖η₁‖ ^ 2 ≤ 2 * e + ‖x'‖ * dist η₂ η₁ := by linarith
  grw [small] at norm
  have : c * e ≤ c ^ 2 * e := by gcongr; nlinarith
  linarith [sq_nonneg (‖x'‖ - 16 * c * dist η₂ η₁)]

end Model

end FontaineMazurTheory.Traces
