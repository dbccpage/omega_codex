import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Basic
import Gln.Reciprocity.FontaineMazur.Zeros.GaloisPairingConductor
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula
import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.JetSlopes

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.DeRham

open Cover Bundle

open Weil (plateau block)

open Fibres (sheetIndicator₂)

theorem exists_plateau_lipschitz : ∃ k : ℝ, 1 ≤ k ∧ ∀ w > 0, ∀ a b x v,
    plateau w a b x - plateau w a b v ≤ k / w * |v - x| := by
  obtain ⟨k, -, hk⟩ := Weil.exists_abs_iteratedDeriv_plateau_le 1
  refine ⟨max k 1, le_max_right .., fun w hw a b x v => (le_abs_self _).trans ?_⟩
  rw [abs_sub_comm v]
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le (f := plateau w a b)
    (fun x _ => (Weil.contDiff_plateau w a b).differentiable (by simp) x) (fun x _ => ?_) (mem_univ v) (mem_univ x)
  have := hk 1 le_rfl w hw a b x
  rw [iteratedDeriv_one, pow_one] at this
  exact this.trans (by gcongr; exact le_max_left ..)

def edgeConstant : ℝ := log (2 * exists_plateau_lipschitz.choose) + 6

theorem edgeConstant_pos : 0 < edgeConstant :=
  add_pos_of_nonneg_of_pos (log_nonneg (by linarith [exists_plateau_lipschitz.choose_spec.1])) (by norm_num)

def sheetConductor (γ r : ℝ) : ℝ := γ - log r + edgeConstant

variable {γ r w u σ d : ℝ}

theorem sheetConductor_pos (hγ : 0 ≤ γ) (pos : 0 < r) (le : r ≤ 1) : 0 < sheetConductor γ r := by
  unfold sheetConductor
  linarith [log_nonpos pos.le le, edgeConstant_pos]

theorem le_integral_mul_plateau (hγ : 0 ≤ γ) (hw : 0 < w) (wr : w ≤ r) (short : r ≤ 1) {g : ℝ → ℝ}
    (hg : Continuous g) (bound : ∀ x A, 1 ≤ A →
      (∀ v, plateau w u (u + r - w) x - plateau w u (u + r - w) v ≤ A * |v - x|) → -(exp x * (γ + log A)) ≤ g x) :
    -((exp (u + r) - exp u) * sheetConductor γ r) ≤ ∫ x, g x * plateau w u (u + r - w) x := by
  obtain ⟨hk, lip⟩ := exists_plateau_lipschitz.choose_spec
  rw [sheetConductor, edgeConstant]
  generalize exists_plateau_lipschitz.choose = k at hk lip
  have pos : 0 < r := hw.trans_le wr
  have le : u ≤ u + r - w := by linarith
  set f := plateau w u (u + r - w)
  have f₀ (x) : 0 ≤ f x := Weil.plateau_nonneg hw le x
  have f₁ (x) : f x ≤ 1 := Weil.plateau_le_one ..
  have point : ∀ x ∈ Ioo u (u + r), exp (u + r) * (log (x - u) + log (u + r - x) - 2 * log r) -
      (γ + log (2 * k) - log r) * exp x ≤ g x * f x := by
    rintro x ⟨h₁, h₂⟩
    have p₁ := sub_pos.2 h₁
    have p₂ := sub_pos.2 h₂
    set ρ := (x - u) * (u + r - x) / r with hρ
    have ρ₀ : 0 < ρ := by positivity
    have ρ₁ : ρ ≤ x - u := (div_le_iff₀ pos).2 (by nlinarith)
    have ρ₂ : ρ ≤ u + r - x := (div_le_iff₀ pos).2 (by nlinarith)
    have one : 1 ≤ 2 * k / ρ := (one_le_div ρ₀).2 (by linarith)
    have low := bound x _ one fun v => by
      obtain near | far := le_total ρ (2 * w)
      · exact (lip w hw _ _ x v).trans (mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ hw ρ₀).2 (by nlinarith)) (abs_nonneg _))
      obtain close | away := le_total |v - x| (ρ / 2)
      · have := abs_le.1 close
        rw [show f v = 1 from Weil.plateau_eq_one hw (by linarith) (by linarith)]
        exact (sub_nonpos.2 (f₁ x)).trans (by positivity)
      · have : 1 ≤ 2 * k / ρ * |v - x| := by rw [div_mul_eq_mul_div, one_le_div ρ₀]; nlinarith
        linarith [f₀ v, f₁ x]
    have nonneg : 0 ≤ exp x * (γ + log (2 * k / ρ)) := mul_nonneg (exp_pos x).le (add_nonneg hγ (log_nonneg one))
    refine le_trans ?_ (show -(exp x * (γ + log (2 * k / ρ))) ≤ g x * f x by nlinarith [f₀ x, f₁ x])
    rw [log_div (by positivity) ρ₀.ne', hρ, log_div (by positivity) pos.ne', log_mul p₁.ne' p₂.ne']
    have : log (x - u) + log (u + r - x) - 2 * log r ≤ 0 := by
      linarith [log_le_log p₁ (show _ ≤ r by linarith), log_le_log p₂ (show _ ≤ r by linarith)]
    linarith [mul_le_mul_of_nonpos_right (exp_le_exp.2 h₂.le) this]
  have i₁ : IntervalIntegrable (fun x => log (x - u)) volume u (u + r) := by
    simpa [add_comm] using (intervalIntegral.intervalIntegrable_log' (a := 0) (b := r)).comp_sub_right u
  have i₂ : IntervalIntegrable (fun x => log (u + r - x)) volume u (u + r) := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := r) (b := 0)).comp_sub_left (u + r)
  have i₃ := ((i₁.add i₂).sub (intervalIntegrable_const (c := 2 * log r))).const_mul (exp (u + r))
  have i₄ := (continuous_exp.intervalIntegrable (μ := volume) u (u + r)).const_mul (γ + log (2 * k) - log r)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := u) (b := u + r) fun x hx =>
    ⟨not_le.1 fun h => hx (by simp [f, Weil.plateau_of_le hw le h]),
      le_of_not_ge fun h => hx (by simp [f, Weil.plateau_of_ge (u := x) hw le (by linarith)])⟩]
  refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (i₃.sub i₄)
    ((hg.mul (Weil.continuous_plateau ..)).intervalIntegrable ..) point)
  rw [intervalIntegral.integral_sub i₃ i₄, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (i₁.add i₂) intervalIntegrable_const, intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_comp_sub_right log, intervalIntegral.integral_comp_sub_left log]
  simp only [sub_self, add_sub_cancel_left, integral_log, integral_exp, intervalIntegral.integral_const,
    smul_eq_mul, exp_add]
  have : exp r * r ≤ 3 * (exp r - 1) := by
    nlinarith [add_one_le_exp r, (exp_le_exp.2 short).trans exp_one_lt_three.le]
  nlinarith [mul_le_mul_of_nonneg_left this (exp_pos u).le]

variable {K : Type} [Group K] [SheetGroup K] [Fintype K] {Q : Form K}

theorem integral_mul_sheetIndicator₂ (g : Pt K → ℝ) (κ : K) (f : ℝ → ℝ) :
    ∫ x, g x * sheetIndicator₂ κ f x = (∫ v, g ⟨v, κ⟩ * f v) / Fintype.card K := by
  refine Eq.trans (congrArg _ (funext fun ⟨v, κ'⟩ => ?_)) (Fibres.degree_sheetIndicator₂ κ fun v => g ⟨v, κ⟩ * f v)
  by_cases h : κ' = κ <;> simp [sheetIndicator₂, h]

theorem isTestDivisor_sheetIndicator₂ {f : ℝ → ℝ} (hf : Weil.IsTest f) (h0 : 0 ≤ f) (κ : K) :
    IsTestDivisor (sheetIndicator₂ κ f) :=
  ⟨Fibres.test_sheetIndicator₂ hf κ, by simpa using Fibres.sheetIndicator₂_mono h0 κ⟩

theorem le_prod_plateau (hQ : Q.ConductorLE γ) (hγ : 0 ≤ γ) (hw : 0 < w) (wr : w ≤ r) (short : r ≤ 1) (κ : K) :
    -((exp (u + r) - exp u) * sheetConductor γ r) / Fintype.card K ≤
      Q.prod (sheetIndicator₂ κ (plateau w u (u + r - w))) (sheetIndicator₂ κ (plateau w u (u + r - w))) := by
  have test := isTestDivisor_sheetIndicator₂ (Weil.isTest_plateau hw u (u + r - w)) (Weil.plateau_nonneg hw (by linarith)) κ
  rw [Form.prod, integral_mul_sheetIndicator₂]
  gcongr
  refine le_integral_mul_plateau hγ hw wr short ((Q.continuous test.toIsTest).comp (by fun_prop)) fun x A hA le => ?_
  simpa using hQ (x := ⟨x, κ⟩) (M := 1) test hA (by simpa [sheetIndicator₂] using Weil.plateau_le_one ..)
    (by simpa [sheetIndicator₂] using le)

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {law : FrobeniusLaw K} {V : Cover.Places P law}
  {S : (Pt K → ℝ) → E.Sub} {N : ℝ → ℝ}

theorem degGE_base_add_cell (h : IsCurve V Q d S) (hQ : Q.ConductorLE γ) (hγ : 0 ≤ γ) (hN : Weil.IsTest N)
    (N₀ : 0 ≤ N) (hσ : 0 ≤ σ) (pos : 0 < r) (short : r ≤ 1) (room : Weil.deg N + σ * r < d) (κ : K) :
    (S (base N + σ • cell (Ico u (u + r)) κ)).DegGE ((S (base N)).deg -
      (σ * (d * (exp (u + r) - exp u) - Weil.form N (block u (u + r))) +
        σ ^ 2 / 2 * ((exp (u + r) - exp u) * sheetConductor γ r)) / Fintype.card K / d) := by
  have hd := h.pos
  have ur : u ≤ u + r := by linarith
  obtain ⟨w, -, hw, lim⟩ := exists_seq_strictAnti_tendsto' pos
  have le (n) : u ≤ u + r - w n := by linarith [(hw n).2]
  set f := fun n => plateau (w n) u (u + r - w n)
  have conv : Weil.Converges f atTop (block u (u + r)) :=
    Weil.converges_plateau_block (fun n => (hw n).1) le lim tendsto_const_nhds (by simpa using lim.const_sub (u + r))
  have test (n) : IsTestDivisor (sheetIndicator₂ κ (f n)) :=
    isTestDivisor_sheetIndicator₂ (Weil.isTest_plateau (hw n).1 ..) (Weil.plateau_nonneg (hw n).1 (le n)) κ
  have tN : IsTestDivisor (base N : Pt K → ℝ) := isTestDivisor_base hN N₀
  have below (n) : base N + σ • sheetIndicator₂ κ (f n) ≤ base N + σ • cell (Ico u (u + r)) κ := by
    rw [cell_eq_sheetIndicator₂]
    refine add_le_add le_rfl (smul_le_smul_of_nonneg_left (Fibres.sheetIndicator₂_mono
      (le_indicator (fun x _ => Weil.plateau_le_one ..) fun x hx => le_of_eq ?_) κ) hσ)
    obtain lt | ge := lt_or_ge x u
    · exact Weil.plateau_of_le (hw n).1 (le n) lt.le
    · exact Weil.plateau_of_ge (hw n).1 (le n) (by simpa [ge] using hx)
  have adm := admissible_add_cell (d := d) hσ ur (admissible_base hN.regular.integrable (by linarith)) κ
  have div := (cell_isDivisor u (u + r) κ).smul hσ
  have near : Tendsto (fun n => S (base N + σ • sheetIndicator₂ κ (f n))) atTop
      (𝓝 (S (base N + σ • cell (Ico u (u + r)) κ))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (g := fun n => σ * w n / Fintype.card K / d)
      (fun _ => dist_nonneg) (fun n => (le_div_iff₀' hd).2 ?_)
      (by simpa using ((lim.const_mul σ).div_const (Fintype.card K : ℝ)).div_const d))
    refine (h.dist_le_of_le (tN.add ((test n).smul hσ)).isDivisor (tN.isDivisor.add div) (below n)).trans_eq ?_
    rw [tN.isDivisor.deg_add div, tN.isDivisor.deg_add ((test n).smul hσ).isDivisor, deg_smul, deg_smul,
      cell_deg ur, Fibres.degree_sheetIndicator₂, Weil.deg_plateau (hw n).1 (le n)]
    ring
  have wt := conv.tendsto_wt
  rw [Weil.wt_block ur] at wt
  refine Sub.DegGE.of_tendsto near ((((((wt.const_mul d).sub ((Weil.Converges.const hN.regular).tendsto_form
    conv)).const_mul σ).add_const _).div_const _).div_const d |>.const_sub _) (.of_forall fun n => ?_)
  have tσ := (test n).smul hσ
  refine ⟨h.finDeg (tN.add tσ) (adm.mono (below n)), ?_⟩
  have e₁ := h.deg_eq (tN.add tσ) (adm.mono (below n))
  have e₂ := h.deg_eq tN (adm.mono (le_add_of_nonneg_right div.nonneg))
  have cross : ∫ x, Q (base N) x * (σ • sheetIndicator₂ κ (f n)) x = σ * Weil.form N (f n) / Fintype.card K := by
    rw [← Fibres.sheetIndicator₂_smul, integral_mul_sheetIndicator₂, ← Weil.form_smul_right]
    simp only [Q.map_base hN, Weil.form]
  have self : Q.prod (σ • sheetIndicator₂ κ (f n)) (σ • sheetIndicator₂ κ (f n)) =
      σ ^ 2 * Q.prod (sheetIndicator₂ κ (f n)) (sheetIndicator₂ κ (f n)) := by
    simp only [Form.prod, Q.map_smul (test n).toIsTest, ← integral_const_mul, Pi.smul_apply, smul_eq_mul]
    congr 1; ext; ring
  rw [Q.half_prod_add_self tN.toIsTest tσ.toIsTest, cross, self, tN.wt_add tσ, wt_smul,
    show Cover.wt (sheetIndicator₂ κ (f n)) = Weil.wt (f n) / Fintype.card K from integral_mul_sheetIndicator₂ ..] at e₁
  have low := mul_le_mul_of_nonneg_left (le_prod_plateau (u := u) hQ hγ (hw n).1 (hw n).2.le short κ) (sq_nonneg σ)
  rw [sub_le_comm, le_div_iff₀' hd]
  linear_combination e₂ - e₁ + low / 2

end FontaineMazurTheory.DeRham
