import Gln.GaussianModel.Foundations.Zeros.Margin.FourierVanishing

noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped Convolution

def zetaZeros : Set ℝ := {t | riemannZeta (1 / 2 + t * I) = 0}

structure IsBoundedOnHalfLine (φ : ℝ → ℝ) : Prop where
  measurable : Measurable φ
  bdd (x) : |φ x| ≤ 1
  zero (x) : x < 0 → φ x = 0

theorem IsBoundedOnHalfLine.integrable {φ} (h : IsBoundedOnHalfLine φ) {s ε : ℝ} (hs : ε < s) :
    Integrable fun x => |φ x| * Real.exp (-s * x + ε * |x|) := by
  have := h.measurable
  refine integrable_of_decay 1 (s - ε) (by linarith) (by fun_prop) fun x => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  rcases lt_or_ge x 0 with hx | hx
  · simp [h.zero x hx, Real.exp_nonneg]
  · rw [abs_of_nonneg hx]; gcongr; exacts [h.bdd x, by linarith]

theorem IsBoundedOnHalfLine.differentiableAt {φ} (h : IsBoundedOnHalfLine φ) {t : ℂ} (ht : 0 < t.im) : DifferentiableAt ℂ (ft φ) t :=
  differentiableAt_fourierTransform (ε := t.im / 4) (by positivity) h.measurable (h.integrable (by linarith))

def cubic (u : ℝ) : ℝ := u * (1 - u) * (2 * u - 1)

def seed (x : ℝ) : ℝ := if 0 ≤ x then cubic (Real.exp (-x)) else 0

def cubicSum (N u : ℝ) : ℝ := N * (N + 1) * u / 2 * (1 - N * u) * ((N + 1) * u - 1)

def comb (x : ℝ) : ℝ := cubicSum ⌊Real.exp x⌋₊ (Real.exp (-x))

theorem sum_cubic (N : ℕ) (u : ℝ) : ∑ n ∈ Finset.range N, cubic ((n + 1) * u) = cubicSum N u := by
  induction N with
  | zero => simp [cubicSum]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [cubic, cubicSum]; push_cast; ring

theorem tsum_seed (x : ℝ) : ∑' n : ℕ, seed (x - Real.log (n + 1)) = comb x := by
  have key (n : ℕ) : 0 ≤ x - Real.log (n + 1) ↔ n ∈ Finset.range ⌊Real.exp x⌋₊ := by
    rw [sub_nonneg, Real.log_le_iff_le_exp (by positivity), Finset.mem_range, ← Nat.add_one_le_iff,
      Nat.le_floor_iff (Real.exp_nonneg _)]; simp
  simp only [seed, key]
  rw [tsum_eq_sum (s := .range ⌊Real.exp x⌋₊) fun n hn => by simp only [hn, ite_false], comb, ← sum_cubic]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [hn, ite_true]
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]

theorem isBoundedOnHalfLine_seed : IsBoundedOnHalfLine seed := by
  refine ⟨.ite measurableSet_Ici (by unfold cubic; fun_prop) measurable_const, fun x => ?_,
    fun x hx => by simp [seed, hx]⟩
  unfold seed cubic
  split_ifs with h
  · have := Real.exp_pos (-x)
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 h)
    rw [abs_mul, abs_mul]
    refine le_trans ?_ (by simp : (1 : ℝ) * 1 * 1 ≤ 1)
    gcongr <;> rw [abs_le] <;> constructor <;> linarith
  · simp

theorem comb_of_neg {x : ℝ} (h : x < 0) : comb x = 0 := by
  simp [comb, cubicSum, Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 h)]

theorem comb_bounds {x : ℝ} (h : 0 ≤ x) : 0 ≤ comb x ∧ comb x ≤ Real.exp (-x) ∧ comb x ≤ x := by
  have hu := Real.exp_pos (-x)
  have e : Real.exp x * Real.exp (-x) = 1 := by simp [← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_nonneg x)) hu.le
  have h2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (Real.exp x)).le hu.le
  have h3 : (1 : ℝ) ≤ ⌊Real.exp x⌋₊ := by simpa using h
  have h4 := Real.add_one_le_exp (-x)
  rw [e] at h1 h2
  unfold comb cubicSum
  generalize (⌊Real.exp x⌋₊ : ℝ) = N at *
  generalize Real.exp (-x) = u at *
  have a := sub_nonneg.2 h1
  have b := sub_nonneg.2 h2
  have c : u ≤ N * u := by nlinarith
  have key : N * (N + 1) * u / 2 * (1 - N * u) * ((N + 1) * u - 1) ≤ 1 - N * u := calc
    _ ≤ N * 2 / 2 * (1 - N * u) * u := by rw [mul_assoc N]; gcongr <;> linarith
    _ ≤ _ := by nlinarith
  exact ⟨by positivity, by linarith, by linarith⟩

theorem isBoundedOnHalfLine_comb : IsBoundedOnHalfLine comb := by
  refine ⟨?_, fun x => ?_, fun _ => comb_of_neg⟩
  · have : Measurable fun x => (⌊Real.exp x⌋₊ : ℝ) := measurable_from_nat.comp Real.measurable_exp.nat_floor
    exact (by unfold cubicSum; fun_prop : Measurable fun p : ℝ × ℝ => cubicSum p.1 (Real.exp (-p.2))).comp
      (this.prodMk measurable_id)
  rcases lt_or_ge x 0 with h | h
  · simp [comb_of_neg h]
  · rw [abs_of_nonneg (comb_bounds h).1]; exact (comb_bounds h).2.1.trans (by simpa)

theorem fourier_comb_eq_zeta_mul {s : ℂ} (hs : 1 < s.re) : ft comb (s * I) = riemannZeta s * ft seed (s * I) := by
  let g (x : ℝ) := seed x * Complex.exp (s * I * x * I)
  have := isBoundedOnHalfLine_seed.measurable
  have hg : Integrable g := (isBoundedOnHalfLine_seed.integrable (s := s.re) (ε := 0) (by linarith)).mono' (by fun_prop)
    (.of_forall fun x => by simp [g, Complex.norm_exp])
  have e (n : ℕ) (x : ℝ) : seed (x - Real.log (n + 1)) * Complex.exp (s * I * x * I) =
      1 / (n + 1 : ℂ) ^ s * g (x - Real.log (n + 1)) := by
    simp only [g]
    rw [mul_left_comm, Complex.cpow_def_of_ne_zero n.cast_add_one_ne_zero, one_div, ← Complex.exp_neg,
      ← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_log (by positivity)]
    congr 2; push_cast; linear_combination s * Complex.log (n + 1) * Complex.I_sq
  have hs' : Summable fun n : ℕ => 1 / (n + 1 : ℂ) ^ s := by
    simpa using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  rw [ft]
  simp only [← tsum_seed, Complex.ofReal_tsum, ← tsum_mul_right, e]
  rw [← integral_tsum_of_summable_integral_norm (fun n => (hg.comp_sub_right _).const_mul _)]
  · simp only [integral_const_mul, integral_sub_right_eq_self g, tsum_mul_right]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; rfl
  · simp only [norm_mul, integral_const_mul, integral_sub_right_eq_self fun x => ‖g x‖]
    exact hs'.norm.mul_right _

theorem fourier_comb_eq_zero_of_zeta_zero {s : ℂ} (hs : 0 < s.re) (h : riemannZeta s = 0) : ft comb (s * I) = 0 := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd {φ} (h : IsBoundedOnHalfLine φ) : DifferentiableOn ℂ (fun s => ft φ (s * I)) {s | 0 < s.re} := fun s hs =>
    ((h.differentiableAt (by simpa using hs)).comp s (differentiableAt_id.mul_const I)).differentiableWithinAt
  have hz {s : ℂ} (h : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    simp [riemannZeta₁, riemannZeta₀, h, mul_sub, sub_ne_zero.2 h]
  have s1 : s ≠ 1 := fun e => riemannZeta_one_ne_zero (e ▸ h)
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
    (((differentiableOn_id.sub_const 1).mul (hd isBoundedOnHalfLine_comb)).analyticOnNhd ho)
    ((differentiable_riemannZeta₁.differentiableOn.mul (hd isBoundedOnHalfLine_seed)).analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) (by
      filter_upwards [(Complex.continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with s hs
      simp [fourier_comb_eq_zeta_mul hs, hz (s := s) (by rintro rfl; simp at hs), mul_assoc]) hs
  simpa [hz s1, h, sub_ne_zero.2 s1] using this

def edge (x : ℝ) : ℝ := Real.exp (-x / 2) * comb x

theorem edge_of_neg {x : ℝ} (h : x < 0) : edge x = 0 := by simp [edge, comb_of_neg h]

theorem edge_nonneg (x : ℝ) : 0 ≤ edge x := by
  rcases lt_or_ge x 0 with h | h
  exacts [(edge_of_neg h).ge, mul_nonneg (Real.exp_nonneg _) (comb_bounds h).1]

theorem edge_le_self {x : ℝ} (h : 0 ≤ x) : edge x ≤ x :=
  (mul_le_of_le_one_left (comb_bounds h).1 (Real.exp_le_one_iff.2 (by linarith))).trans (comb_bounds h).2.2

theorem edge_le (x : ℝ) : edge x * Real.exp |x| ≤ Real.exp (-(1 / 2) * |x|) := by
  rcases lt_or_ge x 0 with h | h
  · simp [edge_of_neg h, Real.exp_nonneg]
  calc _ ≤ Real.exp (-x / 2) * Real.exp (-x) * Real.exp |x| := by unfold edge; gcongr; exact (comb_bounds h).2.1
    _ = _ := by simp only [← Real.exp_add, abs_of_nonneg h]; congr 1; ring

theorem le_edge {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 4) : x / 8 ≤ edge x := by
  have e : Real.exp x * Real.exp (-x) = 1 := by simp [← Real.exp_add]
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.add_one_le_exp x
  have h3 := Real.add_one_le_exp (-x / 2)
  have h4 : 3 / 4 * x ≤ 1 - Real.exp (-x) := by nlinarith
  have h5 : 0 ≤ 1 - Real.exp (-x) := by linarith
  have : ⌊Real.exp x⌋₊ = 1 := (Nat.floor_eq_iff (Real.exp_nonneg _)).2 ⟨by simpa, by push_cast; nlinarith⟩
  calc x / 8 ≤ 7 / 8 * (3 / 4 * (3 / 4 * x) * (1 / 2)) := by linarith
    _ ≤ Real.exp (-x / 2) * (Real.exp (-x) * (1 - Real.exp (-x)) * (2 * Real.exp (-x) - 1)) := by gcongr <;> linarith
    _ = _ := by simp only [edge, comb, cubicSum, this]; ring

theorem principal_edge : Principal zetaZeros edge := by
  have := isBoundedOnHalfLine_comb.measurable
  refine ⟨integrable_of_decay 1 (1 / 2) (by norm_num) (by unfold edge; fun_prop) fun x => ?_, fun {t} ht => ?_⟩
  · rw [Real.norm_of_nonneg (edge_nonneg x), one_mul]
    exact (le_mul_of_one_le_right (edge_nonneg x) (by simp)).trans (edge_le x)
  · rw [← map_eq_zero (starRingEnd ℂ), ← fourier_neg_eq_conj, ← fourier_comb_eq_zero_of_zeta_zero (by simp) ht]
    unfold ft edge
    congr 1; ext x
    push_cast
    rw [mul_comm _ (comb x : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; linear_combination -(1 / 2 + t * I) * x * Complex.I_sq

theorem zero_notMem_zetaZeros : 0 ∉ zetaZeros := fun h => by
  have h0 : ∫ x, edge x = 0 := by simpa [fourierTransform_zero] using principal_edge.2 h
  refine h0.not_gt ((integral_pos_iff_support_of_nonneg edge_nonneg principal_edge.1).2 ?_)
  exact (by simp : 0 < volume (Ioc (0 : ℝ) (1 / 4))).trans_le (measure_mono fun x hx =>
    (lt_of_lt_of_le (by linarith [hx.1]) (le_edge hx.1.le hx.2)).ne')

theorem exists_right_majorant : ∃ C > 0, ∀ w, Weight w → ∃ a, Principal zetaZeros a ∧ ∀ x,
    min 1 (max x 0) * w x ≤ a x ∧ a x ≤ C * (min 1 (max x 0) * w x) := by
  let A := ∫ x : ℝ, Real.exp (-(1 / 2) * |x|)
  have hA : 0 ≤ A := by positivity
  have le1 (x : ℝ) : edge x * Real.exp |x| ≤ 1 := (edge_le x).trans (by simp)
  refine ⟨2000 * (A + 4), by positivity, fun w hw => ?_⟩
  let v := (Ici 0).indicator w
  have hv : Integrable v := hw.1.indicator measurableSet_Ici
  refine ⟨_, ((principal_edge.const_mul (w 0)).add (principal_edge.convolution hv)).const_mul 2000, fun x => ?_⟩
  let g (t : ℝ) := edge t * v (x - t)
  rw [show (edge ⋆ v) x = ∫ t, g t from rfl]
  have wx := hw.nonneg x
  have w0 := mul_nonneg (hw.nonneg 0) (edge_nonneg x)
  have hg : g = (Icc 0 x).indicator fun t => edge t * w (x - t) := by
    ext t
    rcases lt_or_ge t 0 with h | h
    · simp [g, edge_of_neg h, h]
    · simp [g, v, indicator, h]
  rcases lt_or_ge x 0 with hx | hx
  · simp [hg, hx, hx.le, edge_of_neg hx]
  have g0 (t) : 0 ≤ g t := hg ▸ indicator_nonneg (fun t _ => mul_nonneg (edge_nonneg t) (hw.nonneg _)) t
  have g1 (t) : edge t * w (x - t) ≤ edge t * Real.exp |t| * w x := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hw.le (x - t) x) (edge_nonneg t)
  have g2 (t) : g t ≤ w x * Real.exp (-(1 / 2) * |t|) := hg ▸
    indicator_apply_le' (fun _ => by nlinarith [g1 t, edge_le t]) fun _ => by positivity
  have gi : Integrable g := integrable_of_decay _ (1 / 2) (by norm_num) (principal_edge.1.1.mul (hv.comp_sub_left x).1)
    fun t => (Real.norm_of_nonneg (g0 t)).trans_le (g2 t)
  have ind {a b : ℝ} (c : ℝ) : Integrable ((Icc a b).indicator fun _ => c) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have i0 : 0 ≤ ∫ t, g t := integral_nonneg g0
  rw [max_eq_left hx]
  constructor
  · rcases le_total x (1 / 4) with h | h
    · have := hw.near (x := x) (y := 0) (by rw [abs_le]; constructor <;> linarith)
      rw [min_eq_right (by linarith)]; nlinarith [le_edge hx h, hw.nonneg 0]
    · have := integral_mono (ind (a := 1 / 8) (b := 1 / 4) (w x / 200)) gi fun t =>
        indicator_apply_le' (fun ⟨a, b⟩ => by
          have := hw.near (x := x) (y := x - t) (by rw [abs_le]; constructor <;> linarith)
          rw [hg, indicator_of_mem (mem_Icc.2 ⟨by linarith, by linarith⟩)]
          nlinarith [le_edge (by linarith) b, hw.nonneg (x - t)]) fun _ => g0 t
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at this
      nlinarith [min_le_left 1 x]
  · rcases le_total x 1 with h | h
    · have := integral_mono gi (ind (a := 0) (b := x) (w x)) fun t => hg ▸
        indicator_le_indicator (by nlinarith [g1 t, le1 t])
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hx, smul_eq_mul] at this
      have := mul_le_mul (hw.near (x := 0) (y := x) (by rw [abs_le]; constructor <;> linarith)) (edge_le_self hx)
        (edge_nonneg x) (by positivity)
      rw [min_eq_right h]; nlinarith [mul_nonneg hA (mul_nonneg hx wx)]
    · have : ∫ t, g t ≤ w x * A := (integral_mono gi ((integrable_decay (by norm_num)).const_mul _) g2).trans_eq
        (integral_const_mul ..)
      have := sub_self x ▸ g1 x
      rw [min_eq_left h]; nlinarith [le1 x]

theorem exists_majorant : ∃ C > 0, ∀ w, Weight w → ∀ y, ∃ a, Principal zetaZeros a ∧ ∀ x,
    min 1 |x - y| * w x ≤ a x ∧ a x ≤ C * (min 1 |x - y| * w x) := by
  obtain ⟨C, hC, h⟩ := exists_right_majorant
  refine ⟨C, hC, fun w hw y => ?_⟩
  obtain ⟨a, ha, A⟩ := h _ (hw.shift y)
  obtain ⟨b, hb, B⟩ := h _ (hw.shift y).reflect
  refine ⟨_, (ha.add hb.reflect).shift y, fun x => ?_⟩
  have A := A (x - y)
  have B := B (-(x - y))
  simp only [neg_neg, sub_add_cancel] at A B
  rw [show min 1 |x - y| = min 1 (max (x - y) 0) + min 1 (max (-(x - y)) 0) by grind]
  constructor <;> linarith [A.1, A.2, B.1, B.2]

end GaussianFoundations.Zeros.Margins
