import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.SmoothPiece
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.ContourShift
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.MeanSquare
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Basic

noncomputable section
namespace AutomorphicGLn.Converse.Average
open AutomorphicGLn.Statement MvPolynomial Filter Set Real

variable {k : Type} [Field k] [NumberField k] (ex : Finset ℕ) {E M : Power k → ℂ} {T δ A : ℝ}

def cut (E : Power k → ℂ) (n : Power k) : ℂ := if below n.1 ∈ ex then 0 else E n

theorem norm_cut_le (h : ∀ n, ‖E n‖ ≤ T) (n) : ‖cut ex E n‖ ≤ T := by
  refine le_trans ?_ (h n); unfold cut; split_ifs <;> simp

def coef (E : Power k → ℂ) (n : Power k) : ℂ := shift E (1 / 2) (conjPower n) / (n.2 : ℕ)

theorem norm_div_le (z : ℂ) (j : ℕ+) : ‖z / (j : ℕ)‖ ≤ ‖z‖ := by
  rw [norm_div, Complex.norm_natCast]; exact div_le_self (norm_nonneg _) (Nat.one_le_cast.2 j.2)

theorem euler_eq (E : Power k → ℂ) (s : ℂ) : euler E s = Complex.exp (∑' n, shift E s n / (n.2 : ℕ)) := by
  simp only [euler, size_cpow, shift, neg_mul, Complex.exp_neg]; congr 2; ext; ring

variable (k) in
theorem finite_excluded : {v : Place k | below v ∈ ex}.Finite :=
  ex.finite_toSet.preimage' fun p _ => Weights.Field.finite_below k p

theorem summable_of_places {f : Place k → ℝ} (hf : Summable f) (f0 : ∀ v, 0 ≤ f v) {r : ℝ} (hr : 0 < r) :
    Summable fun n : Power k => f n.1 * exp (-r * deg n) := by
  have := (summable_exp_nat_mul_iff.2 (neg_neg_of_pos (mul_pos hr (log_pos one_lt_two)))).comp_injective PNat.coe_injective
  refine (hf.mul_of_nonneg this f0 fun _ => (exp_pos _).le).of_nonneg_of_le (fun n => mul_nonneg (f0 _) (exp_pos _).le)
    fun n => mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (f0 _)
  have : log 2 ≤ log (ResidueFieldSize n.1) := log_le_log two_pos (mod_cast two_le_placeNorm₃ n.1)
  rw [deg_eq]; linear_combination r * (n.2 : ℕ) * this

variable (k) in
theorem excluded_le {r : ℝ} (hr : 0 < r) (T : ℝ) : ∃ H, ∀ E : Power k → ℂ, (∀ n, ‖E n‖ ≤ T) → ∀ s : ℂ, r < s.re →
    DifferentiableAt ℂ (fun s => ∑' n, shift (cut ex E - E) s n / (n.2 : ℕ)) s ∧
      ‖∑' n, shift (cut ex E - E) s n / (n.2 : ℕ)‖ ≤ H := by
  have sum := (summable_of_places (f := fun v : Place k => if below v ∈ ex then 1 else 0)
    (summable_of_ne_finset_zero (s := (finite_excluded k ex).toFinset) (by simp)) (fun _ => by positivity) hr).mul_left T
  refine sum.imp fun H hH E hE s hs => ?_
  have bd (n : Power k) (s : ℂ) (hs : r < s.re) :
      ‖shift (cut ex E - E) s n / (n.2 : ℕ)‖ ≤ T * ((if below n.1 ∈ ex then 1 else 0) * exp (-r * deg n)) := by
    have := deg_pos n
    grw [norm_div_le, norm_shift, ← hs.le]
    split_ifs with h <;> simp [cut, h]
    grw [hE]
  have o : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm sum (fun n => by unfold shift; fun_prop) o bd).differentiableAt
    (o.mem_nhds hs), tsum_of_norm_bounded hH (bd · s hs)⟩

instance : Countable (Place k) := countable_univ_iff.1 <|
  (countable_iUnion fun p => (Weights.Field.finite_below k p).countable).mono fun v _ => by simp

variable [IsImaginaryQuadratic k]

theorem summable_shift (h : ∀ n, ‖E n‖ ≤ T) {s : ℂ} (hs : 1 < s.re) : Summable fun n => shift E s n / (n.2 : ℕ) :=
  ((summable_deg k hs).mul_left T).of_norm_bounded fun n => by grw [norm_div_le, norm_shift, h]

variable {F : Forms k} {N : ℕ} (P : F.ImaginaryQuadraticCuspFormHypotheses) (hM : ∀ n, ‖M n‖ ≤ T) (hδ : δ ∈ Ioo 0 (1 / 2)) (hol : F.HolIn M δ A N)
include P hM hδ hol

theorem eval_piece_le : ∃ C ≥ (0 : ℝ), ∃ l : ℕ, ∀ σ ∈ F.twists N ex, ∀ y, ‖eval (F.seq σ) (piece (coef (cut ex M)) y)‖ ≤
    C * (Ideal.absNorm (F.cond σ) : ℝ) ^ A * F.archConductor σ ^ l * exp (-δ * y) := by
  obtain ⟨c, hc⟩ := hol ex
  obtain ⟨l, hl⟩ := exists_nat_ge c
  obtain ⟨r, r0, hr⟩ := exists_between (sub_pos.2 hδ.2)
  obtain ⟨H, hH⟩ := excluded_le k ex r0 (T * N)
  obtain ⟨C, C0, hC⟩ := smooth_sum_le bump_smooth bump_compact l ⟨hδ.1.le, by linarith [hδ.2]⟩ (monomialDegree (k := k))
  refine ⟨C * l * 2 ^ l * exp H, by positivity, l, fun σ ⟨reg, rk, bad⟩ y => ?_⟩
  obtain ⟨σ', reg', rk', cond, arch, -, seq⟩ := P.exists_dual reg
  obtain ⟨L, hL⟩ := hc σ' ⟨reg', rk'.trans rk, cond ▸ bad⟩
  rw [cond, arch] at hL
  have one := F.one_le_archConductor σ
  have hE (n) : ‖(M * F.seq σ') n‖ ≤ T * N := norm_mul_le_of_le (hM n) (rk ▸ rk' ▸ P.norm_seq_le_of_regular reg' n)
  rw [eval_piece]
  refine (hC _ (fun s => L (1 / 2 + s) *
      Complex.exp (∑' n, shift (cut ex (M * F.seq σ') - M * F.seq σ') (1 / 2 + s) n / (n.2 : ℕ)))
    (l * (Ideal.absNorm (F.cond σ) : ℝ) ^ A * (2 * F.archConductor σ) ^ l * exp H) y (by positivity)
    (fun s hs => ?_) fun s hs => ?_).trans_eq (by ring)
  · have re : 1 < (1 / 2 + s).re := by simp [hs]
    have sum := summable_shift (norm_cut_le ex hE) re
    have : HasSum (shift (coef (cut ex M) * F.seq σ) s) _ :=
      ((conjPower_involutive.toPerm _).hasSum_iff.2 sum.hasSum).congr_fun fun n => by
        simp only [← shift_shift]
        simp [shift, coef, cut, seq, reg.seq_conjPower]; split_ifs <;> ring
    simp only [← term_shift]
    convert hasSum_term this.summable using 1
    rw [this.tsum_eq, hL.eq _ re, euler_eq, ← Complex.exp_add]
    congr 1
    rw [← eq_sub_iff_add_eq', ← sum.tsum_sub (summable_shift hE re)]
    simp only [shift, Pi.sub_apply, sub_mul, sub_div]
  · have re : 1 / 2 - δ ≤ (1 / 2 + s).re := by norm_num; linarith [hs.1]
    obtain ⟨d, b⟩ := hH _ hE _ (hr.trans_le re)
    refine ⟨((hL.analytic _ re).differentiableAt.mul d.cexp).comp s (differentiableAt_id.const_add _), ?_⟩
    have h : F.archConductor σ + ‖1 / 2 + s‖ ≤ 2 * F.archConductor σ * (1 + ‖s‖) := by
      grw [norm_add_le]; norm_num; nlinarith [norm_nonneg s]
    have : 1 ≤ F.archConductor σ + ‖1 / 2 + s‖ := le_add_of_le_of_nonneg one (norm_nonneg _)
    grw [norm_mul, Complex.norm_exp_le_exp_norm, b, hL.bound _ re]
    calc _ ≤ l * (Ideal.absNorm (F.cond σ) : ℝ) ^ A * (F.archConductor σ + ‖1 / 2 + s‖) ^ (l : ℝ) * exp H := by gcongr
      _ ≤ _ := by grw [rpow_natCast, h, mul_pow]; apply le_of_eq; ring

theorem nearly_vanishes (hA : 0 ≤ A) (K : ℕ) : ∃ c ≥ (1 : ℝ), ∀ᶠ D in atTop, ∀ θ w, IsFamily F K N ex θ c D w →
    ∀ y R b, IsNarrowOfSize F K N ex θ D y R b → ‖eval (shift M (1 / 2)) b‖ ≤ R * exp ((2 * A + 2) * D - δ * y) := by
  obtain ⟨C, C0, l, hC⟩ := eval_piece_le ex P hM hδ hol
  have T0 : 0 ≤ T := (norm_nonneg _).trans (hM (Classical.arbitrary _))
  have δ0 := hδ.1
  obtain ⟨c, c1, cl, cK, cT⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop (l : ℝ)).and <|
    (eventually_ge_atTop (4 * K ^ 2 : ℝ)).and <| eventually_ge_atTop ((2 * T + δ) * K / 3 + T)).exists
  refine ⟨c, c1, ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_exp_atTop.eventually_ge_atTop (2 * C + 1)]
  rintro D D1 DC θ w hw y R _ ⟨R0, b, hb, rfl⟩
  rw [eval_mul, eval_C, norm_mul, Complex.norm_of_nonneg R0]
  gcongr
  have err := hw.narrow y b _ hb.narrow hb.hecke <| isHecke_piece (a := coef (cut ex M)) (c := 2 * T) y (by positivity)
    (fun n h => by simp [coef, shift, cut, h]) fun n => by
      grw [norm_shift, coef, norm_div_le, norm_shift, norm_cut_le ex hM, deg_conjPower, mul_assoc, ← exp_add]
      refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp T] : T ≤ exp T) (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_one_iff]; norm_num
      nlinarith [log_two_le_deg n, log_two_gt_d9]
  have g : gauss (normal b * piece (coef (cut ex M)) y) = eval (shift M (1 / 2)) b := by
    rw [gauss_normal_mul_piece _ _ hb.narrow.near]
    exact eval₂Hom_congr' rfl (fun n hn _ => by simp [coef, shift, cut, hb.hecke.avoids n hn]; field_simp) rfl
  have lin (z : ℂ) (B : Poly k) : mean F w (z • B) = z * mean F w B := by simp [mean, Finset.mul_sum, mul_left_comm]
  rw [mul_smul_comm, lin, map_smul, smul_eq_mul, g, ← mul_sub, norm_mul, norm_inv, Complex.norm_of_nonneg (exp_pos _).le,
    inv_mul_le_iff₀ (exp_pos _), ← exp_add] at err
  replace err := err.trans <| exp_le_exp.2 (show _ ≤ (2 * A + 1) * D - δ * y by
    nlinarith [mul_le_mul_of_nonneg_left hb.narrow.le (by positivity : 0 ≤ 2 * T + δ), mul_le_mul_of_nonneg_right cT (by positivity : 0 ≤ D)])
  have each (σ) (hσ : σ ∈ w.support) : ‖eval (F.seq σ) (piece (coef (cut ex M)) y)‖ ≤ C * exp ((2 * A + 1) * D - δ * y) := by
    have := F.one_le_archConductor σ
    grw [hC σ ⟨hw.regular σ hσ, hw.rank σ hσ, hw.ramified σ hσ⟩, hw.cond σ hσ, hw.arch σ hσ, ← exp_nat_mul, cl]
    simp only [← exp_mul, mul_assoc C, ← exp_add]
    apply le_of_eq; congr 2; field_simp; ring
  have main : ‖mean F w (normal b * piece (coef (cut ex M)) y)‖ ≤ 2 * (C * exp ((2 * A + 1) * D - δ * y)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.mean_le_of_sq zero_le_two
      ((hb.mean_sq_le hw cK (by positivity)).trans (by norm_num))) (by positivity))
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun σ hσ => ?_
    have := hw.nonneg σ
    grw [eval_mul, norm_mul, norm_mul, Complex.norm_of_nonneg this, each σ hσ, mul_assoc]
  grw [show (2 * A + 2) * D - δ * y = D + ((2 * A + 1) * D - δ * y) by ring, exp_add, ← DC]
  linarith [norm_le_insert (mean F w (normal b * piece (coef (cut ex M)) y)) (eval (shift M (1 / 2)) b)]

end AutomorphicGLn.Converse.Average
