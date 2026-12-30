import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.WeakRegularity
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.PositiveMixture

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology MeasureTheory Finset

theorem exists_mean_sq_le {Z : Flow} {S : Zeros.Spectrum Z} {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [FiniteDimensional ℝ U]
    {P : Mixture U} {q : Form U} (pos : P.Positive (forms U)) (d : q.PosDef) : ∃ C ≥ 0, ∀ {J : Type} [Fintype J] (w : J → ℝ) (h : J → Form U) {ε : ℝ},
      (∀ j, 0 ≤ w j) → 0 ≤ ε → ∑ j, w j * P.eval (h j) ^ 2 ≤ ε → (∀ y, ∑ j, w j * max (h j y) 0 ^ 2 ≤ ε * q y ^ 2) →
        ∀ x, ∑ j, w j * h j x ^ 2 ≤ C * ε * q x ^ 2 := by
  obtain ⟨a, ha, split⟩ := pos.uniform d
  refine ⟨1 + (2 + 2 * P.eval q ^ 2) / a ^ 2, by positivity, fun {J} _ w h ε hw hε mean part x => ?_⟩
  rcases eq_or_ne x 0 with rfl | n
  · simp
  wlog unit : q x = 1 generalizing x
  · have p := d x n
    have k := this ((√(q x))⁻¹ • x) (by simp [n, Real.sqrt_ne_zero'.2 p]) (by simp [p.le, p.ne'])
    simp only [Form.apply_smul, mul_pow, mul_left_comm (w _), ← mul_sum, mul_left_comm (_ * ε)] at k
    exact le_of_mul_le_mul_left k (by positivity)
  obtain ⟨R, e, l⟩ := split x unit.le
  have r := R.eval_nonneg d.nonneg
  let up j := R.eval fun y => max (h j y) 0 ^ 2 / q y
  have cs j : (R.eval fun y => max (h j y) 0) ^ 2 ≤ R.eval q * up j := by
    simp only [up, Mixture.eval_eq]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => by positivity [d.nonneg y]) (fun y _ => by positivity [d.nonneg y]) fun y _ => ?_
    rcases eq_or_ne y 0 with rfl | n
    · simp
    · have := d y n; apply le_of_eq; field_simp
  have total : ∑ j, w j * up j ≤ ε * R.eval q := by
    simp only [up, ← Mixture.eval_const_mul, ← Mixture.eval_fun_sum, ← mul_div_assoc, ← sum_div]
    exact R.eval_mono fun y => div_le_of_le_mul₀ (d.nonneg y) (mul_nonneg hε (d.nonneg y)) (by linarith [part y])
  have one j : a ^ 2 * h j x ^ 2 ≤ a ^ 2 * max (h j x) 0 ^ 2 + 2 * P.eval (h j) ^ 2 + 2 * R.eval q * up j := by
    have e := Mixture.agree_iff.1 e (h j)
    simp only [Mixture.eval_add, Mixture.eval_smul, Mixture.eval_dirac] at e
    have m := R.eval_mono fun y => le_max_left (h j y) 0
    rcases le_total (h j x) 0 with s | s
    · have k := pow_le_pow_left₀ (mul_nonneg a.coe_nonneg (neg_nonneg.2 s)) (by linarith : a * -h j x ≤ (R.eval fun y => max (h j y) 0) - P.eval (h j)) 2
      rw [max_eq_right s]; linarith [cs j, sq_nonneg ((R.eval fun y => max (h j y) 0) + P.eval (h j))]
    · rw [max_eq_left s]; linarith [cs j, sq_nonneg (R.eval fun y => max (h j y) 0), sq_nonneg (P.eval (h j))]
  have k := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (one j) (hw j)
  simp only [mul_add, sum_add_distrib, mul_left_comm (w _), ← mul_sum] at k
  have p := P.eval_nonneg d.nonneg
  grw [part, mean, total, l, l] at k
  exact le_of_mul_le_mul_left (k.trans_eq (by rw [unit]; field_simp; ring)) (by positivity)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ]

namespace Piece
variable (P : Piece c U) (x : U) (X Y : L.Sub ι)

abbrev law : Measure ℝ := P.vars.slopes (P.probe x) X Y

def sq (a : ℝ) : ℝ := ∫ σ, (σ - a) ^ 2 ∂P.law x X Y

theorem sq_nonneg (a) : 0 ≤ P.sq x X Y a := integral_nonneg fun _ => _root_.sq_nonneg _
theorem finite_law : IsFiniteMeasure (P.law x X Y) := Measure.isFiniteMeasure_map ..

theorem integral_law (f : ℝ → ℝ) : ∫ σ, f (σ - P.form x) ∂P.law x X Y = ∫ σ, f (σ + P.shift x) ∂slopes (P.ev x X) (P.ev x Y) := by
  rw [law, Vars.slopes, (measurableEmbedding_addRight _).integral_map]; simp only [shift, add_sub]

variable {P x X Y} {t : ℝ}

namespace Fin
variable (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y)
include h h' l

theorem law_univ (x) : (P.law x X Y).real .univ = rk Y - rk X := by
  simpa [slopes_univ (h.isSubbundlePair_ev_of_le h' l x), h.rk_ev, h'.rk_ev] using P.integral_law x X Y 1

theorem h0_eq_integral (x t) : P.h0 x X Y t = ∫ σ, max (σ - P.form x + t) 0 ∂P.law x X Y := by
  rw [h0_eq, GaussianFoundations.h0_eq_integral (h.isSubbundlePair_ev_of_le h' l x), P.integral_law x X Y fun σ => max (σ + t) 0]; simp only [add_assoc]

theorem h1_eq_integral (x t) : P.h1 x X Y t = ∫ σ, max (-(σ - P.form x) - t) 0 ∂P.law x X Y := by
  rw [h1_eq, GaussianFoundations.h1_eq_integral (h.isSubbundlePair_ev_of_le h' l x), P.integral_law x X Y fun σ => max (-σ - t) 0]; congr! 3; ring

variable (m : MemLp (fun σ => σ) 2 (P.law x X Y))
include m

theorem sq_le (a b : ℝ) : P.sq x X Y a ≤ 2 * P.sq x X Y b + (rk Y - rk X) * (2 * (a - b) ^ 2) := by
  have := P.finite_law x X Y
  have i (a : ℝ) : Integrable (fun σ => (σ - a) ^ 2) (P.law x X Y) := (m.sub (memLp_const a)).integrable_sq
  rw [← h.law_univ h' l x, ← smul_eq_mul (Measure.real ..), ← integral_const, sq, sq, ← integral_const_mul, ← integral_add ((i b).const_mul 2) (integrable_const _)]
  exact integral_mono (i a) (((i b).const_mul 2).add (integrable_const _)) fun σ => by linarith [_root_.sq_nonneg (σ - 2 * b + a)]

theorem h0_add_h1_le {a b : ℝ} (k : ∀ σ, max (σ + -t) 0 + max (-σ - t) 0 ≤ a * σ ^ 2 + b) :
    P.h0 x X Y (-t) + P.h1 x X Y t ≤ a * P.sq x X Y (P.form x) + (rk Y - rk X) * b := by
  have := P.finite_law x X Y
  have i : Integrable (fun σ => a * (σ - P.form x) ^ 2) (P.law x X Y) := (m.sub (memLp_const _)).integrable_sq.const_mul a
  have j : Integrable (fun σ => σ - P.form x) (P.law x X Y) := (m.integrable one_le_two).sub (integrable_const _)
  have u : Integrable (fun σ => max (σ - P.form x + -t) 0) (P.law x X Y) := (j.add (integrable_const _)).pos_part
  have v : Integrable (fun σ => max (-(σ - P.form x) - t) 0) (P.law x X Y) := (j.neg.sub (integrable_const _)).pos_part
  rw [← h.law_univ h' l x, ← smul_eq_mul (Measure.real ..), ← integral_const, sq, ← integral_const_mul, ← integral_add i (integrable_const _),
    h.h0_eq_integral h' l, h.h1_eq_integral h' l, ← integral_add u v]
  exact integral_mono (u.add v) (i.add (integrable_const _)) fun _ => k _

theorem mul_tails_le (p : 0 ≤ t) : t * (P.h0 x X Y (-t) + P.h1 x X Y t) ≤ P.sq x X Y (P.form x) / 4 := by
  rcases p.eq_or_lt with rfl | p
  · linarith [P.sq_nonneg x X Y (P.form x)]
  grw [h.h0_add_h1_le h' l m (a := (4 * t)⁻¹) (b := 0) fun σ => ?_]
  · apply le_of_eq; field_simp; ring
  rw [add_zero, le_inv_mul_iff₀ (by positivity)]
  rcases max_cases (σ + -t) 0 with a | a <;> rcases max_cases (-σ - t) 0 with b | b <;> rw [a.1, b.1] <;>
    linarith [_root_.sq_nonneg (σ - 2 * t), _root_.sq_nonneg (σ + 2 * t), _root_.sq_nonneg σ, _root_.sq_nonneg t]

end Fin

theorem defect_le (m : MemLp (fun σ => σ) 2 (P.law x P.lo P.hi)) (p : 0 < t) : P.defect x ≤ (4 * t)⁻¹ * P.sq x P.lo P.hi (P.form x) + P.size * t := by
  simpa [size] using P.fin_lo.h0_add_h1_le P.fin_hi P.lo_le_hi m (t := 0) (a := (4 * t)⁻¹) (b := t) fun σ => by
    rw [← sub_le_iff_le_add, le_inv_mul_iff₀ (by positivity)]
    rcases max_cases (σ + -0) 0 with a | a <;> rcases max_cases (-σ - 0) 0 with b | b <;> rw [a.1, b.1] <;>
      linarith [_root_.sq_nonneg (σ - 2 * t), _root_.sq_nonneg (σ + 2 * t), _root_.sq_nonneg σ, _root_.sq_nonneg t]

theorem Fin.mul_slopeTail_le_meanSquare_for_price (h : P.Fin X) (m : MemLp (fun σ => σ) 2 (P.law x P.bot X)) (m' : MemLp (fun σ => σ) 2 (P.law x X P.top)) (p : 0 ≤ t) :
    t * P.price x X t ≤ (P.sq x P.bot X (P.form x) + P.sq x X P.top (P.form x)) / 4 := by
  rw [price]
  linear_combination P.fin_bot.mul_tails_le h h.bot_le m p + h.mul_tails_le P.fin_top h.le_top m' p +
    t * (P.fin_bot.h0_nonneg h h.bot_le x (-t) + h.h1_nonneg P.fin_top h.le_top x t)

end Piece

variable [FiniteDimensional ℝ U]

namespace Stage.Cover
variable {W : Stage c U} (E : W.Cover)

theorem sum_index_le (f : ∀ m, (E.member m).T → ℝ) (p : ∀ m t, 0 ≤ f m t) : W.sum (fun j => f _ (E.index j).2) ≤ ∑ m, E.weight m * ∑ t, f m t := by
  simp only [mul_sum, ← Fintype.sum_sigma']
  grw [← sum_le_univ_sum_of_nonneg (s := univ.map E.index) fun i => mul_nonneg (E.nonneg i.1) (p i.1 i.2), sum_map]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (E.weight_le j) (p ..)

variable {E}

theorem IsWeaklyRegularCover.sum_sq_le {S q} (h : E.IsWeaklyRegularCover S q) (x) : (∀ j, MemLp (fun σ => σ) 2 ((W j).law x (W j).lo (W j).hi)) ∧
    W.sum (fun j => (W j).sq x (W j).lo (W j).hi ((W j).form x)) ≤ 4 * q x ^ 2 := by
  have m j : MemLp (fun σ => σ) 2 ((W j).law x (W j).lo (W j).hi) := E.piece_eq j ▸ Member.memLp ..
  have e j : (W j).sq x (W j).lo (W j).hi (E.chern j x) = (E.member _).var x (E.index j).2 := by rw [E.piece_eq j]; rfl
  have k : W.sum (fun j => (W j).sq x (W j).lo (W j).hi ((W j).form x)) ≤ 2 * W.sum (fun j => (E.member _).var x (E.index j).2) +
      2 * W.sum fun j => (W j).size * ((W j).form x - E.chern j x) ^ 2 := by
    gather_sums
    exact W.sum_le fun j => by rw [Piece.size]; linarith [(W j).fin_lo.sq_le (W j).fin_hi (W j).lo_le_hi (m j) ((W j).form x) (E.chern j x), e j]
  exact ⟨m, by linarith [h.centre x, (E.sum_index_le (fun m => (E.member m).var x) fun _ _ => integral_nonneg fun _ => sq_nonneg _).trans (h.var x)]⟩

end Stage.Cover

theorem Stages.IsWeaklyFlat.neutral {W : Stages c U I} {𝒰} (h : W.IsWeaklyFlat 𝒰) : W.Neutral 𝒰 := by
  refine ⟨h.size, fun q d => ?_⟩
  filter_upwards [h.cover ((3⁻¹ : ℝ) • q) fun x n => mul_pos (by simp) (d x n), h.size.eventually_le_const one_lt_two] with n ⟨E, e⟩ s x
  refine le_of_forall_gt_imp_ge_of_dense fun t l => ?_
  have := d.nonneg x
  have p : 0 < t := by linarith
  obtain ⟨m, k⟩ := e.sum_sq_le x
  refine ((W n).sum_le fun j => Piece.defect_le (m j) (t := t / 3) (by positivity)).trans ?_
  grw [Stage.sum_add, Stage.sum_const_mul, Stage.sum_mul_const, k, ← Stage.size, s, Form.smul_apply, l.le]
  apply le_of_eq; field_simp; ring

end GaussianFoundations.Points.Construction.Flat
