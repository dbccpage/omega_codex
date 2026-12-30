import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainInstability
import Gln.GaussianModel.RationalPoints.Construction.Restriction.BoundedApproximation
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub MeasureTheory Finset SlopeInstability
open GaussianFoundations.Flag (Between)
open scoped ENNReal NNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] [FiniteDimensional ℝ U] {V : Vars c} {p : ShiftEquivariantMap U (Axis c → c.spectrum.N)}
  {Y Y' : L.Sub ι} {P : Mixture U}

variable (V p P) in
def shiftedSlopeSecondMoment (A B : L.Sub ι) (k : ℝ) : ℝ≥0∞ := pieceMeanSquareSlope (fun X => ∀ x, V.Fin (p x) X) (tilt (fun X => P.eval fun x => V.deg (p x) X) k) A B

theorem degreeData_mix {s : ∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y'} {A} (a : (degreeData s).Fin A) (P : Mixture U) :
    (degreeData s).along ((firstSideDirections U).mix P) A = P.eval (fun x => V.deg (p x) A.1) - P.eval fun x => V.deg (p x) Y :=
  (congrArg P.eval (funext (degreeData_along a))).trans (P.eval_fun_sub ..)

theorem shiftedSlopeSecondMoment_eq {s : ∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y'} {A B} (a : (degreeData s).Fin A) (b : (degreeData s).Fin B) (P k) :
    shiftedSlopeSecondMoment V p P A.1 B.1 k = pieceMeanSquareSlope (degreeData s).Fin (tilt ((degreeData s).along ((firstSideDirections U).mix P)) k) A B := by
  rw [shiftedSlopeSecondMoment, pieceMeanSquareSlope_eq, pieceMeanSquareSlope_eq]; congr! 3 with u
  refine le_antisymm (gain_le fun X f l l' => ?_) (gain_le fun X f l l' => le_gain (x := X.1) f l l' ?_)
  · obtain ⟨X, rfl⟩ : ∃ X' : Between Y Y', X'.1 = X := ⟨⟨X, A.ge.trans l, l'.trans B.le⟩, rfl⟩
    refine le_gain (x := X) f l l' ?_
    split_ifs <;> simp only [tilt, degreeData_mix (s := s) f, degreeData_mix a, degreeData_mix b, Between.rk_def] <;> linarith
  · split_ifs <;> simp only [tilt, degreeData_mix f, degreeData_mix a, degreeData_mix b, Between.rk_def] <;> linarith

theorem chainInstability_eq_add_sq (s : ∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y') {g : Form U} (e : ∀ x, V.deg (p x) Y' - V.deg (p x) Y = (rk Y' - rk Y) * g x) (P : Mixture U) (k) :
    shiftedSlopeSecondMoment V p P Y Y' k = shiftedSlopeSecondMoment V p P Y Y' (P.eval g) + .ofReal ((rk Y' - rk Y) * (P.eval g - k) ^ 2) := by
  have d := congrArg P.eval (funext e)
  rw [Mixture.eval_fun_sub, Mixture.eval_const_mul] at d
  have h k : shiftedSlopeSecondMoment V p P Y Y' k = _ := pieceMeanSquareSlope_eq_add (fun x => (s x).left) (fun x => (s x).right) (s 0).le (g := P.eval g - k) (by simp only [tilt]; linarith)
  simp [h]

variable (c) in
theorem exists_instability_le_variance (P : Mixture U) : ∃ R : Mixture U, ∀ {ι : Type} [Finite ι] {V : Vars c} {p : ShiftEquivariantMap U _} {Y Y' : L.Sub ι}, (∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y') →
    (∀ x, MemLp (fun σ => σ) 2 (V.slopes (p x) Y Y')) → ∀ g : U → ℝ,
      shiftedSlopeSecondMoment V p P Y Y' (P.eval g) ≤ .ofReal (R.eval fun x => ∫ σ, (σ - g x) ^ 2 ∂V.slopes (p x) Y Y') := by
  induction P using Mixture.induction with
  | zero => exact ⟨0, by unfold shiftedSlopeSecondMoment tilt; simp⟩
  | add P Q h k =>
    obtain ⟨R, h⟩ := h; obtain ⟨S, k⟩ := k
    refine ⟨(2 : ℝ≥0) • R + (2 : ℝ≥0) • S, fun {ι _ V p Y Y'} s m g => ?_⟩
    have a : shiftedSlopeSecondMoment V p (P + Q) Y Y' ((P + Q).eval g) ≤ .ofReal 2⁻¹⁻¹ * shiftedSlopeSecondMoment V p P Y Y' (P.eval g) + .ofReal 2⁻¹⁻¹ * shiftedSlopeSecondMoment V p Q Y Y' (Q.eval g) :=
      le_of_eq_of_le (by unfold shiftedSlopeSecondMoment tilt; simp only [Mixture.eval_add]; congr! 2; ring) (pieceMeanSquareSlope_add_le (by simp) (by simp) (by norm_num))
    have n (R : Mixture U) : 0 ≤ 2 * R.eval fun x => ∫ σ, (σ - g x) ^ 2 ∂V.slopes (p x) Y Y' :=
      mul_nonneg zero_le_two (R.eval_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    grw [a, h s m, k s m]; simp [ENNReal.ofReal_add (n R) (n S)]
  | single x t =>
    refine ⟨t ^ 2 • .dirac x, fun {ι _ V p Y Y'} s m g => ?_⟩
    have l := ((degreeData s).isDegree x).isLat
    have b : (⊥ : Between Y Y').1 = Y := inf_eq_left.2 (s 0).le
    have h := pieceMeanSquareSlope_le_integral l.bot l.top bot_le (x := x) (by rw [b]; exact m x) (g x)
    have e : shiftedSlopeSecondMoment V p (t • .dirac x) Y Y' (t * g x) = .ofReal (t ^ 2) * shiftedSlopeSecondMoment V p (.dirac x) Y Y' (g x) :=
      Eq.trans (by unfold shiftedSlopeSecondMoment tilt; simp only [Mixture.eval_smul]; congr! 2; ring) (pieceMeanSquareSlope_mul t.coe_nonneg)
    rw [show (firstSideDirections U).ev x = (firstSideDirections U).mix (.dirac x) by simp, ← shiftedSlopeSecondMoment_eq l.bot l.top, b] at h
    simp only [Mixture.eval_smul, Mixture.eval_dirac, e]
    rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul' le_rfl h

theorem controls {T : Type} [Fintype T] {lo hi : T → L.Sub ι} {g : T → Form U} {e : T → ℝ} {χ} {q : Form U} (s : ∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y') (sw : c.C.HasSwaps)
    (r : V.Roch Y Y' χ) (low : ∀ x v, -(q x * q v) ≤ χ (p x) (p v)) (pos : P.Positive (forms U)) (fills : Fills lo hi Y Y')
    (subq : ∀ t x, V.IsFiniteDegreeSubquotient (p x) (lo t) (hi t)) (deg : ∀ t x, V.deg (p x) (hi t) - V.deg (p x) (lo t) = (rk (hi t) - rk (lo t)) * g t x)
    (nonneg : ∀ t, 0 ≤ e t) (small : ∀ t, shiftedSlopeSecondMoment V p P (lo t) (hi t) (P.eval (g t)) ≤ .ofReal (e t)) :
    (∀ t x, MemLp (fun σ => σ) 2 (V.slopes (p x) (lo t) (hi t))) ∧ ∃ I : Mixture U → ℝ, I P ≤ ∑ t, e t ∧
      Cut.Controls (fun x => ∑ t, ∫ σ, (σ - g t x) ^ 2 ∂V.slopes (p x) (lo t) (hi t)) I
        fun x v => ∑ t, (rk (hi t) - rk (lo t)) * (g t).ch x v - χ (p x) (p v) := by
  obtain ⟨k, i, l, u⟩ : ∃ (k : Chain (degreeData s).Fin) (i : Fin k.n ≃ T), (∀ j, lo (i j) = (k j).1) ∧ ∀ j, hi (i j) = (k (j + 1)).1 := by
    obtain ⟨n, e, f, mono, bot, top, h⟩ := fills.exists_monotone fun t => (subq t 0).le
    refine ⟨⟨n, fun i => ⟨f i, inf_le_of_left_le (bot ▸ mono i.zero_le), top _ (le_max_right i n) ▸ mono (le_max_left i n)⟩, mono,
      Between.ext (bot.trans (inf_eq_left.2 (s 0).le).symm), Between.ext (top n le_rfl), fun i x => ?_⟩, e, (h · |>.1), (h · |>.2)⟩
    change V.Fin _ (f i)
    rcases lt_or_ge i n with l | l
    exacts [(h ⟨i, l⟩).1 ▸ (subq _ x).left, (top i l).symm ▸ (s x).right]
  have rank (j : Fin k.n) : k.rank j = rk (hi (i j)) - rk (lo (i j)) := by simp [Chain.rank, Between.rk_def, l, u]
  have chern (j : Fin k.n) : lo (i j) = hi (i j) ∨ (degreeData s).chern k j = g (i j) := or_iff_not_imp_left.2 fun n =>
    Form.ext fun x => mul_left_cancel₀ (sub_pos.2 (rk_strictMono ((subq _ 0).le.lt_of_ne n))).ne' <| by
      have := (degreeData s).mul_chern k ((firstSideDirections U).ev x) j
      rw [rank, degreeData_along (k.mem _), degreeData_along (k.mem _), ← l, ← u, sub_sub_sub_cancel_right, deg] at this
      exact this
  have bound : (degreeData s).centred k ((firstSideDirections U).mix P) ((degreeData s).chern k) ≤ .ofReal (∑ t, e t) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => nonneg t, DegreeData.centred, sum_range, ← i.sum_comp]
    refine sum_le_sum fun j _ => ?_
    rw [← shiftedSlopeSecondMoment_eq (k.mem _) (k.mem _), ← l, ← u]
    rcases chern j with h | h <;> rw [h]
    exacts [by simp [shiftedSlopeSecondMoment], small _]
  obtain ⟨fin, le⟩ : k.heat ((degreeData s).along ((firstSideDirections U).mix P)) ≠ ∞ ∧ (degreeData s).instability k ((firstSideDirections U).mix P) ≤ ∑ t, e t := by
    have f : k.heat ((degreeData s).along ((firstSideDirections U).mix P)) ≠ ∞ := by
      rw [← DegreeData.centred_zero, DegreeData.centred_eq_add]; exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (by simp) bound, by simp⟩
    exact ⟨f, (DegreeData.instability_eq f).2.trans_le (ENNReal.toReal_le_of_le_ofReal (sum_nonneg fun t _ => nonneg t) bound)⟩
  have cools := r.cools s
  have fin := cools.finiteHeat (probeDirections_forms (U := U) ▸ pos) fin
  obtain ⟨A, dir, law⟩ := r.exists_probed s low
  have low x v : -(q x * q v) ≤ χ (p (A.dir x)) (p (A.dir v)) := dir ▸ low x v
  have form f : A.form f = f := Form.ext fun x => by rw [← A.ev_eq, dir]; rfl
  refine ⟨i.surjective.forall.2 fun j x => by rw [l, u, ← law]; exact A.memLp cools fin low x j.2, A.instability k, ?_, ?_⟩
  · rwa [Cut.Probed.instability, dir, show Mixture.map id P = P from Finsupp.mapDomain_id]
  convert A.controls cools fin low with x x v
  · rw [Cut.Probed.var, sum_range, ← i.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    rw [law, form, ← l, ← u]
    rcases chern j with h | h <;> rw [h]
    have z := slopes_univ ((V.lifts _).isFiniteDegreeSubquotient_eval (subq (i j) x))
    rw [h, sub_self, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at z
    simp [Vars.slopes, z]
  · simp only [Cut.Probed.disc, DegreeData.disc, DegreeData.mean, A.chernForm_dir_eq, form, sum_range, ← i.sum_comp, rank]
    refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) (by rw [dir]; rfl)
    rcases chern j with h | h <;> simp [h]

end GaussianFoundations.Points.Construction.Flat
