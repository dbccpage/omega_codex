import Gln.GaussianModel.SteinbergForms.Descent.Angles.BogomolovInequality
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Triangles Filter Topology Real Set Metric ComplexConjugate

variable {C : Type*} [Triangles C] {f : ℂ → Angles C} {a b : C → ℂ} {z y : ℂ} {η u v s t : ℝ}

abbrev Pencil (f : ℂ → Angles C) (a b : C → ℂ) : Prop := Family {z | 0 < z.im} f a b

def ratio (z y : ℂ) : ℂ := (y - z) / (y - conj z)

theorem sub_conj_ne (p : 0 < z.im) (q : 0 < y.im) : y - conj z ≠ 0 := fun e => by have := congrArg Complex.im e; simp at this; linarith

theorem norm_ratio_lt (p : 0 < z.im) (q : 0 < y.im) : ‖ratio z y‖ < 1 := by
  rw [ratio, norm_div, div_lt_one (norm_pos_iff.2 (sub_conj_ne p q))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  simp [Complex.sq_norm, Complex.normSq_apply]; nlinarith

theorem one_sub_ratio (p : 0 < z.im) (q : 0 < y.im) : 1 - ratio z y = (z - conj z) / (y - conj z) := by
  have := sub_conj_ne p q
  unfold ratio; field

theorem ratio_inv (p : 0 < z.im) (q : 0 < y.im) : (z - ratio z y * conj z) / (1 - ratio z y) = y := by
  have := sub_conj_ne p q
  have := sub_conj_ne p p
  rw [one_sub_ratio p q, ratio]; field

def Turns (z y : ℂ) (u v : ℝ) : Prop :=
  0 < z.im ∧ 0 < y.im ∧ ∃ η ∈ Ioo 0 (π / 2), ‖ratio z y‖ < sin η ∧ u + η + (1 - ratio z y).arg ≤ 0 ∧ η ≤ v + (1 - ratio z y).arg

theorem Turns.mono (T : Turns z y u v) (l : s ≤ u) (r : v ≤ t) : Turns z y s t :=
  let ⟨p, q, η, i, n, _, _⟩ := T
  ⟨p, q, η, i, n, by linarith, by linarith⟩

theorem exists_turns_small (p : 0 < η) : ∃ δ > 0, ∀ z y : ℂ, 1 ≤ z.im → 0 < y.im → ‖y - z‖ < δ → Turns z y (-η) η := by
  obtain ⟨x, q, l⟩ := exists_between (lt_min (half_pos p) pi_div_two_pos)
  obtain ⟨l, u⟩ := lt_min_iff.1 l
  have c : Tendsto (fun r : ℂ => |(1 - r).arg|) (𝓝 0) (𝓝 0) := by
    simpa using ((Complex.continuousAt_arg (x := 1 - 0) (by simp)).comp' (f := fun r : ℂ => 1 - r) (by fun_prop)).tendsto.abs
  obtain ⟨δ, d, H⟩ := Metric.eventually_nhds_iff.1
    ((c.eventually_le_const q).and (tendsto_norm_zero.eventually_lt_const (sin_pos_of_pos_of_lt_pi q (by linarith))))
  refine ⟨δ, d, fun z y o py n => ?_⟩
  obtain ⟨r, s⟩ := H (y := ratio z y) (by
    rw [dist_zero_right, ratio, norm_div]
    exact (div_le_self (norm_nonneg _) (le_trans (by simp; linarith) (Complex.im_le_norm _))).trans_lt n)
  rw [abs_le] at r
  exact ⟨by linarith, py, x, ⟨q, u⟩, s, by linarith [r.2], by linarith [r.1]⟩

theorem exists_turns (p : 0 < z.im) (q : 0 < y.im) {c : ℂ} (i : c.im ∈ Icc 0 π) (l : ‖c.exp * (y - z)‖ < (c.exp * (conj y - z)).re) :
    ∃ β ∈ Ico 0 π, Turns z y (c.im - β) c.im := by
  have n := norm_pos_iff.2 (sub_conj_ne p q)
  have e : ‖1 - ratio z y‖ * (exp c.re * sin (c.im + (1 - ratio z y).arg)) = (c.exp * (1 - ratio z y)).im := by
    rw [Complex.mul_im, Complex.exp_re, Complex.exp_im, ← Complex.norm_mul_sin_arg (1 - _), ← Complex.norm_mul_cos_arg (1 - _), sin_add]; ring
  have lo := (1 - ratio z y).neg_pi_lt_arg
  have hi := (1 - ratio z y).arg_le_pi
  obtain ⟨ψ, d⟩ : ∃ ψ, c.im + (1 - ratio z y).arg = ψ := ⟨_, rfl⟩
  have s : ‖ratio z y‖ < sin ψ := by
    have : (c.exp * (1 - ratio z y)).im = ‖1 - ratio z y‖ * ((c.exp * (conj y - z)).re / ‖y - conj z‖) := by
      rw [one_sub_ratio p q, norm_div, ← mul_div_assoc, Complex.div_im, ← Complex.sq_norm, Complex.sub_conj]
      simp [abs_of_pos p]; field
    rw [this, d] at e
    have e := mul_left_cancel₀ (by simp [one_sub_ratio p q, sub_conj_ne p q, sub_conj_ne p p]) e
    refine lt_of_mul_lt_mul_left ?_ (exp_pos c.re).le
    rw [e, ratio, norm_div, ← mul_div_assoc, ← Complex.norm_exp, ← norm_mul]; gcongr
  have sp := (norm_nonneg _).trans_lt s
  have : 0 < ψ := by contrapose! sp; exact sin_nonpos_of_nonpos_of_neg_pi_le sp (by linarith [i.1])
  have : 0 < π - ψ := by contrapose! sp; exact sin_pi_sub ψ ▸ sin_nonpos_of_nonpos_of_neg_pi_le sp (by linarith [i.2])
  obtain ⟨η, lt, pη, s⟩ := ((eventually_gt_nhds (show 0 < min ψ (π - ψ) by positivity)).and
    ((continuous_sin.tendsto _).eventually_const_lt (u := ‖ratio z y‖) (by obtain h | h := min_choice ψ (π - ψ) <;> simpa [h]))).exists_lt
  obtain ⟨_, _⟩ := lt_min_iff.1 lt
  exact ⟨ψ + η, ⟨by linarith, by linarith⟩, p, q, η, ⟨pη, by linarith⟩, s, by linarith, by linarith⟩

namespace Pencil
variable (H : Pencil f a b)
include H

theorem disc (p : 0 < z.im) :
    Family (ball 0 1) (fun r => rot (1 - r).log (f ((z - r * conj z) / (1 - r)))) (fun E => a E + z * b E) fun E => -(a E + conj z * b E) := by
  have slit {r : ℂ} (m : r ∈ ball 0 1) : 1 - r ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one (z := -r) (by simpa using m)
  have ne {r} m := Complex.slitPlane_ne_zero (@slit r m)
  have up {r : ℂ} (m : r ∈ ball 0 1) : (z - r * conj z) / (1 - r) ∈ {z : ℂ | 0 < z.im} := by
    have : ‖r‖ ^ 2 < 1 := by simpa using m
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    show 0 < Complex.im _
    rw [Complex.div_im, ← sub_div]
    exact div_pos (by simp; nlinarith) (Complex.normSq_pos.2 (ne m))
  refine ⟨isOpen_ball, fun m => cuts_rot (H.cuts (up m)) _, fun m E => ?_, fun {r} m => ?_, fun {r} m η q => ?_⟩ <;> have := ne m
  · rw [rot_Z, H.Z_eq (up m), Complex.exp_log this]; field
  · have u := up m
    generalize (z - r * conj z) / (1 - r) = y at *
    obtain ⟨M, _, l⟩ := H.bound u
    refine ⟨(1 + ‖conj z - y‖ * M) / exp (1 - r).log.re, by positivity, fun E => ?_⟩
    grw [show a E + conj z * b E = (f y).Z E + (conj z - y) * b E by rw [H.Z_eq u]; ring, norm_neg, norm_add_le, norm_mul, l, norm_Z_le_mass, rot_mass]
    exact le_of_eq (by field)
  · have c : ContinuousAt (fun r : ℂ => (1 - r).log.im) r := Complex.continuous_im.continuousAt.comp (ContinuousAt.clog (by fun_prop) (slit m))
    filter_upwards [(show ContinuousAt (fun r => (z - r * conj z) / (1 - r)) r by fun_prop (disch := assumption)).eventually (H.near (up m) _ (half_pos q)),
      c.eventually (eventually_abs_sub_lt _ (half_pos q))] with x v l
    obtain ⟨_, _⟩ := abs_lt.1 l
    exact (moves_rot_rot v _ _).mono

theorem norm_conj_le (p : 0 < z.im) (E) : ‖a E + conj z * b E‖ ≤ (f z).mass E := by simpa [-neg_add_rev] using (H.disc p).norm_le E

theorem moves (T : Turns z y u v) : Moves (f z) (f y) u v := by
  obtain ⟨p, q, η, i, l, x, w⟩ := T
  have := ((H.disc p).sharp i l).1.trans (rot_moves _ _)
  simp [ratio_inv p q, Complex.log_im] at this
  exact this.mono

theorem min_mul_mass_le (p : 0 < s) (q : 0 < t) (E) : min s t * (f (s * Complex.I)).mass E ≤ s * (f (t * Complex.I)).mass E := by
  have x : 0 < (s * Complex.I).im := by simpa
  have y : 0 < (t * Complex.I).im := by simpa
  have l := norm_ratio_lt x y
  obtain ⟨η, u, v, w⟩ := ((eventually_gt_nhds pi_div_two_pos).and ((continuous_sin.tendsto' _ _ sin_pi_div_two).eventually_const_lt l)).exists_lt
  have := mul_mass_le ((H.disc x).cuts (z := 0) (by simp)) ((H.disc x).sharp ⟨v, u⟩ w).1 (by linarith) l.le ((H.disc x).norm_sub_le (by simpa)) E
  have e : ratio (s * Complex.I) (t * Complex.I) = ((t - s) / (t + s) : ℝ) := by simp [ratio, ← sub_mul, ← add_mul, mul_div_mul_right]
  have o : 1 - (t - s) / (t + s) = 2 * s / (t + s) := by field
  simp only [ratio_inv x y, sub_zero, zero_mul, div_one, Complex.log_one, rot_zero, rot_mass] at this
  rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub, o, Complex.log_ofReal_re, exp_log (by positivity), Complex.norm_real, norm_div,
    norm_of_nonneg (add_pos q p).le, norm_eq_abs, show 1 - |t - s| / (t + s) = 2 * min s t / (t + s) by field_simp; grind] at this
  exact le_of_mul_le_mul_left (a := 2 / (t + s)) (by linear_combination this) (by positivity)

theorem mass_mono (p : 0 < s) (l : s ≤ t) (E) : (f (s * Complex.I)).mass E ≤ (f (t * Complex.I)).mass E := by
  simpa [l, p] using H.min_mul_mass_le p (p.trans_le l) E

theorem continuousAt_mass (p : 0 < s) (E) : ContinuousAt (fun t : ℝ => (f (t * Complex.I)).mass E) s := by
  refine continuousAt_of_locally_lipschitz p ((f (s * Complex.I)).mass E / s) fun t l => ?_
  have q : 0 < t := by linarith [(abs_lt.1 l).1]
  have x := H.min_mul_mass_le p q E
  have y := H.min_mul_mass_le q p E
  rw [div_mul_eq_mul_div, le_div_iff₀ p, Real.dist_eq, Real.dist_eq]
  obtain o | o := le_total s t <;> simp only [min_eq_left o, min_eq_right o] at x y
  · rw [abs_of_nonneg (sub_nonneg.2 o), abs_of_nonneg (sub_nonneg.2 (H.mass_mono p o E))]; linarith
  · rw [abs_of_nonpos (sub_nonpos.2 o), abs_of_nonpos (sub_nonpos.2 (H.mass_mono q o E))]; linarith

omit H in
private theorem speed {A B u v : ℂ} {m : ℝ} (p : ‖u‖ = 1) (q : ‖v‖ = 1) (l : ‖A - B‖ ≤ m) :
    (v * B).re + 2 * (u * A).re ≤ 2 * (v * (A + B)).re + 3 * ‖v * (A + B) - m‖ := by
  obtain ⟨w, rfl⟩ : ∃ w, u = w * v := ⟨u / v, (div_mul_cancel₀ u (by aesop)).symm⟩
  rw [norm_mul, q, mul_one] at p
  have r := w.re_le_norm
  have s : ‖w‖ ^ 2 = 1 := by simp [p]
  have n : ‖w - 1 / 2‖ ≤ 3 / 2 - w.re := le_of_sq_le_sq (by
    rw [Complex.sq_norm, Complex.normSq_apply] at s ⊢; simp; nlinarith [sq_nonneg (w.re - 1)]) (by linarith)
  have x := ((w - 1 / 2) * (v * (A - B))).re_le_norm
  have y := ((w - 3 / 2) * (v * (A + B) - m)).re_le_norm
  rw [norm_mul, norm_mul, q, one_mul] at x
  grw [norm_mul, norm_sub_le w, p] at y
  have := mul_le_mul n l (norm_nonneg _) (by linarith)
  norm_num at x y ⊢
  linarith [norm_nonneg (v * (A + B) - m)]

theorem mass_sub_le {u : ℂ} (n : ‖u‖ = 1) (l : 1 ≤ t) (E) :
    (f (t * Complex.I)).mass E - (u * a E).re ≤ t ^ 2 * ((f Complex.I).mass E - (u * a E).re) := by
  refine le_of_small (t ^ 3) one_pos fun δ pδ _ => ?_
  refine image_le_of_liminf_slope_right_lt_deriv_boundary (f := fun t : ℝ => (f (t * Complex.I)).mass E - (u * a E).re)
    (f' := fun t : ℝ => 2 / t * ((f (t * Complex.I)).mass E - (u * a E).re))
    (fun s m => ((H.continuousAt_mass (one_pos.trans_le m.1) E).sub continuousAt_const).continuousWithinAt) (fun s m r lt => ?_) (by simp [pδ.le])
    (fun x => ((hasDerivAt_pow 2 x).mul_const ((f Complex.I).mass E - (u * a E).re)).fun_add ((hasDerivAt_pow 3 x).mul_const δ))
    (fun s m e => ?_) ⟨l, le_rfl⟩ <;> have p := one_pos.trans_le m.1
  swap; · rw [e]; norm_num; field_simp; nlinarith
  have ms : s * Complex.I ∈ {z : ℂ | 0 < z.im} := by simpa
  obtain ⟨ε, q, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) ((f (s * Complex.I)).mass E)
  refine Eventually.frequently (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [((H.continuousAt_mass p E).tendsto.mul_const ε).eventually_lt_const small,
    (Continuous.tendsto (f := fun t : ℝ => t * Complex.I) (by fun_prop) s).eventually (H.upper ms q),
    (Continuous.tendsto' (f := fun x => 1 - ε * (x - s)) (by fun_prop) s 1 (by simp)).eventually_const_le one_pos] with x small up o (gt : s < x)
  obtain ⟨M, up⟩ := (up (by simp [gt.ne'])).exists
  obtain ⟨d, pd, rfl⟩ : ∃ d > 0, x = s + d * s := ⟨(x - s) / s, div_pos (sub_pos.2 gt) p, by field⟩
  rw [← sub_mul, ← Complex.ofReal_sub, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (by positivity)] at up
  rw [slope_def_field, add_sub_cancel_left, div_lt_iff₀ (by positivity)]
  rw [add_sub_cancel_left] at o
  have := le_mass (φ := fun E => (1 - ε * (d * s)) * (f ((s + d * s : ℝ) * Complex.I)).mass E + 2 * d * (u * a E).re) (k := 1 + 2 * d) (H.cuts ms)
    (Close.refl _).1 pi_pos (fun T => by grw [mass_le _ T, (H.add ms T).2, mul_add u, Complex.add_re]; linarith) (by positivity) M (3 * d) (fun θ E => by
      have x := up θ E
      have y := speed (A := a E) (B := s * Complex.I * b E) n (norm_seen θ) (by simpa [sub_eq_add_neg] using H.norm_conj_le ms E)
      rw [show seen θ * (f ((s + d * s : ℝ) * Complex.I)).Z E = seen θ * (f (s * Complex.I)).Z E + d * (seen θ * (s * Complex.I * b E)) by
        rw [H.Z_eq ms, H.Z_eq (by simp; positivity)]; push_cast; ring, Complex.add_re, Complex.re_ofReal_mul] at x
      rw [← H.Z_eq ms] at y
      linear_combination x + d * y) E
  linear_combination this + d * s * small - d * ((f (s * Complex.I)).mass E - (u * a E).re) * div_mul_cancel₀ 2 p.ne'

end Pencil
end SteinbergForms.Descent.Angle
