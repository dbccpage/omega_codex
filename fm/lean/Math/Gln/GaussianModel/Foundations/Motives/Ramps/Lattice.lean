import Gln.GaussianModel.Foundations.Motives.Ramps.Flags

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology

theorem integrates_box {r : ℝ} (h : 0 ≤ r) : Integrates (fun t => if |t| ≤ r then 1 else 0) (2 * r) :=
  Integrates.congr (f := (Icc (-r) r).indicator 1) ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Icc,
    integral_indicator_one measurableSet_Icc⟩ (by simp [indicator_apply, abs_le]) (by simp [h, two_mul])

theorem _root_.GaussianFoundations.Flag.Integrates.abs_le_of_le {f g : ℝ → ℝ} {u w : ℝ} (h : Integrates f u) (k : Integrates g w) (l : ∀ t, |f t| ≤ g t) : |u| ≤ w :=
  h.eq ▸ k.eq ▸ norm_integral_le_of_norm_le (f := f) k.integrable (.of_forall l)

theorem abs_sub_le_of_flat {f : ℝ → ℝ} {I g H B : ℝ} (i : Integrates f I) (p : 0 < B) (l : B ≤ H) (small : ∀ t, |f t| ≤ B / H)
    (far : ∀ t, H + B < |t| → f t = 0) (flat : ∀ t, |t| ≤ H - B → f t = g / (2 * H)) : |I - g| ≤ 8 * B ^ 2 / H := by
  have q := p.trans_le l
  have k := flat 0 (by simpa) ▸ small 0
  convert (i.sub ((integrates_box q.le).mul (g / (2 * H)))).abs_le_of_le
    (((integrates_box (add_pos q p).le).sub (integrates_box (sub_nonneg.2 l))).mul (2 * (B / H))) fun t => ?_ using 1
  · congr 2; field_simp
  · ring
  · specialize small t; specialize far t; specialize flat t
    generalize g / (2 * H) = x, B / H = e, |t| = r at *
    rw [abs_le] at small k ⊢; split_ifs <;> grind

variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {v : L.Place} {N a b B t : ℝ} {y z : L.SubspaceFlag} {u u' : ∀ N, (Loc v N).SubspaceFlag}

structure IsLattice (a B : ℝ) (u : ∀ N, (Loc v N).SubspaceFlag) : Prop where
  pos : 0 < a
  wide : 0 < B
  lower (N t : ℝ) : base v N a (t + B) ≤ u N t
  upper (N t : ℝ) : u N t ≤ base v N a (t - B)
  layer {N t : ℝ} (h : IsLayer N (a * (t - B) + N / 2) (2 * a * B)) : layerAt v h (u N t) = u (2 * a * B) 0

theorem ramp_between_base_shifts (h : y.LawSupportedIn (Icc (-b) b)) : (base v N a).shift (-b) ≤ rampFlag v N a y ∧ rampFlag v N a y ≤ (base v N a).shift b := by
  simpa using (lawSupportedIn_Icc_iff₄.1 h).imp (ramp_le_ramp_of_le (v := v) (N := N) (a := a)) (ramp_le_ramp_of_le (v := v) (N := N) (a := a))

theorem layerAt_ramp_eq_ramp (q : 0 < a) (h : IsLayer N (a * (t - B) + N / 2) (2 * a * B)) (y : L.SubspaceFlag) (x) :
    layerAt v h (rampFlag v N a y x) = rampFlag v (2 * a * B) a y (x - t) := by
  refine (DFunLike.congr_fun (map_layerMap_ramp_eq_shift q h y) x).trans ?_
  rw [shift_apply]; congr 2; field_simp; ring

theorem isLattice_ramp_of_lawSupportedIn (v : L.Place) (q : 0 < a) (p : 0 < B) (h : y.LawSupportedIn (Icc (-B) B)) : IsLattice a B (rampFlag v · a y) :=
  ⟨q, p, fun N t => by simpa using (ramp_between_base_shifts h).1 t, fun N t => by simpa using (ramp_between_base_shifts h).2 t, fun l => by simp [layerAt_ramp_eq_ramp q]⟩

theorem IsLattice.sup (h : IsLattice a B u) (k : IsLattice a B u') : IsLattice a B fun N => u N ⊔ u' N :=
  ⟨h.pos, h.wide, fun N t => le_sup_of_le_left (h.lower N t), fun N t => sup_le (h.upper N t) (k.upper N t), fun {N t} l => by
    rw [Flag.sup_apply, layerAt_sup v l (by simpa [base_apply l.pos' h.pos] using h.upper N t), h.layer, k.layer]; rfl⟩

theorem mid_apply {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (y z : Flag α) (t) : mid y z t = (y + z) (2 * t) := by
  rw [mid, Flag.smul_apply _ (by norm_num), div_inv_eq_mul, mul_comm]

theorem mid_within (h : y.LawSupportedIn (Icc (-b) b)) (k : z.LawSupportedIn (Icc (-b) b)) (t) :
    base v N a (t + b) ≤ mid (rampFlag v N a y) (rampFlag v N a z) t ∧ mid (rampFlag v N a y) (rampFlag v N a z) t ≤ base v N a (t - b) :=
  ⟨by simpa [← mid_apply] using add_le_add (ramp_between_base_shifts (v := v) (N := N) (a := a) h).1 (ramp_between_base_shifts (a := a) k).1 (2 * t),
    by simpa [← mid_apply] using add_le_add (ramp_between_base_shifts (v := v) (N := N) (a := a) h).2 (ramp_between_base_shifts (a := a) k).2 (2 * t)⟩

theorem isLattice_mid (v : L.Place) (q : 0 < a) (p : 0 < b) (w : 3 * b ≤ B) (h : y.LawSupportedIn (Icc (-b) b)) (k : z.LawSupportedIn (Icc (-b) b)) :
    IsLattice a B fun N => mid (rampFlag v N a y) (rampFlag v N a z) := by
  refine ⟨q, by linarith, fun N t => (Flag.step_le _ (by linarith : t + b ≤ t + B)).trans (mid_within h k t).1,
    fun N t => (mid_within h k t).2.trans (Flag.step_le _ (by linarith : t - B ≤ t - b)), fun {N t} l => ?_⟩
  obtain ⟨lo, hi⟩ := mid_within (v := v) (N := N) (a := a) h k t
  have top : (twistAt v N (a * (t - B) + N / 2)).pow Unit = base v N a (t - B) := by simp [base_apply l.pos' q]
  have bot : (twistAt v N (a * (t - B) + N / 2 + 2 * a * B)).pow Unit = base v N a (t + B) := by simp [base_apply l.pos' q]; ring_nf
  simp only [mid_apply] at lo hi ⊢
  refine le_antisymm (le_glb fun x => ?_) ?_
  · rw [← add_sub_cancel_right (2 * 0 - x : ℝ) t, ← layerAt_ramp_eq_ramp q l]
    nth_rw 1 [← add_sub_cancel_right (x : ℝ) t, ← layerAt_ramp_eq_ramp q l]
    obtain c | c := le_total (x : ℝ) (-2 * b)
    · exact le_sup_of_le_left ((layerAt v l).mono (hi.trans (le_trans (by simp only [shift_apply]; exact Flag.step_le _ (by linarith)) ((ramp_between_base_shifts h).1 _))))
    · rw [← layerAt_sup v l (top ▸ ((ramp_between_base_shifts h).2 _).trans (by simp only [shift_apply]; exact Flag.step_le _ (by linarith)))]
      exact (layerAt v l).mono (add_le_sup _ _ (by linarith))
  · refine ge_of_tendsto' (((continuous_layerAt v l).tendsto _).comp (tendsto_finset_inf_glb fun x : ℚ => rampFlag v N a y x ⊔ rampFlag v N a z (2 * t - x))) fun S => ?_
    induction S using Finset.cons_induction with
    | empty => simp
    | cons x S _ ih =>
      rw [Function.comp, Finset.inf_cons, inf_comm, layerAt_inf v l _ (bot ▸ (Flag.step_le _ (by linarith)).trans (lo.trans (add_le_sup _ _ (by simp))))]
      refine le_inf ih (le_trans ?_ ((layerMap v l).le_sup ..))
      simp only [layerMap_apply, layerAt_ramp_eq_ramp q]; exact add_le_sup _ _ (by linarith)

def lenIn (B : ℝ) (A : (Loc v N).Sub Unit) (X : L.Sub Unit) : ℝ := B * (2 * rk (A ⊓ redAt v N X) - rk X)

namespace IsLattice
variable (h : IsLattice a B u) (k : IsLattice a B u')
include h

theorem isLayer (l : |t| ≤ N / (2 * a) - B) : IsLayer N (a * (t - B) + N / 2) (2 * a * B) := by
  have := h.pos; have := h.wide
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at l
  exact ⟨by nlinarith [neg_abs_le t], by positivity, by nlinarith [le_abs_self t]⟩

theorem between (p : 0 < N) (t) : twistAt v N (a * (t - B) + N / 2 + 2 * a * B) ≤ u N t ∧ u N t ≤ twistAt v N (a * (t - B) + N / 2) :=
  ⟨le_of_eq_of_le (by rw [base_apply p h.pos]; ring_nf) (h.lower N t), base_apply (v := v) p h.pos _ ▸ h.upper N t⟩

protected theorem base : IsLattice a B (base v · a) := by
  simpa using isLattice_ramp_of_lawSupportedIn (y := 0) v h.pos h.wide (lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.zero_apply, h.wide.le], fun t l => by
    simp [Flag.zero_apply, (h.wide.trans l).not_ge]⟩)

theorem rk_inf (l : |t| ≤ N / (2 * a) - B) (X : L.Sub Unit) :
    N * rk (u N t ⊓ redAt v N X) = (N / 2 - a * t) * rk X + a * lenIn B (u (2 * a * B) 0) X := by
  have i := h.isLayer l
  obtain ⟨lo, hi⟩ := h.between i.pos' t
  have e := rk_layerAt v i (redAt v N X ⊓ u N t)
  rw [layerAt_inf v i _ (by simpa), h.layer] at e
  simp only [layerAt_redAt, Lin.Sub.pow_unit, inf_assoc, inf_of_le_left hi, inf_of_le_right lo] at e
  simp only [inf_comm (redAt v _ X), rk_twistAt_inf_redAt, rk_twistAt v (add_nonneg i.nonneg i.pos.le) i.le] at e
  have := i.pos'; unfold lenIn; field_simp at e; linarith

include k in
theorem dist_eq (l : |t| ≤ N / (2 * a) - B) : N * dist (u N t) (u' N t) = 2 * a * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0) := by
  have i := h.isLayer l
  have e {u : ∀ N, (Loc v N).SubspaceFlag} (h : IsLattice a B u) : liftAt v i (u (2 * a * B) 0) = u N t := by
    simp [← h.layer i, liftAt_layerAt, h.between i.pos' t]
  rw [← dist_liftAt v i, e h, e k]

include k in
theorem dist_le (p : 0 < N) (t) : dist (u N t) (u' N t) ≤ B / (N / (2 * a)) := by
  obtain ⟨lo, hi⟩ := h.between p t
  obtain ⟨lo', hi'⟩ := k.between p t
  have := h.pos; have := h.wide
  rw [dist_eq_rk]
  refine ((sub_le_sub (rk_mono (sup_le hi hi')) (rk_mono (le_inf lo lo'))).trans (le_of_abs_le (abs_rk_sub_le ..))).trans (dist_twistAt_le p ..) |>.trans ?_
  rw [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]; field_simp; rfl

include k in
theorem eq_of_far (p : 0 < N) (l : N / (2 * a) + B < |t|) : u N t = u' N t := by
  have e : base v N a (t - B) = base v N a (t + B) := by
    have := h.wide
    obtain l | l := lt_abs.1 l
    · rw [base_eq_bot p h.pos (by linarith), base_eq_bot p h.pos (by linarith)]
    · rw [base_eq_top p h.pos (by linarith), base_eq_top p h.pos (by linarith)]
  exact le_antisymm ((h.upper N t).trans (e ▸ k.lower N t)) ((k.upper N t).trans (e ▸ h.lower N t))

theorem large (l : 2 * a * B ≤ N) : 0 < N ∧ B ≤ N / (2 * a) := by
  have := h.pos; have := h.wide; exact ⟨lt_of_lt_of_le (by positivity) l, (le_div_iff₀' (by positivity)).2 l⟩

include k in
theorem abs_dist_sub (l : 2 * a * B ≤ N) : |dist (u N) (u' N) - 2 * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0)| ≤ 16 * a * B ^ 2 / N := by
  obtain ⟨p, l⟩ := h.large l
  have := h.pos
  refine (abs_sub_le_of_flat (integrates_dist ..) h.wide l (by simpa using h.dist_le k p) (fun t l => by simp [h.eq_of_far k p l])
    fun t l => ?_).trans_eq (by field_simp; ring)
  rw [← mul_right_inj' p.ne', h.dist_eq k l]; field_simp

theorem abs_meanOn_sub (l : 2 * a * B ≤ N) (X : L.Sub Unit) : |(u N).meanOn (redAt v N X) - lenIn B (u (2 * a * B) 0) X| ≤ 16 * a * B ^ 2 / N := by
  obtain ⟨p, l⟩ := h.large l
  have q := h.pos
  have i := (integrates_meanOn (u N) (redAt v N X)).sub (integrates_meanOn (base v N a) (redAt v N X))
  rw [show (base v N a).meanOn (redAt v N X) = 0 by simpa using pair_base (v := v) p q (ind X)] at i
  simp only [sub_sub_sub_cancel_right, sub_zero] at i
  refine (abs_sub_le_of_flat i h.wide l (fun t => (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (by simpa using h.dist_le h.base p t)))
    (fun t l => by simp [h.eq_of_far h.base p l]) fun t l => ?_).trans_eq (by field_simp; ring)
  have i := h.isLayer l
  rw [← mul_right_inj' p.ne', mul_sub, h.rk_inf l, rk_base_inf p q, base_apply p q, rk_twistAt v (by linarith [i.nonneg, i.pos]) (by linarith [i.le, i.pos])]
  field_simp; ring

omit h in
theorem _root_.GaussianFoundations.Motives.RampLaws.tendsto_of_rate {f : ℝ → ℝ} {c C M : ℝ} (h : ∀ N, M ≤ N → |f N - c| ≤ C / N) : Tendsto f atTop (𝓝 c) :=
  tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (eventually_atTop.2 ⟨M, h⟩) (tendsto_id.const_div_atTop C))

include k in
theorem tendsto_dist : Tendsto (fun N => dist (u N) (u' N)) atTop (𝓝 (2 * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0))) :=
  tendsto_of_rate fun _ => h.abs_dist_sub k

theorem tendsto_meanOn (X : L.Sub Unit) : Tendsto (fun N => (u N).meanOn (redAt v N X)) atTop (𝓝 (lenIn B (u (2 * a * B) 0) X)) :=
  tendsto_of_rate fun _ l => h.abs_meanOn_sub l X

include k in
theorem le_dist (l : 4 * a * B ≤ N) : B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0) ≤ dist (u N) (u' N) := by
  have q := h.pos; have w := h.wide
  have p : 0 < N := lt_of_lt_of_le (by positivity) l
  refine le_of_eq_of_le (by field_simp; ring) (((integrates_box (r := N / (4 * a)) (by positivity)).mul
    (2 * a * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0) / N)).le (integrates_dist ..) fun t => ?_)
  split_ifs with c
  · rw [← h.dist_eq (N := N) k (c.trans (by field_simp; linarith))]; simp [p.ne']
  · simp

theorem abs_pair_sub {M : ℝ} (l : 2 * a * B ≤ N) (l' : 2 * a * B ≤ M) (p : 0 ≤ b) (s : z.LawSupportedIn (Icc (-b) b)) :
    |pair (u N) (hat v N z) - pair (u M) (hat v M z)| ≤ 4 * b * (16 * a * B ^ 2 / N + 16 * a * B ^ 2 / M) := by
  refine (((integrates_pair (u N) (hat v N z)).sub (integrates_pair (u M) (hat v M z))).abs_le_of_le
    ((integrates_box p).mul (2 * (16 * a * B ^ 2 / N + 16 * a * B ^ 2 / M))) fun t => ?_).trans_eq (by ring)
  obtain ⟨top, bot⟩ := lawSupportedIn_Icc_iff.1 s
  by_cases c : |t| ≤ b
  · have e (X) := And.intro (abs_le.1 (h.abs_meanOn_sub l X)) (abs_le.1 (h.abs_meanOn_sub l' X))
    obtain ⟨⟨_, _⟩, _, _⟩ := e (z t)
    have f := e ⊤
    simp only [Lax.map_top, meanOn_top] at f
    obtain ⟨⟨_, _⟩, _, _⟩ := f
    simp only [c, ite_true, map_apply, redMap_apply]
    rw [abs_le]; split_ifs <;> constructor <;> linarith
  · obtain x | x := lt_abs.1 (not_le.1 c)
    · simp [c, bot t x, (p.trans_lt x).not_ge]
    · simp [c, top_le_iff.1 (top ▸ z.step_le (lt_neg.1 x).le), show t ≤ 0 by linarith]

end IsLattice
end GaussianFoundations.Motives.RampLaws
