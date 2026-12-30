import Gln.GaussianModel.RankTwo.Descent.Classes.LongCutBound
import Gln.GaussianModel.RankTwo.Descent.Classes.SmallCorankCuts
import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChangeHulls

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Roofs Filter Topology Real

section
variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {𝓕 : Varieties Ω (Fin 2)}
  {𝓔 : Varieties Ω' (Fin 2)} {X Y Z W V R D : ∀ n, Sys (Ω n)} {j : I → ℕ} {v ω s τ c u ε θ : ℝ} {a : Fin 2 → ℝ}

theorem dot_lift (ξ η : 𝓕.Cl) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).dot (𝓕.up k ξ) (𝓕.up k η) = 𝓕.dot ξ η := by simpa [dot_apply] using inter_up (ξ * η : 𝓕.Chow)

theorem vol_lift (ξ : 𝓕.Cl) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).vol (𝓕.up k ξ) = 𝓕.vol ξ := by simpa [vol_eq_dot] using dot_lift ξ ξ

theorem eventually_cuts_of_precedes (h : 𝓕.Precedes X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) (e : 0 < ε) : ∀ᶠ k in iteratedSlowFilter (𝓕.𝒰 : Filter I), letI 𝓖 := 𝓕.scale k
    ∃ R a, 𝓖.Even R a ∧ 𝓖.Incl (bundle k X) R ∧ 𝓖.Incl (bundle k Y) R ∧ 𝓖.cls R ≤ 𝓖.cls (bundle k Y) + ε • 𝓖.rulings ∧
      ∀ Λ ≥ 0, 𝓖.hull R Λ < 𝓕.vol (𝓕.cls Y) + ε := by
  obtain ⟨δ, d, lt, small⟩ := ((eventually_le_nhds e).and (ContinuousAt.eventually_lt (f := fun δ : ℝ => 𝓕.vol (𝓕.cls Y + δ • 𝓕.rulings))
    (g := fun _ => 𝓕.vol (𝓕.cls Y) + ε) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  refine ((h δ d).and (slow_mul (slow_pos.and ((lifts y).and ((lift_rulings 𝓕).and (vol_lift (𝓕.cls Y + δ • 𝓕.rulings))))))).mono fun k h => (h.1.and_eventually h.2).mono fun l => ?_
  generalize k * l = k
  rintro ⟨⟨R, r, i, j, le⟩, p, y, o, vol⟩
  rw [← vol, map_add, map_smul, o, ← y.cls] at small
  filter_upwards [slow_pos, lifts (𝓕 := 𝓕.scale k) r, lifts (𝓕 := 𝓕.scale k) y.rational, lift_rulings (𝓕.scale k),
    up_mono (𝓕 := 𝓕.scale k) (le.trans (add_le_add_right (smul_rulings_le lt) _)), hull_slow (𝓕 := 𝓕.scale k) r,
    i.slow (x.pows k) r.over, j.slow y.even.over r.over] with l q r y o up few i j
  rw [bundle_def, map_add, map_smul, o, ← y.cls, ← r.cls] at up
  rw [← 𝓕.scale_scale p q, bundle_mul, bundle_mul]
  refine ⟨_, _, r.even, i, j, up, fun Λ p => ((few Λ p).trans_le (min_le_left ..)).trans_lt ?_⟩
  exact ((volume_eq_vol (.cls R)).trans_le (Nef.vol_mono (.cls _) ((Nef.cls _).add ((nef_rulings _).smul d.le)) le)).trans_lt small

theorem iteratedSlowFilter_cut (h : 𝓕.Precedes (W * X * Z) Y) (w : 𝓕.Box W fun _ => ω) (p : 0 < ω) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z)
    (t0 : 0 < θ) (t1 : θ < 1) : ∀ᶠ τ : ℕ in atTop, ∀ ε > 0, ∀ᶠ k in iteratedSlowFilter (𝓕.𝒰 : Filter I), letI 𝓖 := 𝓕.scale k
      ∀ j, 𝓖.Timed (bundle k X) j τ → ∃ R a s D, 𝓖.Even R a ∧ 𝓖.Incl (bundle k Y ^ τ) R ∧ 𝓖.cls R ≤ 𝓖.cls (bundle k Y ^ τ) + ε • 𝓖.rulings ∧
        (∀ Λ ≥ 0, 𝓖.hull R Λ < τ ^ 2 * 𝓕.vol (𝓕.cls Y) + ε) ∧ 𝓖.IsCut (bundle k X) j s D R ∧ 0 < s ∧ (1 - θ) * exp (-τ) ≤ s ∧ 𝓖.Incl (bundle k Z ^ τ) D := by
  obtain ⟨α, deg⟩ := Finite.exists_le (𝓕.deg X)
  have top := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0, top.eventually_ge_atTop (α / ω), top.eventually_ge_atTop (cutConst 2 * (α / ω) ^ 2 / θ)] with τ pos wide long ε e
  have r := (w.even.rational.mul x).mul z
  filter_upwards [eventually_cuts_of_precedes (h.pow r y τ) (r.pow τ).over (y.pow τ) e, iteratedSlowFilter_of_slow ((lifts x).and w.slow)] with k ⟨R, a, r, i, i', le, few⟩ ⟨x, w⟩ j t
  simp only [map_pow, map_mul, mul_pow] at i i' le
  rw [cls_pow y, vol_smul] at few
  obtain ⟨O, o, cut⟩ := exists_base_cuts (W := bundle k W) w p x.even deg
  obtain ⟨s, P, big, cut⟩ := (cut t pos ((div_le_iff₀ p).1 wide)).mono (σ' := (1 - θ) * exp (-τ)) (by
    gcongr; rw [Fintype.card_fin]; field_simp at long ⊢; linarith)
  have s0 := (mul_pos (sub_pos.2 t1) (exp_pos _)).trans_le big
  have b : (𝓕.scale k).Over (bundle k Z ^ τ) := (z.over.pows k).pow τ
  have ro := r.mul o.even
  obtain ⟨D, d, sub⟩ := (cut.mul_right b).incl t (by convert i.mul_right o.even.over using 1; rw [Nat.floor_natCast]; grind) ro.over
  exact ⟨_, _, s, D, ro, i'.comp (incl_mul r.over o.even.over), by rwa [cls_mul r.rational o.even.rational, cls_base o, add_zero],
    fun Λ l => (hull_mul_zero r.over o.even l).trans_lt (few Λ l), d, s0, big, (incl_mul b (cut.over_left s0)).comp (mul_comm P _ ▸ sub s0)⟩

theorem vol_box (w : 𝓕.Box W fun _ => ω) : 𝓕.vol (𝓕.cls W) = ω ^ 2 := by rw [cls_box w, vol_smul, vol_eq_dot]; simp

theorem hull_le_of_incl (i : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (l : 0 ≤ c) : 𝓕.hull X c ≤ 𝓕.hull Y c := (i.covers x y).hull_le y x l

theorem eventually_slices_sys_mul (e : Changes 𝓔 𝓕) (cut : 𝓕.IsCut V j s D R) (t : 𝓕.Timed V j τ) (s0 : 0 < s) (r : 𝓕.Even R a) (i : 𝓕.Incl Y R) (y : 𝓕.Over Y)
    (few : ∀ Λ ≥ 0, 𝓕.hull R Λ < v) (c0 : 0 ≤ c) (full : c ≤ 𝓕.hull D c) (lt : v - s * c < u) :
    ∀ᶠ T : 𝓔.Pad in 𝓔.late .univ, ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, Slices (𝓕.const n) (V n) (j n) η (u * T.κ n) (e.sys T.sys n * Y n) := by
  have l : 0 ≤ ∏ i, (1 + a i) := Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (r.nonneg i)
  filter_upwards [e.eventually_isPad₂ _, Jets.eventually_absorbed_map e r.over, (Jets.tendsto_hullIn_map e r.over l).eventually_le_const (few _ l), eventually_width_le_of_mem _ one_pos]
    with T pad ab few w η h
  have o := pad.box.even
  have le : ∏ i, (T.width + a) i ≤ ∏ i, (1 + a i) := Finset.prod_le_prod₀ (fun i _ => (o.mul r).nonneg i) fun i m => by simpa using w i m
  refine eventually_slices (v := v) (Y := e.sys T.sys * Y) (R := e.sys T.sys * R) (D := e.sys T.sys * D) (by simpa only [mul_comm] using cut.mul_right o.over) t s0
    (i.mul_left o.over) (o.over.mul y) T.κ_pos c0 ((eventually_ge_atTop _).mono fun Λ l => (ab.even T.κ_pos (o.mul r) l).trans_le (ab.even T.κ_pos (o.mul r) le ▸ few)) ?_ h
  grw [← pad.hull_le (cut.over_left s0) c0, ← full]
  exact lt

end

variable {Ω₀ Ω Ω' : Lin} [Tensor Ω₀] [Tensor Ω] [Tensor Ω'] [Complete Ω₀] [Complete Ω] [Complete Ω'] {V₀ : Variety Ω₀ (Fin 2)} {V : Variety Ω (Fin 2)}
  {V' : Variety Ω' (Fin 2)} {B : Ω.Sub Unit} {ω c Λ : ℝ}

theorem divides_of_precedes (e : Change V₀ V) (e' : Change V₀ V') (x : Point Ω Ω') (into : ∀ K : Ω.Sub Unit, V.const K → V'.const (x K))
    (comm : ∀ Y, sysAt x (e.sys Y) = e'.sys Y) {W Y Z} (h : V.family.Precedes (W * (fun _ => sys ⊤ B) * Z) (e.family.sys Y)) (w : V.family.Box W fun _ => ω) (p : 0 < ω)
    (r : V.family.Rational fun _ => sys ⊤ B) (b : B ≠ ⊥) (o : V'.family.Over fun _ => sysAt x (sys ⊤ B)) (y : V₀.family.Rational Y) (z : V.family.Rational Z)
    (lt : c < V.family.vol (V.family.cls Z)) (l0 : 0 < Λ) (le : V'.family.vol (V'.family.cls (e'.family.sys Y)) ≤ Λ) :
    Divides V'.family c Λ (fun _ => sysAt x (sys ⊤ B)) (e'.family.sys Y) := by
  have vol : V.family.vol (V.family.cls (e.family.sys Y)) = V'.family.vol (V'.family.cls (e'.family.sys Y)) := by
    simp only [vol_eq_dot, dot_apply, Changes.inter_cls _ y y]
  have v0 := Growth.vol_nonneg (Nef.cls (𝓕 := V.family) Z)
  set v := V.family.vol (V.family.cls Z)
  obtain ⟨θ, t0, t1, lt⟩ := ((eventually_lt_nhds one_pos).and (ContinuousAt.eventually_lt (f := fun _ => 0) (g := fun θ : ℝ => (1 - θ) * v - c)
    (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  have y' := e'.family.rational y
  filter_upwards [eventually_gt_atTop 0, iteratedSlowFilter_cut h w p r (e.family.rational y) z t0 t1] with τ pos h
  have e0 : 0 < τ ^ 2 * exp (-τ) * ((1 - θ) * v - c) / 2 := by positivity
  filter_upwards [h _ e0, iteratedSlowFilter_of_slow (slow_tendsto.and ((hull_bundle (y'.pow τ) (cls_pow y' τ)).and (hull_bundle (𝓕 := V.family) (z.pow τ) (cls_pow z τ))))] with k h ⟨top, full, line⟩
  rw [map_pow] at full line
  obtain ⟨j, t⟩ := exists_timed (𝓕 := V.family.scale k) (V := bundle k fun _ => sys ⊤ B) (r.over.pows k) (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (sys ⊤ B).rank_nonneg (by simpa [exc] using (rk_nonneg B).lt_of_ne' (mt rk_eq_zero.1 b))).comp top).congr fun _ => (Sys.rank_pow ..).symm) τ.cast_nonneg
  obtain ⟨R, a, s, D, r, i, -, few, cut, s0, big, d⟩ := h j t
  have q n : (bundle k (fun _ => sysAt x (sys ⊤ B)) n).rank = (bundle k (fun _ => sys ⊤ B) n).rank := by simp [bundle, exc]
  refine ⟨j, ⟨o.pows k, t.thin.congr fun n => (q n).symm, t.time.congr fun n => by rw [q]⟩, fun δ d0 => ?_⟩
  have c0 : 0 ≤ τ ^ 2 * v := by positivity
  let u := τ ^ 2 * (V.family.vol (V.family.cls (e.family.sys Y)) - c * exp (-τ))
  obtain ⟨T, cut, pad, small⟩ := ((eventually_slices_sys_mul (u := u) (e.family.scale k) cut t s0 r i (((e.family.over y.over).pows k).pow τ) few c0
    (((line _ c0).trans (min_self _)).ge.trans (hull_le_of_incl d ((z.over.pows k).pow τ) (cut.over_left s0) c0))
    (by grw [← big]; simp only [u]; linarith)).and (((e'.family.scale k).eventually_isPad₂ _).and (eventually_width_le_of_mem _ d0))).exists
  have l : 0 < τ ^ 2 * Λ := by positivity
  obtain ⟨U, s, C, small', cut, big⟩ := exists_cut_of_slices (V := bundle k fun _ => sysAt x (sys ⊤ B)) (j := j) (Y := bundle k (e'.family.sys Y) ^ τ) (u := u) (fun η p => by
    filter_upwards [cut η p, y.over, T.over] with n h y t
    change Slices V.const (sys ⊤ B ^ k n) _ _ _ (e.sys (T.sys n) * (e.sys (Y n) ^ k n) ^ τ) at h
    obtain ⟨A, eq⟩ := exists_top_pow B (k n)
    have q {Y} (y : Sys.Over Y V₀.const V₀.field) : (e'.sys Y).rank = (e.sys Y).rank := (Sys.rank_map _ V₀.le y).trans (Sys.rank_map _ V₀.le y).symm
    have := (eq ▸ h).map x into (by simp [comm, q y, q t])
    simp only [← eq, map_mul, map_pow, comm] at this
    exact this) pad ((y'.over.pows k).pow τ) l
  rw [full _ l.le, min_eq_left (by gcongr), ← vol] at big
  exact ⟨U, _, s, C, small', fun i => small i (by simp), cut, by simp only [u] at big; linarith⟩

end RankTwoForms.Descent
