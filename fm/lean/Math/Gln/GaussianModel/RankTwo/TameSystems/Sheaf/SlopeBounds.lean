import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.TruncatedHeightBoundCost
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.FibreMultiplicity
import Gln.GaussianModel.RankTwo.TameSystems.Norm.RiemannSums

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {Y : ∀ n, (Ω n).Sub Unit} {P K : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {i : Fin 2} {q c e x v v' σ ε τ Λ U : ℝ}

theorem Rational.hullOver_le_deg (k : 𝓕.Rational K) (i) (l : 0 ≤ Λ) : 𝓕.hullOver {i} K Λ ≤ 𝓕.deg K i := by
  refine ge_of_tendsto (f := fun u => 𝓕.deg K i + Λ * (𝓕.deg K i / u))
    (by simpa using ((tendsto_id.const_div_atTop (𝓕.deg K i)).const_mul Λ).const_add (𝓕.deg K i)) ((eventually_gt_atTop 0).mono fun u p => ?_)
  grw [k.hullOver_le_upper i p l, ← k.upper_nonneg i (u := 2 * u) (by positivity), k.upper_le_sub i p.le, ← k.over.tilt_nonneg i p.le, sub_zero]

namespace Sheaf

theorem exists_fibre (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (w0 : 0 < 𝓕.corank Y) (g : Growth.HasRoots 𝓕 P (Pi.single i x)) (x0 : 0 ≤ x) (l : 0 < Λ)
    (h : 𝓕.hullOver {i} (P * quot Y) Λ ≤ c) (ε0 : 0 < ε) (t : 0 ≤ τ) : ∃ T a K σ e, 𝓕.Even T a ∧ a i ≤ x + ε ∧ Growth.Fills 𝓕 T (quot Y) K σ e ∧ 0 ≤ e ∧
      𝓕.trunc (𝓕.ruling (i + 1)) τ Y + x * (1 - σ) + Λ * e ≤ 𝓕.corank Y * c + 2 * ε + τ * (1 - 𝓕.corank Y - σ + 2 * e) := by
  obtain ⟨T, ⟨K, σ, e, f, e0, count⟩, free⟩ := ((eventually_fills {i} g.even.rational (over_quot y w0) (tendsto_share Y) w0 l x0
    (lt_add_of_le_of_pos h ε0)).and (eventually_width_le_of_mem {i} ε0)).exists
  replace free := free i (by simp)
  obtain ⟨X, s, near, le⟩ := exists_span f g T.rational
  refine ⟨_, _, K, σ, e, T.even.mul g.even, by simpa [add_comm x], f, e0, ?_⟩
  have : σ * 𝓕.hullOver {i} K x ≤ σ * 𝓕.degree i (𝓕.cls K) := by
    obtain rfl | p := f.nonneg.eq_or_lt
    · simp
    have k := f.pieces.choose_spec.1 p
    grw [k.hullOver_le_deg i x0, degree_cls k]
  replace le := degree_mono i le
  simp only [map_add, map_smul, smul_eq_mul, degree_cls g.even.rational, degree_cls T.rational, g.even.deg_eq, T.even.deg_eq, Pi.single_eq_same] at le
  rw [(g.even.box fun _ h => Pi.single_eq_of_ne h _).hullOver_eq x0, Finset.prod_singleton, Pi.single_eq_same, min_self] at count
  grw [s.trunc_le (𝓕.nef_ruling _) t, near, dot_ruling_succ]
  linarith [mul_le_of_le_one_left ε0.le (corank_le_one (𝓕 := 𝓕) Y)]

theorem term {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) {N A C Y : Ω.Sub Unit} {B E : h.L.Sub Unit} {S : Set Site} {u : ℝ}
    (o : (sys N A).Over k F) (y : F Y) (c : k C) (le : C ≤ N) (q : IsSubbundlePair B (h.emb N)) (b : Bdl E) (oy : On S Y) (oe : On S E) (on : On Sᶜ N) (oa : On Sᶜ A)
    (ob : On Sᶜ B) (val : exc C (A ⊔ Y) ≤ e * exc N A) (u0 : 0 < u) (v0 : 0 ≤ v) (xv : x ≤ v) (vv : v ≤ v') (U0 : 0 ≤ U) :
    letI δ := dist B (h.emb N ⊓ h.emb A) / exc N A
    (v - x) * (h1 ⊥ E (v * u) / u - h1 ⊥ E (v' * u) / u) ≤ (v' - v) * ((v - x) * (rk Y - exc C A / exc N A + dist E (h.emb Y) + δ) +
      (v + U) * (e + dist E (h.emb Y) + δ) + h0 B (h.emb N) (-(x * u)) / exc N A / u + (1 + δ) * (h0 E ⊤ (-(U * u)) / u)) := by
  obtain ⟨kn, fa, p⟩ := Sys.over_sys.1 o
  have fn := h.le kn
  have fc := h.le c
  have l := h.emb.mono fc fn le
  have qe : IsSubbundlePair ⊥ E := ⟨Bdl.bot, b, bot_le⟩
  have main := excess_le_of_slopes₄ q (subquotient_step_right qe (-(v * u))) (h.neutral c) l (h.on fn on) ob (by simpa) (by simpa using on_step qe (Class.bot _) oe _) (x * u) (v * u) (U * u)
  have p₁ := Cut.exc_sup_le_of_indep (B := B) (E := h.emb Y) (E' := E) l (inf_le_left (b := h.emb A))
    (On.indep_compl (Class.prod _ (h.on y oy) oe) (Class.prod _ (h.on fn on) (Class.inf _ (h.on fn on) (h.on fa oa)))).symm
  have p₂ := excess_triangle₄ (h.emb N) (h.emb N ⊓ h.emb A) B
  have val' : exc (h.emb C) (h.emb N ⊓ h.emb A ⊔ h.emb Y) ≤ e * exc N A := by
    rw [← h.emb.map_inf fn fa, ← h.emb.map_sup (F.inf fn fa) y, h.emb.exc_apply_apply fc (Class.sup _ (F.inf fn fa) y)]
    have := kernel_inf_sup on oa (Class.top _) (by simpa : On Sᶜᶜ Y)
    simp only [inf_top_eq, top_inf_eq] at this
    exact ((excess_mono₃ le_rfl (by rw [this]; order)).trans_eq (Hulls.excess_inf_right_of_le₂ le _)).trans val
  grw [Hulls.excess_self_inf₃, h.emb.exc_apply_apply fn fa, excess_le_dist₂ (_ ⊓ _) B, dist_comm] at p₁ p₂
  grw [val', excess_le_dist₂ _ E, dist_comm _ E] at p₁
  have := h0_nonneg ⟨b, Bdl.top, le_top⟩ (-(U * u))
  grw [(slopesLe_step qe _).h0_eq (subquotient_step_right qe _) (by simp), zero_add, p₁, p₂] at main
  have s := h0_add_le qe (v * u) (v' * u)
  have os := on_step qe (Class.bot _) oe (-(v * u))
  generalize step ⊥ E (-(v * u)) = E' at *
  have rank : exc C A ≤ rk E' * exc N A + exc (h.emb C) (B ⊔ E') + dist B (h.emb N ⊓ h.emb A) := by
    grw [← h.emb.exc_apply_apply fc fa, Growth.excess_le_of_indep l (On.indep_compl os (h.on fn on)).symm (On.indep_compl os (h.on fa oa)).symm, h.emb.exc_apply_apply fn fa,
      excess_triangle₄ (h.emb C) (B ⊔ E'), excess_sup_right_le, excess_mono₃ (le_refl B) (inf_le_right (a := h.emb N)), excess_le_dist₂ B, add_assoc]
  have tail : h1 ⊥ E (v * u) / u - h1 ⊥ E (v' * u) / u ≤ (v' - v) * (rk Y + dist E (h.emb Y) - rk E') := by
    have := (abs_le.1 (abs_rk_sub_le E (h.emb Y))).2
    rw [h.emb.rk_eq y] at this
    rw [← sub_div, div_le_iff₀ u0]
    linarith [h0_sub_h1 ⊥ E (v * u), h0_sub_h1 ⊥ E (v' * u), mul_le_mul_of_nonneg_left this (mul_nonneg (sub_nonneg.2 vv) u0.le)]
  refine (mul_le_mul_of_nonneg_left tail (sub_nonneg.2 xv)).trans ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 vv)))
  generalize h0 B _ _ = f at main ⊢
  generalize h0 E ⊤ _ = g at main ⊢
  field_simp
  linarith [mul_le_mul_of_nonneg_left rank (mul_nonneg (sub_nonneg.2 xv) u0.le)]

theorem lower_sub_le (y : 𝓕.Rational (quot Y)) (p : 𝓕.Even P a) (f : Growth.Fills 𝓕 P (quot Y) K σ e) (x0 : 0 ≤ x) (ax : a i ≤ x) (xv : x ≤ v) (vv : v ≤ v')
    (U0 : 0 ≤ U) : (v - x) * (𝓕.corank Y * (𝓕.lower (quot Y) i v - 𝓕.lower (quot Y) i v')) ≤
      (v' - v) * ((v - x) * (1 - 𝓕.corank Y - σ) + (v + U) * e + 𝓕.corank Y * 𝓕.upper (quot Y) i U) := by
  obtain ⟨N, c⟩ := skolem.1 (f.sections.mono fun _ => valued)
  obtain ⟨A, c⟩ := skolem.1 c
  have even : 𝓕.Even (fun n => sys (N n) (A n)) a := p.congr (c.mono fun _ ⟨_, _, h⟩ => h.2.2.2.2.2.2.1.symm)
  obtain ⟨B, b⟩ := even.rational.exists_isBest i
  obtain ⟨E, m⟩ := y.exists_isBest i
  have t (s) {u} (p : 0 ≤ u) : Tendsto (fun n => Norms.tailHt s (E n) ⊤ (u * 𝓕.unit n) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.corank Y * 𝓕.sideTail s (quot Y) i u)) :=
    ((tendsto_corank Y).mul (m.tails s p)).congr' (Eventually.mono y.over fun n o => by
      have := (Sys.over_sys.1 o).2.2
      simp only [← excess_top_eq_one_sub_rank, PHom.map_top]; field_simp)
  have near : Tendsto (fun n => dist (E n) (((𝓕.term n).height i).emb (Y n))) 𝓕.𝒰 (𝓝 (𝓕.corank Y * 0)) :=
    ((tendsto_corank Y).mul m.near).congr' (Eventually.mono y.over fun n o => by
      have := (Sys.over_sys.1 o).2.2
      simp only [← excess_top_eq_one_sub_rank, PHom.map_top, top_inf_eq]; field_simp)
  have z : 𝓕.sideTail true (fun n => sys (N n) (A n)) i x = 0 := (even.upper_eq i x0).trans (by simpa)
  have v0 := x0.trans xv
  refine le_trans (le_of_eq ?_) ((le_of_tendsto_of_tendsto (((t false v0).sub (t false (v0.trans vv))).const_mul (v - x))
    ((((((((tendsto_one_sub_corank Y).sub f.share).add near).add b.near).const_mul (v - x)).add (((near.const_add e).add b.near).const_mul (v + U))).add
      (b.tails true x0) |>.add ((b.near.const_add 1).mul (t true U0))).const_mul (v' - v)) ?_).trans_eq ?_)
  · rw [mul_sub (𝓕.corank Y)]; rfl
  rotate_left
  · simp only [z, mul_zero, add_zero, one_mul]; rfl
  filter_upwards [c, even.over, y.over, b.subq, b.sites, m.subq, m.sites] with n ⟨C, S, ⟨_, _, oy⟩, on, oa, kc, le, val, eP, eK⟩ o o' q ob q' oe
  simp only [← eP, ← eK, Sys.rank_sys, Sys.size_sys, sup_bot_eq, Norms.tailHt, cond, rk_top, Nat.card_unique, Nat.cast_one, mul_one]
  have u := 𝓕.unit_pos n
  exact term _ o (Sys.over_sys.1 o').2.1 kc (le.trans inf_le_left) q q'.1 oy (oe S (Class.top _) oy) on oa (ob _ on oa) val u v0 xv vv U0

theorem lower_le_slack (y : 𝓕.Subsheaf Y) (w0 : 0 < 𝓕.corank Y) (i) (t : 0 < τ) :
    𝓕.corank Y * 𝓕.lower (quot Y) i (4 * τ) ≤ 𝓕.corank Y * 𝓕.lower (quot Y) i (8 * τ) + 4 * 𝓕.slack (𝓕.ruling (i + 1)) Y τ := by
  have r := y.rational w0
  obtain ⟨P, g⟩ := Growth.exists_hasRoots 𝓕 (a := Pi.single i (2 * τ)) (fun j => by rw [Pi.single_apply]; positivity)
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
    (f := fun ε => 𝓕.corank Y * 𝓕.lower (quot Y) i (8 * τ) + 4 * 𝓕.slack (𝓕.ruling (i + 1)) Y τ + 12 * ε) (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsGT t] with ε ⟨ε0, small⟩
  obtain ⟨U, U0, high⟩ := ((eventually_ge_atTop 0).and ((r.tendsto_deg i).eventually_const_le (sub_lt_self _ ε0))).exists
  obtain ⟨T, a, K, σ, e, p, ax, f, e0, count⟩ := exists_fibre (Λ := 6 * τ + U) y.field w0 g (by positivity) (by positivity)
    ((g.even.rational.mul r).hullOver_le_deg i (by positivity)) ε0 t.le
  have := lower_sub_le (i := i) (x := 3 * τ) (v := 4 * τ) (v' := 8 * τ) r p f (by positivity) (by linarith) (by linarith) (by linarith) U0
  rw [deg_mul g.even.rational r, g.even.deg_eq, Pi.single_eq_same] at count
  have u := (mul_le_of_le_one_left (r.upper_nonneg i U0) (corank_le_one (𝓕 := 𝓕) Y)).trans ((r.upper_le_sub i U0).trans (sub_le_comm.1 high))
  rw [slack, dot_ruling_succ, y.degree_chern]
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left (add_le_add count u) t.le]) t

theorem upper_le_slack (y : 𝓕.Subsheaf Y) (w0 : 0 < 𝓕.corank Y) (i) (t : 0 < τ) :
    𝓕.corank Y * 𝓕.upper (quot Y) i (20 * τ) ≤ 5⁻¹ * (𝓕.corank Y * 𝓕.upper (quot Y) i (9 * τ)) + 𝓕.slack (𝓕.ruling (i + 1)) Y τ := by
  have r := y.rational w0
  obtain ⟨P, g⟩ := Growth.exists_hasRoots 𝓕 (a := Pi.single i τ) (fun j => by rw [Pi.single_apply]; positivity)
  have z := g.even.rational.mul r
  have h := z.hullOver_le_upper i (u := τ + 9 * τ) (Λ := 2 * τ) (by positivity) (by positivity)
  grw [g.even.rational.upper_mul r i t.le (by positivity), g.even.upper_eq i t.le, deg_mul g.even.rational r, g.even.deg_eq, show 2 * (τ + 9 * τ) = 20 * τ by ring,
    ← (mul_comm (quot Y) P ▸ incl_mul r.over g.even.over : 𝓕.Incl (quot Y) (P * quot Y)).upper_le r.over z i (by positivity)] at h
  rw [Pi.single_eq_same, sub_self, max_self, zero_add, show ∀ x, 2 * τ * (x / (τ + 9 * τ)) = 5⁻¹ * x from fun _ => by field_simp; ring] at h
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨T, a, K, σ, e, -, -, -, -, count⟩ := exists_fibre y.field w0 g t.le (by positivity) h (half_pos ε0) t.le
  rw [slack, dot_ruling_succ, y.degree_chern]
  linarith

open intervalIntegral in
theorem squares_step {f s : ℝ → ℝ} {α β c d R : ℝ} (hf : AntitoneOn f (.Ici 0)) (hs : AntitoneOn s (.Ici 0)) (sq : SquaresLe s q) (a0 : 0 < α) (b0 : 0 < β)
    (d0 : 0 ≤ d) (h : ∀ τ > 0, f (α * τ) ≤ c * f (β * τ) + d * s τ) (R0 : 0 ≤ R) : α⁻¹ * ∫ u in 0..α * R, f u ≤ c * (β⁻¹ * ∫ u in 0..β * R, f u) + d * (q / 2) := by
  have int {f : ℝ → ℝ} {α : ℝ} (h : AntitoneOn f (.Ici 0)) (p : 0 < α) : IntervalIntegrable (fun τ => f (α * τ)) MeasureTheory.volume 0 R :=
    AntitoneOn.intervalIntegrable (Set.uIcc_of_le R0 ▸ fun _ a _ b l => h (mul_nonneg p.le a.1) (mul_nonneg p.le b.1) (by gcongr))
  have is : IntervalIntegrable s MeasureTheory.volume 0 R := by simpa using int hs one_pos
  have := integral_mono_on_of_le_Ioo R0 (int hf a0) (((int hf b0).const_mul c).add (is.const_mul d)) fun τ t => h τ t.1
  rw [integral_add ((int hf b0).const_mul c) (is.const_mul d), integral_const_mul, integral_const_mul, integral_comp_mul_left f a0.ne',
    integral_comp_mul_left f b0.ne', mul_zero, mul_zero] at this
  exact this.trans (add_le_add le_rfl (by gcongr; linarith [sq R R0]))

open intervalIntegral in
theorem squares_sides (y : 𝓕.Subsheaf Y) (w0 : 0 < 𝓕.corank Y) (i : Fin 2) (h : SquaresLe (𝓕.slack (𝓕.ruling (i + 1)) Y) q) :
    SquaresLe (fun u => 𝓕.corank Y * 𝓕.upper (quot Y) i u) (36 * q) ∧ SquaresLe (fun u => 𝓕.corank Y * 𝓕.lower (quot Y) i u) (32 * q) := by
  have r := y.rational w0
  have hs : AntitoneOn (𝓕.slack (𝓕.ruling (i + 1)) Y) (.Ici 0) := fun _ p _ _ l => slack_anti (by simp) p l Y
  have a : Norms.IsTail fun u => 𝓕.corank Y * 𝓕.upper (quot Y) i u :=
    ⟨fun p => mul_nonneg w0.le (r.upper_nonneg i p), fun p l => mul_le_mul_of_nonneg_left (r.upper_anti i p l) w0.le⟩
  have b : Norms.IsTail fun u => 𝓕.corank Y * 𝓕.lower (quot Y) i u :=
    ⟨fun p => mul_nonneg w0.le (r.lower_nonneg i p), fun p l => mul_le_mul_of_nonneg_left (r.lower_anti i p l) w0.le⟩
  refine ⟨fun R R0 => ?_, fun R R0 => ?_⟩
  · have := squares_step (α := 20) (β := 9) (c := 5⁻¹) (d := 1) (R := R / 20) (fun _ p _ _ => a.anti p) hs h (by simp) (by simp) (by simp)
      (fun τ t => by simpa using upper_le_slack y w0 i t) (by positivity)
    rw [mul_div_cancel₀ R (by simp)] at this
    linarith [integral_mono_interval (a := 0) (b := 9 * (R / 20)) le_rfl (by positivity) (by linarith)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun u p => a.nonneg p.1.le) (a.integrable le_rfl R0)]
  have step (R) (R0 : 0 ≤ R) := squares_step (α := 4) (β := 8) (c := 1) (d := 4) (R := R / 4) (fun _ p _ _ => b.anti p) hs h (by simp) (by simp) (by simp)
    (fun τ t => by simpa using lower_le_slack y w0 i t) (by positivity)
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨U, U0, high⟩ := ((eventually_ge_atTop 0).and ((r.tendsto_deg i).eventually_const_le (sub_lt_self _ (show 0 < ε / 4 / (R + 1) by positivity)))).exists
  replace high := (mul_le_of_le_one_left (r.lower_nonneg i U0) (corank_le_one (𝓕 := 𝓕) Y)).trans ((r.lower_le_sub i U0).trans (sub_le_comm.1 high))
  set f := fun u => 𝓕.corank Y * 𝓕.lower (quot Y) i u
  have iter (m : ℕ) : ∀ R, 0 ≤ R → ∫ u in 0..R, f u ≤ 16 * q + R * f U + 2⁻¹ ^ m * ∫ u in 0..U, f u := by
    induction m with
    | zero =>
      intro R R0
      have q0 : 0 ≤ q := by simpa using h 0 le_rfl
      have l : U ≤ R + U := by linarith
      have l' : R ≤ R + U := by linarith
      linarith [integral_add_adjacent_intervals (b.integrable le_rfl U0) (b.integrable U0 (U0.trans l)), (b.integral_mem U0 l).2, (b.integral_mem R0 l').1,
        integral_add_adjacent_intervals (b.integrable le_rfl R0) (b.integrable R0 (U0.trans l)), mul_nonneg U0 (b.nonneg (U0.trans l))]
    | succ m ih => exact fun R R0 => by have := step R R0; rw [mul_div_cancel₀ R (by simp)] at this; rw [pow_succ]; linarith [ih (8 * (R / 4)) (by positivity)]
  have := ge_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_const _).const_add _) (iter · R R0)
  linarith [(le_div_iff₀ (by positivity)).1 (show f U ≤ _ from high), b.nonneg U0]

end Sheaf

@[irreducible] def stepsConst : ℝ := 68

theorem stepsConst_pos : 0 < stepsConst := by norm_num [stepsConst]

theorem Subsheaf.squaresLe_tilt (y : 𝓕.Subsheaf Y) (i : Fin 2) (h : SquaresLe (𝓕.slack (𝓕.ruling (i + 1)) Y) q) :
    SquaresLe (fun u => 𝓕.corank Y * (𝓕.deg (quot Y) i - 𝓕.tilt (quot Y) i u)) (stepsConst * q) := fun R R0 => by
  obtain w0 | w0 := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
  · simpa [← w0, stepsConst] using h 0 le_rfl
  have r := y.rational w0
  have int {f : ℝ → ℝ} (h : ∀ {u v}, 0 ≤ u → u ≤ v → f v ≤ f u) : IntervalIntegrable (fun u => 𝓕.corank Y * f u) MeasureTheory.volume 0 R :=
    (AntitoneOn.intervalIntegrable (Set.uIcc_of_le R0 ▸ fun _ a _ _ => h a.1)).const_mul _
  have a := int (r.upper_anti i)
  have b := int (r.lower_anti i)
  have := intervalIntegral.integral_mono_on R0 (int (f := fun u => 𝓕.deg (quot Y) i - 𝓕.tilt (quot Y) i u) fun p l => sub_le_sub_left (r.over.tilt_mono i p l) _)
    (a.add b) fun u p => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (r.sub_le_upper_add_lower i p.1) w0.le
  rw [intervalIntegral.integral_add a b] at this
  obtain ⟨a, b⟩ := Sheaf.squares_sides y w0 i h
  rw [stepsConst]
  linarith [a R R0, b R R0]

end
end Maass.Varieties
