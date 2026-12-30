import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.ExponentialMoments.RationalBox
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.WallProducts
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.BogomolovInequality

namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Roofs RankTwoForms RankTwoForms.Surf RankTwoForms.Descent Filter Topology Truth

theorem eventually_isNearlyBox {k : Lin} [Tensor k] [Complete k] {S : Surf k} {u B} {M ε : ℝ} (T : (S.V.family.scale u).Pad)
    (box : (S.V.family.scale u).Box B fun _ => M) (m0 : 0 < M) (e0 : 0 < ε) (thin : ∀ i, T.width i ≤ ε * M)
    (few : (S.V.family.scale u).hullIn (T.sys * B) T.κ (M ^ 2 / ε) < (1 + ε) * M ^ 2) :
    ∀ᶠ n in hyperfilter ℕ, IsNearlyBox S (T.sys n * B n) (M ^ 2 * T.κ n) ((2 + 3 * ε) * M * (S.V.family.scale u).unit n) ε := by
  have o := T.over.mul box.even.over
  have pos : 0 < ε * M ^ 2 := by positivity
  have full : (S.V.family.scale u).hull B (M ^ 2) = M ^ 2 := by simp [box.hull_eq (sq_nonneg M)]
  have many : (1 - ε) * M ^ 2 < (S.V.family.scale u).hullIn (T.sys * B) T.κ (M ^ 2) := by linarith [T.isPad.hull_le box.even.over (sq_nonneg M)]
  have cheap : ∀ᶠ n in hyperfilter ℕ, ∀ c h : ℝ, 0 ≤ c → 0 ≤ h →
      HasSmallHeightSubsystem (T.sys n * B n) ((1, 0) : S.SystemClass₂) (c * (M ^ 2 * T.κ n)) (3 * ε) (h * ((2 + 3 * ε) * M * (S.V.family.scale u).unit n)) → 1 - 6 * ε ≤ c + h := by
    by_contra! no
    obtain ⟨c, no⟩ := no.choice
    have mem : ∀ᶠ n in (S.V.family.scale u).𝒰, c n ∈ Set.Icc 0 (1 - 6 * ε) := no.mono fun n ⟨h, a, b, _, l⟩ => ⟨a, by linarith⟩
    obtain ⟨lo, hi⟩ := Varieties.lim_mem _ mem
    have t := Varieties.tendsto_lim _ mem
    generalize (S.V.family.scale u).lim c = d at *
    have h0 : 0 ≤ 1 - 11 / 2 * ε - d := by linarith
    have := hull_le_of_small_height (c := (d + ε / 2) * M ^ 2) (η := 3 * ε) (h := (1 - 11 / 2 * ε - d) * ((2 + 3 * ε) * M)) T.isPad box.even.over m0.le (by positivity) (by
      filter_upwards [no, t (Icc_mem_nhds (a := d - ε / 2) (b := d + ε / 2) (by linarith) (by linarith))]
        with n ⟨h, _, _, ⟨Q, N, A, C, Y, q, z, eq, const, l, y, l', corank, move, size, height⟩, lt⟩ ⟨lo, hi⟩
      have := T.κ_pos n; have := exc_nonneg N A; have := (S.V.family.scale u).unit_pos n
      exact ⟨Q, N, A, C, Y, q, z, eq, const, l, y, l', by grw [corank, hi]; linarith, move, size,
        by grw [height, show h ≤ 1 - 11 / 2 * ε - d by linarith]; linarith⟩)
    linarith [mul_pos e0 pos, mul_nonneg lo pos.le]
  filter_upwards [o, cheap, (Varieties.tendsto_hullIn o T.κ_pos (by positivity)).eventually_lt_const few,
    (Varieties.tendsto_hullIn o T.κ_pos (sq_nonneg M)).eventually_const_le many,
    Cut.eventually_gentle_scale (S := S) (u := u) (N := fun n => (T.sys n * B n).source) (A := fun n => (T.sys n * B n).kernel) (a := T.width + fun _ => M)
      (α := ε * M + M) (ν := (2 + 3 * ε) * M) (by simp only [Sys.sys_source]; exact T.even.mul box.even) (fun i => by simpa using thin i) (by positivity)
      (by linarith [mul_pos e0 m0]) e0] with n o cheap few many ⟨B, gentle⟩
  rw [div_lt_iff₀ (T.κ_pos n), div_mul_eq_mul_div, mul_assoc] at few
  rw [le_div_iff₀ (T.κ_pos n), mul_assoc] at many
  exact ⟨o, few, many, ⟨_, _, B, Sys.sys_source _, gentle⟩, cheap _ _⟩

theorem Blade.mono {K F : RankTwoForms.Ground} {e : K.Hom F} {V t m m' m₂} (l : m ≤ m') : Blade e V t m m₂ → Blade e V t m' m₂ := by
  unfold Blade; gcongr; exact rk_nonneg _

theorem exists_exponentialMomentBound_of_le_box : ∃ c : ℝ, ∀ {K F : RankTwoForms.Ground} (e : K.Hom F) {u X B R} {M ε b : ℝ}, letI 𝓕 := F.S.V.family.scale u; letI μ := (2 + 3 * ε) * M
    (∀ n, 0 < u n) → (K.S.V.family.scale u).Box B (fun _ => M) → 𝓕.Incl X R → 𝓕.Incl (e.change.toChange.family.sys B) R → 𝓕.Over X → 𝓕.Over R →
    0 < M → ε ∈ Set.Ioc 0 (1 / 12) → b ∈ Set.Icc 0 1 → 2 * (ε * μ) ≤ 1 → 𝓕.hull R (M ^ 2 / ε) < (1 + ε) * M ^ 2 → b * M ^ 2 ≤ 𝓕.hull X (M ^ 2) →
      ∀ᶠ T : (K.S.V.family.scale u).Pad in (K.S.V.family.scale u).late .univ, ∀ᶠ n in hyperfilter ℕ, letI V := e.change.toChange.sys (T.sys n) * X n
        Blade e V (ε / u n) (Real.exp (-(1 + ε * μ * gain c b (ε * μ) ε) * V.rank)) (Real.exp (6 * V.rank)) := by
  obtain ⟨c, blade⟩ := exponentialMomentBound_of_roof
  refine ⟨c, fun {K F} e u X B R M ε b u0 box i j o r m0 ⟨e0, e1⟩ mem t1 few many => ?_⟩
  let g := e.change.toChange.family.scale u
  have l : 0 ≤ M ^ 2 / ε := by positivity
  have pos : 0 < ε * M ^ 2 := by positivity
  filter_upwards [g.eventually_isPad₂ _, (Jets.tendsto_hullIn_map g r l).eventually_lt_const few, Varieties.eventually_width_le_of_mem _ (mul_pos e0 m0),
    (Change.tendsto_hullIn_hull box.even.over l).eventually_lt_const (u := (1 + ε) * M ^ 2) (by grw [box.hull_eq l, min_le_left, Fin.prod_univ_two]; linarith)]
    with T pad few thin few'
  have t := pad.box.even.over
  replace many : (b - ε) * M ^ 2 < (F.S.V.family.scale u).hullIn (g.sys T.sys * X) T.κ (M ^ 2) := by linarith [pad.hull_le o (sq_nonneg M)]
  filter_upwards [eventually_isNearlyBox T box m0 e0 (fun i => thin i (by simp)) few', i.mul_left t ε e0, j.mul_left t ε e0, t.mul o, t.mul r,
    g.sys_mul T.over box.even.over, (Varieties.tendsto_hullIn (t.mul r) T.κ_pos l).eventually_lt_const few,
    (Varieties.tendsto_hullIn (t.mul o) T.κ_pos (sq_nonneg M)).eventually_const_le many] with n x i j v r mul few many
  have k0 := T.κ_pos n
  have := u0 n
  replace j : Sys.Incl F.S.V.const ε (g.sys (T.sys * B) n) ((g.sys T.sys * R) n) := by rw [mul]; exact j
  rw [Varieties.unit_scale _ u0, Variety.family_unit, one_mul] at x
  rw [div_lt_iff₀ k0, div_mul_eq_mul_div, mul_assoc] at few
  rw [le_div_iff₀ k0, mul_assoc] at many
  have eq : ε / u n * ((2 + 3 * ε) * M * u n) = ε * ((2 + 3 * ε) * M) := by field_simp
  rw [← eq]
  exact blade e x i j v r ⟨e0, e1⟩ (by positivity) (by positivity) mem (by positivity) (by linarith) few many

theorem settled_blade : ∃ c : ℝ, ∀ {K F : RankTwoForms.Ground} (e : K.Hom F) {Z} {M ν : ℝ}, F.S.Fixed Z → 0 < M → F.S.cls Z ≼ M • (1, 0) →
    ν < 2 * M - c * (2 * M ^ 2 - dot (F.S.cls Z) (F.S.cls Z)) / M → ∃ t > (0 : ℝ), ∀ᶠ k in iteratedSlowFilter (hyperfilter ℕ : Filter ℕ), ∀ δ > (0 : ℝ), ∃ T a C,
      (K.S.V.family.scale k).Even T a ∧ (∀ i, a i ∈ Set.Ioc 0 δ) ∧ ∀ᶠ n in hyperfilter ℕ, letI V := e.change.toChange.sys (T n) * Z ^ k n
        Blade e V (t / k n) (Real.exp (-(1 + t * ν) * V.rank)) (Real.exp (C * V.rank)) := by
  obtain ⟨c, blade⟩ := exists_exponentialMomentBound_of_le_box
  refine ⟨c, fun {K F} e Z M ν z m0 le lt => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, dot (F.S.cls Z) (F.S.cls Z) = b * M ^ 2 * 2 := ⟨dot (F.S.cls Z) (F.S.cls Z) / M ^ 2 / 2, by field_simp⟩
  have sq := pow_pos m0 2
  have b0 : 0 ≤ b := by nlinarith only [(nef_cls (S := F.S) Z).dot_nonneg (nef_cls Z), hb, sq]
  have b1 : b ≤ 1 := by
    have := le.dot (nef_cls Z)
    grw [dot_smul_right, dot_rulings_right, Pi.one_apply, Pi.one_apply, le.fst, le.fst, hb] at this
    simp at this; nlinarith only [this, sq]
  obtain ⟨ε, e0, e1, t1, lt⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 12 by norm_num)).and
    ((ContinuousAt.eventually_lt (f := fun ε : ℝ => 2 * (ε * ((2 + 3 * ε) * M))) (g := fun _ => 1) (by fun_prop) (by fun_prop) (by simp)).and
      (ContinuousAt.eventually_lt (f := fun _ => ν) (g := fun ε : ℝ => (2 + 3 * ε) * M * gain c b (ε * ((2 + 3 * ε) * M)) ε) (by fun_prop)
        (by unfold gain; fun_prop) (lt.trans_eq (by simp [gain, hb]; field_simp))))).exists_gt
  have pos := mul_pos e0 sq
  let g := e.change.toChange.family
  obtain ⟨B, box⟩ := K.S.V.family.exists_box (a := fun _ => M) fun _ => m0.le
  have y := (g.box box).even.rational
  have prec : F.S.V.family.Precedes (fun _ => Z) (g.sys B) := precedes_of_le (ε := -M) z .one (le.congr (by ext <;> simp; ring)) z y (by
    rw [cls_box (g.box box), ← Pi.one_def, Varieties.cls_one]; module)
  refine ⟨ε, e0, ?_⟩
  have slow := (slow_pos (l := (hyperfilter ℕ : Filter ℕ))).and (Eventually.and (f := Maass.slow (hyperfilter ℕ : Filter ℕ))
    (Varieties.hull_slow (𝓕 := F.S.V.family) z) (box.slow (𝓕 := K.S.V.family)))
  refine ((iteratedSlowFilter_of_slow slow).and (eventually_cuts_of_precedes prec z.over y pos :)).mono fun u h δ d0 => ?_
  obtain ⟨⟨u0, many, box'⟩, roof⟩ := h
  obtain ⟨R, a, r, i, j, -, few⟩ := roof
  rw [vol_box (g.box box), ← one_add_mul] at few
  rw [Varieties.volume_eq_vol (.cls _), Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls, hb, mul_div_cancel_right₀ _ two_ne_zero] at many
  obtain ⟨T, blade, thin⟩ := ((blade e (X := fun n => Z ^ u n) (R := R) u0 box' i (fun η p => by
    filter_upwards [j η p, g.sys_pows box.even.over u] with n j eq; rw [eq]; exact j) (z.over.pows u) r.over m0 ⟨e0, e1⟩ ⟨b0, b1⟩ t1.le (few _ (by positivity))
      ((many _ sq.le).trans (min_eq_left (mul_le_of_le_one_left sq.le b1))).ge).and (Varieties.eventually_width_le_of_mem _ d0)).exists
  refine ⟨T.sys, _, 6, T.even, fun i => ⟨T.isPad.pos i, thin i (by simp)⟩, blade.mono fun n => Blade.mono ?_⟩
  rw [mul_assoc ε]
  gcongr; exact Sys.rank_nonneg _

end SteinbergRankThree.Descent.Walls
