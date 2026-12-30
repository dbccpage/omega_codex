import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.UniqueMultiplicity

noncomputable section

namespace SteinbergRankThree.Hodge.Power
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {X : Sys Ω} {m : ℕ → ℕ} {t v ε : ℝ}

variable (V) in
def Keeps (X : Sys Ω) (v : ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), ∀ δ > 0, ∀ η > 0, ∃ r < t, ∀ᶠ s : ℝ in atTop, ∀ m : ℕ, r * s ≤ m → Full V (X ^ m) s η (t ^ 2 * v) δ

variable (V) in
def plain : Family V := .ofUnit V (fun n => (n + 1 : ℕ)) (fun _ => by positivity) (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem tendsto_self (e : ∀ n, m n = 𝓕.unit n) : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 1) := by simp [e, (𝓕.unit_pos _).ne']

variable (V) in
theorem tendsto_plain : Tendsto (fun n => (n + 1 : ℕ) / (plain V).unit n) (plain V).𝒰 (𝓝 1) := tendsto_self fun _ => rfl

theorem nonneg_of_tendsto (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) : 0 ≤ t :=
  ge_of_tendsto' l fun n => div_nonneg (Nat.cast_nonneg _) (𝓕.unit_pos n).le

variable [Complete Ω]

theorem exists_narrow_pow (x : V.Finite X) (e : 0 < ε) : ∃ C, ∀ m : ℕ, V.Narrow (X ^ m) (C * m) ε := by
  obtain ⟨C, h⟩ := x.covered ε e
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  refine ⟨C * (1 + N), fun m => ?_⟩
  obtain rfl | p := m.eq_zero_or_pos
  · simpa using .one le_rfl e.le
  refine .of_mul ?_ (x.over.pow m) (x.over.pow (N * m))
  rw [← pow_add]
  exact .mono ⟨x.over.pow _, h _ (by nlinarith)⟩ (by push_cast; linarith) le_rfl

theorem narrow_pow (x : V.Finite X) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) (e : 0 < ε) :
    ∃ C, ∀ j : ℕ, ∀ᶠ n in 𝓕.𝒰, V.Narrow ((X ^ m n) ^ j) ((C * t + ε) * j * 𝓕.unit n) ε :=
  (exists_narrow_pow x e).imp fun C h j => ((l.const_mul C).eventually_le_const (lt_add_of_pos_right _ e)).mono fun n o => by
    have := 𝓕.unit_pos n
    rw [← pow_mul]
    exact (h _).mono (by push_cast; linear_combination (norm := (apply le_of_eq; field)) (j : ℝ) * 𝓕.unit n * o) le_rfl

theorem rational_pow (x : V.Finite X) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) : 𝓕.Rational fun n => X ^ m n :=
  ⟨.of_forall fun _ => x.over.pow _, fun _ e => let ⟨_, h⟩ := narrow_pow x l e; ⟨_, .of_forall h⟩⟩

theorem null_pow (x : V.Finite X) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 0)) : 𝓕.Null fun n => X ^ m n := fun _ e =>
  let ⟨_, h⟩ := narrow_pow x l e; by simpa using h 1

theorem keeps_low (x : V.Finite X) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) (t0 : 0 < t) :
    Keeps V X ((low 𝓕 fun n => X ^ m n) / t ^ 2) := fun a a0 δ d η w => by
  obtain ⟨r, lt, N, h⟩ := eventually_full (t := a / t) (rational_pow x l) (by positivity) d w
  obtain ⟨b, lo, hi⟩ := exists_between ((lt_div_iff₀ t0).1 lt)
  obtain ⟨n, h, o, p⟩ := (h.and (((l.const_mul r).eventually_lt_const lo).and (l.eventually_const_lt t0))).exists
  have u := 𝓕.unit_pos n
  replace p : 0 < m n := by simpa [u] using p
  refine ⟨b, hi, ?_⟩
  filter_upwards [eventually_ge_atTop (N * 𝓕.unit n), eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (sub_pos.2 o)).eventually_ge_atTop (m n : ℝ)]
    with s big s0 room M le
  have q : (M : ℝ) ≤ m n * ((M / m n : ℕ) + 1) := mod_cast (Nat.lt_mul_div_succ M p).le
  rw [id] at room
  filter_upwards [h s big (M / m n) (by linear_combination (norm := (apply le_of_eq; field)) 𝓕.unit n / m n * (q + le + room)),
    V.pad_over (mul_pos w s0)] with p h o
  have := low_nonneg 𝓕 fun n => X ^ m n
  rw [← pow_mul, div_pow, div_mul_eq_mul_div, mul_div_assoc] at h
  exact h.trans (level_pow_mono x.over (Nat.mul_div_le ..) s0 (by positivity) o)

theorem Keeps.le_hull (h : Keeps V X v) (x : V.Finite X) (v0 : 0 ≤ v) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) :
    t ^ 2 * v ≤ 𝓕.hull (fun n => X ^ m n) (t ^ 2 * v) := Power.le_hull (rational_pow x l).over (by positivity) fun i => by
  obtain ⟨r, lt, h⟩ := h t (nonneg_of_tendsto l) (1 / (i + 1)) (by positivity) (1 / (i + 1)) (by positivity)
  filter_upwards [𝓕.large.eventually h, l.eventually_const_le lt] with n h o
  exact (h _ ((le_div_iff₀ (𝓕.unit_pos n)).1 o)).le (x.over.pow _) (𝓕.unit_pos n) (by positivity) (by positivity)

variable (V) in
def fixedVol (X : Sys Ω) : ℝ := low (plain V) fun n => X ^ (n + 1)

theorem keeps_fixedVol (x : V.Finite X) : Keeps V X (fixedVol V X) := by simpa [fixedVol] using keeps_low x (tendsto_plain V) one_pos

theorem low_pow_eq (x : V.Finite X) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) : (low 𝓕 fun n => X ^ m n) = t ^ 2 * fixedVol V X := by
  obtain rfl | t0 := (nonneg_of_tendsto l).eq_or_lt
  · simpa using (low_mul_null (Rational.one.pow 0) (null_pow x l)).trans (low_pow .one 0)
  refine (le_low_of_hull (rational_pow x l) ((keeps_fixedVol x).le_hull x (low_nonneg ..) l)).antisymm' ((div_le_iff₀' (by positivity)).1 ?_)
  simpa [fixedVol] using le_low_of_hull (rational_pow x (tendsto_plain V))
    ((keeps_low x l t0).le_hull x (div_nonneg (low_nonneg ..) (sq_nonneg t)) (tendsto_plain V))

theorem low_le_hull_pow (x : V.Finite X) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) :
    (low 𝓕 fun n => X ^ m n) ≤ 𝓕.hull (fun n => X ^ m n) (low 𝓕 fun n => X ^ m n) :=
  low_pow_eq x l ▸ (keeps_fixedVol x).le_hull x (low_nonneg ..) l

theorem eventually_padHull_le {Λ c : ℝ} (x : V.Finite X) (l : 0 ≤ Λ) (lt : fixedVol V X < c) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, padHull V (X ^ m) m η Λ ≤ c := by
  by_contra! h
  obtain ⟨φ, mono, pos, h⟩ := exists_subseq (f := fun η m => padHull V (X ^ m) m η Λ) (fun η w => (padHull_compare V w w l).mono fun δ h =>
    (tendsto_natCast_atTop_atTop.eventually h).mono fun m h => h _ (x.over.pow m)) h
  let 𝓕 := ofUnit V (φ ·) (by simpa) (tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop)
  have t := tendsto_self (𝓕 := 𝓕) (m := φ) fun _ => rfl
  linarith [le_hull (c := c) (rational_pow x t).over l fun i => 𝓕.le_atTop ((h i).mono fun _ h => h.le),
    hull_le_low (rational_pow x t) (low_le_hull_pow x t) l, low_pow_eq x t]

theorem hasVolume_fixedVol (x : V.Finite X) : V.HasVolume X (fixedVol V X) := fun Λ l ε e => by
  filter_upwards [eventually_padHull_le x l (lt_add_of_pos_right _ (half_pos e)), eventually_mem_nhdsWithin] with η hi (w : 0 < η)
  obtain ⟨r, r1, lo⟩ := keeps_fixedVol x 1 zero_le_one ε e η w
  filter_upwards [hi, tendsto_natCast_atTop_atTop.eventually (lo.and (eventually_gt_atTop 0))] with m hi ⟨lo, m0⟩
  filter_upwards [eventually_level (c := fixedVol V X + ε) (x.over.pow m) m0 w l (by linarith), lo m (by nlinarith), V.pad_over (mul_pos w m0)]
    with p hi lo o
  have i := isHull_level (x.over.pow m) m0 o
  rw [one_pow, one_mul] at lo
  rw [← level, abs_le]
  obtain o | o := le_total (fixedVol V X) Λ
  · rw [min_eq_left o]; constructor <;> linarith [i.mono (Λ := fixedVol V X) (low_nonneg ..) o]
  · rw [min_eq_right o]; constructor <;> linarith [i.le l, i.le_add l o]

omit [Complete Ω] in
theorem volume_unique {V : Polarised Ω} {v' : ℝ} (h : V.HasVolume X v) (h' : V.HasVolume X v') : v = v' := eq_of_forall_dist_le fun ε e => by
  obtain ⟨Λ, l, a, b⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop v).and (eventually_ge_atTop v'))).exists
  obtain ⟨η, w, h, h'⟩ := (eventually_mem_nhdsWithin.and ((h Λ l _ (half_pos e)).and (h' Λ l _ (half_pos e)))).exists
  obtain ⟨m, p, h, h'⟩ := ((eventually_gt_atTop 0).and (h.and h')).exists
  have := V.pads_neBot (mul_pos w (Nat.cast_pos.2 p))
  obtain ⟨p, h, h'⟩ := (h.and h').exists
  simp only [min_eq_left a, min_eq_left b, Real.dist_eq, abs_le] at h h' ⊢
  constructor <;> linarith

theorem fixedVol_eq (x : V.Finite X) (h : V.HasVolume X v) : fixedVol V X = v := volume_unique (hasVolume_fixedVol x) h

variable (V) in
theorem exists_pad_pow {δ : ℝ} (d : 0 < δ) : ∃ j : ℕ, 0 < j ∧ ∀ᶠ t in atTop, ∀ᶠ p in V.pads t, 1 - δ < padHull V (p.1 ^ j) (t * j) δ 1 := by
  refine ((eventually_gt_atTop 0).and (V.eventually_pad_pow (half_pos d) d)).exists.imp fun j ⟨j0, h⟩ => ⟨j0, ?_⟩
  filter_upwards [(tendsto_id.atTop_mul_const (Nat.cast_pos.2 j0)).eventually h, eventually_gt_atTop 0] with t h t0
  rw [id, mul_div_cancel_right₀ _ (by positivity)] at h
  filter_upwards [h, V.pad_over t0] with p h o
  refine lt_of_lt_of_le (by linarith) (Full.le (δ := δ / 2) (o.1.pow j) (by positivity) d zero_le_one ?_)
  filter_upwards [h, V.pad_over (η := δ * (t * j)) (by positivity)] with q h ⟨_, _⟩
  rwa [level, mul_one, le_div_iff₀' (by positivity)]

variable (𝓕) in
theorem pads_low : ∀ᶠ p in 𝓕.pads 𝓕.unit, (𝓕.Rational fun n => (p n).1) ∧ 1 ≤ low 𝓕 fun n => (p n).1 := by
  obtain ⟨C, c⟩ := V.pad_width
  choose j j0 h using fun i : ℕ => exists_pad_pow V (δ := 1 / (i + 1)) (by positivity)
  filter_upwards [pads_of_eventually (.of_forall fun n => c _ (𝓕.unit_pos n)),
    eventually_countable_forall.2 fun i => pads_of_eventually (𝓕.large.eventually (h i))] with p w h
  have r := Rational.of_width (w.mono fun _ h => h.1)
  exact ⟨r, le_low_of_frequently r zero_le_one (tendsto_widths.frequently (.of_forall fun i => ⟨j i, j0 i, h i⟩))⟩

end SteinbergRankThree.Hodge.Power
