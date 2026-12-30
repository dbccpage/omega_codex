import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.StableHull
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.PaddedHull
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Domination

noncomputable section

namespace SteinbergRankThree.Hodge.Power
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓢} (𝓕 : Family V 𝓢) {X Y M : ℕ → Sys Ω} {u δ η s Λ c C : ℝ}

def Above (X : ℕ → Sys Ω) (u : ℝ) : Prop := 0 ≤ u ∧ ∀ δ > 0, ∀ η > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, Full V (X n ^ j) (𝓕.unit n * j) η u δ

def low (X : ℕ → Sys Ω) : ℝ := sSup {u | Above 𝓕 X u}

theorem low_nonneg (X) : 0 ≤ low 𝓕 X := Real.sSup_nonneg fun _ h => h.1

theorem unit_mul_pos (n) {j : ℕ} (p : 0 < j) : 0 < 𝓕.unit n * j := mul_pos (𝓕.unit_pos n) (by positivity)

variable {𝓕}

theorem tendsto_padHull (x : 𝓕.Over X) (w : 0 < η) (l : 0 ≤ Λ) : Tendsto (fun n => padHull V (X n) (𝓕.unit n) η Λ) 𝓕.𝒰 (𝓝 (𝓕.hullAt X η Λ)) :=
  tendsto_limsup_term x.sourced w l

theorem Above.le (h : Above 𝓕 X u) (x : ∃ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, V.Narrow (X n ^ j) (C * j * 𝓕.unit n) (1 / 4)) : u ≤ 32 * C ^ 2 := by
  obtain rfl | u0 := h.1.eq_or_lt
  · positivity
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ : ℝ => 2 * δ + 2 * (δ + 4 * C) ^ 2)
    ((Continuous.tendsto' (by fun_prop) _ _ (by ring)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun δ d => ?_)
  obtain ⟨j, x, h, p⟩ := (x.and_eventually ((h.2 δ d δ d).and (eventually_gt_atTop 0))).exists
  obtain ⟨n, x, h⟩ := (x.and h).exists
  linarith [h.le x.1 (unit_mul_pos 𝓕 n p) d u0.le, padHull_le_of_narrow (c := C) (x.mono (by linarith) le_rfl) (unit_mul_pos 𝓕 n p) d u0]

theorem Above.le_low (h : Above 𝓕 X u) (x : 𝓕.Rational X) : u ≤ low 𝓕 X :=
  let ⟨_, c⟩ := x.narrow (1 / 4) (by simp); le_csSup ⟨_, fun _ h => Above.le h c.frequently⟩ h

theorem full_of_lt (x : 𝓕.Over X) (s0 : 0 < s) (u0 : 0 ≤ u) (d : 0 < δ) (w : 0 < η) (lt : (u - δ) * s ^ 2 < low 𝓕 X) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, Full V (X n ^ j) (𝓕.unit n * j * s) η u δ := by
  have z : Above 𝓕 X 0 := ⟨le_rfl, fun δ d η w => (eventually_gt_atTop 0).mono fun j p => Eventually.mono x fun n x =>
    (level_mem (x.pow j) (unit_mul_pos 𝓕 n p) w le_rfl).mono fun _ h => by linarith [h.1]⟩
  obtain ⟨v, h : Above 𝓕 X v, lt⟩ := exists_lt_of_lt_csSup ⟨0, z⟩ lt
  filter_upwards [h.2 _ (lt_min (mul_pos d (pow_pos s0 2)) (sub_pos.2 lt)) _ (mul_pos w s0), eventually_gt_atTop 0] with j f p
  filter_upwards [f, x] with n f x
  exact (full_mul s0).2 (f.mono (x.pow j) (unit_mul_pos 𝓕 n p) (mul_pos w s0) h.1 (by positivity) (min_le_left ..) (by grw [min_le_right]; linarith))

theorem above_low (x : 𝓕.Over X) : Above 𝓕 X (low 𝓕 X) :=
  ⟨low_nonneg .., fun δ d η w => by simpa using full_of_lt x one_pos (low_nonneg 𝓕 X) d w (by simpa)⟩

theorem tendsto_widths : Tendsto (fun i : ℕ => 1 / (i + 1 : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩

variable [Complete Ω]

theorem le_hull (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : ∀ i : ℕ, ∀ᶠ n in 𝓕.𝒰, c - 1 / (i + 1) ≤ padHull V (X n) (𝓕.unit n) (1 / (i + 1)) Λ) :
    c ≤ 𝓕.hull X Λ := by
  simpa using le_of_tendsto_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub c) ((tendsto_hullAt x.sourced l).comp tendsto_widths)
    fun i => ge_of_tendsto (tendsto_padHull x Nat.one_div_pos_of_nat l) (h i)

theorem full_of_power {ε : ℝ} (x : 𝓕.Rational X) (u0 : 0 ≤ u) (e : 0 < ε) (w : 0 < η)
    (h : ∃ᶠ δ in 𝓝[>] 0, ∃ j : ℕ, 0 < j ∧ ∀ᶠ n in 𝓕.𝒰, u - δ < padHull V (X n ^ j) (𝓕.unit n * j) δ u) :
    ∃ N, ∀ᶠ n in 𝓕.𝒰, ∀ s ≥ N * 𝓕.unit n, ∀ m : ℕ, s ≤ 𝓕.unit n * m → Full V (X n ^ m) s η u ε := by
  have := 𝓕.scales
  obtain ⟨δ, ⟨i, i0, h⟩, p, d⟩ := (h.and_eventually ((persist V e u0 w 𝓢).and eventually_mem_nhdsWithin)).exists
  obtain ⟨C, c⟩ := (x.pow i).exists_narrow d
  obtain ⟨N, p⟩ := p (C / i)
  use N * i
  filter_upwards [𝓕.large.eventually (V.scale_mul (Nat.cast_pos.2 i0) p), c, h, x.over] with n p c h x s l m o
  exact p _ i x (c.mono (le_of_eq (by field)) le_rfl) h s (by linarith) m (by linear_combination (i : ℝ) * o)

theorem le_low_of_frequently (x : 𝓕.Rational X) (u0 : 0 ≤ u)
    (h : ∃ᶠ δ in 𝓝[>] 0, ∃ j : ℕ, 0 < j ∧ ∀ᶠ n in 𝓕.𝒰, u - δ < padHull V (X n ^ j) (𝓕.unit n * j) δ u) : u ≤ low 𝓕 X := by
  refine Above.le_low ⟨u0, fun ε e η w => ?_⟩ x
  obtain ⟨N, h⟩ := full_of_power x u0 e w h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop N] with j l
  exact h.mono fun n h => h _ (by nlinarith [𝓕.unit_pos n]) j le_rfl

theorem le_low_of_power (x : 𝓕.Rational X) (u0 : 0 ≤ u)
    (h : ∀ δ > 0, ∃ j : ℕ, 0 < j ∧ ∀ᶠ n in 𝓕.𝒰, u - δ < padHull V (X n ^ j) (𝓕.unit n * j) δ u) : u ≤ low 𝓕 X :=
  le_low_of_frequently x u0 (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) h).frequently

theorem eventually_full {t : ℝ} (x : 𝓕.Rational X) (t0 : 0 ≤ t) (d : 0 < δ) (w : 0 < η) :
    ∃ r < t, ∃ N, ∀ᶠ n in 𝓕.𝒰, ∀ s ≥ N * 𝓕.unit n, ∀ m : ℕ, r * s ≤ 𝓕.unit n * m → Full V (X n ^ m) s η (t ^ 2 * low 𝓕 X) δ := by
  obtain rfl | t0 := t0.eq_or_lt
  · exact ⟨-1, by simp, 1, Eventually.mono x.over fun n x s l m _ => (level_mem (Λ := 0 ^ 2 * low 𝓕 X) (x.pow m) (by linarith [𝓕.unit_pos n]) w
      (by simp)).mono fun _ h => by linarith [h.1]⟩
  have u0 := low_nonneg 𝓕 X
  obtain ⟨r, near, r0, lt⟩ := ((((show Continuous fun r : ℝ => r ^ 2 * low 𝓕 X by fun_prop).continuousWithinAt (s := .Iio t) (x := t)).eventually_const_le
    (sub_lt_self _ (half_pos d))).and (Ioo_mem_nhdsLT t0)).exists
  obtain ⟨N, h⟩ := full_of_power (ε := δ / 2 / r ^ 2) (η := η / r) x u0 (by positivity) (by positivity) <| Eventually.frequently <|
    eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => ((eventually_gt_atTop 0).and ((above_low x.over).2 _ (half_pos d) δ d)).exists.imp
      fun j ⟨p, h⟩ => ⟨p, (h.and x.over).mono fun n h => by linarith [h.1.le (h.2.pow j) (unit_mul_pos 𝓕 n p) d u0]⟩
  refine ⟨r, lt, max (N / r) 1, (h.and x.over).mono fun n ⟨h, x⟩ s l m o => ?_⟩
  have := 𝓕.unit_pos n
  replace h := h (s * r) (by grw [l, ← le_max_left]; exact le_of_eq (by field)) m (by linarith)
  rw [full_mul r0, div_mul_cancel₀ _ r0.ne', div_mul_cancel₀ _ (by positivity)] at h
  exact h.mono (x.pow m) (lt_of_lt_of_le (by positivity) l) w (by positivity) (by positivity) (by linarith) (by linarith)

theorem le_low_of_hull (x : 𝓕.Rational X) (h : u ≤ 𝓕.hull X u) : u ≤ low 𝓕 X := by
  obtain u0 | u0 := le_total u 0
  · exact u0.trans (low_nonneg ..)
  refine le_low_of_power x u0 fun δ d => ⟨1, one_pos, ?_⟩
  simpa using (tendsto_padHull x.over d u0).eventually_const_lt (u := u - δ) (by linarith [hull_le_hullAt x.over.sourced d u0])

theorem le_low (x : 𝓕.Rational X) (u0 : 0 ≤ u) (h : ∀ δ > 0, ∃ (Y : _) (m : ℕ), 𝓕.Over Y ∧ 0 < m ∧ u * m ^ 2 ≤ low 𝓕 Y ∧
    ∃ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∃ Z, V.Narrow Z (δ * (𝓕.unit n * j * m)) δ ∧ Sys.Covers V.const δ ((X n ^ m) ^ j * Z) (Y n ^ j)) :
    u ≤ low 𝓕 X := le_low_of_power x u0 fun ε e => by
  have := 𝓕.scales
  have e3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, a, d, d1⟩ := ((padHull_absorb V e3 e u0 𝓢).and (Ioc_mem_nhdsGT e3)).exists
  obtain ⟨Y, m, y, m0, l, h⟩ := h δ d
  obtain ⟨j, h, f, j0⟩ := (h.and_eventually ((full_of_lt (s := m) y (by positivity) u0 d d (l.trans_lt' (by gcongr; linarith))).and
    (eventually_gt_atTop 0))).exists
  replace a := V.scale_mul (Nat.cast_pos.2 j0) (V.scale_mul (Nat.cast_pos.2 m0) (a.and (V.scale_pos _)))
  refine ⟨j * m, by positivity, ?_⟩
  filter_upwards [h, f, 𝓕.large.eventually a, x.over, y] with n ⟨Z, z, c⟩ f ⟨a, t⟩ x y
  rw [Nat.cast_mul, ← mul_assoc, pow_mul']
  linarith [a _ _ Z ((x.pow m).pow j) (y.pow j) z c, f.le (y.pow j) t d u0]

theorem low_le_of_dominates (h : 𝓕.Dominates X Y) (x : 𝓕.Rational X) (y : 𝓕.Over Y) : low 𝓕 Y ≤ low 𝓕 X :=
  le_low x (low_nonneg ..) fun δ d => ⟨Y, 1, y, one_pos, by simp, (h δ d).frequently.mono fun _ h => h.mono fun n h =>
    have := 𝓕.unit_pos n; ⟨1, .one (by positivity) d.le, by simpa⟩⟩

theorem low_le_of_covers (h : 𝓕.Covers X Y) (x : 𝓕.Rational X) (y : 𝓕.Over Y) : low 𝓕 Y ≤ low 𝓕 X :=
  low_le_of_dominates (h.dominates x.over y) x y

theorem low_le_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : low 𝓕 X ≤ low 𝓕 (X * Y) := low_le_of_covers (covers_mul x.over y.over) (x.mul y) x.over

theorem low_mul_null (x : 𝓕.Rational X) (y : 𝓕.Null Y) : low 𝓕 (X * Y) = low 𝓕 X := by
  refine (low_le_mul x y.rational).antisymm' (le_low x (low_nonneg ..) fun δ d => ⟨X * Y, 1, x.over.mul y.over, one_pos, by simp, ?_⟩)
  refine (eventually_ge_atTop 1).frequently.mono fun j p => (y.pow j δ d).mono fun n h => ⟨_, h.mono ?_ le_rfl, ?_⟩
  · simpa [d, 𝓕.unit_pos n]
  · simpa [mul_pow] using (Sys.Covers.refl _ _).mono d.le

theorem low_pow (x : 𝓕.Rational X) (m : ℕ) : low 𝓕 (X ^ m) = m ^ 2 * low 𝓕 X := by
  obtain rfl | m0 := m.eq_zero_or_pos
  · simpa using (low_nonneg 𝓕 1).antisymm' (by
      simpa using (above_low (𝓕 := 𝓕) .one).le (C := 0) (.of_forall fun j => .of_forall fun n => by simpa using .one le_rfl (by simp)))
  have := low_nonneg 𝓕 X
  have := low_nonneg 𝓕 (X ^ m)
  refine le_antisymm ((div_le_iff₀' (by positivity)).1 (le_low x (by positivity) fun δ d => ⟨X ^ m, m, x.over.pow m, m0, le_of_eq (by field), ?_⟩))
    (Above.le_low ⟨by positivity, fun δ d η w => ?_⟩ (x.pow m))
  · exact .of_forall fun j => .of_forall fun n => have := 𝓕.unit_pos n; ⟨1, .one (by positivity) d.le, by simpa using (Sys.Covers.refl _ _).mono d.le⟩
  filter_upwards [(tendsto_id.atTop_mul_const' m0).eventually ((above_low x.over).2 (δ / m ^ 2) (by positivity) (η / m) (by positivity))] with j h
  filter_upwards [h] with n h
  rw [id, Nat.cast_mul, ← mul_assoc, full_mul (by positivity), pow_mul'] at h
  simpa [m0.ne', mul_comm (low 𝓕 X)] using h

theorem tendsto_low (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : Tendsto (fun j : ℕ => low 𝓕 (X ^ j * Y) / j ^ 2) atTop (𝓝 (low 𝓕 X)) := by
  refine tendsto_order.2 ⟨fun u l => (eventually_gt_atTop 0).mono fun j p => l.trans_le ?_, fun u l => ?_⟩
  · rw [le_div_iff₀' (by positivity), ← low_pow x]; exact low_le_mul (x.pow j) y
  by_contra! h
  refine l.not_ge (le_low x ((low_nonneg ..).trans l.le) fun δ d => ?_)
  obtain ⟨C, c⟩ := y.narrow δ d
  obtain ⟨m, h, p, l⟩ := (h.and_eventually ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop d).eventually_ge_atTop C))).exists
  refine ⟨_, m, ((x.pow m).mul y).over, p, (le_div_iff₀ (by positivity)).1 h, c.frequently.mono fun j c => c.mono fun n c => ?_⟩
  have := 𝓕.unit_pos n
  exact ⟨_, c.mono (by linear_combination (j : ℝ) * 𝓕.unit n * l) le_rfl, by simpa [mul_pow] using (Sys.Covers.refl _ _).mono d.le⟩

theorem low_le_of_outweighs {α : Type} {s : Finset α} {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) (r : ∀ a ∈ s, 𝓕.Rational (X a))
    (m : 𝓕.Rational M) {e e' : α → ℕ} {t : ℝ} (t0 : 0 ≤ t) (l : ∀ a ∈ s, e' a + t * c a ≤ e a) :
    low 𝓕 (M * ∏ a ∈ s, X a ^ e' a) ≤ low 𝓕 (M * ∏ a ∈ s, X a ^ e a) := by
  have x (e : α → ℕ) : 𝓕.Rational (M * ∏ a ∈ s, X a ^ e a) := m.mul (.prod fun a i => (r a i).pow _)
  refine ge_of_tendsto (tendsto_low (x e) (.prod r)) ((eventually_gt_atTop 0).mono fun j p => ?_)
  rw [le_div_iff₀' (by positivity), ← low_pow (x e')]
  refine low_le_of_dominates ?_ (((x e).pow j).mul (.prod r)) ((x e').pow j).over
  simpa only [pow_succ, pow_mul, Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, mul_assoc] using
    (h.dominates (fun a i => (r a i).over) (e := (e · * j + 1)) (e' := (e' · * j)) (t := t * j) (by positivity) fun a i =>
      .inr (by push_cast; linear_combination (j : ℝ) * l a i)).mul_left (m.over.pow j)

theorem slow_low_le_hull (x : 𝓕.Over X) : ∀ᶠ k in 𝓕.slow, low 𝓕 X ≤ (𝓕.scale k).hull (fun n => X n ^ k n) (low 𝓕 X) := by
  filter_upwards [slow_pos, eventually_countable_forall.2 fun i : ℕ =>
    slow_of_eventually ((above_low x).2 (1 / (i + 1)) (by positivity) (1 / (i + 1)) (by positivity))] with k p h
  refine le_hull (𝓕 := 𝓕.scale k) (x.pows k) (low_nonneg ..) fun i => ((h i).and x).mono fun n ⟨h, x⟩ => ?_
  rw [unit_scale _ p]
  exact h.le (x.pow _) (unit_mul_pos 𝓕 n (p n)) (by positivity) (low_nonneg ..)

theorem slow_low (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, low (𝓕.scale k) (fun n => X n ^ k n) = low 𝓕 X := by
  suffices ∀ᶠ k in 𝓕.slow, ∀ ε > 0, low (𝓕.scale k) (fun n => X n ^ k n) ≤ low 𝓕 X + ε by
    filter_upwards [this, x.up, slow_low_le_hull x.over] with k h r l using (le_of_forall_pos_le_add h).antisymm (le_low_of_hull r l)
  refine slow_forall_pos (fun ε e => ?_) fun _ _ _ _ _ _ => by linarith
  have u0 := add_nonneg (low_nonneg 𝓕 X) e.le
  have h := mt (le_low_of_power x u0) (by simpa)
  simp only [not_forall, not_exists, not_and, ← Ultrafilter.eventually_not, not_lt] at h
  obtain ⟨δ, d, h⟩ := h
  filter_upwards [slow_pos, eventually_countable_forall.2 fun j : ℕ+ =>
    slow_of_eventually ((eventually_gt_atTop 0).mono fun m p => h (m * j) (Nat.mul_pos p j.2))] with k p h
  by_contra! lt
  obtain ⟨j, f, j0⟩ := ((full_of_lt (𝓕 := 𝓕.scale k) (x.over.pows k) one_pos u0 (half_pos d) d (by linarith)).and (eventually_gt_atTop 0)).exists
  obtain ⟨n, h, f, x⟩ := ((h ⟨j, j0⟩).and (f.and x.over)).exists
  rw [mul_one] at f
  replace f := f.le ((x.pow _).pow j) (unit_mul_pos _ n j0) d u0
  rw [unit_scale _ p] at f
  rw [PNat.mk_coe, pow_mul, Nat.cast_mul, ← mul_assoc] at h
  linarith

end SteinbergRankThree.Hodge.Power
