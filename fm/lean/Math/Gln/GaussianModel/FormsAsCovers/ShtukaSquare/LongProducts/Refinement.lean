import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.AbstractHulls

noncomputable section

namespace FormsAsCovers.Blur.Long
open Filter Topology HullFunction

structure Ruled (S : Type) [CommMonoid S] (d : ℕ) where
  h : HullFunction S
  F : ℕ → S
  W : S
  pos : 0 < d
  vol : ℝ
  vol_pos : 0 < vol
  prod : ∏ i ∈ .range d, F i = W
  dvd (i) : F i ∣ W
  concave (i) (j : ℕ) : h.Concave (F i ^ j)
  cube {j : ℕ} {Λ} : 0 < j → 0 ≤ Λ → h (W ^ j) Λ = min (vol * j ^ d) Λ
  𝒱 : Ultrafilter ℕ
  late : (𝒱 : Filter ℕ) ≤ atTop

variable {S : Type} [CommMonoid S] {α : Type*} {d e : ℕ} {s t Λ ε c : ℝ}

def ray (X : S) (t : ℝ) (m : ℕ) : S := X ^ ⌈t * m⌉₊

@[simp] theorem ray_zero (X : S) : ray X 0 = 1 := by ext; simp [ray]
@[simp] theorem one_ray (t) : ray (1 : S) t = 1 := by ext; simp [ray]
@[simp] theorem ray_one (X : S) (m) : ray X 1 m = X ^ m := by simp [ray]
theorem ray_mul (X Y : S) (t) : ray (X * Y) t = ray X t * ray Y t := by ext; simp [ray, mul_pow]
theorem ray_nat (X : S) (j : ℕ) : ray X j = ray X 1 ^ j := by ext m; rw [ray, ← Nat.cast_mul, Nat.ceil_natCast]; simp [pow_mul']
theorem pi_dvd {X Y : ℕ → S} (h : ∀ m, X m ∣ Y m) : X ∣ Y := by choose Z e using h; exact ⟨Z, funext e⟩
theorem ray_dvd (X : S) (l : s ≤ t) : ray X s ∣ ray X t := pi_dvd fun m => pow_dvd_pow _ (by gcongr)
theorem ray_add_dvd (X : S) (s t) : ray X (s + t) ∣ ray X s * ray X t := pi_dvd fun m => by simpa [ray, ← pow_add, add_mul] using pow_dvd_pow X (Nat.ceil_add_le ..)

theorem tendsto_ceil (p : 0 ≤ t) : Tendsto (fun m : ℕ => (⌈t * m⌉₊ / m : ℝ)) atTop (𝓝 t) := (tendsto_nat_ceil_mul_div_atTop p).comp tendsto_natCast_atTop_atTop

namespace Ruled
variable (R : Ruled S d) {X Y : ℕ → S}

def coarse : HullFunction (ℕ → S) := HullFunction.lim R.𝒱 fun m => R.h.shift (Pi.evalMonoidHom _ m) 1 (m ^ d)

def fine : HullFunction (ℕ → S) := HullFunction.lim (.of (𝓝[>] (0 : ℝ))) fun t => R.coarse.shift (.id _) (ray R.W t) 1

def hull (e : ℕ) : HullFunction S := R.h.level R.F d e

def long (e : ℕ) : HullFunction (ℕ → S) := R.fine.level (fun i => ray (R.F i) 1) d e

@[simp] theorem hull_top : R.hull d = R.h := level_self
@[simp] theorem long_top : R.long d = R.fine := level_self

theorem tendsto_coarse (X) (l : 0 ≤ Λ) : Tendsto (fun m : ℕ => R.h (X m) (Λ * m ^ d) / m ^ d) R.𝒱 (𝓝 (R.coarse X Λ)) := by
  simpa [coarse] using tendsto_lim R.𝒱 (fun m => R.h.shift (Pi.evalMonoidHom _ m) 1 (m ^ d)) X l

theorem tendsto_fine (X) (l : 0 ≤ Λ) : Tendsto (fun t => R.coarse (X * ray R.W t) Λ) (Ultrafilter.of (𝓝[>] (0 : ℝ))) (𝓝 (R.fine X Λ)) := by
  simpa [fine] using tendsto_lim (.of (𝓝[>] (0 : ℝ))) (fun t => R.coarse.shift (.id _) (ray R.W t) 1) X l

theorem fine_le (X) (l : 0 ≤ Λ) (p : 0 < t) : R.fine X Λ ≤ R.coarse (X * ray R.W t) Λ :=
  le_of_tendsto (R.tendsto_fine X l) <| Ultrafilter.of_le _ <| mem_of_superset (Ioo_mem_nhdsGT p) fun _ o => R.coarse.dvd (mul_dvd_mul_left _ (ray_dvd _ o.2.le)) l

variable {R} in
theorem exists_coarse_lt (l : 0 ≤ Λ) (o : R.fine X Λ < c) : ∃ t > 0, R.coarse (X * ray R.W t) Λ < c :=
  ((eventually_mem_nhdsWithin.filter_mono (Ultrafilter.of_le _)).and ((R.tendsto_fine X l).eventually_lt_const o)).exists

theorem coarse_le (X) (l : 0 ≤ Λ) : R.coarse X Λ ≤ R.fine X Λ := ge_of_tendsto' (R.tendsto_fine X l) fun _ => R.coarse.dvd (dvd_mul_right ..) l

theorem coarse_cube (p : 0 < t) (l : 0 ≤ Λ) : R.coarse (ray R.W t) Λ = min (R.vol * t ^ d) Λ := by
  refine tendsto_nhds_unique (R.tendsto_coarse _ l) (.mono_left (((((tendsto_ceil p.le).pow d).const_mul _).min tendsto_const_nhds).congr' ?_) R.late)
  filter_upwards [eventually_gt_atTop 0] with m q
  rw [ray, R.cube (by positivity) (by positivity), ← min_div_div_right (by positivity), div_pow, mul_div_cancel_right₀ _ (by positivity), mul_div_assoc]

theorem concave_ray (i t) : R.fine.Concave (ray (R.F i) t) := .lim fun _ => .shift (.lim fun _ => .shift (R.concave i _))

variable {R}

theorem coarse_le_of (a : ∀ᶠ m in R.𝒱, R.h.HullLe₂ (X m) (Y m)) : R.coarse.HullLe₂ X Y := .lim (a.mono fun _ a => .shift a)
theorem fine_le_of (a : ∀ᶠ m in R.𝒱, R.h.HullLe₂ (X m) (Y m)) : R.fine.HullLe₂ X Y := .lim (.of_forall fun _ => .shift (coarse_le_of a))

theorem fine_cov_of (a : ∀ᶠ m in R.𝒱, R.h.Cov ε (X m) (Y m)) : R.fine.Cov ε X Y :=
  .lim (.of_forall fun _ => .shift (.lim (by filter_upwards [a, R.late (eventually_gt_atTop 0)] with m a (p : 0 < m) using .shift a (by positivity))) one_pos)

theorem eventually_le_ray (X : S) (p : 0 ≤ s) (q : 0 ≤ t) (o : s + t < c) : ∀ᶠ m in R.𝒱, R.h.HullLe₂ ((ray X s * ray X t) m) (ray X c m) := by
  refine R.late ((((tendsto_ceil p).add (tendsto_ceil q)).eventually_lt (tendsto_ceil (by linarith)) o).mono fun m l => .of_dvd ?_)
  rw [← add_div] at l
  simp only [Pi.mul_apply, ray, ← pow_add]
  exact pow_dvd_pow _ (not_lt.1 fun o => l.not_ge (div_le_div_of_nonneg_right (mod_cast o.le) (by positivity)))

theorem ray_lt (X : S) (p : 0 ≤ s) (q : 0 ≤ t) (o : s + t < c) : R.fine.HullLe₂ (ray X s * ray X t) (ray X c) := fine_le_of (eventually_le_ray X p q o)

theorem exists_long_lt (l : 0 ≤ Λ) (o : R.long e X Λ < c) : ∃ t > 0, R.long e (ray R.W t * X) Λ < c := by
  refine level_induction (P := fun _ g => ∀ X Λ c, 0 ≤ Λ → g X Λ < c → ∃ t > 0, g (ray R.W t * X) Λ < c) (fun _ _ X Λ c l o => ?_) (fun e _ i X Λ c l o => ?_) e X Λ c l o
  · obtain ⟨t, p, o⟩ := exists_coarse_lt l o
    have q : 0 < t / 3 := by positivity
    refine ⟨_, q, o.trans_le' ((R.fine_le _ l q).trans ?_)⟩
    rw [mul_comm _ X, mul_assoc]
    exact ((coarse_le_of (eventually_le_ray _ q.le q.le (by linarith))).mul_left X).le l
  obtain ⟨j, (p : 0 < j), o⟩ := (((eventually_gt_atTop 0).filter_mono hyperfilter_le_atTop_nat).and ((tendsto_freeze _ _ X l).eventually_lt_const o)).exists
  obtain ⟨t, q, o⟩ := i _ _ _ (by positivity) ((div_lt_iff₀ (by positivity)).1 o)
  exact ⟨t, q, ((R.concave_ray e 1).level.freeze_le _ l p).trans_lt (by rwa [mul_assoc, div_lt_iff₀ (by positivity)])⟩

variable (R) in
def Small (l : Filter α) (Z : α → ℕ → S) : Prop := ∀ ε > 0, ∀ᶠ a in l, R.fine.Cov ε (Z a) (ray R.W ε)

namespace Small
variable {l : Filter α} {Z Z' : α → ℕ → S}

theorem one : R.Small l fun _ => 1 := fun _ e => .of_forall fun _ => (HullLe₂.of_dvd (one_dvd _)).cov e.le
theorem of_le (z : R.Small l Z) (a : ∀ᶠ a in l, R.fine.HullLe₂ (Z' a) (Z a)) : R.Small l Z' := fun ε e => by filter_upwards [z ε e, a] with _ using .left

theorem mul (z : R.Small l Z) (z' : R.Small l Z') : R.Small l fun a => Z a * Z' a := fun ε e => by
  have q : 0 < ε / 3 := by positivity
  filter_upwards [z _ q, z' _ q] with _ a b using ((a.mul b).mono (by linarith)).right (ray_lt _ q.le q.le (by linarith))

theorem prod {β : Type*} {s : Finset β} {Z : β → α → ℕ → S} (z : ∀ j ∈ s, R.Small l (Z j)) : R.Small l fun a => ∏ j ∈ s, Z j a := by
  simpa only [Finset.prod_fn] using s.prod_induction Z (R.Small l) (fun _ _ => mul) one z

theorem tendsto (z : R.Small l Z) (e X) (p : 0 ≤ Λ) : Tendsto (fun a => R.long e (Z a * X) Λ) l (𝓝 (R.long e X Λ)) := by
  refine tendsto_order.2 ⟨fun c o => .of_forall fun _ => o.trans_le ((R.long e).dvd (dvd_mul_left ..) p), fun c o => ?_⟩
  obtain ⟨t, q, o⟩ := exists_long_lt p o
  obtain ⟨ε, r, u⟩ := exists_pos_mul_lt (sub_pos.2 o) Λ
  filter_upwards [z _ (lt_min q r)] with a b
  have : (R.long e).Cov _ _ _ := ((b.mono (min_le_right ..)).right (.of_dvd (ray_dvd _ (min_le_left ..)))).level
  linarith [this X p]

theorem le [l.NeBot] (z : R.Small l Z) (a : ∀ᶠ a in l, (R.long e).HullLe₂ X (Z a * Y)) : (R.long e).HullLe₂ X Y := fun M _ p =>
  ge_of_tendsto (z.tendsto e _ p) (a.mono fun _ a => by simpa only [mul_assoc] using a M p)

theorem fine_le [l.NeBot] (z : R.Small l Z) (a : ∀ᶠ a in l, R.fine.HullLe₂ X (Z a * Y)) : R.fine.HullLe₂ X Y := by simpa using z.le (e := d) (by simpa using a)
end Small

variable (R) in
def Tame (X : S) : Prop := R.Small (𝓝 0) (ray X)

namespace Tame
variable {X Y : S}

theorem of_exists (a : ∀ ε > 0, ∃ t > 0, R.fine.Cov ε (ray X t) (ray R.W ε)) : R.Tame X := fun ε e =>
  let ⟨_, p, a⟩ := a ε e; (eventually_le_nhds p).mono fun _ l => a.left (.of_dvd (ray_dvd _ l))

theorem exists_cov (x : R.Tame X) (e : 0 < ε) : ∃ t > 0, R.fine.Cov ε (ray X t) (ray R.W ε) := (x ε e).exists_gt
theorem small (x : R.Tame X) {l : Filter α} {f : α → ℝ} (t : Tendsto f l (𝓝 0)) : R.Small l fun a => ray X (f a) := fun ε e => t.eventually (x ε e)
theorem W : R.Tame R.W := of_exists fun ε e => ⟨ε, e, HullLe₂.rfl.cov e.le⟩
theorem of_le (y : R.Tame Y) (a : R.h.HullLe₂ X Y) : R.Tame X := Small.of_le y (.of_forall fun _ => fine_le_of (.of_forall fun _ => a.pow _))
theorem one : R.Tame 1 := W.of_le (.of_dvd (one_dvd _))
theorem F (i) : R.Tame (R.F i) := W.of_le (.of_dvd (R.dvd i))
theorem mul (x : R.Tame X) (y : R.Tame Y) : R.Tame (X * Y) := by simpa only [← ray_mul, Tame] using Small.mul x y
theorem pow (x : R.Tame X) (j : ℕ) : R.Tame (X ^ j) := by induction j <;> simp [pow_succ, one, mul, *]

theorem ray_add (x : R.Tame X) (p : 0 ≤ s) (q : 0 ≤ t) : R.fine.HullLe₂ (ray X s * ray X t) (ray X (s + t)) :=
  (x.small (l := 𝓝[>] 0) nhdsWithin_le_nhds).fine_le <| eventually_mem_nhdsWithin.mono fun c (o : 0 < c) =>
    (ray_lt X p q (lt_add_of_pos_left _ o)).trans (.of_dvd (ray_add_dvd ..))

theorem const (x : R.Tame X) : R.fine.HullLe₂ (fun _ => X) 1 :=
  (x.small (l := 𝓝[>] 0) nhdsWithin_le_nhds).fine_le <| eventually_mem_nhdsWithin.mono fun c (o : 0 < c) => fine_le_of <|
    R.late <| (eventually_gt_atTop 0).mono fun m p => .of_dvd (by rw [mul_one]; exact dvd_pow_self _ (by positivity))
end Tame

theorem fine_cube (p : 0 < t) (l : 0 ≤ Λ) : R.fine (ray R.W t) Λ = min (R.vol * t ^ d) Λ := by
  refine le_antisymm (ge_of_tendsto (x := 𝓝[>] t) ((((continuous_pow d).const_mul _).min continuous_const).continuousWithinAt) ?_) (R.coarse_cube p l ▸ R.coarse_le _ l)
  filter_upwards [eventually_mem_nhdsWithin] with c (o : t < c)
  have q : 0 < (c - t) / 2 := by linarith
  exact (R.fine_le _ l q).trans (((coarse_le_of (eventually_le_ray _ p.le q.le (by linarith))).le l).trans (R.coarse_cube (p.trans o) l).le)

theorem Tame.eventually_lt {X : S} (x : R.Tame X) (l : 0 ≤ Λ) (o : R.vol < c) : ∃ m > 0, R.h (X * R.W ^ m) (Λ * (m : ℕ) ^ d) / m ^ d < c := by
  have := (R.coarse_le _ l).trans (x.const (ray R.W 1) l)
  rw [one_mul, fine_cube one_pos l, one_pow, mul_one] at this
  simpa using (((eventually_gt_atTop 0).filter_mono R.late).and ((R.tendsto_coarse _ l).eventually_lt_const (this.trans_lt (min_lt_of_left_lt o)))).exists

theorem Tame.hull_zero {X : S} (x : R.Tame X) (l : 0 ≤ Λ) : R.hull 0 X Λ ≤ R.vol := le_of_forall_gt fun c o => by
  obtain ⟨m, p, o⟩ := x.eventually_lt l o
  exact (level_le (fun i => by simpa using R.concave i 1) X l p).trans_lt (by rwa [← Finset.range_eq_Ico, R.prod])

theorem Tame.finite {X : S} (x : R.Tame X) (e : 0 < ε) : ∃ Λ > 0, R.h X Λ ≤ ε * Λ := by
  have := R.vol_pos
  obtain ⟨m, p, o⟩ := x.eventually_lt (Λ := (R.vol + 1) / ε) (by positivity) (lt_add_one _)
  rw [div_lt_iff₀ (by positivity)] at o
  exact ⟨_, by positivity, ((R.h.dvd (dvd_mul_right ..) (by positivity)).trans o.le).trans_eq (by field_simp)⟩

theorem newton (o : e < d) (M) (l : 0 ≤ Λ) (p : 0 ≤ c) (q : 0 ≤ t) : R.long (e + 1) M Λ + t * R.long e M c ≤ R.long (e + 1) (M * ray (R.F e) t) (Λ + t * c) := by
  refine le_trans (add_le_add le_rfl ?_) ((R.concave_ray e t).level.newton M l (mul_nonneg q p))
  refine le_of_tendsto_of_tendsto' ((((tendsto_nat_floor_mul_div_atTop q).comp tendsto_natCast_atTop_atTop).mono_left hyperfilter_le_atTop_nat).mul_const _)
    (tendsto_freeze _ _ M (mul_nonneg q p)) fun j => ?_
  rw [Function.comp, div_mul_eq_mul_div]
  gcongr
  have f := Nat.floor_le (show 0 ≤ t * j by positivity)
  generalize ⌊t * j⌋₊ = i at *
  obtain rfl | z := i.eq_zero_or_pos
  · simpa using HullFunction.nonneg _ _ (by positivity)
  rw [long, level_of_lt o]
  refine ((le_div_iff₀' (by positivity)).1 ((R.concave_ray e 1).level.freeze_le M p z)).trans
    ((HullFunction.mono _ _ (by positivity) (by nlinarith)).trans (HullFunction.dvd _ (mul_dvd_mul_left _ (pi_dvd fun m => ?_)) (by positivity)))
  rw [Pi.pow_apply, ray_one, Pi.pow_apply, ray, ← pow_mul, ← pow_mul]
  refine pow_dvd_pow _ (Nat.cast_le (α := ℝ).1 ?_)
  push_cast; grw [f, ← Nat.le_ceil]; linarith

theorem le_long_zero (M) (l : 0 ≤ Λ) (o : Λ ≤ R.vol) : Λ ≤ R.long 0 M Λ := not_lt.1 fun lt => by
  obtain ⟨j, p, lt⟩ := ((eventually_gt_atTop 0).and (eventually_lt_of_level (R.concave_ray · 1) l lt)).exists
  have e : ∏ i ∈ .Ico 0 d, ray (R.F i) 1 = ray R.W 1 := by ext; simp [← R.prod, Finset.prod_pow]
  refine lt.not_ge (le_trans ?_ (R.fine.dvd (dvd_mul_left ..) (by positivity)))
  rw [e, ← ray_nat, fine_cube (by positivity) (by positivity)]
  exact le_min (mul_le_mul_of_nonneg_right o (by positivity)) le_rfl

end Ruled
end FormsAsCovers.Blur.Long
