import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GenericDefect

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Products Products.Rough Filter Topology
open Grand.Limit (Divisors IsConvex)

variable {f g : ℝ × ℝ × ℝ → ℝ} {u v : ℝ × ℝ × ℝ} {e r s ε : ℝ}

variable (f e r) in
def IsArea : Prop := ∀ R : ℕ, ∀ ε > 0, ∀ᶠ m : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ u, Fits R m p u → |f u - r * (u.2.1 * degree e u)| ≤ ε * (p * m)

theorem IsArea.sub (x : IsArea f e r) (y : IsArea g e s) : IsArea (f - g) e (r - s) := fun R _ pos => ((x R _ (half_pos pos)).and (y R _ (half_pos pos))).mono fun _ h =>
  (h.1.and h.2).mono fun _ h u m => le_of_eq_of_le (congrArg _ (by dsimp; ring)) ((abs_sub ..).trans ((add_le_add (h.1 u m) (h.2 u m)).trans_eq (by ring)))

section
variable {P K : Type} [Divisors P] [OpField K] {d} {X : Summit.Model P d} {Y : X.Over} {H} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M]
  {a Φ z z' : Deg H} {T : GradedSubmodules M} (t : IsTorsion Φ z z' T) (slant : Slant X Φ.1 z.1 z'.1 e) (c : IsConvex a.1)
include t slant c

theorem IsTorsion.isArea {N : GradedSubmodules (GradedSubmodules.quot T)}
    (rank : HasRank r (twists Φ z z') a N) : IsArea (fun u => dm (N.1 (a + twists Φ z z' u))) e r := fun R ε pos => by
  by_contra! no
  have this (n : ℕ) : ∃ m p : ℝ, (n + 1 ≤ m ∧ m * m ≤ p) ∧ ∃ u, Fits R m p u ∧ ε * (p * m) < |dm (N.1 (a + twists Φ z z' u)) - r * (u.2.1 * degree e u)| :=
    (no.forall_exists_of_atTop _).imp fun _ k => (k.2.forall_exists_of_atTop _).imp fun _ l => ⟨⟨k.1, l.1⟩, l.2⟩
  choose m p large u fits bad using this
  have m0 (n) : 0 < m n := n.cast_add_one_pos.trans_le (large n).1
  have p0 (n) : 0 < p n := (mul_pos (m0 n) (m0 n)).trans_le (large n).2
  have top : Tendsto m (hyperfilter ℕ) atTop := tendsto_atTop_mono (fun n => (lt_add_one _).le.trans (large n).1) (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  let σ : Scales ℕ := ⟨hyperfilter ℕ, m, p, fun n => ⟨m0 n, p0 n⟩, top, tendsto_atTop_mono (large · |>.2) (top.atTop_mul_atTop₀ top)⟩
  have base := t.isBase (σ := σ) slant (squeeze_zero (fun n => (div_pos (m0 n) (p0 n)).le)
    (fun n => (div_le_div_of_nonneg_left (m0 n).le (mul_pos (m0 n) (m0 n)) (large n).2).trans_eq (div_self_mul_self' _)) top.inv_tendsto_atTop) fun _ => t.top
  obtain ⟨U, lim, z, cone, -⟩ := (isRow_of_fits (σ := σ) rfl fits le_rfl le_rfl).lim
  obtain ⟨n, l⟩ := Eventually.exists (f := (hyperfilter ℕ).1) (((base.tendsto c lim (fits · |>.1) z cone rank).sub
    ((lim.fast.mul (lim.slow.add (lim.wall.const_mul e))).const_mul r)).abs.eventually_le_const (u := ε) (by simpa))
  refine (bad n).not_ge ((div_le_iff₀ (σ.unit_pos n)).1 (le_of_eq_of_le ?_ l))
  have := m0 n; have := p0 n
  rw [← abs_of_pos (σ.unit_pos n), ← abs_div, abs_of_pos (σ.unit_pos n)]; exact congrArg _ (by dsimp only [σ, Scales.unit, degree]; field_simp)

theorem IsTorsion.areas {N : GradedSubmodules M} (x : HasRank r (twists Φ z z') a (⊤ : GradedSubmodules (GradedSubmodules.quot T))) (y : HasRank s (twists Φ z z') a N)
    (le : ∀ u ≥ 0, T.1 (a + twists Φ z z' u) ≤ N.1 (a + twists Φ z z' u)) :
    IsArea (fun u => ex ⊤ (T.1 (a + twists Φ z z' u))) e r ∧ IsArea (fun u => ex ⊤ (N.1 (a + twists Φ z z' u))) e (r - (s - 0)) := by
  have key (a) : dm (⊤ : Submodule Kᵐᵒᵖ ((GradedSubmodules.quot T).obj a)) = ex ⊤ (T.1 a) := by simpa using! ex_map (T.1 a).mkQ ⊤ ⊥
  replace key (a) : dm ((⊤ : GradedSubmodules (GradedSubmodules.quot T)).1 a) = ex ⊤ (T.1 a) := key a
  replace x := t.isArea slant c x
  simp only [key] at x
  refine ⟨x, fun R ε pos => ?_⟩
  filter_upwards [x.sub (t.isArea slant c (t.hasRank slant c y)) R ε pos] with m l
  filter_upwards [l] with p l u fits
  refine le_of_eq_of_le (congrArg abs (congrArg₂ _ ?_ rfl)) (l u fits)
  rw [Pi.sub_apply, dim_map_proj, show (N ⊓ T).1 _ = _ from inf_eq_right.2 (le u fits.1)]
  rw [ex_of_le le_top, ex_of_le le_top]; ring

end

variable (f v) in
def Bends : Prop := ∀ u ≥ 0, f (u + v + v) - f (u + v) ≤ f (u + v) - f u

variable (f) in
def Rises : Prop := ∀ ⦃u v⦄, 0 ≤ u → u ≤ v → u.1 = v.1 → f u ≤ f v

namespace Bends
variable (h : Bends f v) (v0 : 0 ≤ v) (u0 : 0 ≤ u)
include h v0 u0

theorem anti : Antitone fun n : ℕ => f (u + (n + 1) • v) - f (u + n • v) := antitone_nat_of_succ_le fun n => by
  simpa only [succ_nsmul, ← add_assoc] using h _ (add_nonneg u0 (nsmul_nonneg v0 n))

theorem chord (n : ℕ) : f (u + n • v) - f u ∈ Set.Icc (n * (f (u + n • v + v) - f (u + n • v))) (n * (f (u + v) - f u)) := by
  have := sum_range_sub (fun n => f (u + n • v)) n
  rw [zero_nsmul, add_zero] at this
  rw [← this, add_assoc, ← succ_nsmul]
  exact ⟨le_of_eq_of_le (by rw [card_range, nsmul_eq_mul n (_ : ℝ)]) (card_nsmul_le_sum _ _ _ fun _ m => h.anti v0 u0 (mem_range_le m)),
    (sum_le_card_nsmul _ _ _ fun j _ => h.anti v0 u0 j.zero_le).trans_eq (by simp)⟩

omit h v0 u0

theorem bounded (k : Bends f (0, 1, 0)) (mono : Rises f) {w p s t : ℝ} (w0 : 0 ≤ w) (p0 : 0 ≤ p) (s0 : 0 ≤ s) (t0 : 0 ≤ t) :
    f (w, p + t, s) - f (w, p, s) ≤ (⌈t⌉₊ + 1) * (f (w, 1, s) - f (w, 0, s)) := by
  have z {p : ℝ} (l : 0 ≤ p) : 0 ≤ (w, p, s) := ⟨w0, l, s0⟩
  have one := (k.chord (by simp [Prod.le_def]) (z ⌊p⌋₊.cast_nonneg) (⌈t⌉₊ + 1)).2
  have two := k.anti (by simp [Prod.le_def]) (z le_rfl) ⌊p⌋₊.zero_le
  simp only [Prod.smul_mk, Prod.mk_add_mk, nsmul_zero, add_zero, zero_add, nsmul_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at one two
  grw [← two, ← one]
  exact sub_le_sub (mono (z (by positivity)) ⟨le_rfl, by dsimp; linarith [Nat.lt_floor_add_one p, Nat.le_ceil t], le_rfl⟩ rfl)
    (mono (z (by positivity)) ⟨le_rfl, Nat.floor_le p0, le_rfl⟩ rfl)

theorem exists_tendsto (k : Bends f (0, 1, 0)) (mono : Rises f) : ∃ γ, Tendsto (fun p => f (0, p + 1, 0) - f (0, p, 0)) atTop (𝓝 γ) := by
  have z {p : ℝ} (l : 0 ≤ p) : 0 ≤ ((0 : ℝ), p, (0 : ℝ)) := ⟨le_rfl, l, le_rfl⟩
  have up {p q} (l : 0 ≤ p) (k : p ≤ q) : f (0, p, 0) ≤ f (0, q, 0) := mono (z l) ⟨le_rfl, k, le_rfl⟩ rfl
  have chord (p l) := k.chord (z zero_le_one) (z (p := p) l)
  have anti := k.anti (z zero_le_one) (z le_rfl)
  simp only [Prod.smul_mk, Prod.mk_add_mk, nsmul_zero, zero_add, nsmul_one, Nat.cast_succ] at chord anti
  obtain ⟨γ, lim⟩ := Exists.intro (p := fun γ => Tendsto (fun n : ℕ => f (0, n + 1, 0) - f (0, n, 0)) atTop (𝓝 γ)) _
    (tendsto_atTop_ciInf anti ⟨0, Set.forall_mem_range.2 fun n => sub_nonneg.2 (up n.cast_nonneg (by simp))⟩)
  refine ⟨γ, tendsto_order.2 ⟨fun x l => ?_, fun x l => ?_⟩⟩
  · obtain ⟨n, lt⟩ := exists_nat_gt (x / (γ - x))
    filter_upwards [eventually_ge_atTop 0] with p p0
    have one := (chord p p0 (n + 1)).2; have two := mul_le_mul_of_nonneg_left (anti.le_of_tendsto lim (⌈p⌉₊ + n)) n.cast_nonneg
    rw [div_lt_iff₀ (sub_pos.2 l)] at lt; push_cast at one two
    refine lt_of_mul_lt_mul_left ?_ n.cast_add_one_pos.le
    linarith [(chord _ ⌈p⌉₊.cast_nonneg n).1, up p0 (Nat.le_ceil p), up (p := ⌈p⌉₊ + n) (q := p + (n + 1)) (by positivity) (by linarith [Nat.ceil_lt_add_one p0])]
  obtain ⟨n, lt⟩ := exists_nat_gt (γ / (x - γ))
  rw [div_lt_iff₀ (sub_pos.2 l)] at lt
  rw [← map_add_atTop_eq (n : ℝ), eventually_map]
  filter_upwards [eventually_ge_atTop 0, tendsto_nat_floor_atTop.eventually ((lim.const_mul (n + 1 : ℝ)).eventually_lt_const (u := n * x) (by linarith))] with p p0 near
  have one := (chord _ ⌊p⌋₊.cast_nonneg (n + 1)).2
  push_cast at one
  refine lt_of_mul_lt_mul_left ?_ n.cast_nonneg
  linarith [(chord p p0 n).1, up ⌊p⌋₊.cast_nonneg (Nat.floor_le p0), up (p := p + n) (q := ⌊p⌋₊ + (n + 1)) (by positivity) (by linarith [Nat.lt_floor_add_one p])]

end Bends

variable (f r) in
def HasSlope : Prop := ∀ R : ℕ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ w ∈ Set.Icc 0 (R * s), ∀ᶠ p : ℝ in atTop, |f (w, p, s + 1) - f (w, p, s) - r * p| ≤ ε * p

theorem HasSlope.sub (x : HasSlope f r) (y : HasSlope g s) : HasSlope (f - g) (r - s) := fun R _ pos => ((x R _ (half_pos pos)).and (y R _ (half_pos pos))).mono fun _ h w m =>
  ((h.1 w m).and (h.2 w m)).mono fun _ h => le_of_eq_of_le (congrArg _ (by dsimp; ring)) ((abs_sub ..).trans ((add_le_add h.1 h.2).trans_eq (by ring)))

theorem IsArea.hasSlope (h : IsArea f e r) (k : Bends f (0, 0, 1)) : HasSlope f r := fun R ε pos => by
  filter_upwards [h (2 * R + 2) (ε / 8) (by positivity), eventually_ge_atTop 4] with s h large w m
  filter_upwards [h, eventually_ge_atTop 0] with p h p0
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, n ≤ s / 2 ∧ s ≤ 4 * n := ⟨_, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one (s / 2)]⟩
  have n0 : (0 : ℝ) < n := by linarith
  have R0 := R.cast_nonneg (α := ℝ)
  have near (t) (x : s ≤ 2 * t) (y : t ≤ 2 * s) := abs_le.1 <| (h (w, p, t) ⟨⟨m.1, p0, by dsimp; linarith⟩, by push_cast; nlinarith [m.2], by push_cast; nlinarith,
    by push_cast; nlinarith⟩).trans (show _ ≤ ε / 8 * (p * (4 * n)) by gcongr)
  have one := (k.chord (u := (w, p, s - n)) (by simp [Prod.le_def]) ⟨m.1, p0, by dsimp; linarith⟩ n).1
  have two := (k.chord (u := (w, p, s)) (by simp [Prod.le_def]) ⟨m.1, p0, by dsimp; linarith⟩ n).2
  simp only [Prod.smul_mk, Prod.mk_add_mk, nsmul_zero, add_zero, nsmul_one, sub_add_cancel] at one two
  obtain ⟨x, y, z⟩ := And.intro (near (s - n) (by linarith) (by linarith)) (And.intro (near s (by linarith) (by linarith)) (near (s + n) (by linarith) (by linarith)))
  dsimp only [degree] at x y z
  exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) n0, le_of_mul_le_mul_left (by linarith) n0⟩

theorem HasSlope.many (h : HasSlope f r) (R : ℕ) (pos : 0 < ε) : ∀ᶠ s : ℝ in atTop, ∀ w ∈ Set.Icc 0 (R * s), ∀ n : ℕ, ∀ᶠ p : ℝ in atTop,
    |f (w, p, s + n) - f (w, p, s) - n * (r * p)| ≤ n * (ε * p) := (eventually_forall_ge_atTop.2 (h R ε pos)).mono fun s h w m n => by
  induction n with
  | zero => simp
  | succ n ih =>
    have l : s ≤ s + n := by simp
    filter_upwards [ih, h _ l w ⟨m.1, m.2.trans (by gcongr)⟩] with p x y
    rw [Nat.cast_succ, ← add_assoc]
    exact le_of_eq_of_le (congrArg _ (by ring)) ((abs_add_le ..).trans ((add_le_add x y).trans_eq (by ring)))

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
