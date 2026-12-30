import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.FixedSystem

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Power

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y K M : ℕ → Sys Ω} {Λ σ u ε : ℝ}

theorem vol_nonneg (x : 𝓕.Rational X) : 0 ≤ 𝓕.vol X := vol_eq_low x ▸ low_nonneg ..

theorem vol_pow (x : 𝓕.Rational X) (j : ℕ) : 𝓕.vol (X ^ j) = j ^ 2 * 𝓕.vol X := by rw [vol_eq_low x, vol_eq_low (x.pow j), low_pow x]

theorem Dominates.vol_le (h : 𝓕.Dominates X Y) (x : 𝓕.Rational X) (y : 𝓕.Over Y) : 𝓕.vol Y ≤ 𝓕.vol X := by
  rw [vol_eq_low x, vol_eq_low (h.rational x y)]; exact low_le_of_dominates h x y

theorem Covers.vol_le (h : 𝓕.Covers X Y) (x : 𝓕.Rational X) (y : 𝓕.Over Y) : 𝓕.vol Y ≤ 𝓕.vol X := (h.dominates x.over y).vol_le x y

theorem Null.vol_mul (y : 𝓕.Null Y) (x : 𝓕.Rational X) : 𝓕.vol (X * Y) = 𝓕.vol X := by
  rw [vol_eq_low x, vol_eq_low (x.mul y.rational), low_mul_null x y]

theorem tendsto_vol (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : Tendsto (fun j : ℕ => 𝓕.vol (X ^ j * Y) / j ^ 2) atTop (𝓝 (𝓕.vol X)) := by
  simpa only [vol_eq_low x, vol_eq_low ((x.pow _).mul y)] using tendsto_low x y

theorem sqrt_vol_add_le (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : √(𝓕.vol X) + √(𝓕.vol Y) ≤ √(𝓕.vol (X * Y)) := by
  rw [vol_eq_low x, vol_eq_low y, vol_eq_low (x.mul y)]; exact sqrt_low_add_le x y

theorem vol_le_of_narrow {C : ℝ} (x : 𝓕.Rational X) (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, V.Narrow (X n ^ j) (C * j * 𝓕.unit n) (1 / 4)) :
    𝓕.vol X ≤ 32 * C ^ 2 := vol_eq_low x ▸ (above_low x.over).le h.frequently

theorem exists_vol_pos (𝓕 : Family V) : ∃ X, 𝓕.Rational X ∧ 0 < 𝓕.vol X :=
  have := 𝓕.neBot_pads 𝓕.unit_pos; let ⟨_, x, h⟩ := (pads_low 𝓕).exists; ⟨_, x, by linarith [vol_eq_low x]⟩

theorem PositivePartCovers.vol_le {α : Type} {s : Finset α} {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) (r : ∀ a ∈ s, 𝓕.Rational (X a)) (m : 𝓕.Rational M)
    {e e' : α → ℕ} {t : ℝ} (t0 : 0 ≤ t) (l : ∀ a ∈ s, e' a + t * c a ≤ e a) : 𝓕.vol (M * ∏ a ∈ s, X a ^ e' a) ≤ 𝓕.vol (M * ∏ a ∈ s, X a ^ e a) := by
  have (e : α → ℕ) := vol_eq_low (m.mul (.prod fun a i => (r a i).pow (e a)))
  rw [this, this]; exact low_le_of_outweighs h r m t0 l

theorem sum_hull_le {α : Type} {s : Finset α} {c Λ : α → ℝ} (x : 𝓕.Rational X) (c0 : ∀ a ∈ s, 0 ≤ c a) (l : ∀ a ∈ s, 0 ≤ Λ a)
    (h : ∀ u ≥ 0, ∑ a ∈ s, c a * min u (Λ a) ≤ √u) : ∑ a ∈ s, c a * 𝓕.hull X (Λ a) ≤ √(𝓕.vol X) := vol_eq_low x ▸ sum_hull_le_low x c0 l h

theorem le_vol (x : 𝓕.Rational X) (h : u ≤ 𝓕.hull X u) : u ≤ 𝓕.vol X := vol_eq_low x ▸ le_low_of_hull x h

theorem pure_of_le (x : 𝓕.Rational X) (h : 𝓕.vol X ≤ 𝓕.hull X (𝓕.vol X)) : 𝓕.Pure X :=
  ⟨x, x.over.isHull.eq_min (vol_nonneg x) h fun _ => by rw [vol_eq_low x] at h ⊢; exact hull_le_low x h⟩

theorem Rational.slow_pure (x : 𝓕.Rational X) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Pure (fun n => X n ^ k n) ∧ (𝓕.scale k).vol (fun n => X n ^ k n) = 𝓕.vol X := by
  filter_upwards [x.up, slow_low x, slow_low_le_hull x.over] with k r e h
  exact ⟨pure_of_le r (by rwa [vol_eq_low r, e]), by rw [vol_eq_low r, e, vol_eq_low x]⟩

theorem Rational.slow_pure_of_tendsto (x : 𝓕.Rational X) {φ : ℕ → ℕ} {t : ℝ} (l : Tendsto (fun j => (φ j : ℝ) / j) atTop (𝓝 t)) : ∀ᶠ k in 𝓕.slow,
    (𝓕.scale k).Pure (fun n => X n ^ φ (k n)) ∧ (𝓕.scale k).vol (fun n => X n ^ φ (k n)) = t ^ 2 * 𝓕.vol X := by
  have t0 : 0 ≤ t := ge_of_tendsto' l fun _ => by positivity
  have v0 := low_nonneg 𝓕 X
  filter_upwards [x.up, slow_low x, slow_pos, slow_tendsto] with k r e p big
  have c {b : ℕ} : (𝓕.scale k).Covers ((fun n => X n ^ k n) ^ (⌊t * b⌋₊ + 1)) ((fun n => X n ^ φ (k n)) ^ b) := covers_of_zero (𝓕 := 𝓕) <| by
    filter_upwards [x.over, ((l.comp big).mul_const (b : ℝ)).eventually_le_const (Nat.lt_floor_add_one _)] with n x o
    rw [Function.comp, div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.2 (p n))] at o
    simp only [Pi.pow_apply, ← pow_mul]
    rw [← pow_mul_pow_sub (X n) (show φ (k n) * b ≤ k n * (⌊t * b⌋₊ + 1) from mod_cast o)]
    exact Sys.covers_mul V.polarised_const_rich (x.pow _) (x.pow _)
  have y : (𝓕.scale k).Rational fun n => X n ^ φ (k n) := by simpa using c.rational (r.pow _) ((x.over.pows _).pow 1)
  have lo := Power.le_hull (c := t ^ 2 * low 𝓕 X) (Λ := t ^ 2 * low 𝓕 X) y.over (by positivity) fun i => by
    obtain ⟨a, lt, N, h⟩ := eventually_full (δ := 1 / (i + 1)) (η := 1 / (i + 1)) x t0 (by positivity) (by positivity)
    filter_upwards [h, x.over, big.eventually ((l.eventually_const_le lt).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop N))] with n h x ⟨o, b⟩
    have := 𝓕.unit_pos n
    rw [unit_scale _ p]
    exact (h _ (by nlinarith) _ (by linear_combination 𝓕.unit n * (le_div_iff₀ (Nat.cast_pos.2 (p n))).1 o)).le (x.pow _) (unit_mul_pos 𝓕 n (p n))
      (by positivity) (by positivity)
  have eq : (𝓕.scale k).vol (fun n => X n ^ φ (k n)) = t ^ 2 * low 𝓕 X := by
    have := (((tendsto_nat_floor_mul_div_atTop t0).add tendsto_inv_atTop_zero).pow 2).mul_const (low 𝓕 X)
    rw [add_zero] at this
    refine (le_vol y lo).antisymm' (ge_of_tendsto (this.comp tendsto_natCast_atTop_atTop) ((eventually_gt_atTop 0).mono fun b b0 => ?_))
    have h := c.vol_le (r.pow _) (y.over.pow b)
    rw [vol_pow y, vol_pow r, vol_eq_low r, e, Nat.cast_succ] at h
    rw [Function.comp]
    linear_combination (norm := (apply le_of_eq; field)) h / (b : ℝ) ^ 2
  exact ⟨pure_of_le y (eq ▸ lo), by rw [eq, vol_eq_low x]⟩

theorem _root_.SteinbergRankThree.Hodge.Variety.exists_volume {X : Sys Ω} (x : V.Finite X) : ∃ v, V.HasVolume X v := ⟨_, hasVolume_fixedVol x⟩

theorem pure_pow {𝓕 : Family V} {X : Sys Ω} {v t : ℝ} {m : ℕ → ℕ} (x : V.Finite X) (h : V.HasVolume X v) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) :
    𝓕.Pure (fun n => X ^ m n) ∧ 𝓕.vol (fun n => X ^ m n) = t ^ 2 * v :=
  have r := rational_pow x l; ⟨pure_of_le r (vol_eq_low r ▸ low_le_hull_pow x l), by rw [vol_eq_low r, low_pow_eq x l, fixedVol_eq x h]⟩

end SteinbergRankThree.Hodge.Family
