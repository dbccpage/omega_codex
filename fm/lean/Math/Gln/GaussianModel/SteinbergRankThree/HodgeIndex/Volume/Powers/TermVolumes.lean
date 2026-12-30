import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.SerreHodge
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Powers
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.BogomolovHulls

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family Fixed

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {u w θ ε : ℝ}

attribute [local irreducible] Family.inter Family.vol

namespace Power
variable {P : ℝ × Sys Ω → Prop}

variable (V) in
def certified (u : ℝ) : Filter (ℝ × Sys Ω) := (𝓝[>] 0).bind fun δ => ⨆ R, atTop.bind fun t =>
  map (t, ·) (𝓟 {X | V.Finite X ∧ V.Narrow X (R * t) δ ∧ u - δ < padHull V X t δ u})

theorem eventually_certified : (∀ᶠ i in certified V u, P i) ↔
    ∀ᶠ δ in 𝓝[>] 0, ∀ R, ∀ᶠ t in atTop, ∀ X, V.Finite X → V.Narrow X (R * t) δ → u - δ < padHull V X t δ u → P (t, X) := by
  simp only [certified, eventually_bind, eventually_iSup, eventually_map, eventually_principal]
  simp

theorem certified_finite : ∀ᶠ i in certified V u, 1 ≤ i.1 ∧ V.Finite i.2 :=
  eventually_certified.2 (.of_forall fun _ _ => (eventually_ge_atTop 1).mono fun _ t _ x _ _ => ⟨t, x⟩)

variable [Complete Ω]

theorem certified_terms {𝓢} {𝓕 : Family V 𝓢} {X : ℕ → Sys Ω} (x : 𝓕.Rational X) (h : ∀ᶠ i in certified V (𝓕.vol X), P i) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ n in 𝓕.𝒰, V.Finite (X n) → P (𝓕.unit n * j, X n ^ j) := by
  obtain ⟨δ, h, d : 0 < δ⟩ := ((eventually_certified.1 h).and eventually_mem_nhdsWithin).exists
  obtain ⟨C, c⟩ := x.narrow δ d
  refine ((eventually_gt_atTop 0).and (((above_low x.over).2 _ (half_pos d) δ d).and
    (c.and (tendsto_natCast_atTop_atTop.eventually (V.scale_ge (h C)))))).exists.imp fun j ⟨p, f, c, h⟩ => ⟨p, ?_⟩
  filter_upwards [𝓕.one_le, c, f] with n u c f o
  exact h _ (le_mul_of_one_le_left j.cast_nonneg u) _ (o.pow j) (c.mono (by linarith) le_rfl)
    (by rw [vol_eq_low x]; linarith [f.le (o.over.pow j) (unit_mul_pos 𝓕 n p) d (low_nonneg ..)])

theorem certified_pads (h : ∀ᶠ i in certified V 1, P i) : ∃ j : ℕ, 0 < j ∧ ∀ᶠ t in atTop, ∀ᶠ p in V.pads t, P (t * j, p.1 ^ j) := by
  obtain ⟨δ, h, d : 0 < δ⟩ := ((eventually_certified.1 h).and eventually_mem_nhdsWithin).exists
  obtain ⟨C, c⟩ := V.pad_width
  refine (exists_pad_pow V d).imp fun j ⟨p, f⟩ => ⟨p, ?_⟩
  filter_upwards [(tendsto_id.atTop_mul_const (Nat.cast_pos.2 p)).eventually (h C), f, eventually_gt_atTop 0] with t h f t0
  filter_upwards [f, c t t0] with p f ⟨c, _⟩
  exact h _ (.pow (.of_width c) j) (((Polarised.Narrow.of_width c le_rfl).pow j).mono (by dsimp; linarith) (by linarith)) f

theorem certified_sharp (sharp : V.IsSharp) (w0 : 0 < w) (h : ∀ᶠ i in certified V (w ^ 2), P i) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ p in V.pads w, P (j, p.1 ^ j) := by
  obtain ⟨δ, h, d : 0 < δ⟩ := ((eventually_certified.1 h).and eventually_mem_nhdsWithin).exists
  obtain ⟨C, c⟩ := V.pad_width
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h (C * w)), sharp.transfer (half_pos d) w0 d, eventually_gt_atTop 0] with j h f j0
  filter_upwards [f, c w w0] with p f ⟨c, _⟩
  refine h _ (.pow (.of_width c) j) (((Polarised.Narrow.of_width c le_rfl).pow j).mono (by linarith) (by linarith))
    (lt_of_lt_of_le (by linarith) (Full.le (δ := δ / 2) ((V.width_over c).pow j) (by positivity) d (sq_nonneg w) ?_))
  filter_upwards [f, V.pad_over (η := δ * j) (by positivity)] with q h ⟨_, _⟩
  rwa [level, le_div_iff₀' (by positivity)]

theorem certified_factor (u0 : 0 ≤ u) (θ0 : 0 < θ) (e : 0 < ε) : ∀ᶠ i in certified V u, ∃ G : ℕ → Sys Ω,
    (∀ᶠ n in V.powers.𝒰, V.Width (G n) (θ * i.1 * V.powers.unit n)) ∧ (u - ε) * i.1 ^ 2 ≤ V.powers.vol (G * up i.2) := by
  obtain ⟨C, c⟩ := V.pad_width
  obtain ⟨η, w, lt⟩ := exists_pos_mul_lt θ0 C
  refine eventually_certified.2 ((persist V (half_pos e) u0 w).mono fun δ h R => ?_)
  obtain ⟨N, h⟩ := h R
  filter_upwards [h, eventually_gt_atTop 0] with t h t0 X x narrow full
  have z (n) := mul_pos (mul_pos w t0) (V.powers.unit_pos n)
  have := V.powers.neBot_pads z
  replace h := (V.powers.large.eventually_ge_atTop N).mono fun n l => (full_mul t0).1
    (h X 1 x.over (by simpa) (by simpa) (V.powers.unit n * t) (by gcongr) (n + 1) (by simp))
  obtain ⟨p, b, h, c⟩ := (((rational_up x).hullIn_le_sqrt (mul_pos w t0)).and
    ((pads_of_eventually h).and (pads_of_eventually (.of_forall fun n => c _ (z n))))).exists
  obtain ⟨c, pos⟩ := eventually_and.1 c
  have r := (Rational.of_width (C := C * (η * t)) (c.mono fun n c => V.width_mono c (by linarith))).mul (rational_up x)
  have l : 0 ≤ u * t ^ 2 := by positivity
  refine ⟨_, c.mono fun n c => V.width_mono c (by have := V.powers.unit_pos n; linear_combination t * V.powers.unit n * lt.le), ?_⟩
  have v := vol_nonneg r
  have mean {a b : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) : √(a * b) ≤ (a + b) / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (a - b)]⟩
  linear_combination 2 * ((ge_of_tendsto (tendsto_hullIn r.over pos l) h).trans (b _ 1 one_pos (.refl r.over) _ l)).trans (mean l v)

theorem inter_narrow_le {G : ℕ → Sys Ω} {X : Sys Ω} {a b : ℝ} (g : ∀ᶠ n in V.powers.𝒰, V.Width (G n) (a * V.powers.unit n)) (x : V.Finite X)
    (h : ∀ m : ℕ, V.Narrow (X ^ m) (b * m) (1 / 4)) (J : ℕ) : J * (V.powers.vol G + 2 * V.powers.inter G (up X)) ≤ 32 * (J * a + b) ^ 2 := by
  have r := Rational.of_width g
  have y := rational_up x
  have := vol_le_of_narrow (C := J * a + b) ((r.pow J).mul y) (.of_forall fun j => g.mono fun n g => by
    have := ((Polarised.Narrow.of_width g le_rfl).pow (J * j)).mul (h ((n + 1) * j))
    rw [pow_mul, pow_mul, ← mul_pow] at this
    exact this.mono (by simp; linarith) (by simp))
  rw [Family.vol_mul (r.pow J) y, vol_pow r, inter_pow_left r y] at this
  linarith [vol_nonneg y, mul_le_mul_of_nonneg_right (show (J : ℝ) ≤ J ^ 2 from mod_cast Nat.le_self_pow two_ne_zero J) (vol_nonneg r)]

theorem vol_mul_le_of_inter {X G H : ℕ → Sys Ω} (x : 𝓕.Rational X) (g : 𝓕.Rational G) (h : 𝓕.Rational H) (p : 0 < 𝓕.vol H)
    (l : 3 * 𝓕.inter G H ≤ 𝓕.vol H) : 𝓕.vol (G * X) ≤ 𝓕.vol (X * H) := by
  have a0 := inter_nonneg x h
  have b0 := inter_nonneg g h
  obtain ⟨b, lo, hi⟩ : ∃ b : ℕ, 3 * 𝓕.inter X H / 𝓕.vol H < b ∧ b - 1 ≤ 3 * 𝓕.inter X H / 𝓕.vol H :=
    ⟨_, Nat.lt_succ_floor _, by simpa using Nat.floor_le (by positivity)⟩
  have pos : (0 : ℝ) < b := lo.trans_le' (by positivity)
  rw [div_lt_iff₀ p] at lo
  rw [le_div_iff₀ p] at hi
  have index := vol_mul_vol_le ((g.pow b).mul x) h
  rw [mul_inter (g.pow b) x h, inter_pow_left g h, Family.vol_mul (g.pow b) x, inter_pow_left g x] at index
  replace index := index.trans (pow_le_pow_left₀ (b := 2 / 3 * b * 𝓕.vol H) (by positivity) (by linear_combination (lo.le + (b : ℝ) * l) / 3) 2)
  have small := (vol_mul_vol_le g h).trans (pow_le_pow_left₀ (b := 𝓕.vol H / 3) b0 (by linarith) 2)
  rw [Family.vol_mul g x, Family.vol_mul x h]
  linear_combination (norm := (apply le_of_eq; field))
    (index / 𝓕.vol H + vol_nonneg (g.pow b) + vol_nonneg x) / (b : ℝ) + small / 𝓕.vol H + 4 / 9 * (hi + p.le) + 2 / 3 * a0

theorem certified_mul {H : Sys Ω} (u0 : 0 ≤ u) (h : V.Finite H) (big : V.HasVolume H w) (w0 : 0 < w) (θ0 : 0 < θ) (e : 0 < ε) :
    ∀ᶠ i in certified V u, ∀ m : ℕ, θ * i.1 ≤ m → (u - ε) * i.1 ^ 2 ≤ V.powers.vol (up (i.2 * H ^ m)) := by
  obtain ⟨C, c⟩ := exists_narrow_pow (ε := 1 / 4) h (by simp)
  obtain ⟨J, lt⟩ := exists_nat_gt (48 * (1 + C) ^ 2 / w)
  have J0 : (0 : ℝ) < J := lt.trans_le' (by positivity)
  filter_upwards [certified_factor u0 (div_pos θ0 J0) e, certified_finite] with i ⟨G, g, le⟩ ⟨t, x⟩ m l
  have m0 : (0 : ℝ) < m := l.trans_lt' (by positivity)
  have r := Rational.of_width g
  have v : V.powers.vol (up (H ^ m)) = m ^ 2 * w := by rw [map_pow, vol_pow (rational_up h), (pure_up_of h big).2]
  have := inter_narrow_le (a := m / J) (b := C * m)
    (g.mono fun n g => V.width_mono g (by have := V.powers.unit_pos n; linear_combination V.powers.unit n / J * l)) (h.pow m)
    (fun j => by simpa [pow_mul, mul_assoc] using c (m * j)) J
  rw [map_mul]
  refine le.trans (vol_mul_le_of_inter (rational_up x) r (rational_up (h.pow m)) (by rw [v]; positivity) ?_)
  linear_combination (norm := (apply le_of_eq; field)) 3 / 2 * (this / (J : ℝ) + vol_nonneg r) + (m : ℝ) ^ 2 * w / J * lt.le - v

end Power
open Power

variable [Complete Ω]

theorem Variety.exists_big (V : Variety Ω) : ∃ X w v, V.Width X w ∧ V.HasVolume X v ∧ 0 < v := by
  obtain ⟨C, c⟩ := V.pad_width
  obtain ⟨J, lt⟩ := exists_nat_gt (64 * (1 + C) ^ 2)
  have J0 : (0 : ℝ) < J := lt.trans_le' (by positivity)
  obtain ⟨j, j0, h⟩ := certified_pads (certified_factor (V := V) zero_le_one (inv_pos.2 J0) one_half_pos)
  obtain ⟨t, t0, h⟩ := ((eventually_gt_atTop 0).and h).exists
  have := V.pads_neBot t0
  obtain ⟨p, ⟨G, g, le⟩, c, -⟩ := (h.and (c t t0)).exists
  have x := Polarised.Finite.of_width c
  refine ⟨_, _, _, c, hasVolume_up x, ?_⟩
  have := inter_narrow_le (b := C * t * j) g (x.pow j) (fun m => (((Polarised.Narrow.of_width c le_rfl).pow j).pow m).mono (by linarith) (by simp)) J
  dsimp only at this le
  rw [Family.vol_mul (.of_width g) (rational_up (x.pow j))] at le
  rw [map_pow] at le this
  rw [vol_pow (rational_up x)] at le
  linear_combination (norm := (apply le_of_eq; field)) (le + this / (J : ℝ)) / (j : ℝ) ^ 2 + t ^ 2 / (2 * J) * lt

theorem Family.vol_le_terms {X : ℕ → Sys Ω} {H : Sys Ω} (x : 𝓕.Rational X) (h : V.Finite H) (big : V.HasVolume H w)
    (w0 : 0 < w) (θ0 : 0 < θ) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, V.Finite (X n) → ∀ m : ℕ, θ * 𝓕.unit n ≤ m → ∀ v, V.HasVolume (X n * H ^ m) v → (𝓕.vol X - ε) * 𝓕.unit n ^ 2 ≤ v := by
  obtain ⟨j, j0, f⟩ := certified_terms x (certified_mul (vol_nonneg x) h big w0 θ0 e)
  filter_upwards [f] with n f o m l v has
  have := f o (m * j) (by push_cast; linear_combination (j : ℝ) * l)
  rw [pow_mul, ← mul_pow, map_pow, vol_pow (rational_up (o.mul (h.pow m))), (pure_up_of (o.mul (h.pow m)) has).2] at this
  linear_combination (norm := (apply le_of_eq; field)) this / (j : ℝ) ^ 2

end SteinbergRankThree.Hodge
