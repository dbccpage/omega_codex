import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.Yomdin

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set

variable {Ω : Lin} [Tensor Ω] {X Y : Sys Ω} {s t l Λ L c C C' B M W ε δ η η' x : ℝ} {r n : ℕ}

theorem exists_small_lt {f g : ℝ → ℝ} (a : ContinuousAt f 0) (b : ContinuousAt g 0) (h : f 0 < g 0) : ∃ δ, 0 < δ ∧ δ < 1 ∧ f δ < g δ :=
  ((eventually_lt_nhds one_pos).and (a.eventually_lt b h)).exists_gt

namespace Polarised
variable (V : Polarised Ω)

theorem eventually_pad (w : 0 < η) : ∀ᶠ p in V.pads η, p.1.Over V.const V.field ∧ 0 < p.2 :=
  (V.pad_width.choose_spec η w).mono fun _ h => ⟨V.width_over h.1, h.2⟩

theorem eventually_full (w : 0 < η) (m : 0 < M) : ∀ᶠ p in V.pads η, (1 - M⁻¹) * (p.2 * η ^ 2) ≤ p.1.hull V.const (p.2 * η ^ 2) :=
  (V.full w (δ := M⁻¹ * η ^ 2) (by positivity)).mono fun _ h => by linarith

theorem narrow_one_zero (d : 0 ≤ δ) : V.Narrow 1 0 δ := ⟨V.width_over V.width_one, 1, V.width_one, (Sys.Covers.refl _ _).mono d⟩

end Polarised

namespace Points
variable {V : Polarised Ω} {P : Points V.const V.field}

theorem Saves.le_hull (h : P.Saves X s r (t * X.rank) (ε * X.rank)) (d : P.VanishingCodimGe Y s l Λ c) (x : 0 < X.rank) (y : Y.Over V.const V.field)
    (c0 : 0 ≤ c) (l0 : 0 ≤ l) (z : 0 ≤ Λ) (le : r * l ≤ L) : t * c - Λ * ε ≤ (Y * X).hull V.const L := by
  rw [Sys.hull_eq_div, Sys.rank_mul, le_div_iff₀ (mul_pos y.pos x), mul_comm Y]
  linarith [h Y l Λ c y c0 l0 z d, Sys.unnormalizedHull_mono (X := X * Y) (k := V.const) (by positivity) le]

theorem VanishingCodimGe.of_mul (h : P.VanishingCodimGe X s (t * l) Λ (t * c)) (p : 0 < s) (z : 0 ≤ Λ) (o : 1 ≤ t) : P.VanishingCodimGe X s l Λ c := fun Q N A A' Y q n e f y =>
  (h Q N A A' Y q n e f y).mono fun w h => le_of_mul_le_mul_left (a := t)
    (by nlinarith [exc_nonneg N (Y w), mul_nonneg z (P.nonneg p f y)]) (by linarith)

end Points

namespace Variety
variable (V : Variety Ω)

def PadsHaveQuadraticVanishingCodim (η s C : ℝ) : Prop := ∀ Λ ≥ 0, ∀ᶠ p in V.pads η, ¬V.points.VanishingCodimGe p.1 s (Λ * p.2) (Λ * p.2) (C * p.2 * s ^ 2)

def BoundsCostPadVanishing (all : Prop) (C : ℝ) : Prop := ∀ ρ : ℝ, ∃ s₀ ≥ 0, (all → s₀ = 0) ∧ ∀ s > s₀, ∀ η ∈ Ioc 0 (ρ * s), V.PadsHaveQuadraticVanishingCodim η s C

variable {V} {all : Prop}

theorem BoundsCostPadVanishing.mono (h : V.BoundsCostPadVanishing all C) (le : C ≤ C') : V.BoundsCostPadVanishing False C' := fun ρ => by
  obtain ⟨s₀, z, -, h⟩ := h ρ
  refine ⟨s₀, z, False.elim, fun s p η m Λ l => ?_⟩
  filter_upwards [h s p η m Λ l, V.eventually_pad m.1] with q h ⟨_, k⟩ d
  exact h (d.mono (z.trans_lt p) le_rfl le_rfl (by positivity) le_rfl (by gcongr))

theorem BoundsCostPadVanishing.lt (h : V.BoundsCostPadVanishing False C) (e : 0 < ε) {ρ : ℝ} (w : 0 < ρ)
    (dear : ∃ᶠ s in atTop, ∃ᶠ p in V.pads (ρ * s), ¬V.points.HasVanishingSubspace p.1 s (c * p.2 * s ^ 2) ε) (pos : 0 < C) : c < C := by
  by_contra! le
  have := pos.trans_le le
  obtain ⟨s₀, z, -, h⟩ := h.mono le ρ
  obtain ⟨s, dear, l⟩ := (dear.and_eventually (eventually_gt_atTop s₀)).exists
  have p := z.trans_lt l
  refine dear ?_
  filter_upwards [h s l _ ⟨mul_pos w p, le_rfl⟩ (c * s ^ 2 / ε) (by positivity), V.eventually_pad (mul_pos w p)] with q h ⟨o, k⟩
  exact not_not.2 (Points.small_codim_of_not_vanishingCodimGe h o p (by positivity) (le_of_eq (by field_simp)))

variable [Complete Ω]

omit [Complete Ω] in
theorem padsHaveQuadraticVanishingCodim_of_saves (w : 0 < η) (w' : 0 < η') (c0 : 0 ≤ C) (lt : (η + n * η') ^ 2 < t * C * s ^ 2)
    (h : ∀ ε > 0, ∃ᶠ q in V.pads η', V.points.Saves (q.1 ^ n) s r (t * (q.1 ^ n).rank) (ε * (q.1 ^ n).rank)) : V.PadsHaveQuadraticVanishingCodim η s C := by
  intro Λ z
  obtain ⟨ε, e0, e1, lt⟩ := exists_small_lt (f := fun ε => (η + n * η') ^ 2 + ε * (r * Λ + 1) + Λ * ε) (g := fun _ => t * C * s ^ 2)
    (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨q, h, b, o, -⟩ := ((h ε e0).and_eventually
    ((V.bound (Λ := r * Λ + 1) n V.width_one w w' e0 e1.le (by positivity)).and (V.eventually_pad w'))).exists
  filter_upwards [b, V.eventually_pad w] with p b ⟨y, k⟩ d
  have := h.le_hull (L := p.2 * (r * Λ + 1)) d (o.pow n).pos y (by positivity) (by positivity) (by positivity) (by linarith)
  rw [mul_one, zero_div, add_zero] at b
  linarith [mul_lt_mul_of_pos_left lt k]

variable (V) in
theorem pad_saves (d : 0 < δ) : ∃ M ≥ (1 : ℝ), ∀ {W s C : ℝ}, 0 < W → 0 < s → 0 < C → ∀ ε > 0, ∃ Λ ≥ 0, ∀ᶠ q in V.pads W,
    ¬V.points.VanishingCodimGe q.1 s (Λ * q.2) (Λ * q.2) (C * q.2 * s ^ 2) → ∀ x ∈ Icc 0 1,
      x = 0 ∨ ¬V.points.VanishingCodimGe q.1 s (C * q.2 * s ^ 2) (Λ * q.2) ((1 - x) * (C * q.2 * s ^ 2)) →
        V.points.Saves q.1 s ⌈M * (W ^ 2 / (C * s ^ 2))⌉₊ ((1 + 2 * x ^ 2 - δ) * (W ^ 2 / (C * s ^ 2)) * q.1.rank) (ε * q.1.rank) := by
  obtain ⟨M, m, h⟩ := V.points.saves_greedy d
  refine ⟨M, m, fun {W s C} w p c ε e => ?_⟩
  obtain ⟨Λ, l, h⟩ := h (W ^ 2 / (C * s ^ 2)) (by positivity) _ (Nat.le_ceil _) ε e
  refine ⟨Λ * (C * s ^ 2), mul_nonneg (by linarith) (by positivity), ?_⟩
  filter_upwards [V.eventually_pad w, V.eventually_full w (one_pos.trans_le m)] with q ⟨o, k⟩ full
  rw [show Λ * (C * s ^ 2) * q.2 = Λ * (C * q.2 * s ^ 2) by ring]
  exact fun a x m b => h q.1 s _ x p (by positivity) o m (by rwa [show W ^ 2 / (C * s ^ 2) * (C * q.2 * s ^ 2) = q.2 * W ^ 2 by field_simp]) a b

theorem padsHaveQuadraticVanishingCodim_of_wide (w : 0 < η) (w' : 0 < W) (p : 0 < s) (c : 0 < C) (m : x ∈ Icc 0 1) (lt : C * (η / W + 1) ^ 2 < (1 + 2 * x ^ 2) * C')
    (h : ∀ Λ ≥ 0, ∃ᶠ q in V.pads W, ¬V.points.VanishingCodimGe q.1 s (Λ * q.2) (Λ * q.2) (C * q.2 * s ^ 2) ∧
      (x = 0 ∨ ¬V.points.VanishingCodimGe q.1 s (C * q.2 * s ^ 2) (Λ * q.2) ((1 - x) * (C * q.2 * s ^ 2)))) : V.PadsHaveQuadraticVanishingCodim η s C' := by
  have c' : 0 < C' := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) lt) (by positivity)
  obtain ⟨δ, d, -, lt⟩ := exists_small_lt (f := fun _ => C * (η / W + 1) ^ 2) (g := fun δ => (1 + 2 * x ^ 2 - δ) * C') (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨M, -, saves⟩ := V.pad_saves d
  refine padsHaveQuadraticVanishingCodim_of_saves (n := 1) (r := ⌈M * (W ^ 2 / (C * s ^ 2))⌉₊) (t := (1 + 2 * x ^ 2 - δ) * (W ^ 2 / (C * s ^ 2))) w w' c'.le ?_ fun ε e => ?_
  · refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_right lt (show 0 < W ^ 2 / C by positivity)).trans_eq ?_) <;> push_cast <;> field_simp
  · obtain ⟨Λ, z, saves⟩ := saves w' p c ε e
    exact (h Λ z).mp (saves.mono fun q a b => by simpa only [pow_one] using a b.1 x m b.2)

theorem boundsCostPadVanishing_of_small_codim (c : 0 < C) (lt : C < C') (h : ∃ᶠ ρ : ℝ in atTop, ∃ s₀ ≥ 0, (all → s₀ = 0) ∧ ∀ s > s₀, ∀ ε > 0,
    ∃ᶠ p in V.pads (ρ * s), ∃ c ≤ C * p.2 * s ^ 2, V.points.HasVanishingSubspace p.1 s c ε) : V.BoundsCostPadVanishing all C' := by
  intro ρ
  obtain ⟨B, l, u⟩ := exists_between lt
  have lim : Tendsto (fun R : ℝ => B * (ρ / R + 1) ^ 2) atTop (𝓝 B) := by
    simpa using (((tendsto_id.const_div_atTop ρ).add_const 1).pow 2).const_mul B
  obtain ⟨R, ⟨s₀, z, a, h⟩, small, R0⟩ := (h.and_eventually ((lim.eventually_lt_const u).and (eventually_gt_atTop 0))).exists
  refine ⟨s₀, z, a, fun s big η ⟨w, le⟩ => ?_⟩
  have p := z.trans_lt big
  have b := c.trans l
  refine padsHaveQuadraticVanishingCodim_of_wide (x := 0) w (mul_pos R0 p) p b (by simp) (lt_of_le_of_lt ?_ (small.trans_eq (by simp))) fun Λ z => ?_
  · rw [← mul_div_mul_right ρ R p.ne']; gcongr
  obtain ⟨ε, e, -, lt⟩ := exists_small_lt (f := fun ε => C * s ^ 2 + Λ * ε) (g := fun _ => B * s ^ 2) (by fun_prop) (by fun_prop)
    (by simp only [mul_zero, add_zero]; gcongr)
  refine (h s big ε e).mp ((V.eventually_pad (mul_pos R0 p)).mono fun q ⟨o, k⟩ ⟨c, le, h⟩ => ⟨h.not_vanishingCodimGe_of_lt o (by positivity) ?_, .inl rfl⟩)
  linarith [mul_lt_mul_of_pos_left lt k]

theorem exists_orders {a b : ℝ} (p : 0 < a) (d : 0 < δ) : ∃ T : Set ℝ, T.Finite ∧ T ⊆ Icc a ((1 + δ) * b) ∧ ∀ s ∈ Icc a b, ∃ t ∈ T, s ≤ t ∧ t ≤ (1 + δ) * s := by
  have z := mul_pos d p
  refine ⟨(fun j : ℕ => j * (δ * a)) '' Iic ⌈b / (δ * a)⌉₊ ∩ Icc a ((1 + δ) * b), ((finite_Iic _).image _).inter_of_left _, inter_subset_right, fun s ⟨l, u⟩ => ?_⟩
  have lo : s ≤ ⌈s / (δ * a)⌉₊ * (δ * a) := (div_le_iff₀ z).1 (Nat.le_ceil _)
  have hi : ⌈s / (δ * a)⌉₊ * (δ * a) ≤ (1 + δ) * s := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (p.le.trans l) z.le)) z
    rw [add_mul, div_mul_cancel₀ _ z.ne'] at this; nlinarith
  exact ⟨_, ⟨⟨_, mem_Iic.2 (by gcongr), rfl⟩, l.trans lo, hi.trans (by gcongr)⟩, lo, hi⟩

theorem BoundsCostPadVanishing.exists_weight (h : V.BoundsCostPadVanishing all C) (c : 0 < C) (lt : C < B) (m : 1 ≤ M) : ∃ σ > 0, ∀ ρ : ℝ, ∃ s₀ ≥ 0, (all → s₀ = 0) ∧
    ∀ s > s₀, ∀ {η w : ℝ} {X}, 0 < η → η + w ≤ ρ * s → V.Narrow X w σ → ∀ Λ ≥ 0, ∀ᶠ p in V.pads η,
      ∃ b, V.points.IsWeight b s M (B * p.2) Λ ∧ b (p.1 * X) ≤ B * p.2 := by
  have b0 := c.trans lt
  have m0 := one_pos.trans_le m
  obtain ⟨δ, d0, d1, fits⟩ := exists_small_lt (f := fun δ => C * (1 + δ) ^ 2 / (1 - δ) * ((1 + δ) ^ 2 + 3 * δ)) (g := fun _ => B)
    (by fun_prop (disch := simp)) (by fun_prop) (by simpa)
  have d' := sub_pos.2 d1
  obtain ⟨D, D0, eD⟩ : ∃ D > 0, C * (1 + δ) ^ 2 / (1 - δ) = D := ⟨_, by positivity, rfl⟩
  obtain ⟨K, K1, saves⟩ := V.pad_saves d0
  obtain ⟨L, L0, eL⟩ : ∃ L > 0, M * B * (K / C + ((1 + δ) * M) ^ 2) = L := ⟨_, by positivity, rfl⟩
  obtain ⟨σ, σ0, σ1, σL⟩ := exists_small_lt (f := (· * L)) (g := fun _ => δ) (by fun_prop) (by fun_prop) (by simpa)
  refine ⟨σ, σ0, fun ρ => ?_⟩
  obtain ⟨s₀, z, a, h⟩ := h (max 1 (ρ / (σ * δ)) * M)
  refine ⟨s₀ * M, by positivity, fun t => by simp [a t], fun s big η w X n le ⟨x, G, g, cov⟩ Λ Λ0 => ?_⟩
  have p : 0 < s := lt_of_le_of_lt (by positivity) big
  obtain ⟨W, eW⟩ : ∃ W, max 1 (ρ / (σ * δ)) * s = W := ⟨_, rfl⟩
  have sW : s ≤ W := eW ▸ le_mul_of_one_le_left p.le (le_max_left ..)
  have W0 := p.trans_le sW
  have w0 := V.width_nonneg g
  have wide : η + (1 : ℕ) * W + w / σ ≤ (1 + δ) * W := by
    have : ρ * s ≤ σ * δ * W := by
      rw [← eW, ← mul_assoc]; gcongr; exact (div_le_iff₀' (by positivity)).1 (le_max_right ..)
    have : w / σ ≤ δ * W - η := (div_le_iff₀ σ0).2 (by nlinarith)
    push_cast; linarith
  obtain ⟨T, fin, sub, grid⟩ := exists_orders (b := s * M) (div_pos p m0) d0
  obtain ⟨ε, e0, -, tiny⟩ := exists_small_lt (f := (Λ * B * (s * M) ^ 2 * ·)) (g := fun _ => δ * W ^ 2) (by fun_prop) (by fun_prop)
    (by simp only [mul_zero]; positivity)
  have each : ∀ t ∈ T, ∀ᶠ q in V.pads W,
      V.points.Saves q.1 t ⌈K * (W ^ 2 / (C * t ^ 2))⌉₊ ((1 - δ) * (W ^ 2 / (C * t ^ 2)) * q.1.rank) (ε * q.1.rank) := fun t mem => by
    have lo := (sub mem).1
    obtain ⟨Λ, z, saves⟩ := saves W0 ((div_pos p m0).trans_le lo) c ε e0
    filter_upwards [saves, h t (((lt_div_iff₀ m0).2 big).trans_le lo) W ⟨W0, by
      rw [← eW, mul_assoc]; gcongr; exact (div_le_iff₀' m0).1 lo⟩ Λ z] with q a b
    simpa using a b 0 (by simp) (.inl rfl)
  have := V.pads_neBot W0
  obtain ⟨q, each, bound, o, -⟩ := (fin.eventually_all.2 each |>.and
    ((V.bound (Λ := W ^ 2 * L) 1 g n W0 σ0 σ1.le (by positivity)).and (V.eventually_pad W0))).exists
  filter_upwards [bound, V.eventually_pad n] with ⟨P, κ⟩ bound ⟨y, k⟩
  dsimp only at *
  have price : 0 ≤ κ * (W ^ 2 * L) := by positivity
  have h0 (Y : Sys Ω) : 0 ≤ (Y * q.1).hull V.const (κ * (W ^ 2 * L)) := Sys.hull_nonneg price
  refine ⟨fun Y => D / W ^ 2 * ((Y * q.1).hull V.const (κ * (W ^ 2 * L)) + δ * κ * W ^ 2), ⟨fun Y => by have := h0 Y; positivity, ?_, ?_, ?_⟩, ?_⟩
  · intro Y Q y c ne
    rw [mul_right_comm Y, Sys.hull_mul_const V.polarised_const_rich (y.mul o).source (Sys.over_const c ne) price]
  · intro N A E n _ e le
    have := mul_le_mul_of_nonneg_left (Sys.hull_mul_add_quot e n o price le A) (show 0 ≤ D / W ^ 2 by positivity)
    rw [Hulls.exc_sup_eq_sub_of_le le] at this ⊢; linarith
  · intro Y u y mem d
    obtain ⟨t, m, lo, hi⟩ := grid u mem
    have u0 := (div_pos p m0).trans_le mem.1
    have t0 := u0.trans_le lo
    have z := h0 Y
    have := ((each t m).of_order_le u0 lo).le_hull (L := κ * (W ^ 2 * L)) d o.pos y (by positivity) (by positivity) (by positivity) <| calc
      _ ≤ (K * (W ^ 2 / (C * t ^ 2)) + 1) * (M * (B * κ) * t ^ 2) := by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
      _ = κ * (M * B * (K / C * W ^ 2 + t ^ 2)) := by field_simp
      _ ≤ κ * (M * B * (K / C * W ^ 2 + ((1 + δ) * (W * M)) ^ 2)) := by gcongr; exact (sub m).2.trans (by gcongr)
      _ = _ := by rw [← eL]; ring
    generalize (Y * q.1).hull V.const (κ * (W ^ 2 * L)) = H at this z
    have gain : H + δ * κ * W ^ 2 ≤ (1 - δ) * (W ^ 2 / (C * t ^ 2)) * (D / W ^ 2 * (H + δ * κ * W ^ 2) * u ^ 2) := calc
      _ = (1 - δ) * (W ^ 2 / (C * ((1 + δ) * u) ^ 2)) * (D / W ^ 2 * (H + δ * κ * W ^ 2) * u ^ 2) := by rw [← eD]; field_simp
      _ ≤ _ := by gcongr
    linarith [mul_lt_mul_of_pos_left tiny k, show Λ * (B * κ) * u ^ 2 * ε ≤ Λ * (B * κ) * (s * M) ^ 2 * ε by gcongr; exact mem.2]
  · have a := cov (P * q.1) (y.mul o).top _ price
    rw [mul_comm G, mul_left_comm X, ← mul_assoc P] at a
    rw [pow_one] at bound; beta_reduce
    have b : κ * ((η + (1 : ℕ) * W + w / σ) ^ 2) ≤ κ * ((1 + δ) * W) ^ 2 := by gcongr
    calc _ ≤ D / W ^ 2 * (((1 + δ) ^ 2 + 3 * δ) * κ * W ^ 2) := by
          gcongr; linarith [mul_lt_mul_of_pos_left σL (show 0 < κ * W ^ 2 by positivity)]
      _ = C * (1 + δ) ^ 2 / (1 - δ) * ((1 + δ) ^ 2 + 3 * δ) * κ := by rw [eD]; field_simp
      _ ≤ _ := by gcongr

end Variety
end SteinbergRankThree.Hodge
