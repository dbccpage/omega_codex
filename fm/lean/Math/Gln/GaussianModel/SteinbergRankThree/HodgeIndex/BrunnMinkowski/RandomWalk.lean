import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.HighMultiplicities

noncomputable section

namespace SteinbergRankThree.Hodge.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Filter Topology Set Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} (sharp : V.IsSharp) (tame : V.IsTame) {θ σ γ g a b w W y ρ ε : ℝ}
include sharp tame

theorem exists_rates (w0 : 0 < w) (θ0 : 0 < θ) (σ0 : 0 < σ) (lt : σ ^ 2 < γ) (g0 : 0 < g) (a0 : 0 < a) (U : ℝ) (n : ℕ) : ∃ C ≥ 0, ∀ᶠ v in 𝓝[>] 0,
    ∀ 𝓈 : Scale V, Rates 𝓈 (Survives 𝓈 w θ σ n) θ U C (fun u => exp (a * (g - u) + n * γ * (a * exp (a * g))) + 2 * n * (γ / θ / g * γ)) v := by
  have γ0 := (sq_nonneg σ).trans_lt lt
  have chord (x) (m : x ∈ Icc 0 g) : exp (a * x) ≤ 1 + a * exp (a * g) * x := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(a * x))) (exp_pos (a * x)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    have := m.1
    grw [← m.2]; linarith
  have k0 : 0 < a * exp (a * g) := by positivity
  generalize a * exp (a * g) = k at *
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT w0] with v m 𝓈 X ξ u e y t x o _ _ full _ le
    have le : t ≤ y := le.trans (by rw [zero_mul, sub_zero]; exact sub_le_self _ (by positivity))
    have := x.pos
    have := o.pos
    exact ⟨x.mul o, v, m, by grw [← fill_le_mul x.source o.source θ0.le, ← full, Sys.rank_mul, le]; linarith⟩
  | succ n ih =>
    obtain ⟨C, C0, ih⟩ := ih
    have C1 : 0 ≤ C + k + γ / θ / g := by positivity
    refine ⟨_, C1, ?_⟩
    filter_upwards [eventually_refuse (l := γ / θ) (ε := γ / θ / g * γ) θ0 C0 (fun _ => by positivity) g0 (by positivity) sharp ih k w0 (by positivity),
      eventually_cut sharp tame (max U θ) (half_pos w0) σ0 lt] with v refuse cut 𝓈 X ξ u e y t x o hu hX hξ t0 le
    have e0 : 0 ≤ e := by linarith [le_of_mul_le_mul_right (hX.trans (fill_mem x.source hu.1 v).2) x.pos]
    have y1 : y ≤ 1 := by nlinarith [le_of_mul_le_mul_right (hξ.trans (fill_mem o.source θ0.le v).2) o.pos]
    obtain ⟨r, eq⟩ : ∃ r, a * (g - u) + n * γ * k = r := ⟨_, rfl⟩
    beta_reduce at le
    grw [show a * (g - u) + (n + 1 : ℕ) * γ * k = r + γ * k by push_cast; linarith, exp_add, ← add_one_le_exp (γ * k)] at le
    have small : exp r ≤ 1 := by
      linarith [mul_nonneg C1 e0, show 0 ≤ exp r * (γ * k) + 2 * (n + 1 : ℕ) * (γ / θ / g * γ) by positivity]
    have high : g ≤ u := le_of_mul_le_mul_left (by linarith [exp_le_one_iff.1 small, show 0 ≤ n * γ * k by positivity]) a0
    refine ⟨x.mul o, fun m s δ S s0 mass d0 cS => ?_⟩
    obtain ⟨T, N, A, Z, d₁, c, hN, hK⟩ := cut x ⟨hu.1, le_max_of_le_left hu.2⟩ hX s0 mass (half_pos d0) cS
    obtain ⟨T', M, B, Z', d₂, c', hM, hW⟩ := cut o ⟨θ0.le, le_max_right ..⟩ hξ s0 mass (half_pos d0) (cS.union c.countable)
    obtain ⟨d₂, d⟩ := disjoint_union_left.1 d₂
    have both := c.blend d (mul_pos σ0 s0) c'
    refine ⟨_, _, _, _, d₁.union_right d₂, both, fun E card => ?_⟩
    obtain ⟨G, width, chain⟩ := refuse (b := exp r * k) (c.pair d.subset_compl_right E) (c'.pair (compl_compl T').ge E) (by simpa using c'.countable)
      ⟨high, hu.2⟩ ⟨by positivity, mul_le_of_le_one_left k0.le small⟩
      (fun z m => by grw [show a * (g - (u - z)) + n * γ * k = r + a * z by linarith, eq, exp_add, chord z m]; linarith)
      hN (hK E card) hM ((le_of_eq (by field)).trans (hW E card)) (both.meet_mem E)
      (by have := Finset.inf_mono_fun (s := E) fun y _ => (le_sup_left : Z ≤ Z ⊔ Z') y; order)
      (by have := Finset.inf_mono_fun (s := E) fun y _ => (le_sup_right : Z' ≤ Z ⊔ Z') y; order)
    refine ⟨G, width, chain.mono (mul_le_mul_of_nonneg_left ?_ G.rank_nonneg)⟩
    rw [excess_inf_sup_of_on_compl₂ c.on_N c.on_A (On.compl c'.on_N d) (On.compl c'.on_A d), mul_comm t, eq]
    exact mul_le_mul_of_nonneg_left (by push_cast at le; linear_combination le + k * e * small) (mul_pos c.pos c'.pos).le

theorem eventually_survives (θ0 : 0 < θ) (a0 : 0 < a) (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (lt : ρ < y) : ∀ᶠ n : ℕ in atTop, ∀ w > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ v in 𝓝[>] 0,
    ∀ {𝓈 : Scale V} {X ξ : Sys Ω}, X.Over V.const V.field → ξ.Over V.const V.field → (a ^ 2 - δ) * X.rank ≤ fill 𝓈 v X (a ^ 2) →
      y * θ * ξ.rank ≤ fill 𝓈 v ξ θ → Survives 𝓈 w θ (ρ * a / √n) n (X * ξ) ρ := by
  obtain ⟨Γ, lo, hi⟩ := exists_between (show (ρ * a) ^ 2 < a ^ 2 by gcongr; exact mul_lt_of_lt_one_left a0 ρ1)
  obtain ⟨b, h, b0⟩ := (((tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hi))).eventually_lt_const (sub_pos.2 lt)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨g, g0, -, h⟩ := exists_small_lt (f := fun g => exp (b * (g - a ^ 2) + Γ * (b * exp (b * g)))) (g := fun _ => y - ρ) (by fun_prop) (by fun_prop)
    (lt_of_eq_of_lt (by simp; ring) h)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (2 * Γ ^ 2 / θ / g)).eventually_lt_const (sub_pos.2 h), eventually_gt_atTop 0] with n h n0 w w0
  obtain ⟨C, -, rates⟩ := exists_rates (σ := ρ * a / √n) (γ := Γ / n) sharp tame w0 θ0 (by positivity) (by rw [div_pow, sq_sqrt n.cast_nonneg]; gcongr) g0 b0
    (a ^ 2) n
  filter_upwards [nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const (sub_pos.2 h))] with δ small
  filter_upwards [rates] with v rates 𝓈 X ξ x o hX hξ
  refine rates 𝓈 x o ⟨sq_nonneg a, le_rfl⟩ hX hξ ρ0 ?_
  beta_reduce
  rw [show n * (Γ / n) = Γ by field, show 2 * n * (Γ / n / θ / g * (Γ / n)) = 2 * Γ ^ 2 / θ / g / n by field]
  linarith

theorem exists_le_fill_mul {c : ℝ} (a0 : 0 < a) (b0 : 0 < b) (W0 : 0 < W) (lt : c < (a + b) ^ 2) : ∃ δ > 0, ∃ v > 0, ∀ {𝓈 : Scale V} {X Y : Sys Ω},
    X.Over V.const V.field → Y.Over V.const V.field → (a ^ 2 - δ) * X.rank ≤ fill 𝓈 v X (a ^ 2) → (b ^ 2 - δ) * Y.rank ≤ fill 𝓈 v Y (b ^ 2) →
      c * (X * Y).rank ≤ fill 𝓈 W (X * Y) ((a + b) ^ 2) := by
  obtain ⟨e, e0, e1, room⟩ := exists_small_lt (f := fun e => max (c + e - ((1 - e) * (a + b)) ^ 2 * ((1 - e) * (1 - e) - e)) (e - (1 - e) * (1 - e)))
    (g := fun _ => 0) (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨room, gap⟩ := max_lt_iff.1 room
  have ρ0 := sub_pos.2 e1
  have ρ1 := sub_lt_self 1 e0
  generalize 1 - e = ρ at *
  obtain ⟨y, lo, hi⟩ := exists_between ρ1
  obtain ⟨η, η0, absorbs⟩ := exists_absorbs sharp (sq_nonneg (a + b)) e0 W0
  have less : (ρ * (a + b)) ^ 2 < (a + b) ^ 2 := by gcongr; exact mul_lt_of_lt_one_left (by positivity) ρ1
  obtain ⟨s, solid, (s0 : 0 < s), fits⟩ := ((eventually_solid sharp (half_pos η0) hi).and (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (((continuous_pow 2).tendsto' 0 0 (by simp)).eventually_le_const (sub_pos.2 less))))).exists
  have θ0 := pow_pos s0 2
  obtain ⟨n, n0, hX, hY⟩ := ((eventually_gt_atTop 0).and ((eventually_survives sharp tame θ0 a0 ρ0 ρ1 lo).and
    (eventually_survives sharp tame θ0 b0 ρ0 ρ1 lo))).exists
  obtain ⟨w, count, (w0 : 0 < w)⟩ := ((counts_survives (σ := ρ * a / √n + ρ * b / √n) sharp θ0 (by positivity) n η η0 e e0).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hX, hY, d0⟩ := ((hX _ (half_pos w0)).and ((hY _ (half_pos w0)).and self_mem_nhdsWithin)).exists
  obtain ⟨v, hX, hY, v0⟩ := (hX.and (hY.and self_mem_nhdsWithin)).exists
  refine ⟨δ, d0, v, v0, fun {𝓈 X Y} x y fX fY => ?_⟩
  obtain ⟨ξ, width, full⟩ := solid 𝓈 v v0
  have o := 𝓈.width_over width
  have h := count 𝓈 _ _ (mul_pos ρ0 ρ0) ((hX x o fX full).mul (hY y o fY full) θ0 (by positivity) (by positivity) ρ0 ρ0)
  rw [← add_div, ← mul_add, div_pow, sq_sqrt n.cast_nonneg, mul_div_cancel₀ _ (by positivity), mul_mul_mul_comm X, mul_comm (X * Y), Sys.rank_mul] at h
  replace h := (h.trans (fill_mono ((o.mul o).mul (x.mul y)).source (by positivity) (le_sub_iff_add_le.1 fits))).trans
    (absorbs 𝓈 η ⟨η0, le_rfl⟩ _ (add_halves η ▸ 𝓈.width_mul width width) _ (x.mul y).source)
  have r := (o.mul o).pos
  have := (x.mul y).pos
  exact le_of_mul_le_mul_left (by linear_combination h + (ξ * ξ).rank * (X * Y).rank * (room + s ^ 2 * gap)) r

end SteinbergRankThree.Hodge.Minkowski
