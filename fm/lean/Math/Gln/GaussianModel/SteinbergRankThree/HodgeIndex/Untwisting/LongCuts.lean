import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.Inverse
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.PencilInverse

namespace SteinbergRankThree.Hodge.Untwist
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family Riemann Variety
open Pads (Has meets)

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {u : ℕ → ℕ} {W G Y : ℕ → Sys Ω} {X Z : Sys Ω} {σ δ : ℝ} {b j q t : ℕ}
  (z : V.Finite Z) (big : 0 < V.cls Z ⬝ V.cls Z)
include z big

theorem exists_serre (ξ : V.Cl) : ∃ (𝓕 : Family V) (u : ℕ → ℕ) (W G G' : _), (∀ n, 𝓕.unit n = u n) ∧ 𝓕.IsPencil W (Z ^ u ·) ∧ Knife 𝓕 W G' ∧
    Inside 𝓕 u ξ G ∧ Riemann.Tame 𝓕 G ∧ Has 𝓕 W 1 1 G 1 := by
  obtain ⟨𝓕, u, e, serre⟩ : ∃ (𝓕 : Family V) (u : ℕ → ℕ), (∀ n, 𝓕.unit n = u n) ∧ Form.Serre 𝓕 (Z ^ u ·) := by
    obtain ⟨k, h, pos⟩ := ((Form.serre_of_spans (Fixed.rational_up z) (by rwa [vol_up z])).and_eventually slow_pos).exists
    exact ⟨V.powers.scale k, fun n => (n + 1) * k n, fun n => by rw [unit_scale _ pos]; simp, by simpa [pow_mul] using h⟩
  obtain ⟨W, w⟩ := exists_isPencil (𝓕 := 𝓕) (N := (Z ^ u ·)) (fun j => by simpa only [Pi.pow_def, pow_right_comm Z j] using (pure_unit e (z.pow j)).1)
    (by rwa [(pure_unit e z).2])
  obtain ⟨P, B, σ, p, s0, sub, b, spans⟩ := w.spans
  obtain ⟨O, S, o, c⟩ := serre W B w b spans
  have g := (o.rational.mul w.right).mul b
  have tame {Z} (z : V.Finite Z) := (hasClass_pow z (tendsto_unit e)).tame
  simp only [Pi.pow_def, pow_right_comm Z _ 5] at sub
  refine ⟨𝓕, u, W, (Z ^ u ·) * B, _, e, w, ⟨w.rational, g, w.size, S, exists_cuts c w.size⟩,
    (Exact.pow e z).inside.mul ⟨_, _, σ, s0, (Exact.thin e p).mul (.pow e (z.pow 5)), sub⟩,
    (tame z).mul (((Thin.hasClass p).tame.mul (tame (z.pow 5))).piece b sub.share s0 ?_),
    O, S, 1, o, mul_assoc O _ B ▸ Pads.Pencil.of_isCut ⟨w.over, w.size⟩ g.over c, le_rfl⟩
  filter_upwards [sub.sub, (Thin.hasClass p).finite] with n ⟨N, M, A, c, l, k, x⟩ f
  obtain ⟨f, -, le⟩ := Splits.chern ⟨M, A, N, c, l, x, k, rfl⟩ (f.mul ((z.pow 5).pow _))
  exact ⟨fun p => f (pos_of_mul_pos_left p (inv_nonneg.2 (Sys.rank_nonneg _))),
    le.trans' (le_add_of_nonneg_right ((nef_cls _).smul (div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _))).nonneg)⟩

variable (e : ∀ n, 𝓕.unit n = u n)
include e

theorem generates_of_has (h : Has 𝓕 W 1 (j + 1) Y σ) (r : 𝓕.Rational fun n => meets (W n) j) (y : 𝓕.Rational Y) (p : 0 < σ) :
    ∃ P, Thin 𝓕 P ∧ Generates 𝓕 (fun n => meets (W n) j) (P * ((Z ^ u ·) * Y)) (σ * (2 ^ (j + 1))⁻¹) := by
  obtain ⟨O, S, τ, o, c, le⟩ := h
  obtain ⟨k, t, long⟩ := (slow_tendsto.and (slow_of_eventually ((eventually_gt_atTop 0).mono fun (m : ℕ) p => c.long (m : ℝ)⁻¹ (by positivity)))).exists
  obtain ⟨ρ, s⟩ := exists_steps (S := S) r.over c.whole ((tendsto_const_div_atTop_nhds_zero_nat (j + 1 : ℝ)).comp t) <| by
    filter_upwards [long, c.whole] with n l x
    have := x.pos
    rw [Pi.one_apply, mul_one] at l
    exact (l.step (by positivity)).mono (le_of_eq (by simp; ring))
  obtain rfl : ρ = τ * (2 ^ (j + 1))⁻¹ := tendsto_nhds_unique_of_eventuallyEq s.share.share (c.share.mul_const _)
    (c.pencil.size.mono fun n two => by simp [two, mul_pow]; ring)
  have := p.trans_le le
  obtain ⟨P, thin, g⟩ := s.transfer o r y (rational_unit e z) (by positivity) big (by rw [(pure_unit e z).1.hull_eq big.le, (pure_unit e z).2, min_self])
  exact ⟨P, thin, fun δ d => ((g δ d).and r.over).mono fun n ⟨⟨S, c, l⟩, o⟩ =>
    ⟨S, c, l.trans' (mul_le_mul_of_nonneg_right (by gcongr) (mul_nonneg (Sys.rank_nonneg _) (size_pos o).le))⟩⟩

theorem eventually_has (w : 𝓕.IsPencil W (Z ^ u ·)) (g : 𝓕.Over G) (serre : Has 𝓕 W 1 1 G 1) (x : V.Finite X) (t0 : 0 < t) (q0 : 0 < q) (d : 0 < δ)
    (count : b * ((V.cls X + (t : ℝ) • V.cls Z) ⬝ (V.cls X + (t : ℝ) • V.cls Z)) < t * (V.cls X ⬝ V.cls X)) :
    ∀ᶠ j in atTop, Has 𝓕 W 1 (b * (q * j)) ((X ^ u ·) ^ (q * j) * G ^ (b * j)) (1 - δ) := by
  have two : Pads.Pencil 𝓕 W := ⟨w.over, w.size⟩
  have f := x.mul (z.pow t)
  have pos : 0 < (V.cls X + (t : ℝ) • V.cls Z) ⬝ (V.cls X + (t : ℝ) • V.cls Z) := by
    have := V.cls_dot_nonneg X X; have := V.cls_dot_nonneg X Z; have := V.cls_dot_nonneg Z X
    simp only [dot_add, add_dot, dot_smul, smul_dot]; positivity
  rw [← cls_pow z, ← cls_mul x (z.pow t)] at pos count
  obtain ⟨c, c0, c1⟩ := exists_between (lt_min one_pos (sub_pos.2 ((div_lt_div_iff₀ (Nat.cast_pos.2 t0) pos).2 (count.trans_eq (mul_comm ..)))))
  rw [lt_min_iff] at c1
  have some : ∀ᶠ m in atTop, Has 𝓕 W 1 (b * m) ((X ^ u ·) ^ m * (G ^ b) ^ 0) c := by
    filter_upwards [eventually_gt_atTop 0] with m p
    have v : 𝓕.vol ((X ^ u ·) ^ m * (Z ^ u ·) ^ (t * m)) = m ^ 2 * (V.cls (X * Z ^ t) ⬝ V.cls (X * Z ^ t)) := by
      rw [← (pure_unit e f).2, ← vol_pow (rational_unit e f), pow_mul, ← mul_pow]
      simp only [Pi.mul_def, Pi.pow_apply, mul_pow X, pow_right_comm Z t]
    rw [pow_zero, mul_one]
    refine (two.has (Pads.within w.hasShare) w.right (fun j => ?_) (Nat.mul_pos t0 p) (by rw [v]; positivity) _).mono (c1.2.le.trans_eq ?_)
    · simpa only [Pi.mul_def, Pi.pow_apply, mul_pow, pow_right_comm _ (u _)] using (pure_unit e ((x.pow m).mul (z.pow j))).1
    rw [v, vol_pow (rational_unit e x), (pure_unit e x).2]
    push_cast
    field
  filter_upwards [(tendsto_id.const_mul_atTop' q0).eventually ((two.demand (rational_unit e x).over (g.pow b) (by simpa using serre.pow two b)).negligible
    c0 c1.1 some (t := (q : ℝ)⁻¹) (by positivity) d)] with j h
  exact pow_mul G b j ▸ h j (by simp [q0.ne'])

omit big in
theorem exists_norm_le (g : Riemann.Tame 𝓕 G) : ∃ C ≥ 0, ∀ P, Thin 𝓕 P → ∀ j : ℕ, 0 < j →
    ∀ᶠ n in 𝓕.𝒰, V.Finite (P n * (Z ^ u n * G n ^ j)) ∧ ‖V.cls (P n * (Z ^ u n * G n ^ j))‖ ≤ C * j * 𝓕.unit n := by
  obtain ⟨B, b⟩ := g.2
  refine ⟨1 + ‖V.cls Z‖ + |B|, by positivity, fun P p j j0 => ?_⟩
  filter_upwards [b, p.hasClass.finite, p.hasClass.tendsto.norm.eventually_le_const (u := 1) (by simp)] with n ⟨g, b⟩ p l
  have f := (z.pow (u n)).mul (g.pow j); have pos := 𝓕.unit_pos n
  rw [norm_smul, norm_inv, Real.norm_of_nonneg pos.le, inv_mul_le_one₀ pos] at l
  refine ⟨p.mul f, ?_⟩
  grw [cls_mul p f, cls_mul (z.pow _) (g.pow j), cls_pow z, cls_pow g, norm_add_le, norm_add_le, norm_smul, norm_smul, Real.norm_natCast, Real.norm_natCast, ← e, l, b]
  linear_combination 𝓕.unit n * ((j : ℝ) * le_abs_self B + (1 + ‖V.cls Z‖) * (Nat.one_le_cast (α := ℝ)).2 j0)

end SteinbergRankThree.Hodge.Untwist
