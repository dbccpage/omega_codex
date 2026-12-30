import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.BaseReplacement
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.ClassSubtraction
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.SubsystemDimensions

namespace SteinbergRankThree.Hodge.Untwist
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family Riemann Variety
open Pads (Step meet meets size_meets rank_meets rank_meet)

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {E G W X L M S : ℕ → Sys Ω} {Z T : Sys Ω} {σ κ ε : ℝ} {u : ℕ → ℕ}

theorem steps_of_cuts (h : Cuts 𝓕 W X S L σ) (k : Knife 𝓕 W G) (x : 𝓕.Over X) : Steps 𝓕 W X S (σ / 2) 0 := by
  obtain ⟨δ, t, c⟩ := h.cut
  refine ⟨k.left.over, x, ⟨(δ · / 2), by simpa using t.div_const 2, ?_⟩, h.share⟩
  filter_upwards [c, k.size] with n ⟨U, N, A, M, B, C, o, c, l, e, x, w, s, _⟩ two
  exact ⟨U, N, A, M, B, C, o, c, l, e.trans_eq (by rw [two]; ring), x, w, s⟩

theorem rank_meets_eq (two : Z.size = 2 * Z.rank) (j : ℕ) : (meets Z j).rank = (1 - (2 ^ (j + 1))⁻¹) * (meets Z j).size := by
  rw [rank_meets, size_meets, show Z.size - Z.rank = Z.rank by linarith, two, mul_pow]; field

theorem rational_meets (k : Knife 𝓕 W G) (o : ∀ j, 𝓕.Over fun n => meets (W n) j) (j : ℕ) : 𝓕.Rational fun n => meets (W n) j := by
  induction j with
  | zero => exact k.left
  | succ j e =>
    have ratio := k.size.mono fun _ h => rank_meets_eq h j
    have lt : (2 ^ (j + 1) : ℝ)⁻¹ < 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans_lt one_lt_two
    generalize (2 ^ (j + 1) : ℝ)⁻¹ = κ at ratio lt
    have w := k.left
    have ov : ∀ a ∈ Finset.univ, 𝓕.Over (![fun n => meets (W n) (j + 1), W, fun n => meets (W n) j, W * fun n => meets (W n) j] a) := by
      simp [Fin.forall_fin_succ, o, w.over, (w.mul e).over]
    refine PositivePartCovers.rational (c := ![κ - 2, 1, 2 * (1 - κ), κ - 1]) ⟨by simp [Fin.sum_univ_four]; ring, fun ε p => ?_⟩ ov
      (by simp [Fin.forall_fin_succ, w, e, w.mul e, lt.not_gt]) 0 (by simp) (by simpa)
    filter_upwards [k.size, ratio, w.over, o j, o (j + 1)] with n two ratio w e f Y y Λ l
    have k := Pads.rawHull_meet_le V.polarised_const_rich w.source e.source y.source l
    rw [meets] at f
    rw [((w.mul e).top.mul y).raw_eq_rank_mul_hull, (f.top.mul y).raw_eq_rank_mul_hull, (w.top.mul y).raw_eq_rank_mul_hull, (e.top.mul y).raw_eq_rank_mul_hull] at k
    simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.mul_apply, Sys.rank_mul, meets, rank_meet, two, ratio] at k ⊢
    have := w.pos; have := y.pos; have := size_pos e
    linear_combination (norm := (apply le_of_eq; field)) k / ((W n).rank * (meets (W n) j).size * Y.rank) + ε * l

theorem Steps.inter_meet (h : Steps 𝓕 W X S (1 / 2) 0) (two : ∀ᶠ n in 𝓕.𝒰, (W n).size = 2 * (W n).rank)
    (ratio : ∀ᶠ n in 𝓕.𝒰, (E n).rank = (1 - κ) * (E n).size) (w : 𝓕.Rational W) (x : 𝓕.Rational X) (e : 𝓕.Rational E)
    (f : 𝓕.Rational fun n => meet (W n) (E n)) (m : 𝓕.Rational M) :
    (1 - κ) * (𝓕.inter M S + 𝓕.inter M E - 𝓕.inter M X) + 𝓕.inter M W ≤ (2 - κ) * 𝓕.inter M fun n => meet (W n) (E n) := by
  have s := h.share.rational (x.mul (null_plain w.over).rational) (by simp)
  have r : ∀ a ∈ Finset.univ, 𝓕.Rational (![X * fun n => meet (W n) (E n), S * E, X * W] a) := by simp [Fin.forall_fin_succ, x.mul f, s.mul e, x.mul w]
  suffices o : 𝓕.PositivePartCovers .univ ![2 - κ, κ - 1, -1] ![X * fun n => meet (W n) (E n), S * E, X * W] by
    have := o.inter_nonneg r m
    simp [Fin.sum_univ_three, inter_mul m x f, inter_mul m s e, inter_mul m x w] at this
    linarith
  obtain ⟨δ, t, c⟩ := h.step
  refine positivePartCovers_of_tendsto (w := fun n => ![2 - κ, (S n).rank / (X n * plain (W n)).rank * (2 * (κ - 1)), -1]) (fun a m => (r a m).over.sourced)
    (by simpa [Fin.forall_fin_succ] using h.share.share.mul_const (2 * (κ - 1))) (by simp [Fin.sum_univ_three]; ring) fun ε p => ?_
  filter_upwards [c, t.eventually_le_const (half_pos p), two, ratio, w.over, x.over, e.over, f.over, s.over] with n c t two ratio w x e f s Y y Λ l
  have k := c.raw_mul_size_le_raw_meet V.polarised_const_rich x.source w.source e.source y.source l
  rw [((s.mul e).top.mul y).raw_eq_rank_mul_hull, ((x.mul w).top.mul y).raw_eq_rank_mul_hull, ((x.mul f).top.mul y).raw_eq_rank_mul_hull] at k
  simp only [Fin.sum_univ_three, Matrix.cons_val, Pi.mul_apply, Sys.rank_mul, rank_meet, rank_plain, two, ratio] at k ⊢
  have := x.pos; have := w.pos; have := y.pos; have := size_pos e
  linear_combination (norm := (apply le_of_eq; field)) k / ((X n).rank * (W n).rank * (E n).size * Y.rank) + 2 * Λ * t

variable (e : ∀ n, 𝓕.unit n = u n)
include e

theorem pure_unit (z : V.Finite Z) : 𝓕.Pure (Z ^ u ·) ∧ 𝓕.vol (Z ^ u ·) = V.cls Z ⬝ V.cls Z := by simpa using pure_pow z (hasVolume z) (tendsto_unit e)

theorem rational_unit (z : V.Finite Z) : 𝓕.Rational (Z ^ u ·) := (pure_unit e z).1.rational

theorem inter_unit (t : V.Finite T) (z : V.Finite Z) : 𝓕.inter (T ^ u ·) (Z ^ u ·) = V.cls T ⬝ V.cls Z := by
  have := vol_mul (rational_unit e t) (rational_unit e z)
  simp only [Pi.mul_def, ← mul_pow, pure_unit e t, pure_unit e z, pure_unit e (t.mul z), cls_mul t z, dot_add, add_dot, dot_comm _ (V.cls T)] at this
  linarith

theorem inter_unit_pow (t : V.Finite T) (x : 𝓕.Rational X) (a : ℕ) : 𝓕.inter ((T ^ a) ^ u ·) X = a * 𝓕.inter (T ^ u ·) X := by
  simpa only [Pi.pow_def, pow_right_comm T a] using inter_pow_left (rational_unit e t) x a

theorem le_inter_of_big {ζ : V.Cl} (x : 𝓕.Rational X) (z : V.Finite Z) (big : 0 < V.cls Z ⬝ V.cls Z)
    (h : ∀ T, V.Finite T → 0 < V.cls T ⬝ V.cls T → V.cls T ⬝ ζ ≤ 𝓕.inter (T ^ u ·) X) (t : V.Finite T) : V.cls T ⬝ ζ ≤ 𝓕.inter (T ^ u ·) X := by
  by_contra! lt
  obtain ⟨a, l⟩ := exists_lt_nsmul (sub_pos.2 lt) (𝓕.inter (Z ^ u ·) X - V.cls Z ⬝ ζ)
  have := h _ ((t.pow a).mul z) <| by
    simp only [cls_mul (t.pow a) z, dot_add, add_dot]
    linarith [V.cls_dot_nonneg (T ^ a) (T ^ a), V.cls_dot_nonneg (T ^ a) Z, V.cls_dot_nonneg Z (T ^ a)]
  simp only [mul_pow, cls_mul (t.pow a) z, cls_pow t, add_dot, smul_dot, nsmul_eq_mul] at this l
  rw [← Pi.mul_def, mul_inter (rational_unit e (t.pow a)) (rational_unit e z) x, inter_unit_pow e t x] at this
  linarith

variable (w : 𝓕.IsPencil W (Z ^ u ·)) (k : Knife 𝓕 W G) (z : V.Finite Z) (big : 0 < V.cls Z ⬝ V.cls Z) (t : V.Finite T) (p : 0 < V.cls T ⬝ V.cls T)
include w k z big t p

theorem exists_saturated (e0 : 0 < ε) : ∃ X S, 𝓕.Rational X ∧ Steps 𝓕 W X S (1 / 2) 0 ∧
    𝓕.inter (T ^ u ·) X ≤ 𝓕.inter (T ^ u ·) S + 𝓕.inter (T ^ u ·) W + ε := by
  have m := rational_unit e t
  obtain ⟨r, r0, sq⟩ : ∃ r > 0, V.cls T ⬝ V.cls T = r ^ 2 := ⟨_, Real.sqrt_pos.2 p, (Real.sq_sqrt p.le).symm⟩
  obtain ⟨a, cuts, a0, wide⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const r0).eventually ((k.eventually_cuts (ε := ε / (3 * r))
    (by have := w.vol_mul .one 1; simp only [one_mul, pow_one, pure_unit e z] at this; rwa [this]) (𝓕.inter (T ^ u ·) W / r) (by positivity)).and
      ((eventually_gt_atTop 0).and (eventually_ge_atTop (𝓕.inter (T ^ u ·) G / r))))).exists
  obtain ⟨pure, bounded, rad, -⟩ := line_bundle (M := 1) (m := u) z (t.pow a) e (by simp) w
  rw [Nat.cast_one, div_one, Riemann.radius, cls_pow t, dot_smul, smul_dot, sq, ← mul_assoc, ← pow_two, ← mul_pow, Real.sqrt_sq a0.le] at rad
  have i := (inter_comm k.left pure.rational).trans (inter_unit_pow e t k.left a)
  obtain ⟨O, S, L, σ, o, c, share, degree⟩ := cuts _ pure bounded rad.ge (i.trans (by field)).le
  have x := o.null.rational.mul pure.rational
  obtain ⟨S', L', c'⟩ := k.serre
  obtain ⟨_, c₁, -⟩ := c.mul x.over w.over k.right.over
  obtain ⟨_, c₂, -⟩ := c'.mul k.right.over w.over x.over
  obtain ⟨R, _, _, θ, h, one, sub⟩ := c₁.sup (mul_comm G _ ▸ c₂)
  have y := x.mul k.right
  obtain rfl := (h.le_one k y.over).antisymm one
  refine ⟨_, R, y, steps_of_cuts h k y.over, ?_⟩
  have σ0 : 0 ≤ σ := by linarith [c.share.nonneg]
  have σ1 := sub_nonneg.2 (c.le_one k x.over)
  have rR := h.rational k y one_pos
  have chain : σ * (r * √(𝓕.vol S) + 𝓕.inter (T ^ u ·) G) ≤ 𝓕.inter (T ^ u ·) R := by
    obtain rfl | pos := σ0.eq_or_lt
    · simpa using inter_nonneg m rR
    obtain ⟨b, s⟩ := exists_hasShare (sub.mono fun _ h => h.1)
    obtain rfl : σ = b := by linarith [tendsto_nhds_unique c₁.share.share (s.trans h.share).share]
    obtain ⟨Q, q, le⟩ := (Pads.within s).chain rR
    have rS := c.rational k x pos
    grw [← le _ m, inter_mul m rS k.right, ← sqrt_le_inter m rS, (pure_unit e t).2, sq, Real.sqrt_sq r0.le, le_add_iff_nonneg_right]
    obtain rfl | lt := s.le_one.eq_or_lt
    exacts [by simp, mul_nonneg σ1 (inter_nonneg m (q lt).1)]
  rw [inter_mul m x k.right, inter_mul m o.null.rational pure.rational, o.null.inter_eq m, inter_unit e t (t.pow a), cls_pow t, dot_smul, sq]
  rw [rad, i, mul_div_mul_left _ _ (left_ne_zero_of_mul a0.ne')] at degree
  linear_combination (norm := (apply le_of_eq; field)) chain + σ * r * degree.le + 2 * r * share.le + (1 - σ) * (r * wide + inter_nonneg m k.left + e0.le / 3)

theorem le_inter_meets (r : ∀ j, 𝓕.Rational fun n => meets (W n) j) (j : ℕ) :
    (j + 1) * 𝓕.inter (T ^ u ·) W ≤ (2 ^ (j + 1) - 1) * 𝓕.inter (T ^ u ·) fun n => meets (W n) j := by
  induction j with
  | zero => norm_num [meets]
  | succ j ih =>
    refine le_of_forall_pos_le_add fun ε e0 => ?_
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e0 (2 ^ (j + 1) - 1)
    obtain ⟨X, S, x, h, le⟩ := exists_saturated e w k z big t p d
    have := h.inter_meet (κ := (2 ^ (j + 1))⁻¹) k.size (k.size.mono fun _ h => rank_meets_eq h j) k.left x (r j) (r (j + 1)) (rational_unit e t)
    have one := sub_nonneg.2 (one_le_pow₀ (n := j + 1) (one_le_two (α := ℝ)))
    simp only [meets, Nat.cast_succ, pow_succ _ (j + 1)]
    linear_combination (norm := (apply le_of_eq; field)) 2 ^ (j + 1) * this + ih + (2 ^ (j + 1) - 1) * le + l.le

end SteinbergRankThree.Hodge.Untwist
