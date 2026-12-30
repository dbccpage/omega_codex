import Mathlib

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped ComplexConjugate Nat

namespace FontaineMazurTheory.Local.Infinity

def character (a : ℂ × ℂ) (s : ℂ) : ℂ := Complex.exp (a.1 * s + a.2 * conj s)

@[simp] theorem character_zero (a) : character a 0 = 1 := by simp [character]

theorem character_add (a s t) : character a (s + t) = character a s * character a t := by
  simp only [character, ← Complex.exp_add, map_add]; ring_nf

@[fun_prop] theorem continuous_character (a) : Continuous (character a) := by unfold character; fun_prop

theorem character_injective : Function.Injective character := fun a b h => by
  have d (a : ℂ × ℂ) (s : ℂ) : HasDerivAt (fun t : ℝ => character a (t * s)) (a.1 * s + a.2 * conj s) 0 := by
    convert (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (a.1 * s + a.2 * conj s)).cexp).comp_ofReal using 1
    · ext t; simp [character]; ring_nf
    · simp
  have e s := (d a s).unique (h ▸ d b s)
  have h1 : a.1 + a.2 = b.1 + b.2 := by simpa using e 1
  have h2 : a.1 - a.2 = b.1 - b.2 := mul_right_cancel₀ Complex.I_ne_zero (by have := e .I; rw [Complex.conj_I] at this; linear_combination this)
  exact Prod.ext (by linear_combination (h1 + h2) / 2) (by linear_combination (h1 - h2) / 2)

def triangle (w : ℕ) : Finset (ℕ × ℕ) := (range (w + 1)).biUnion antidiagonal

@[simp] theorem mem_triangle {w : ℕ} {p : ℕ × ℕ} : p ∈ triangle w ↔ p.1 + p.2 ≤ w := by simp [triangle]

theorem norm_character_sub_le (R : ℝ) (w : ℕ) : ∃ C, ∀ (a : ℂ × ℂ) (s : ℂ) (ϱ : ℝ), ‖a‖ ≤ R → ‖s‖ ≤ 2 * ϱ → ϱ ≤ 1 →
    ‖character a s - ∑ p ∈ triangle w, s ^ p.1 * conj s ^ p.2 / (p.1 ! * p.2 !) * (a.1 ^ p.1 * a.2 ^ p.2)‖ ≤ C * ϱ ^ (w + 1) := by
  refine ⟨(4 * R) ^ (w + 1) * Real.exp (4 * R), fun a s ϱ hR le one => ?_⟩
  have R0 := (norm_nonneg a).trans hR
  have pos : 0 ≤ ϱ := by linarith [norm_nonneg s]
  have b : ‖a.1 * s + a.2 * conj s‖ ≤ 4 * R * ϱ := by
    grw [norm_add_le, norm_mul, norm_mul, Complex.norm_conj, le, norm_fst_le a, norm_snd_le a, hR]; linarith
  have e : ∑ p ∈ triangle w, s ^ p.1 * conj s ^ p.2 / (p.1 ! * p.2 !) * (a.1 ^ p.1 * a.2 ^ p.2) =
      ∑ m ∈ range (w + 1), (a.1 * s + a.2 * conj s) ^ m / m ! := by
    rw [triangle, sum_biUnion fun m _ n _ ne => disjoint_left.2 fun p h k => ne ((mem_antidiagonal.1 h).symm.trans (mem_antidiagonal.1 k))]
    refine sum_congr rfl fun m _ => ?_
    rw [(Commute.all _ _).add_pow', sum_div]
    refine sum_congr rfl fun p h => ?_
    obtain rfl := mem_antidiagonal.1 h
    have ne (n : ℕ) : (n ! : ℂ) ≠ 0 := mod_cast n.factorial_ne_zero
    rw [nsmul_eq_mul, Nat.cast_add_choose, mul_pow, mul_pow]
    field_simp [ne]
  rw [e, mul_right_comm, ← mul_pow]
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp ..).trans ?_
  gcongr
  exact b.trans (mul_le_of_le_one_right (by positivity) one)

variable {N : Type} [Fintype N] [DecidableEq N] {a : N → ℂ × ℂ}

theorem exists_centres (inj : Function.Injective a) : ∃ (J : Type) (_ : Fintype J) (σ : J → ℂ) (η C : ℝ), 0 < η ∧ η ≤ 1 ∧
    (∀ j, 2 ≤ (σ j).re) ∧ ∀ b : N → ℂ × ℂ, (∀ n, dist (b n) (a n) < η) → ∀ s : J → ℂ, (∀ j, dist (s j) (σ j) < η) →
      ∃ B : N → J → ℂ, (∀ n j, ‖B n j‖ ≤ C) ∧ ∀ n m, ∑ j, B n j * character (b m) (s j) = if n = m then 1 else 0 := by
  classical
  let χ n : Multiplicative ℂ →* ℂ := ⟨⟨fun s => character (a n) s.toAdd, by simp⟩, fun _ _ => character_add ..⟩
  have li : LinearIndependent ℂ fun n => character (a n) :=
    (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp χ fun n m h => inj (character_injective (congrArg DFunLike.coe h))
  choose c hc using fun n => Finsupp.mem_span_range_iff_exists_finsupp.1
    ((span_flip_eq_top_iff_linearIndependent.2 li).ge (Submodule.mem_top (x := fun m => if n = m then (1 : ℂ) else 0)))
  let t := univ.biUnion fun n => (c n).support
  obtain ⟨R, hR⟩ := Finite.exists_le fun j : t => 2 - j.1.re
  let σ (j : t) : ℂ := j + R
  let B : Matrix N t ℂ := .of fun n j => c n j * character (a n) (-R)
  let X (s : (N → ℂ × ℂ) × (t → ℂ)) : Matrix t N ℂ := .of fun j m => character (s.1 m) (s.2 j)
  have one : B * X (a, σ) = 1 := by
    ext n m
    have := congrFun (hc n) m
    rw [(c n).sum_of_support_subset (s := t) (subset_biUnion_of_mem (fun n => (c n).support) (mem_univ n)) _ (by simp),
      Finset.sum_apply, ← sum_coe_sort] at this
    simp only [Pi.smul_apply, flip, smul_eq_mul] at this
    have e (j : t) : B n j * X (a, σ) j m = c n j * character (a m) j * (character (a n) (-R) * character (a m) R) := by
      simp only [B, X, σ, Matrix.of_apply, character_add]; ring
    rw [Matrix.mul_apply, sum_congr rfl fun j _ => e j, ← sum_mul, this, Matrix.one_apply]
    split_ifs with e <;> simp [e, ← character_add]
  have cont : Continuous fun s => B * X s := continuous_const.matrix_mul (continuous_matrix fun j m => by simp only [X, Matrix.of_apply, character]; fun_prop)
  let Y s n j := (B * X s).det⁻¹ * ((B * X s).adjugate * B) n j
  have ne : (B * X (a, σ)).det ≠ 0 := by simp [one]
  have cY : ContinuousAt Y (a, σ) := continuousAt_pi.2 fun n => continuousAt_pi.2 fun j =>
    (cont.matrix_det.continuousAt.inv₀ ne).mul ((cont.matrix_adjugate.matrix_mul continuous_const).matrix_elem n j).continuousAt
  obtain ⟨η, pos, near⟩ := Metric.eventually_nhds_iff.1 ((cont.matrix_det.continuousAt.eventually_ne ne).and
    (cY.norm.eventually_le_const (lt_add_one _)))
  refine ⟨t, inferInstance, σ, min η 1, ‖Y (a, σ)‖ + 1, by positivity, min_le_right .., fun j => by simp [σ]; linarith [hR j], fun b hb s h => ?_⟩
  obtain ⟨ne, le⟩ := @near (b, s) (max_lt ((dist_pi_lt_iff pos).2 fun n => (lt_min_iff.1 (hb n)).1)
    ((dist_pi_lt_iff pos).2 fun j => (lt_min_iff.1 (h j)).1))
  refine ⟨Y (b, s), fun n j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ n)).trans le, fun n m => ?_⟩
  simp only [Y, mul_assoc, ← mul_sum]
  change _ * ((B * X (b, s)).adjugate * B * X (b, s)) n m = _
  rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ ne, Matrix.one_apply]

theorem exists_small_disc {X : Type} [MeasurableSpace X] (μ : Measure X) (h : ℂ → X) {σ : ℂ} {η m : ℝ} (le : η ≤ 1) (pos : 0 < m)
    (big : .ofReal m ≤ μ (h '' Metric.ball σ η)) {P : ℕ} (hP : 0 < P) :
    ∃ s ∈ Metric.ball σ η, .ofReal (m / 9 / P ^ 2) ≤ μ (h '' (Metric.ball σ η ∩ Metric.closedBall s (2 / P))) := by
  have P0 : (0 : ℝ) < P := mod_cast hP
  let cell (s : ℂ) := (⌊P * (s - σ).re⌋, ⌊P * (s - σ).im⌋)
  let t := Icc (-P : ℤ) P ×ˢ Icc (-P : ℤ) P
  let F c := μ (h '' {s ∈ Metric.ball σ η | cell s = c})
  have floor {x : ℝ} (h : |x| ≤ 1) : ⌊P * x⌋ ∈ Icc (-P : ℤ) P := by
    rw [mem_Icc, Int.le_floor, Int.floor_le_iff]; push_cast; constructor <;> nlinarith [abs_le.1 h]
  have sum : ∑ _ ∈ t, ENNReal.ofReal (m / 9 / P ^ 2) ≤ ∑ c ∈ t, F c := by
    refine le_trans ?_ (big.trans ((measure_mono ?_).trans (measure_biUnion_finset_le ..)))
    · have : (#t : ℝ) ≤ 9 * P ^ 2 := by
        have : #(Icc (-P : ℤ) P) ≤ 3 * P := by simp; omega
        rw [card_product]; norm_cast; nlinarith
      rw [sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      exact ENNReal.ofReal_le_ofReal (by grw [this]; exact le_of_eq (by field_simp))
    rintro _ ⟨s, mem, rfl⟩
    have := (mem_ball_iff_norm.1 mem).le.trans le
    exact Set.mem_biUnion (x := cell s) (mem_product.2 ⟨floor ((Complex.abs_re_le_norm _).trans this),
      floor ((Complex.abs_im_le_norm _).trans this)⟩) ⟨s, ⟨mem, rfl⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := ENNReal.exists_le_of_sum_le ⟨(0, 0), by simp [t]⟩ sum
  obtain ⟨_, s, ⟨mem, rfl⟩, -⟩ := nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.2 (by positivity)).trans_le hc).ne'
  refine ⟨s, mem, hc.trans (measure_mono (Set.image_mono fun z ⟨m, e⟩ => ⟨m, ?_⟩))⟩
  have re := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst e)
  have im := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd e)
  simp only [← mul_sub, abs_mul, abs_of_pos P0, ← Complex.sub_re, ← Complex.sub_im, sub_sub_sub_cancel_right] at re im
  grw [mem_closedBall_iff_norm, Complex.norm_le_abs_re_add_abs_im, le_div_iff₀ P0]
  linarith

end FontaineMazurTheory.Local.Infinity
