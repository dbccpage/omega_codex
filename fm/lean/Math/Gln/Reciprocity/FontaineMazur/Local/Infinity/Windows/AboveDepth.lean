import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.ShortWindow
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.Ideals

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

namespace Sparse

variable {δ : Λ} (pos : 0 < δ) (apart : ∀ t : ℝ, 0 < t → ∀ p, t • δ ⊓ P p = 0) (blind : IsBlindLowDigitIndependent W δ)

def periods (j k : ℕ) : ℝ := (j * k : ℕ) * log 2

theorem periods_nonneg (j k : ℕ) : 0 ≤ periods j k := by unfold periods; positivity

theorem periods_add (i j k : ℕ) : periods i k + periods j k = periods (i + j) k := by simp [periods, add_mul]

theorem periods_le {i j : ℕ} (le : i ≤ j) (k : ℕ) : periods i k ≤ (j * k : ℕ) * log 2 := by unfold periods; gcongr

theorem bounded_periods (j : ℕ) : levels.Bounded (periods j) := ((bounded_mul j).const_mul (log 2)).mono fun _ => (mul_comm ..).le

theorem bounded_width (m : ℕ) : levels.Bounded fun k => (17 * (m * k) : ℕ) := by simpa only [mul_assoc] using bounded_mul (17 * m)

theorem eventually_shift {p : (ℕ → ℝ) → Prop} (h : ∀ᶠ a in atTop, p a) (l : ℕ → ℝ) : ∀ᶠ a : ℕ → ℝ in atTop, p fun k => a k + l k :=
  (tendsto_atTop_add_const_right _ l tendsto_id).eventually h

include pos apart blind

theorem eventually_transversal {i j m : ℕ} (m0 : 0 < m) (le : i + j ≤ m) : ∀ᶠ a : ℕ → ℝ in atTop, ∀ d : ℕ → ℝ,
    (∀ k, a k + periods i k ≤ d k) → levels.Small fun k => (G.pairingAt (exp (d k) • δ)).pair
      (legs W (a k) (periods i k) (value (17 * (m * k)))) (legs W (a k + periods i k) (periods j k) (value (17 * (m * k)))) := by
  have log1 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have sizes (k) : i * k + j * k ≤ m * k ∧ k ≤ m * k := ⟨add_mul i j k ▸ Nat.mul_le_mul_right k le, Nat.le_mul_of_pos_left k m0⟩
  obtain ⟨N, eN⟩ : ∃ N : ℕ → ℕ, ∀ k, i * k + N k = 17 * (m * k) := ⟨fun k => 17 * (m * k) - i * k, fun k => Nat.add_sub_cancel' (by have := sizes k; omega)⟩
  choose e he using fun k => exists_digits (eN k)
  filter_upwards [eventually_shift (blind (n := (i * ·)) (N := N) ⟨bounded_mul i, (bounded_width m).mono fun k =>
    (Real.log_le_self (N k).cast_nonneg).trans (Nat.cast_le.2 (by have := eN k; omega)),
    .of_forall fun k => by have := eN k; have := sizes k; omega⟩ (bounded_periods j)
    (.of_forall fun k => ⟨periods_nonneg .., by grw [periods, log1]; norm_cast; have := eN k; have := sizes k; omega⟩)) (periods i)]
    with a blind d deep
  specialize blind (fun k => a k + periods i k) (Scale.small_of_nonpos fun k => by simp [Real.log_natCast_nonneg])
  have wide {j} (le : j ≤ m) (k) : Wide X (periods j k) (spaced (i * k) (N k) (2 ^ (i * k))) :=
    (wide_value (n := 17 * (m * k)) (periods_nonneg ..) ((periods_le le k).trans (by gcongr ((?_ : ℕ) : ℝ) * _; omega))).congr (e k).symm
      (by simp [← he])
  obtain ⟨y₁, near, height⟩ := isLow_legs W (S := levels) (s := fun k => (17 * (m * k) : ℕ)) (u := fun k => a k + periods i k) a
    (wide (j := i) (by omega)) (bounded_periods i) (fun _ => Nat.cast_nonneg _) (fun k x => by
      grw [← he, value, Int.cast_natCast, Nat.abs_cast, ZMod.val_lt, ← Real.exp_one_pow, Nat.cast_pow, Nat.cast_ofNat, Real.exp_one_gt_two])
    ((((bounded_width m).add levels.small_one.bounded).small_log fun _ => by positivity).mono fun _ => by simp) (levels.small_const 0)
  refine ((blind.add ((near.mul_sqrt (bounded_periods j)).const_mul 2)).add (levels.small_const (1 / size δ))).mono fun k => ?_
  have t0 := Real.exp_pos (a k + periods i k)
  refine (pairingAt_anti pos.le t0 (Real.exp_le_exp.2 (deep k)) _ _).trans ?_
  have key := product_formula (y := legs W (a k) (periods i k) (spaced (i * k) (N k) (2 ^ (i * k))))
    ((smul_nonneg t0.le pos.le).lt_of_ne' (smul_ne_zero t0.ne' pos.ne')) (P.pos Nat.prime_two) (apart _ t0 2)
    (by simpa only [one_mul] using! noise_legs_coneAdd_lowInfoSubWhole W (a := a k) (k := i * k) one_ne_zero fun x => (2 ^ (i * k) : ℕ) * value (N k) x)
    noise_htLE_lowInfoSubWhole le_rfl (height k) (legs W (a k + periods i k) (periods j k) (spaced (i * k) (N k) (2 ^ (i * k)))) 0
  rw [← Real.sqrt_sq (EuclideanCone.norm_nonneg _), (wide (by omega) k).norm_sq] at key
  simp only [Points.Pairing.pair_zero, EuclideanCone.norm_zero, mul_zero, add_zero, sub_zero, size_smul] at key
  rw [mul_assoc, mul_le_iff_le_one_right t0, ← le_div_iff₀' (size_pos pos)] at key
  rw [← relabel_legs W (e k) (he k), ← relabel_legs W (e k) (he k), Points.Pairing.pair_relabel]
  linarith

end Sparse

open Sparse in
theorem IsBlindLowDigitIndependent.collapse {W : ReceivesPaths X G V} {δ : Λ} (blind : IsBlindLowDigitIndependent W δ) (pos : 0 < δ)
    (apart : ∀ t : ℝ, 0 < t → ∀ p, t • δ ⊓ P p = 0) : (ideals W).Collapse δ := by
  obtain ⟨C, R, ne, bound, short⟩ := exists_spacing W pos apart blind
  refine ⟨C, fun m => ⟨R, bound, eventually_atTop.1 ((eventually_all_finite (Set.finite_Iio m)).2 fun j (lt : j < m) => ?_)⟩⟩
  have m0 : 0 < m := by omega
  have := moderate_of_bounded (bounded_mul m)
  have := moderate_of_bounded (bounded_width m)
  have wide {j} (le : j ≤ m) (k) : Wide X (periods j k) (spaced (m * k) (17 * (m * k)) (R k)) :=
    wide_spaced_low (periods_nonneg ..) (periods_le le k) _ _
  have iff {j} (le : j ≤ m) (a d : ℕ → ℝ) := noise_small_pair_lowInfoSubWhole_iff (fun k => G.pairingAt (exp (d k) • δ))
    (isSharp_ideal W (S := levels) (wide le) (fun _ => carries_spaced ..) a).isCrudeSubgroup
  have join {i j} (le : i + j ≤ m) (a d : ℕ → ℝ) := group_ideal_add W (fun k => G.pairingAt (exp (d k) • δ)) (n := (m * ·)) (a := a)
    (bounded_width m) (fun _ => by omega) ne (periods_nonneg i) (periods_nonneg j) fun k => (periods_add i j k).trans_le (periods_le le k)
  simp only [periods_add] at join
  have long (j) (le : j ≤ m) : ∀ᶠ a : ℕ → ℝ in atTop, levels.Small fun k => -(G.pairingAt (exp (a k + periods 1 k) • δ)).pair
      (negFirstVariableNoise G _ _) (legs W (a k) (periods j k) (spaced (m * k) (17 * (m * k)) (R k))) := by
    induction j with
    | zero =>
      refine .of_forall fun a => Scale.small_of_nonpos fun k => ?_
      rw [EuclideanCone.norm_eq_zero.1 (sq_eq_zero_iff.1 (((wide le k).norm_sq W (a k)).trans (by simp [periods])))]
      simp
    | succ j ih =>
      rw [add_comm j] at le ⊢
      filter_upwards [short m m0, eventually_shift (ih (by omega)) (periods 1), eventually_transversal W pos apart blind m0 le]
        with a short rest transversal
      refine (iff le a _).2 fun E x => join le a _ (rest.mono fun k => ?_) (transversal _ fun _ => le_rfl) E
        ((iff m0 a _).1 (by simpa only [periods, Nat.succ_eq_add_one, zero_add, one_mul] using short) E x)
      exact neg_le_neg (pairingAt_anti pos.le (Real.exp_pos _) (by simpa using periods_nonneg 1 k) _ _)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  filter_upwards [eventually_shift (long i (by omega)) (periods j), eventually_transversal W pos apart blind m0 le_rfl]
    with u rest transversal _ E x mem
  have depth (k : ℕ) : u k + periods j k + periods 1 k = u k + (j + 1) * k * log 2 := by simp only [periods]; push_cast; ring
  simp only [depth] at rest
  refine join le_rfl u _ rest (transversal _ fun k => by linarith [depth k, periods_nonneg 1 k]) E ?_
  simp only [← Nat.cast_mul j] at mem
  simpa using (arrow_ideal W (a := u) (θ := fun _ x => (x, 0)) (fun k => wide_value (periods_nonneg j k) (periods_le lt.le k)) (wide lt.le)
    (fun _ => carries_spaced ..) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => ⟨1, one_ne_zero, by simp [spaced, value]⟩).map_mem (fun _ => .inl _ _) mem

end FontaineMazurTheory.Local.Infinity.Legs
