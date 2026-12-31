import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.NoGaps

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {X X' Y Z : ℕ → Sys Ω}

section
variable (x : 𝓕.Rational X) (y : 𝓕.Rational Y)
include x y

theorem vol_convex (j : ℕ) : 𝓕.vol (X * Y ^ j) - 𝓕.vol X ∈
    Set.Icc (j * (𝓕.vol (X * Y) - 𝓕.vol X)) (j * (𝓕.vol (X * Y ^ (j + 1)) - 𝓕.vol (X * Y ^ j))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := vol_mul_sub_le x (y.pow j) y
    have b := mul_le_mul_of_nonneg_left (vol_mul_sub_le (x.mul (y.pow j)) y y) (Nat.cast_add_one_pos j).le
    simp only [mul_assoc, ← pow_succ] at a b
    constructor <;> push_cast <;> linarith [ih.1, ih.2]

theorem Saturation.sqrt_le_slope (j : ℕ) : √(𝓕.vol X) * √(𝓕.vol Y) ≤ (𝓕.vol (X ^ (j + 1) * Y) - 𝓕.vol (X ^ (j + 1))) / (2 * (j + 1)) := by
  have h := sqrt_vol_add_le (x.pow (j + 1)) y
  rw [Real.le_sqrt (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (vol_nonneg ((x.pow _).mul y)), add_sq, Real.sq_sqrt (vol_nonneg (x.pow _))] at h
  nth_rw 2 [vol_pow x] at h
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Nat.cast_succ] at h
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg √(𝓕.vol Y)]

theorem sqrt_le_inter : √(𝓕.vol X) * √(𝓕.vol Y) ≤ 𝓕.inter X Y := le_ciInf (Saturation.sqrt_le_slope x y)

theorem inter_nonneg : 0 ≤ 𝓕.inter X Y := (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (sqrt_le_inter x y)

theorem vol_mul_vol_le : 𝓕.vol X * 𝓕.vol Y ≤ 𝓕.inter X Y ^ 2 :=
  (Real.sqrt_le_left (inter_nonneg x y)).1 (Real.sqrt_mul (vol_nonneg x) _ ▸ sqrt_le_inter x y)

theorem vol_add_inter_le : 𝓕.vol X + 2 * 𝓕.inter X Y ≤ 𝓕.vol (X * Y) := by
  have : 𝓕.inter X Y ≤ _ := ciInf_le ⟨_, Set.forall_mem_range.2 (Saturation.sqrt_le_slope x y)⟩ 0
  simp at this; linarith

theorem tendsto_inter : Tendsto (fun j : ℕ => (𝓕.vol (X ^ j * Y) - 𝓕.vol (X ^ j)) / (2 * j)) atTop (𝓝 (𝓕.inter X Y)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  push_cast
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun i => ?_) ⟨_, Set.forall_mem_range.2 (Saturation.sqrt_le_slope x y)⟩
  have pos : (0 : ℝ) < (i + 1 : ℕ) := by positivity
  rw [← Nat.cast_add_one i]
  generalize i + 1 = j at pos ⊢
  have h := (vol_convex ((x.pow (j + 1)).pow j) y j).2
  rw [← mul_pow, vol_pow ((x.pow _).mul y), pow_right_comm, ← mul_pow, vol_pow ((x.pow _).mul y), vol_pow (x.pow _), vol_pow x] at h
  rw [vol_pow x, vol_pow x, div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < j * (j + 1) by positivity)
  push_cast at h ⊢; linarith

theorem inter_pow_left (j : ℕ) : 𝓕.inter (X ^ j) Y = j * 𝓕.inter X Y := by
  refine tendsto_nhds_unique (tendsto_inter (x.pow j) y) ?_
  obtain rfl | p := j.eq_zero_or_pos
  · simpa [← div_div] using tendsto_const_div_atTop_nhds_zero_nat _
  refine (((tendsto_inter x y).comp (tendsto_id.const_mul_atTop' p)).const_mul _).congr fun i => ?_
  simp only [Function.comp, id, pow_mul, Nat.cast_mul]
  field_simp

theorem inter_mul (z : 𝓕.Rational Z) : 𝓕.inter X (Y * Z) = 𝓕.inter X Y + 𝓕.inter X Z := by
  refine le_antisymm (sub_le_iff_le_add'.1 (le_ciInf fun s => ?_))
    (le_of_tendsto_of_tendsto' ((tendsto_inter x y).add (tendsto_inter x z)) (tendsto_inter x (y.mul z)) fun j => ?_)
  · have key {X} (x : 𝓕.Rational X) : 𝓕.inter X (Y * Z) - 𝓕.inter X Y ≤ (𝓕.vol (X * Z) - 𝓕.vol X) / 2 := by
      refine le_of_tendsto_of_tendsto ((tendsto_inter x (y.mul z)).sub (tendsto_inter x y))
        (((tendsto_vol (x.mul z) y).sub (tendsto_vol x y)).div_const 2) ((eventually_gt_atTop 0).mono fun j p => ?_)
      have := (vol_convex ((x.pow j).mul y) z j).1
      simp only [mul_pow, mul_right_comm _ (Z ^ j), ← mul_assoc]
      field_simp; linarith
    have := key (x.pow (s + 1))
    rw [inter_pow_left x (y.mul z), inter_pow_left x y, Nat.cast_succ] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  · rw [← add_div, ← mul_assoc]
    exact div_le_div_of_nonneg_right (by linarith [vol_mul_sub_le (x.pow j) y z]) (by positivity)

theorem inter_pow (j : ℕ) : 𝓕.inter X (Y ^ j) = j * 𝓕.inter X Y := by
  induction j with
  | zero => simp [inter]
  | succ j ih => rw [pow_succ, inter_mul x (y.pow j) y, ih]; push_cast; ring

theorem slow_inter : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).inter (fun n => X n ^ k n) (fun n => Y n ^ k n) = 𝓕.inter X Y := by
  filter_upwards [eventually_countable_forall.2 fun j => ((x.pow j).mul y).slow_pure.and (x.pow j).slow_pure] with k h
  refine iInf_congr fun j => ?_
  rw [← (h _).1.2, ← (h _).2.2]
  congr 3 <;> ext n <;> simp [mul_pow, pow_right_comm _ (k n)]

end

theorem inter_self (x : 𝓕.Rational X) : 𝓕.inter X X = 𝓕.vol X := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_inter x x)
    (add_zero (𝓕.vol X) ▸ (tendsto_const_div_atTop_nhds_zero_nat (𝓕.vol X / 2)).const_add (𝓕.vol X)) ((eventually_gt_atTop 0).mono fun j p => ?_)
  simp only [← pow_succ, vol_pow x]
  push_cast; field_simp; ring

theorem vol_mul_le (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.vol X * 𝓕.vol (X * Y) ≤ (𝓕.vol X + 𝓕.inter X Y) ^ 2 := by
  simpa only [inter_mul x x y, inter_self x] using vol_mul_vol_le x (x.mul y)

theorem Incl.inter_le (h : 𝓕.Incl X X') (x : 𝓕.Rational X) (x' : 𝓕.Rational X') (y : 𝓕.Rational Y) : 𝓕.inter X Y ≤ 𝓕.inter X' Y :=
  le_of_tendsto_of_tendsto' (tendsto_inter x y) (tendsto_inter x' y) fun j =>
    div_le_div_of_nonneg_right (by linarith [(h.pow j).vol_sub_le (x.pow j) (x'.pow j) y]) (by positivity)

theorem Covers.inter_le (h : 𝓕.Covers Y Z) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Over Z) : 𝓕.inter X Z ≤ 𝓕.inter X Y :=
  le_of_tendsto_of_tendsto' (tendsto_inter x (h.rational y z)) (tendsto_inter x y) fun j =>
    div_le_div_of_nonneg_right (sub_le_sub_right ((h.mul_left (x.pow j).over).vol_le ((x.pow j).mul y) ((x.pow j).over.mul z)) _) (by positivity)

end SteinbergRankThree.Hodge.Family
