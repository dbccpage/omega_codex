import Gln.Reciprocity.FontaineMazur.Traces.Pairing

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory

variable {Ω A B : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B]

namespace Boxes

variable {ι κ : Type} [Fintype ι] [Nonempty ι] {f g : ι → ℝ}

theorem sq_expect_le_expect (h : ∀ i, f i ^ 2 ≤ g i) : (𝔼 i, f i) ^ 2 ≤ 𝔼 i, g i := by
  have := expect_mul_sq_le_sq_mul_sq univ f fun _ => (1 : ℝ)
  simp only [mul_one, one_pow, Fintype.expect_const] at this
  exact this.trans (expect_le_expect fun i _ => h i)

theorem expect_le_sqrt_expect (h : ∀ i, f i ^ 2 ≤ g i) : 𝔼 i, f i ≤ √(𝔼 i, g i) :=
  le_sqrt_of_sq_le (sq_expect_le_expect h)

theorem expect_sqrt_le (h : ∀ i, 0 ≤ g i) : 𝔼 i, √(g i) ≤ √(𝔼 i, g i) :=
  expect_le_sqrt_expect fun i => (sq_sqrt (h i)).le

omit [Nonempty ι] in
theorem expect_choice_le_sum [Fintype κ] {f : κ → ι → ℝ} (h : ∀ k i, 0 ≤ f k i) (k : ι → κ) :
    𝔼 i, f (k i) i ≤ ∑ k, 𝔼 i, f k i := by
  rw [← expect_sum_comm]
  exact expect_le_expect fun i _ => single_le_sum (fun k _ => h k i) (mem_univ _)

end Boxes

namespace Traces.Points.Pairing

variable {P : Points} (β : P.Pairing) (y y' x x' x'' : P.Point Ω)

irreducible_def gap (β : P.Pairing) (x x' : P.Point Ω) : ℝ :=
  ⨆ f : {f : P.Point Ω → ℝ // ∀ a b, |f a - f b| ≤ β.dis a b}, |f.1 x - f.1 x'|

theorem gap_nonneg : 0 ≤ β.gap x x' := gap_def β x x' ▸ Real.iSup_nonneg fun _ => abs_nonneg _

theorem gap_le_localDistance : β.gap x x' ≤ β.dis x x' :=
  gap_def β x x' ▸ Real.iSup_le (fun f => f.2 _ _) (β.inducedDist_nonneg _ _)

theorem gap_comm : β.gap x x' = β.gap x' x := by
  rw [gap_def, gap_def]
  exact iSup_congr fun _ => abs_sub_comm _ _

theorem gap_le_dist : β.gap x x' ≤ dist x x' := (β.gap_le_localDistance _ _).trans (β.pairingDist_le_dist _ _)

@[simp] theorem gap_self : β.gap x x = 0 :=
  le_antisymm (by simpa using β.gap_le_dist x x) (β.gap_nonneg _ _)

theorem abs_sub_le_gap {f : P.Point Ω → ℝ} (h : ∀ a b, |f a - f b| ≤ β.dis a b) (x x') :
    |f x - f x'| ≤ β.gap x x' := by
  rw [gap_def]
  exact le_ciSup_of_le ⟨β.dis x x', Set.forall_mem_range.2 fun f => f.2 _ _⟩ ⟨f, h⟩ le_rfl

theorem abs_sub_le_mul_gap {f : P.Point Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b, |f a - f b| ≤ C * β.dis a b) (x x') : |f x - f x'| ≤ C * β.gap x x' := by
  obtain rfl | pos := hC.eq_or_lt
  · simpa using h x x'
  have := β.abs_sub_le_gap (f := fun a => f a / C)
  simp only [← sub_div, abs_div, abs_of_pos pos, div_le_iff₀' pos] at this
  exact this h x x'

theorem gap_triangle : β.gap x x'' ≤ β.gap x x' + β.gap x' x'' := by
  rw [gap_def β x x'']
  exact Real.iSup_le (fun f => (abs_sub_le _ (f.1 x') _).trans
    (add_le_add (β.abs_sub_le_gap f.2 _ _) (β.abs_sub_le_gap f.2 _ _)))
    (add_nonneg (β.gap_nonneg _ _) (β.gap_nonneg _ _))

theorem abs_gap_sub_le : |β.gap x y - β.gap x' y| ≤ β.gap x x' := by
  rw [abs_le]
  constructor <;> linarith [β.gap_triangle x x' y, β.gap_triangle x' x y, β.gap_comm x x']

theorem gap_le_gap_add_dist : β.gap x y ≤ β.gap x' y' + (dist x x' + dist y y') := by
  linarith [β.gap_triangle x x' y, β.gap_triangle x' y' y, β.gap_comm y y', β.gap_le_dist x x',
    β.gap_le_dist y y']

theorem gap_map_le (β' : P.Pairing) {F : P.Point A → P.Point B} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b, β'.dis (F a) (F b) ≤ C * β.dis a b) (x x') : β'.gap (F x) (F x') ≤ C * β.gap x x' := by
  have := β.abs_sub_le_mul_gap (f := fun a => β'.gap (F a) (F x')) hC
    (fun a b => ((β'.abs_gap_sub_le _ _ _).trans (β'.gap_le_localDistance _ _)).trans (h a b)) x x'
  simpa [abs_of_nonneg (β'.gap_nonneg _ _)] using this

theorem gap_map_le_gap (β' : P.Pairing) (F : P.Point A → P.Point B)
    (h : ∀ a b, β'.dis (F a) (F b) ≤ β.dis a b) (x x') : β'.gap (F x) (F x') ≤ β.gap x x' := by
  simpa using β.gap_map_le β' zero_le_one (by simpa using h) x x'

@[simp] theorem gap_relabel (e : A ≃ B) (x x') : β.gap (P.relabel e x) (P.relabel e x') = β.gap x x' :=
  le_antisymm (β.gap_map_le_gap β _ (by simp) _ _)
    (by simpa using β.gap_map_le_gap β (P.relabel e.symm) (by simp) (P.relabel e x) (P.relabel e x'))

theorem gap_sum_left_le (x x' : P.Point A) (y : P.Point B) : β.gap (P.sum x y) (P.sum x' y) ≤ β.gap x x' :=
  β.gap_map_le_gap β (P.sum · y) (by simp) _ _

theorem gap_sum_right_le (x : P.Point A) (y y' : P.Point B) : β.gap (P.sum x y) (P.sum x y') ≤ β.gap y y' :=
  β.gap_map_le_gap β (P.sum x) (by simp) _ _

theorem gap_sum_le (x x' : P.Point A) (y y' : P.Point B) :
    β.gap (P.sum x y) (P.sum x' y') ≤ β.gap x x' + β.gap y y' :=
  (β.gap_triangle _ _ _).trans (add_le_add (β.gap_sum_left_le _ _ _) (β.gap_sum_right_le _ _ _))

theorem abs_four_points_gap :
    |β.pair y x - β.pair y' x - (β.pair y x' - β.pair y' x')| ≤ dist y y' * β.gap x x' := by
  refine β.abs_sub_le_mul_gap (f := fun a => β.pair y a - β.pair y' a) dist_nonneg (fun a b => ?_) x x'
  have := β.four_points y' y a b
  rw [dist_comm] at this
  exact abs_le.2 ⟨by linarith, β.four_points y y' a b⟩

theorem abs_pair_sub_le_gap : |β.pair y x - β.pair y x'| ≤ ‖y‖ * β.gap x x' :=
  β.abs_sub_le_mul_gap (EuclideanCone.norm_nonneg _) (β.abs_pair_sub_le_norm_mul_pairingDist y) _ _

theorem pair_le_pair_add_gap : β.pair y x ≤ β.pair y x' + ‖y‖ * β.gap x x' := by
  linarith [le_of_abs_le (β.abs_pair_sub_le_gap y x x')]

theorem abs_norm_sub_le_gap : |‖x‖ - ‖x'‖| ≤ β.gap x x' := β.abs_sub_le_gap β.abs_norm_sub_le_pairingDist _ _

theorem gap_sq_le : β.gap x x' ^ 2 ≤ (‖x‖ ^ 2 - β.pair x x') + (‖x'‖ ^ 2 - β.pair x' x) := by
  have h := pow_le_pow_left₀ (β.gap_nonneg _ _) (β.gap_le_localDistance x x') 2
  have h' := pow_le_pow_left₀ (β.gap_nonneg _ _) (β.gap_le_localDistance x' x) 2
  rw [dis_sq_eq_norm_sq_add_sub_pair] at h h'
  rw [gap_comm] at h'
  linarith

theorem localDistance_sq_add_sq_le : β.dis x x' ^ 2 + β.dis x' x ^ 2 ≤ 2 * dist x x' * β.gap x x' := by
  have := le_of_abs_le (β.abs_four_points_gap x x' x x')
  simp only [pair_self, dis_sq_eq_norm_sq_add_sub_pair] at *
  linarith

theorem localDistance_sq_le_gap : β.dis x x' ^ 2 ≤ 2 * (‖x‖ + ‖x'‖) * β.gap x x' := by
  have : dist x x' ≤ ‖x‖ + ‖x'‖ := dist_triangle_right x x' 0
  nlinarith [β.localDistance_sq_add_sq_le x x', β.gap_nonneg x x', sq_nonneg (β.dis x' x)]

end Traces.Points.Pairing

namespace Traces.Model

variable (M : Model) {q : ℕ} {δ δ' c c' : ℝ} {x y : M.Point Ω}

theorem gap_mono (v : M.Place q) (pos : 0 < δ) (le : δ ≤ δ') (x x' : M.Point Ω) :
    (M.atDepth v δ).gap x x' ≤ (M.atDepth v δ').gap x x' :=
  (M.atDepth v δ').gap_map_le_gap _ id (M.atDepth_dis_mono v pos le) x x'

theorem expect_pair_le_inner_add (hq : q.Prime) (pos : 0 < δ) (hy : M.HeightLE y (δ * c))
    (hx : M.HeightLE x (δ * c')) :
    𝔼 v : M.Place q, (M.atDepth v δ).pair y x ≤ ⟪y, x⟫ + 2 * c + 2 * ‖y‖ * √c' := by
  have h := M.liouville (s := {q}) (by simpa using hq) pos hy hx
  simp only [sum_singleton] at h
  have half : 1 / 2 ≤ log q := le_trans (by linarith [log_two_gt_d9])
    (log_le_log two_pos (by exact_mod_cast hq.two_le))
  have hc := nonneg_of_mul_nonneg_right (M.height_nonneg hy) pos
  have hc' := nonneg_of_mul_nonneg_right (M.height_nonneg hx) pos
  have root : √(2 * (δ * log q) * (δ * c')) ≤ 2 * δ * log q * √c' := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hc']
    nlinarith [mul_nonneg (by positivity : 0 ≤ δ ^ 2 * log q * c') (sub_nonneg.2 half)]
  refine le_of_mul_le_mul_left ?_ (mul_pos pos (by linarith : 0 < log q))
  nlinarith [mul_le_mul_of_nonneg_left root (EuclideanCone.norm_nonneg y),
    mul_nonneg (mul_nonneg pos.le hc) (sub_nonneg.2 half)]

theorem dist_sq_le_expect_gap (hq : q.Prime) (pos : 0 < δ) (hy : M.HeightLE y (δ * c))
    (hx : M.HeightLE x (δ * c')) : dist y x ^ 2 ≤
      2 * (‖y‖ + ‖x‖) * 𝔼 v : M.Place q, (M.atDepth v δ).gap y x + 4 * c + 4 * ‖y‖ * √c' := by
  have := expect_le_expect (s := univ) fun (v : M.Place q) _ => (M.atDepth v δ).localDistance_sq_le_gap y x
  simp only [Points.Pairing.dis_sq_eq_norm_sq_add_sub_pair, expect_sub_distrib, ← mul_expect, Fintype.expect_const] at this
  linarith [M.expect_pair_le_inner_add hq pos hy hx, dist_sq_eq y x]

end Traces.Model

end FontaineMazurTheory
