import Gln.GaussianModel.TensorProducts.Windows.Frame
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.UnitMajorant
import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory FormsAsCovers.Boundary Real
open Chain.Blocks (decay)
open scoped RealInnerProductSpace Matrix

variable {n j : ℕ} {W ε : ℝ} {ξ : Euc (Fin n)} {u η : Fin n → 𝔸} {i : Fin n}

variable (n) in
def seed : Test (Fin n) ℝ := .cell (Entry.round _ 1) 0 1

theorem seed_apply : seed n u = open Classical in if finite u ∈ lattice _ 1 then Entry.round _ 1 (real u) else 0 := by
  rw [seed, Test.cell_apply _ _ one_ne_zero, sub_zero]

theorem seed_nonneg : 0 ≤ seed n u := by rw [seed_apply]; split; exacts [(Entry.isBump_round one_pos).nonneg _, le_rfl]

theorem integral_seed : 0 < ∫ u, seed n u := by simpa [seed, Test.integral_cell] using (Entry.isBump_round (E := Euc (Fin n)) one_pos).integral_pos

variable (n) in
def bell : Test (Fin n) ℝ := (2 / ∫ u, seed n u) • Test.mirror (seed n)

theorem bell_zero : bell n 0 = 2 := by rw [bell, Test.smul_apply, Test.mirror_apply_zero]; exact div_mul_cancel₀ _ integral_seed.ne'

theorem bell_nonneg : 0 ≤ bell n u := mul_nonneg (div_pos two_pos integral_seed).le <| by
  rw [seed, Label.mirror_cell_one (Entry.isBump_round one_pos).even]; split; exacts [(Entry.isBump_round one_pos).definite _, le_rfl]

def width (j : ℕ) (W : ℝ) (i : Fin n) : ℝ := if i < j then (8 * (n + 1) : ℝ)⁻¹ else max W 1

theorem le_width : (8 * (n + 1) : ℝ)⁻¹ ≤ width j W i := by
  unfold width; split; exacts [le_rfl, le_max_of_le_right (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))]

theorem width_pos : 0 < width j W i := lt_of_lt_of_le (by positivity) le_width

variable (n j W) in
def widen : GL (Fin n) 𝔸 := .mkOfMulEqOne (.diagonal fun i => (width j W i, 1)) (.diagonal fun i => ((width j W i)⁻¹, 1)) (by simp [width_pos.ne', ← Prod.one_eq_mk])

theorem widen_mulVec : (widen n j W).1 *ᵥ u = vec (.toLp 2 fun i => width j W i * real u i) (finite u) := by ext1 i; simp [widen, Matrix.mulVec_diagonal, Prod.ext_iff]

theorem inv_widen : (widen n j W)⁻¹.1 = .diagonal fun i => ((width j W i)⁻¹, 1) := rfl

variable (n j W) in
def firstTestFunction : Test (Fin n) ℝ := (widen n j W)⁻¹ • bell n

theorem firstTestFunction_apply : firstTestFunction n j W u = bell n ((widen n j W).1 *ᵥ u) := by rw [firstTestFunction, Test.act_apply, inv_inv]

variable (n j W) in
theorem exists_mirror_slab_eq_mul_seed : ∃ C > 0, ∀ η, Test.mirror (firstTestFunction n j W) η = C * seed n (vec (.toLp 2 fun i => (width j W i)⁻¹ * real η i) (finite η)) := by
  refine ⟨absDet (widen n j W)⁻¹ * (2 / ∫ u, seed n u), mul_pos (absDet_pos _) (div_pos two_pos integral_seed), fun η => ?_⟩
  rw [firstTestFunction, Test.mirror_act, bell, LinearMap.map_smul, show Test.mirror (Test.mirror (seed n)) = seed n from Label.mirror_mirror_cell (Entry.isBump_round one_pos).even,
    show dualGL (widen n j W)⁻¹ = widen n j W from Units.ext (Matrix.diagonal_transpose _), Test.smul_apply, Test.act_apply, Test.smul_apply, mul_assoc, inv_widen]
  congr 3; ext1 i; simp [Matrix.mulVec_diagonal, Prod.ext_iff]

theorem distorts_widen : Test.LevelSeminormBound ((widen n j W).1 *ᵥ ·) 1 (max 1 (n * n * (|W| + 8 * (n + 1))) ^ 2) := by
  have one : (1 : ℝ) ≤ 8 * (n + 1) := by linarith [n.cast_nonneg (α := ℝ)]
  have key {a : Fin n → ℝ} (p : ∀ i, 0 < a i) (h : ∀ i, a i ≤ |W| + 8 * (n + 1)) (i k) :
      (Matrix.diagonal (fun i => ((a i, 1) : 𝔸)) i k).2 ∈ multiples ((1 : ℕ) : ℚ)⁻¹ ∧ |(Matrix.diagonal (fun i => ((a i, 1) : 𝔸)) i k).1| ≤ |W| + 8 * (n + 1) := by
    rw [Matrix.diagonal_apply]; split
    exacts [by simpa [mem_multiples_one, abs_of_pos (p i)] using h i, by simpa using (p i).le.trans (h i)]
  simpa only [Fintype.card_fin] using Test.LevelSeminormBound.of_entries (P := (widen n j W).1) (Q := (widen n j W)⁻¹.1) (fun x => by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])
    one_ne_zero (key (fun _ => width_pos) fun i => by have := inv_le_one_of_one_le₀ one; unfold width; split; exacts [by linarith [abs_nonneg W], max_le (by linarith [le_abs_self W]) (by linarith [abs_nonneg W])])
    (key (fun _ => inv_pos.2 width_pos) fun i => le_add_of_nonneg_of_le (abs_nonneg _) (inv_le_of_inv_le₀ (by positivity) le_width))

variable (j W ξ) in
def probe : Test (Fin n) ℝ := Test.mirror (Test.translate (vec ξ 0) (Test.mirror (firstTestFunction n j W)))

theorem level_shift {φ : Test (Fin n) ℝ} : (Test.translate (vec ξ 0) φ).level ∣ φ.level := Test.level_translate_dvd dvd_rfl (zero_mem _)

theorem level_probe_dvd_one : (probe j W ξ).level ∣ 1 := (Test.level_mirror_dvd _).trans <| level_shift.trans <| (Test.level_mirror_dvd _).trans <|
  (distorts_widen.dvd fun _ => firstTestFunction_apply).trans <| by rw [one_mul]; exact (Test.level_smul_dvd ..).trans ((Test.level_mirror_dvd _).trans (by simp [seed]))

theorem testFunction_apply_eq_cos_mul : probe j W ξ u = cos (2 * π * ⟪ξ, real u⟫) * firstTestFunction n j W u := by
  rw [probe, Bars.mirror_translate_even (Test.mirror_neg _), Test.mirror_mirror, psi_dotProduct,
    show firstTestFunction n j W (-u) = firstTestFunction n j W u by simp only [firstTestFunction_apply, Matrix.mulVec_neg, bell, Test.smul_apply, Test.mirror_neg], add_self_div_two, finite_vec, dotProduct_zero,
    psi_finite_eq_one.2 (zero_mem _), mul_one, fourierChar_apply, Complex.exp_ofReal_mul_I_re, real_vec, real_inner_comm]

theorem mirror_testFunction_nonneg : 0 ≤ Test.mirror (probe j W ξ) η := by
  obtain ⟨C, p, e⟩ := exists_mirror_slab_eq_mul_seed n j W
  simp only [probe, Test.mirror_mirror, Test.translate_apply, e]
  exact div_nonneg (add_nonneg (mul_nonneg p.le seed_nonneg) (mul_nonneg p.le seed_nonneg)) two_pos.le

theorem exists_abs_sub_le_width_of_mirror_probe_ne_zero (h : Test.mirror (probe j W ξ) η ≠ 0) : ∃ m : ℤˣ, ∀ i, |(m : ℤ) * real η i - ξ i| ≤ width j W i := by
  obtain ⟨C, p, e⟩ := exists_mirror_slab_eq_mul_seed n j W
  classical
  have key {η} (z : Test.mirror (firstTestFunction n j W) η ≠ 0) (i) : |real η i| ≤ width j W i := by
    rw [e, seed_apply] at z
    have := (abs_le_norm _ i).trans (not_le.1 (mt (Entry.isBump_round one_pos).support (ite_ne_right_iff.1 (right_ne_zero_of_mul z)).2)).le
    simpa [abs_mul, abs_of_pos width_pos, inv_mul_le_one₀ width_pos] using this
  rw [probe, Test.mirror_mirror, Test.translate_apply, Test.translate_apply] at h
  by_cases z : Test.mirror (firstTestFunction n j W) (η - vec ξ 0) = 0
  exacts [⟨-1, by simpa using key (η := -η - vec ξ 0) (by simpa [z] using h)⟩, ⟨1, by simpa using key z⟩]

theorem integral_testFunction (l : i < j) (h : 1 / 2 ≤ |ξ i|) : ∫ u, probe j W ξ u = 0 := not_not.1 fun z => by
  obtain ⟨m, b⟩ := exists_abs_sub_le_width_of_mirror_probe_ne_zero ((Test.mirror_apply_zero _).trans_ne z)
  have : |ξ i| ≤ width j W i := by simpa using b i
  rw [width, ite_eq_left l] at this
  linarith [inv_anti₀ (show (0 : ℝ) < 8 by simp) (show (8 : ℝ) ≤ 8 * (n + 1) by simp)]

variable (n) in
theorem gauge_windowTest_le (k : ℕ) : ∃ C : ℕ, ∀ j (W : ℝ) (ξ : Euc (Fin n)), 2 ≤ W → ‖ξ‖ ≤ W → (probe j W ξ).gauge k ≤ W ^ C := by
  let ι := {p : ℕ × ℝ × Euc (Fin n) // 2 ≤ p.2.1 ∧ ‖p.2.2‖ ≤ p.2.1}
  let R (p : ι) := p.1.2.1
  let G (φ : ι → Test (Fin n) ℝ) := ∀ k, Limit.Bounded R fun p => (φ p).gauge k
  have mirror {φ} (h : G φ) : G fun p => Test.mirror (φ p) := fun k =>
    let ⟨l, C, _, b⟩ := Test.gauge_mirror_le (ι := Fin n) k; ((Limit.Bounded.const C).mul (h l)).of_nonneg (fun _ => Test.gauge_nonneg ..) fun _ => b _
  have a : G fun p => firstTestFunction n p.1.1 (R p) := fun k =>
    .of_nonneg (by bounded) (fun _ => Test.gauge_nonneg ..) fun p => (distorts_widen (j := p.1.1) (W := R p)).gauge_le (fun _ => firstTestFunction_apply) k
  have b : G fun p => Test.translate (vec p.1.2.2 0) (Test.mirror (firstTestFunction n p.1.1 (R p))) := fun k =>
    ((show Limit.Bounded R fun p => (1 + R p) ^ k by bounded).mul (mirror a k)).of_nonneg (fun _ => Test.gauge_nonneg ..) fun p =>
      (Test.gauge_le level_shift (Test.level_ne_zero _) (Test.seminorm_translate_le ..)).trans <| (mul_left_comm ..).trans_le <|
        mul_le_mul_of_nonneg_right (by gcongr; exact p.2.2) (Test.gauge_nonneg ..)
  exact ((Limit.bounded_iff_two_le fun p : ι => p.2.1).1 (mirror b k)).imp fun C h j W ξ x y => le_of_abs_le (h ⟨(j, W, ξ), x, y⟩)

variable (n) in
theorem exists_pow_mul_slab_le (k : ℕ) : ∃ C ≥ 0, ∀ j (W : ℝ) u (i : Fin n), 0 ≤ W → (1 + ‖real u‖ + if j ≤ i.1 then W * |real u i| else 0) ^ k * firstTestFunction n j W u ≤ C := by
  have := (bell n).seminorm_nonneg k
  refine ⟨(8 * (n + 1) + 1) ^ k * (bell n).seminorm k, by positivity, fun j W u i p => ?_⟩
  obtain ⟨y, e⟩ : ∃ y, (widen n j W).1 *ᵥ u = y := ⟨_, rfl⟩
  have val (i) : |real y i| = width j W i * |real u i| := by simp [← e, widen_mulVec, abs_of_pos width_pos]
  have a : ‖real u‖ ≤ ‖(8 * (n + 1) : ℝ) • real y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; gcongr with i
    rw [PiLp.smul_apply, norm_smul_of_nonneg (by positivity), norm_eq_abs, norm_eq_abs, val, ← inv_mul_le_iff₀ (by positivity)]
    gcongr; exact le_width
  rw [norm_smul_of_nonneg (by positivity)] at a
  have b : (if j ≤ i.1 then W * |real u i| else 0) ≤ ‖real y‖ := by
    split_ifs with l
    exacts [le_trans (by rw [val, width, ite_eq_right l.not_gt]; gcongr; simp) (abs_le_norm _ i), norm_nonneg _]
  rw [firstTestFunction_apply, e]
  calc _ ≤ ((8 * (n + 1) + 1) * (1 + ‖real y‖)) ^ k * ((bell n).seminorm k * decay k (real y)) := by
        gcongr; exacts [bell_nonneg, by linarith [n.cast_nonneg (α := ℝ)], le_of_abs_le (Chain.Blocks.abs_le_decay ..)]
    _ = _ := by rw [mul_pow, decay]; field_simp

theorem firstTestFunction_nonneg : 0 ≤ firstTestFunction n j W u := firstTestFunction_apply (j := j) (W := W) (u := u) ▸ bell_nonneg

theorem abs_probe_le_slab : |probe j W ξ u| ≤ firstTestFunction n j W u := by
  rw [testFunction_apply_eq_cos_mul, abs_mul, abs_of_nonneg firstTestFunction_nonneg]; exact mul_le_of_le_one_left firstTestFunction_nonneg (abs_cos_le_one _)

end GaussianTensorProducts.Window
