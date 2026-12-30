import Gln.Reciprocity.FontaineMazur.Fibres.Barycentre
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum

noncomputable section

open Finset Real Filter Topology RealFiltration EuclideanCone
open scoped NNReal RealInnerProductSpace CatZeroCone

namespace FontaineMazurTheory.DeRham.Generation

open Fibres Traces

variable {Λ : DepthSpace} {K : Type} [Fintype K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ}
  (V : PlaceDepths P bad law) {W : Bundle Λ} {s s' : Finset ℕ} {A T e h m : ℝ}
  {z z' : ℕ → K → RealFiltration W.Sub} {x x' : K → RealFiltration W.Sub} {y : RealFiltration W.Sub}

def terms (s : Finset ℕ) (A : ℝ) (z : ℕ → K → RealFiltration W.Sub) (y : RealFiltration W.Sub) : ℝ :=
  A⁻¹ * ∑ v ∈ s ×ˢ (univ : Finset K), pairing ((A / v.1) • V v.1 v.2) y (z v.1 v.2)

def centre (s : Finset ℕ) (A : ℝ) (z : ℕ → K → RealFiltration W.Sub) : RealFiltration W.Sub :=
  A⁻¹.toNNReal • barycentre (s ×ˢ (univ : Finset K)) (fun v => (A / v.1) • V v.1 v.2) fun v => z v.1 v.2

abbrev centre₂ (s s' : Finset ℕ) (A : ℝ) (x x' : K → RealFiltration W.Sub) : RealFiltration W.Sub :=
  centre V (s ∪ s') A fun p => if p ∈ s then x else x'

theorem tendsto_weight_window {w : ℝ} (hw : 0 ≤ w) : Tendsto (fun X => weight (window w X)) atTop (𝓝 w) := by
  obtain ⟨C, hC⟩ := Window.abs_weight_sub_le
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨L, two, lt⟩ := ((eventually_ge_atTop (2 : ℝ)).and (tendsto_inv_atTop_zero.eventually_lt_const pos)).exists
  exact (eventually_ge_atTop (L ^ C)).mono fun X le => (hC two le hw).trans_lt lt

theorem eventually_good (bad : Finset ℕ) (w : ℝ) : ∀ᶠ X in atTop, ∀ p ∈ window w X, p.Prime ∧ p ∉ bad := by
  filter_upwards [bad.eventually_all.2 fun p _ => eventually_gt_atTop (p : ℝ)] with X lt p hp
  exact ⟨(mem_window.1 hp).1, fun mem => (lt p mem).not_ge (mem_window.1 hp).2.1⟩

theorem centre_congr (eq : ∀ p ∈ s, z p = z' p) : centre V s A z = centre V s A z' := by
  rw [centre, centre, barycentre_eq_barycentre (t := s ×ˢ univ) (δ' := fun v => (A / v.1) • V v.1 v.2)
    (x' := fun v => z' v.1 v.2) fun _ => sum_congr rfl fun v hv => by rw [eq _ (mem_product.1 hv).1]]

theorem terms_union (apart : Disjoint s s') : terms V (s ∪ s') A z y = terms V s A z y + terms V s' A z y := by
  simp only [terms, sum_product, sum_union apart, mul_add]

theorem terms_congr (eq : ∀ p ∈ s, z p = z' p) : terms V s A z y = terms V s A z' y := by
  unfold terms
  exact congrArg (A⁻¹ * ·) (sum_congr rfl fun v hv => by rw [eq _ (mem_product.1 hv).1])

theorem terms_ite (apart : Disjoint s s') : terms V (s ∪ s') A (fun p => if p ∈ s then x else x') y =
    terms V s A (fun _ => x) y + terms V s' A (fun _ => x') y := by
  rw [terms_union V apart, terms_congr V fun _ hp => if_pos hp,
    terms_congr V (s := s') fun _ hp => if_neg (disjoint_right.1 apart hp)]

variable (hA : 0 < A)
include hA

theorem apart_div (s : Finset (ℕ × K)) : Depth.Apart s fun v => (A / v.1) • V v.1 v.2 := by
  simpa using apart_depth V hA 0 s

theorem depth_nonneg (p : ℕ) (g : K) : 0 ≤ (A / p) • V p g := smul_nonneg (by positivity) (V.nonneg ..)

theorem sum_size_le {F : ℕ × K → ℝ} (hT : 0 ≤ T) (le : ∀ p ∈ s, ∀ g, F (p, g) ≤ T) :
    A⁻¹ * ∑ v ∈ s ×ˢ (univ : Finset K), size ((A / v.1) • V v.1 v.2) * F v ≤ weight s * T := by
  rw [sum_size_depth_mul, inv_mul_cancel_left₀ hA.ne', weight, sum_mul]
  exact placeSum_le V le fun _ _ => hT

theorem sum_size_eq (good : ∀ p ∈ s, p.Prime ∧ p ∉ bad) (c : ℝ) :
    A⁻¹ * ∑ v ∈ s ×ˢ (univ : Finset K), size ((A / v.1) • V v.1 v.2) * c = weight s * c := by
  rw [sum_size_depth_mul V A fun _ => c, inv_mul_cancel_left₀ hA.ne', weight, sum_mul]
  exact placeSum_eq V (fun p h => (good p h).1) (fun p h => (good p h).2) _

theorem terms_smul_left (f : ℝ≥0) : terms V s A z (f • y) = f * terms V s A z y := by
  simp only [terms, pairing_smul_left (depth_nonneg V hA _ _), ← mul_sum, mul_left_comm]

theorem terms_smul {f : ℝ≥0} (pos : 0 < f) :
    terms V s A (fun p g => f • z p g) y = f * terms V s (f * A) z y := by
  simp only [terms, pairing_smul_right (depth_nonneg V hA _ _), smul_smul, mul_div_assoc]
  field_simp

theorem centre_smul {f : ℝ≥0} (pos : 0 < f) :
    centre V s A (fun p g => f • z p g) = f • centre V s (f * A) z := by
  rw [centre, barycentre_smul (fun _ _ => depth_nonneg V hA _ _)]
  simp only [centre, smul_smul, mul_div_assoc, Real.toNNReal_inv, Real.toNNReal_mul f.coe_nonneg,
    Real.toNNReal_coe, mul_inv (a := f), mul_inv_cancel_left₀ pos.ne']

theorem terms_translate (good : ∀ p ∈ s, p.Prime ∧ p ∉ bad) (c : ℝ) :
    terms V s A (fun p g => (z p g).translate c) y = terms V s A z y + weight s * (c * y.mean) := by
  simp only [terms, pairing_translate_right (depth_nonneg V hA _ _), mul_left_comm c, sum_add_distrib, mul_add,
    sum_size_eq V hA good]

theorem terms_translate_left (c : ℝ) :
    terms V s A z (y.translate c) = terms V s A z y + c * placeSum V s fun p g => (z p g).mean := by
  simp only [terms, pairing_translate_left (depth_nonneg V hA _ _), sum_add_distrib, ← mul_sum, sum_size_depth_mul]
  field_simp

theorem abs_terms_sub_le (hT : 0 ≤ T) (he : 0 ≤ e) (norm : ∀ p ∈ s, ∀ g, ‖z p g‖ ≤ T)
    (near : ∀ p ∈ s, ∀ g, dist (z p g) (z' p g) ≤ e) (y y' : RealFiltration W.Sub) :
    |terms V s A z y - terms V s A z' y'| ≤ weight s * (T * dist y y' + ‖y'‖ * e) := by
  have := EuclideanCone.norm_nonneg y'
  refine le_trans ?_ (sum_size_le V hA (F := fun v => ‖z v.1 v.2‖ * dist y y' + ‖y'‖ * dist (z v.1 v.2) (z' v.1 v.2))
    (by positivity) fun p hp g => by grw [norm p hp g, near p hp g])
  rw [terms, terms, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hA), ← sum_sub_distrib]
  grw [abs_sum_le_sum_abs]
  gcongr with v
  exact (abs_pairing_sub_le (depth_nonneg V hA _ _) ..).trans_eq (by ring)

variable [W.IsNeutral]

theorem terms_sub_le (hy : HtLE y (A * h)) : terms V s A z y - h ≤ ⟪y, centre V s A z⟫ := by
  have := (isBarycentre_barycentre (apart_div V hA (s ×ˢ univ)) fun v => z v.1 v.2).le_inner hy
  rw [centre, EuclideanCone.inner_smul_right, Real.coe_toNNReal _ (by positivity)]
  grw [← this, mul_sub, inv_mul_cancel_left₀ hA.ne', terms]

theorem heightLE_centre (s : Finset ℕ) (z : ℕ → K → RealFiltration W.Sub) :
    HtLE (centre V s A z) (A * (terms V s A z (centre V s A z) - ‖centre V s A z‖ ^ 2)) := by
  refine ((isBarycentre_barycentre (apart_div V hA (s ×ˢ univ)) fun v => z v.1 v.2).htLE.smul _).mono (le_of_eq ?_)
  rw [centre, terms_smul_left V hA, EuclideanCone.norm_smul, Real.coe_toNNReal _ (by positivity), terms]
  field_simp

theorem norm_centre_le (hT : 0 ≤ T) (norm : ∀ p ∈ s, ∀ g, ‖z p g‖ ≤ T) : ‖centre V s A z‖ ≤ weight s * T := by
  rw [centre, EuclideanCone.norm_smul, Real.coe_toNNReal _ (by positivity)]
  grw [norm_barycentre_le (apart_div V hA _)]
  exact sum_size_le V hA hT norm

theorem dist_centre_le (he : 0 ≤ e) (near : ∀ p ∈ s, ∀ g, dist (z p g) (z' p g) ≤ e) :
    dist (centre V s A z) (centre V s A z') ≤ weight s * e := by
  rw [centre, centre, EuclideanCone.dist_smul_smul, Real.coe_toNNReal _ (by positivity)]
  grw [dist_barycentre_le (apart_div V hA _)]
  exact sum_size_le V hA he near

theorem isBounded_centre (hT : 0 ≤ T) (bounded : ∀ p ∈ s, ∀ g, (z p g).IsBounded T) :
    (centre V s A z).IsBounded (weight s * T) := by
  refine ((isBounded_barycentre (apart_div V hA _) (R := fun _ => T) fun v hv =>
    bounded v.1 (mem_product.1 hv).1 v.2).smul A⁻¹.toNNReal).mono ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  exact sum_size_le V hA hT fun _ _ _ => le_rfl

theorem mean_centre : (centre V s A z).mean = placeSum V s fun p g => (z p g).mean := by
  rw [centre, mean_smul, Real.coe_toNNReal _ (by positivity), mean_barycentre (apart_div V hA _), sum_size_depth_mul,
    inv_mul_cancel_left₀ hA.ne']

theorem centre_translate (good : ∀ p ∈ s, p.Prime ∧ p ∉ bad) (c : ℝ) :
    centre V s A (fun p g => (z p g).translate c) = (centre V s A z).translate (weight s * c) := by
  rw [centre, barycentre_translate (apart_div V hA _), smul_translate, Real.coe_toNNReal _ (by positivity),
    sum_size_eq V hA good, centre]

variable (apart : Disjoint s s')
include apart

theorem le_inner_centre₂ (x x' : K → RealFiltration W.Sub) :
    ‖centre V s A fun _ => x‖ ^ 2 + terms V s' A (fun _ => x') (centre V s A fun _ => x) ≤
    ⟪centre V s A fun _ => x, centre₂ V s s' A x x'⟫ := by
  refine le_trans ?_ (terms_sub_le V hA (heightLE_centre V hA s fun _ => x))
  rw [terms_ite V apart]
  linarith

theorem norm_centre₂_sq_le (x : K → RealFiltration W.Sub) (hT : 0 ≤ T) (norm : ∀ g, ‖x' g‖ ≤ T) : ‖centre₂ V s s' A x x'‖ ^ 2 ≤
    ‖centre V s A fun _ => x‖ ^ 2 + 2 * terms V s' A (fun _ => x') (centre V s A fun _ => x) + (weight s' * T) ^ 2 := by
  have test := terms_sub_le V hA (s := s) (z := fun _ => x) (heightLE_centre V hA (s ∪ s') fun p => if p ∈ s then x else x')
  rw [terms_ite V apart] at test
  have moved := (abs_le.1 (abs_terms_sub_le V hA (s := s') hT le_rfl (fun _ _ => norm) (fun _ _ _ => (dist_self _).le)
    (centre₂ V s s' A x x') (centre V s A fun _ => x))).2
  linarith [dist_sq_eq (centre₂ V s s' A x x') (centre V s A fun _ => x),
    sq_nonneg (dist (centre₂ V s s' A x x') (centre V s A fun _ => x) - weight s' * T)]

end FontaineMazurTheory.DeRham.Generation
