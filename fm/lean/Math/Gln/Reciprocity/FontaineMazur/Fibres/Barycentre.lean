import Gln.Reciprocity.FontaineMazur.Fibres.Defs
import Gln.ForMathlib.ValuedLattice.RealFiltration.Inner

noncomputable section

open Finset Real RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {K : Type} [Fintype K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {W : Bundle Λ} {s : Finset ℕ} {p : ℕ}
  {F : ℕ → K → ℝ} {f : ℕ → ℝ} {b x : ℝ}

theorem sum_size_places (hp : p.Prime) (good : p ∉ bad) : ∑ g, size (V p g) = log p := by
  rw [← size_sum, V.sum_eq good, P.size_eq hp]

theorem sum_size_places_le (p : ℕ) : ∑ g, size (V p g) ≤ log p := by
  by_cases good : p ∈ bad
  · simp [V.eq_zero good, log_natCast_nonneg]
  by_cases hp : p.Prime
  · exact (sum_size_places V hp good).le
  · rw [← size_sum, V.sum_eq good, P.eq_zero hp, size_zero]
    exact log_natCast_nonneg p

def placeSum (s : Finset ℕ) (F : ℕ → K → ℝ) : ℝ := ∑ p ∈ s, ∑ g, size (V p g) / p * F p g

theorem placeSum_mono {F' : ℕ → K → ℝ} (h : ∀ p ∈ s, ∀ g, F p g ≤ F' p g) :
    placeSum V s F ≤ placeSum V s F' :=
  sum_le_sum fun p hp => sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (h p hp g) (div_nonneg (size_nonneg (V.nonneg p g)) p.cast_nonneg)

theorem placeSum_nonneg (h : ∀ p ∈ s, ∀ g, 0 ≤ F p g) : 0 ≤ placeSum V s F := by
  simpa [placeSum] using placeSum_mono V (F := fun _ _ => 0) h

theorem placeSum_const_mul (c : ℝ) : placeSum V s (fun p g => c * F p g) = c * placeSum V s F := by
  simp only [placeSum, mul_sum, mul_left_comm]

theorem placeSum_le (h : ∀ p ∈ s, ∀ g, F p g ≤ f p) (nonneg : ∀ p ∈ s, 0 ≤ f p) :
    placeSum V s F ≤ ∑ p ∈ s, log p / p * f p := by
  refine (placeSum_mono V h).trans (sum_le_sum fun p hp => ?_)
  rw [← sum_mul, ← sum_div]
  gcongr
  exacts [nonneg p hp, sum_size_places_le V p]

theorem placeSum_eq (prime : ∀ p ∈ s, p.Prime) (good : ∀ p ∈ s, p ∉ bad) (f : ℕ → ℝ) :
    placeSum V s (fun p _ => f p) = ∑ p ∈ s, log p / p * f p :=
  sum_congr rfl fun p hp => by rw [← sum_mul, ← sum_div, sum_size_places V (prime p hp) (good p hp)]

theorem sum_size_depth_mul (c : ℝ) (F : ℕ × K → ℝ) :
    ∑ v ∈ s ×ˢ (univ : Finset K), size ((c / v.1) • V v.1 v.2) * F v =
      c * placeSum V s fun p g => F (p, g) := by
  simp only [placeSum, sum_product, mul_sum, size_smul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem apart_depth (hb : 0 < b) (x : ℝ) (s : Finset (ℕ × K)) :
    Depth.Apart s fun v => (b * exp x / v.1) • V v.1 v.2 :=
  (V.apart s).smul fun _ _ => by positivity

structure Carries (s : Finset ℕ) (z : Marking K W) (x : ℝ) : Prop where
  prime : ∀ p ∈ s, p.Prime
  mem : ∀ p : ℕ, p.Prime → z (x - log p) ≠ 0 → p ∈ s

variable {z z' : Marking K W}

omit [Fintype K] in
theorem Carries.of_eq_zero (h : Carries s z x) (zero : ∀ u, z u = 0 → z' u = 0) : Carries s z' x :=
  ⟨h.prime, fun p hp ne => h.mem p hp (mt (zero _) ne)⟩

omit [Fintype K] in
theorem Carries.smul (h : Carries s z x) (a : ℝ≥0) : Carries s (fun u κ => a • z u κ) x :=
  h.of_eq_zero fun u e => funext fun κ => by rw [e]; exact RealFiltration.smul_zero a

omit [Fintype K] in
theorem Carries.marked_subset (h : Carries s z x) : marked z x ⊆ s :=
  fun p hp => h.mem p (of_mem_marked hp).1 (of_mem_marked hp).2

theorem dist_smul_self {X : Type*} [CatZeroCone X] (a : ℝ≥0) (y : X) :
    dist (a • y) y = |(a : ℝ) - 1| * ‖y‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (EuclideanCone.norm_nonneg y)),
    EuclideanCone.dist_sq_eq, EuclideanCone.norm_smul, CatZeroCone.inner_smul_left,
    EuclideanCone.inner_self, mul_pow, mul_pow, sq_abs]
  ring

variable [Group K]

theorem expect_placeSum (F : ℕ → K → ℝ) :
    𝔼 κ, placeSum V s (fun p g => F p (g⁻¹ * κ)) = placeSum V s fun p _ => 𝔼 κ, F p κ := by
  simp only [placeSum, expect_sum_comm, ← mul_expect]
  refine sum_congr rfl fun p _ => sum_congr rfl fun g _ => ?_
  rw [Fintype.expect_equiv (Equiv.mulLeft g⁻¹) (fun κ => F p (g⁻¹ * κ)) (F p) fun _ => rfl]

theorem eta_add (b : ℝ) (z : Marking K W) (x t : ℝ) (κ : K) :
    eta V b z (x + t) κ = eta V (b * exp t) (fun u => z (u + t)) x κ := by
  have e : b * exp (x + t) = b * exp t * exp x := by rw [exp_add]; ring
  have m : marked z (x + t) = marked (fun u => z (u + t)) x := by
    have : {p : ℕ | p.Prime ∧ z (x + t - log p) ≠ 0} = {p : ℕ | p.Prime ∧ z (x - log p + t) ≠ 0} := by
      simp only [add_sub_right_comm]
    unfold marked
    rw [this]
  simp only [eta, m, add_sub_right_comm, e]

theorem eta_smul (hb : 0 < b) (h : Carries s z x) {a : ℝ≥0} (ha : 0 < a) (κ : K) :
    eta V b (fun u κ => a • z u κ) x κ = a • eta V (b * a) z x κ := by
  rw [eta_eq V hb.le (h.smul a).mem h.prime, eta_eq V (by positivity) h.mem h.prime,
    barycentre_smul (apart_depth V hb x _).nonneg, ← RealFiltration.mul_smul]
  congr 1
  · ext
    rw [NNReal.coe_mul, coe_toNNReal _ (by positivity), coe_toNNReal _ (by positivity)]
    field_simp
  · congr 1
    funext v
    rw [smul_smul]
    congr 1
    ring

variable [W.IsNeutral]

theorem norm_eta_le (hb : 0 < b) (h : Carries s z x) (κ : K) :
    ‖eta V b z x κ‖ ≤ placeSum V s fun p g => ‖z (x - log p) (g⁻¹ * κ)‖ := by
  have A := apart_depth V hb x (s ×ˢ univ)
  rw [eta_eq V hb.le h.mem h.prime, EuclideanCone.norm_smul, coe_toNNReal _ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  exact (norm_barycentre_le A _).trans_eq (sum_size_depth_mul V _ _)

theorem dist_eta_le (hb : 0 < b) (h : Carries s z x) (h' : Carries s z' x) (κ : K) :
    dist (eta V b z x κ) (eta V b z' x κ) ≤
      placeSum V s fun p g => dist (z (x - log p) (g⁻¹ * κ)) (z' (x - log p) (g⁻¹ * κ)) := by
  have A := apart_depth V hb x (s ×ˢ univ)
  rw [eta_eq V hb.le h.mem h.prime, eta_eq V hb.le h'.mem h.prime, EuclideanCone.dist_smul_smul,
    coe_toNNReal _ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact (dist_barycentre_le A _ _).trans_eq (sum_size_depth_mul V _ _)

theorem mean_eta (hb : 0 < b) (h : Carries s z x) (κ : K) :
    (eta V b z x κ).mean = placeSum V s fun p g => (z (x - log p) (g⁻¹ * κ)).mean := by
  have A := apart_depth V hb x (s ×ˢ univ)
  rw [eta_eq V hb.le h.mem h.prime, mean_smul, coe_toNNReal _ (by positivity),
    mean_barycentre A, sum_size_depth_mul, inv_mul_cancel_left₀ (by positivity)]

theorem expect_mean_eta (hb : 0 < b) (h : Carries s z x) (good : ∀ p ∈ s, p ∉ bad) :
    𝔼 κ, (eta V b z x κ).mean = ∑ p ∈ s, log p / p * 𝔼 κ, (z (x - log p) κ).mean := by
  simp only [mean_eta V hb h]
  rw [expect_placeSum V fun p κ => (z (x - log p) κ).mean, placeSum_eq V h.prime good]

theorem htLE_eta (hb : 0 < b) (h : Carries s z x) (κ : K) :
    HtLE (eta V b z x κ) (b * exp x * (placeSum V s fun p g => ‖z (x - log p) (g⁻¹ * κ)‖) ^ 2 / 4) := by
  have A := apart_depth V hb x (s ×ˢ univ)
  rw [eta_eq V hb.le h.mem h.prime]
  refine ((htLE_barycentre A _).smul _).mono (le_of_eq ?_)
  rw [coe_toNNReal _ (by positivity), sum_size_depth_mul]
  field_simp

theorem eta_translate (hb : 0 < b) (h : Carries s z x) (h' : Carries s z' x) {c : ℝ → K → ℝ}
    (e : ∀ u κ, z' u κ = (z u κ).translate (c u κ)) (κ : K) :
    eta V b z' x κ = (eta V b z x κ).translate (placeSum V s fun p g => c (x - log p) (g⁻¹ * κ)) := by
  have A := apart_depth V hb x (s ×ˢ univ)
  rw [eta_eq V hb.le h.mem h.prime, eta_eq V hb.le h'.mem h.prime]
  simp only [e]
  rw [barycentre_translate A, smul_translate, coe_toNNReal _ (by positivity),
    sum_size_depth_mul, inv_mul_cancel_left₀ (by positivity)]

theorem dist_eta_scale_le (hb : 0 < b) (h : Carries s z x) {a : ℝ} (ha : 0 < a) (κ : K) :
    dist (eta V (b * a) z x κ) (eta V b z x κ) ≤
      2 * |a - 1| * placeSum V s fun p g => ‖z (x - log p) (g⁻¹ * κ)‖ := by
  lift a to ℝ≥0 using ha.le
  have h₁ := dist_eta_le V hb (h.smul a) h κ
  simp only [dist_smul_self, placeSum_const_mul, eta_smul V hb h (a := a) ha] at h₁
  have h₂ := dist_triangle_left (eta V (b * a) z x κ) (eta V b z x κ) (a • eta V (b * a) z x κ)
  rw [dist_smul_self] at h₂
  linarith [mul_le_mul_of_nonneg_left (norm_eta_le V (mul_pos hb ha) h κ) (abs_nonneg ((a : ℝ) - 1))]

end FontaineMazurTheory.Fibres
