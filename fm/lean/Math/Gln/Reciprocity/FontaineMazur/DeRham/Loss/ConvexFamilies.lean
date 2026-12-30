import Gln.Reciprocity.FontaineMazur.Ground.Product.Projection

noncomputable section

open Filter Topology Set CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Loss

variable {X : Type*} [CatZeroCone X] {K : Type} [Fintype K]

theorem coneAdd_left (a b : ℝ≥0) (x y : X) : x ∔ (a • x ∔ b • y) = (1 + a) • x ∔ b • y := by
  rw [← smul_coneAdd_smul, one_smul]
  refine (coneAdd_assoc_of_additive ?_).symm
  have := smul_coneAdd_smul 1 a x
  rw [one_smul] at this
  simp only [this, EuclideanCone.inner_smul_right]; push_cast; linarith

theorem of_halves {p : ℝ≥0 → ℝ≥0 → Prop} (closed : IsClosed {x : ℝ≥0 × ℝ≥0 | p x.1 x.2}) (start : p 1 0)
    (left : ∀ s t, p s t → p (2⁻¹ * (1 + s)) (2⁻¹ * t)) (right : ∀ s t, p s t → p (2⁻¹ * s) (2⁻¹ * (1 + t)))
    {s t : ℝ≥0} (sum : s + t = 1) : p s t := by
  have near (n : ℕ) : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a b, p a b ∧ |s - a| ≤ 2⁻¹ ^ n ∧ (a + b : ℝ) = 1 := by
    induction n with
    | zero => exact fun s h => ⟨1, 0, start, abs_le.2 (by constructor <;> simp <;> linarith [h.1, h.2]), by simp⟩
    | succ n ih =>
      rintro s ⟨h₀, h₁⟩
      rcases le_total s 2⁻¹ with le | le
      · obtain ⟨a, b, h, near, e⟩ := ih (2 * s) ⟨by linarith, by linarith⟩
        refine ⟨_, _, right a b h, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> push_cast [pow_succ] <;> linarith [abs_le.1 near]
      · obtain ⟨a, b, h, near, e⟩ := ih (2 * s - 1) ⟨by linarith, by linarith⟩
        refine ⟨_, _, left a b h, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> push_cast [pow_succ] <;> linarith [abs_le.1 near]
  have sum : (s + t : ℝ) = 1 := mod_cast sum
  refine (Metric.mem_of_closed' closed (a := (s, t))).2 fun ε pos => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos two_inv_lt_one
  obtain ⟨a, b, h, near, e⟩ := near n s ⟨s.2, by linarith [t.coe_nonneg]⟩
  refine ⟨(a, b), h, max_lt (near.trans_lt hn) (show |(t - b : ℝ)| < ε from abs_lt.2 ⟨?_, ?_⟩)⟩ <;> linarith [abs_le.1 near]

theorem dist_sq_pi (x y : PiLp 2 fun _ : K => X) : dist x y ^ 2 = ∑ κ, dist (x κ) (y κ) ^ 2 := by
  rw [PiLp.dist_eq_sum (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

variable (X K) in
@[reducible] def piCone : CatZeroCone (PiLp 2 fun _ : K => X) :=
  letI : Zero (PiLp 2 fun _ : K => X) := ⟨.toLp 2 0⟩
  { inner x y := ∑ κ, ⟪x κ, y κ⟫
    coneAdd x y := .toLp 2 fun κ => x κ ∔ y κ
    inner_eq x y := by
      simp only [dist_sq_pi, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun κ _ => inner_eq _ _
    inner_smul_left a x y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun κ _ => CatZeroCone.inner_smul_left a (x κ) (y κ)
    dist_midpoint_sq_le w x y := by
      simp only [dist_sq_pi, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_le_sum fun κ _ => dist_midpoint_sq_le (w κ) (x κ) (y κ) }

theorem proj_mem {C : Set (K → X)} (closed : IsClosed C)
    (convex : ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ≥0, a + b = 1 → (fun κ => a • x κ ∔ b • y κ) ∈ C)
    {ι : Type*} (e : ι → X → X) (keeps : ∀ i x y, ⟪e i x, e i y⟫ = ⟪x, y⟫) (stable : ∀ i, ∀ x ∈ C, (fun κ => e i (x κ)) ∈ C)
    {z p : K → X} (mem : z ∈ C) (fixed : ∀ i κ, e i (p κ) = p κ) (ge : ∀ κ, ‖p κ‖ ^ 2 ≤ ⟪p κ, z κ⟫)
    (le : ∀ κ w, (∀ i, e i w = w) → ⟪w, z κ⟫ ≤ ⟪w, p κ⟫) : p ∈ C := by
  letI := piCone X K
  let D : Set (PiLp 2 fun _ : K => X) := {x | x.ofLp ∈ C} ∩ ⋂ κ, {x | ‖p κ‖ ^ 2 ≤ ⟪p κ, x κ⟫}
  have hD : IsConvex D := fun x hx y hy a b sum => ⟨convex _ hx.1 _ hy.1 a b sum, mem_iInter.2 fun κ =>
    isConvex_le_inner _ (p κ) (x κ) (mem_iInter.1 hx.2 κ) (y κ) (mem_iInter.1 hy.2 κ) a b sum⟩
  have hz : .toLp 2 z ∈ D := ⟨mem, mem_iInter.2 ge⟩
  obtain ⟨y, hy, least⟩ := hD.exists_nearest ((closed.preimage (PiLp.continuous_ofLp _ _)).inter <|
    isClosed_iInter fun κ => isClosed_le continuous_const (continuous_const.coneInner (PiLp.continuous_apply _ _ κ))) ⟨_, hz⟩ (.toLp 2 0)
  have above (κ) : ‖p κ‖ ^ 2 ≤ ⟪p κ, y κ⟫ := mem_iInter.1 hy.2 κ
  have eq (w : K → X) (hw : .toLp 2 w ∈ D) (q : K → X) (h : ∀ κ, ‖q κ‖ ^ 2 + 2 * ⟪y κ, w κ⟫ ≤ ‖y κ‖ ^ 2 + 2 * ⟪y κ, q κ⟫) : y = .toLp 2 q := by
    have : dist y (.toLp 2 q) ^ 2 + dist (WithLp.toLp 2 (0 : K → X)) (.toLp 2 w) ^ 2 ≤ dist (.toLp 2 0) y ^ 2 + dist y (.toLp 2 w) ^ 2 := by
      simp only [dist_sq_pi, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun κ _ => ?_
      simp only [EuclideanCone.dist_sq_eq, Pi.zero_apply, EuclideanCone.inner_zero_left]
      linarith [h κ]
    simpa using this.trans (least _ hw)
  have inv (i κ) : e i (y κ) = y κ := by
    refine (congr($(eq (fun κ => e i (y κ)) ⟨stable i _ hy.1, mem_iInter.2 fun κ => ?_⟩ (fun κ => e i (y κ)) fun κ => ?_) κ)).symm
    · exact (above κ).trans (by rw [← keeps i (p κ) (y κ), fixed])
    · simp only [← EuclideanCone.inner_self, keeps, le_rfl]
  rw [eq z hz p fun κ => by linarith [le κ _ (inv · κ), above κ, EuclideanCone.dist_sq_eq (p κ) (y κ), sq_nonneg (dist (p κ) (y κ))]] at hy
  exact hy.1

end FontaineMazurTheory.DeRham.Loss
