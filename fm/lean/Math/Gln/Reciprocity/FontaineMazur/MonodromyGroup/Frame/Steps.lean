import Gln.Reciprocity.FontaineMazur.Ground.Product.RunningMeans
import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.Bundle

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Frame

open CatZeroCone EuclideanCone CompleteMetricLattice
open scoped RealInnerProductSpace NNReal

variable {L : Type*} [CompleteMetricLattice L] {K : Set L} {z : ℕ → RealFiltration L} {x y : RealFiltration L} {a b : ℝ}

theorem tendsto_relVal_step {z' : ℕ → RealFiltration L} (lim : Tendsto (fun n => dist (z n) (z' n)) atTop (𝓝 0)) (lt : b < a) :
    Tendsto (fun n => relVal ((z n).step a) ((z' n).step b)) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n => dist (z n) (z' n) ^ 2 / (a - b) ^ 2) (fun _ => relVal_nonneg _ _) (fun n => ?_)
    (by simpa using (lim.pow 2).div_const ((a - b) ^ 2))
  rw [le_div_iff₀ (pow_pos (sub_pos.2 lt) 2)]
  simpa using RealFiltration.relVal_mul_sq_le (z n) (z' n) b (sub_pos.2 lt).le

theorem step_mem_closure (lim : Tendsto z atTop (𝓝 x)) (h : ∀ᶠ n in atTop, ∀ a, (z n).step a ∈ K) (a : ℝ) :
    x.step a ∈ closure K := by
  have d := tendsto_iff_dist_tendsto_zero.1 lim
  have anti : Antitone fun k : ℕ => x.step (a - 1 / (k + 1)) := fun i j le => x.antitone_step (by gcongr)
  have eq : ⨅ k : ℕ, x.step (a - 1 / (k + 1)) = x.step a := le_antisymm
    (le_trans (le_iInf₂ fun b (hb : b < a) => (exists_nat_one_div_lt (sub_pos.2 hb)).elim fun k hk =>
      iInf_le_of_le k (x.antitone_step (by linarith))) (x.iInf_le_step a))
    (le_iInf fun k => x.antitone_step (sub_le_self _ (by positivity)))
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  have third : 0 < ε / 3 := by positivity
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 (eq ▸ tendsto_atTop_iInf anti) _ third).exists
  obtain ⟨b, l₁, l₂⟩ := exists_between (sub_lt_self a (Nat.one_div_pos_of_nat (α := ℝ) (n := k)))
  obtain ⟨n, mem, h₁, h₂⟩ := (h.and (((tendsto_relVal_step d l₁).eventually_lt_const third).and
    ((tendsto_relVal_step (z := fun _ => x) (z' := z) (by simpa only [dist_comm] using d) l₂).eventually_lt_const third))).exists
  refine ⟨_, mem b, ?_⟩
  rw [dist_eq_relVal_add_relVal] at hk ⊢
  linarith [relVal_triangle ((z n).step b) (x.step (a - 1 / (k + 1))) (x.step a), relVal_nonneg (x.step a) (x.step (a - 1 / (k + 1)))]

theorem inner_runningSum_eq (V : ℕ → L) (W : L) (h : ∀ k j, Distributes (W ⊓ atLeast V k j) (atLeast V k (j + 1)) (V k)) (n : ℕ) :
    ⟪runningSum (fun k => RealFiltration.indicator (V k)) n, .indicator W⟫ = ∑ k ∈ Finset.range n, val (W ⊓ V k) := by
  simp only [inner_runningSum_indicator, RealFiltration.inner_indicator_indicator, inf_comm _ W]
  induction n with
  | zero => simp
  | succ n ih =>
    have key j : val (W ⊓ atLeast V (n + 1) (j + 1)) = val (W ⊓ atLeast V n (j + 1)) +
        (val (W ⊓ atLeast V n j ⊓ V n) - val (W ⊓ atLeast V n (j + 1) ⊓ V n)) := by
      have le := antitone_atLeast V n (Nat.le_add_right j 1)
      have := distributes_iff_val.1 (h n j)
      rw [← inf_assoc, inf_assoc W _ (atLeast V n (j + 1)), inf_of_le_right le] at this
      rw [atLeast_succ, Nat.add_sub_cancel, inf_comm (atLeast V n j), ← sup_inf_assoc_of_le _ le, inf_comm (_ ⊔ _), ← inf_assoc]
      linarith
    simp only [key, Finset.sum_add_distrib]
    rw [Finset.sum_range_sub' fun j => val (W ⊓ atLeast V n j ⊓ V n), Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [atLeast_of_lt V (Nat.lt_add_one n), val_bot]

theorem inner_add_eq_zero {w : RealFiltration L}
    (h : ∀ S, S = ⊥ ∨ S = ⊤ ∨ S ∈ range w.step → ⟪.indicator S, x⟫ + ⟪.indicator S, y⟫ = 0) : ⟪w, x⟫ + ⟪w, y⟫ = 0 := by
  rw [RealFiltration.inner_eq_lovasz w, RealFiltration.inner_eq_lovasz w, add_eq_zero_iff_eq_neg, RealFiltration.lovasz,
    RealFiltration.lovasz, ← integral_neg]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [layerCakeIntegrand]
  split_ifs <;> linarith [h (w.step a) (by simp), h ⊥ (by simp), h ⊤ (by simp)]

theorem isOpposite_of_inner (hx : ⟪x, x⟫ + ⟪x, y⟫ = 0) (hy : ⟪y, x⟫ + ⟪y, y⟫ = 0) : IsOpposite x y := by
  have : dist (x ∔ y) 0 ^ 2 = 0 := by
    have : ‖x ∔ y‖ ^ 2 = 0 := by
      rw [norm_coneAdd_sq]
      linarith [EuclideanCone.inner_self x, EuclideanCone.inner_self y, RealFiltration.inner_comm x y]
    rw [EuclideanCone.dist_sq_eq, this]; simp
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 this)

theorem eq_of_inner (hx : ⟪x, x⟫ = ⟪x, y⟫) (hy : ⟪y, x⟫ = ⟪y, y⟫) : x = y :=
  dist_eq_zero.1 (sq_eq_zero_iff.1 (by rw [RealFiltration.dist_sq_eq_inner]; linarith [RealFiltration.inner_comm x y]))

theorem norm_indicator_sq (S : L) : ‖RealFiltration.indicator S‖ ^ 2 = val S := by
  rw [← EuclideanCone.inner_self, RealFiltration.inner_indicator_indicator, inf_idem]

theorem inner_runningMean (ξ : ℕ → RealFiltration L) (n : ℕ) : ⟪x, runningMean ξ n⟫ = (n : ℝ)⁻¹ * ⟪runningSum ξ n, x⟫ := by
  rw [runningMean, EuclideanCone.inner_smul_right, RealFiltration.inner_comm]; simp

theorem continuous_inner_right (x : RealFiltration L) : Continuous fun y : RealFiltration L => ⟪x, y⟫ := by fun_prop

structure Grades {μ : Measure ℝ} (γ : Grading L μ) (a : ℝ) (e f : RealFiltration L) : Prop where
  below : ∀ r, γ (Iic r) = e.step (a - r / 2)
  above : ∀ r, γ (Ici r) = f.step (a + r / 2)

variable {μ ν : Measure ℝ} {γ : Grading L μ} {γ' : Grading L ν} {e f : RealFiltration L} {Ω : Set ℝ}

theorem grading_Ioi (γ : Grading L μ) (r : ℝ) : γ (Ioi r) = ⨆ n : ℕ, γ (Ici (r + 1 / (n + 1))) := by
  rw [← γ.map_iUnion fun _ => measurableSet_Ici]
  congr 1; ext t
  simp only [mem_Ioi, mem_iUnion, mem_Ici]
  exact ⟨fun h => (exists_nat_one_div_lt (sub_pos.2 h)).imp fun _ _ => by linarith,
    fun ⟨n, h⟩ => (lt_add_of_pos_right _ Nat.one_div_pos_of_nat).trans_le h⟩

theorem Grades.eq (h : Grades γ a e f) (h' : Grades γ' a e f) (hΩ : MeasurableSet Ω) : γ Ω = γ' Ω :=
  γ.eq_of_Iic γ' (fun r => by simp only [grading_Ioi, h.below, h'.below, h.above, h'.above, and_self]) hΩ

theorem Grades.mem (h : Grades γ a e f) (closed : IsClosed K) (bot : ⊥ ∈ K) (top : ⊤ ∈ K) (sup : SupClosed K) (inf : InfClosed K)
    (he : ∀ t, e.step t ∈ K) (hf : ∀ t, f.step t ∈ K) (hΩ : MeasurableSet Ω) : γ Ω ∈ K :=
  Grading.mem_of_Iic closed bot top sup inf γ (fun r => by
    simp only [grading_Ioi, h.below, h.above]
    exact ⟨he _, sup.iSup_mem_of_isClosed closed bot fun _ => hf _⟩) hΩ

theorem exists_grades (h : IsOpposite (f.translate (-a)) (e.translate (-a))) : ∃ (μ : Measure ℝ) (γ : Grading L μ), Grades γ a e f ∧
    ∀ S, ⟪.indicator S, f.translate (-a)⟫ + ⟪.indicator S, e.translate (-a)⟫ = 0 → γ.Splits S := by
  obtain ⟨γ, up, down, splits⟩ := exists_grading_of_isOpposite h
  refine ⟨_, γ.push ((measurable_mul_const (2 : ℝ)).measurePreserving _), ⟨fun r => ?_, fun r => ?_⟩, fun S h => (splits S h).push _⟩
  · change γ ((· * 2) ⁻¹' Iic r) = _
    rw [preimage_mul_const_Iic₀ _ two_pos, down, RealFiltration.step_translate]; congr 1; ring
  · change γ ((· * 2) ⁻¹' Ici r) = _
    rw [preimage_mul_const_Ici₀ _ two_pos, up, RealFiltration.step_translate]; congr 1; ring

end Frame

end FontaineMazurTheory.Monodromy
