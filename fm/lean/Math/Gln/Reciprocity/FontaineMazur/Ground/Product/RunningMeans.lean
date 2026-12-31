import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces
import Gln.ForMathlib.CatZeroCone.Embedding

noncomputable section

open Filter Topology Set MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

section Cone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y] {ξ ξ' : ℕ → X} {y : X} {n : ℕ} {C ε : ℝ}

theorem runningSum_mem {K : Set X} (cone : IsSubcone K) (h : ∀ k < n, ξ k ∈ K) : runningSum ξ n ∈ K := by
  induction n with
  | zero => exact cone.zero_mem
  | succ n ih => exact cone.coneAdd_mem _ (ih fun k hk => h k (by omega)) _ (h n (by omega))

theorem smul_runningMean (ξ : ℕ → X) (n : ℕ) : (n : ℝ≥0) • runningMean ξ n = runningSum ξ n := by
  obtain rfl | ne := eq_or_ne n 0
  · simp [runningMean]
  · exact smul_inv_smul₀ (by simpa) _

theorem runningMean_mem {K : Set X} (convex : IsConvex K) (pos : 0 < n) (h : ∀ k < n, ξ k ∈ K) :
    runningMean ξ n ∈ K := by
  induction n, pos using Nat.le_induction with
  | base => simpa [runningMean, runningSum_succ] using h 0 one_pos
  | succ n _ ih =>
    rw [runningMean, runningSum_succ, ← smul_runningMean, smul_coneAdd, smul_smul]
    exact convex _ (ih fun k hk => h k (by omega)) _ (h n (by omega)) _ _ (by push_cast; field_simp)

theorem map_runningSum {j : X → Y} (hj : IsConeEmbedding j) (ξ : ℕ → X) (n : ℕ) :
    j (runningSum ξ n) = runningSum (fun k => j (ξ k)) n := by
  induction n <;> simp [runningSum_succ, hj.map_zero, hj.map_coneAdd, *]

theorem map_runningMean {j : X → Y} (hj : IsConeEmbedding j) (ξ : ℕ → X) (n : ℕ) :
    j (runningMean ξ n) = runningMean (fun k => j (ξ k)) n := by
  rw [runningMean, hj.map_smul, map_runningSum hj, runningMean]

theorem sum_inner_le_inner_runningSum (z : X) (ξ : ℕ → X) (n : ℕ) :
    ∑ k ∈ Finset.range n, ⟪z, ξ k⟫ ≤ ⟪z, runningSum ξ n⟫ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, runningSum_succ]; linarith [inner_add_inner_le z (runningSum ξ n) (ξ n)]

theorem dist_runningSum_le (ξ ξ' : ℕ → X) (n : ℕ) :
    dist (runningSum ξ n) (runningSum ξ' n) ≤ ∑ k ∈ Finset.range n, dist (ξ k) (ξ' k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; exact (dist_coneAdd_coneAdd_le ..).trans (by linarith)

theorem isConvex_le_inner (a : ℝ) (z : X) : IsConvex {w | a ≤ ⟪z, w⟫} := fun x hx y hy s t sum => by
  refine le_trans ?_ (inner_add_inner_le ..)
  rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right]
  have sum : (s : ℝ) + t = 1 := mod_cast sum
  linear_combination mul_le_mul_of_nonneg_left hx.out s.coe_nonneg +
    mul_le_mul_of_nonneg_left hy.out t.coe_nonneg - a * sum

theorem isConvex_preimage {j : X → Y} (hj : IsConeEmbedding j) {K : Set Y} (convex : IsConvex K) :
    IsConvex (j ⁻¹' K) := fun x hx y hy s t sum => by
  simpa only [mem_preimage, hj.map_coneAdd, hj.map_smul] using convex _ hx _ hy s t sum

theorem dist_runningSum_sq_le (bound : ∀ k < n, ‖ξ k‖ ^ 2 ≤ C)
    (past : ∀ k < n, ⟪runningSum ξ k, ξ k⟫ ≤ ⟪runningSum ξ k, y⟫ + k * ε)
    (near : ∀ k < n, ‖y‖ ^ 2 ≤ ⟪y, ξ k⟫ + ε) :
    dist (runningSum ξ n) ((n : ℝ≥0) • y) ^ 2 ≤ n * (C - ‖y‖ ^ 2) + 2 * n ^ 2 * ε := by
  induction n with
  | zero => simp [EuclideanCone.zero_smul]
  | succ n ih =>
    have ih := ih (fun k _ => bound k (by omega)) (fun k _ => past k (by omega)) fun k _ => near k (by omega)
    have past := past n n.lt_succ_self
    rw [EuclideanCone.dist_sq_eq, EuclideanCone.inner_smul_right, EuclideanCone.norm_smul] at ih ⊢
    rw [EuclideanCone.inner_comm _ y] at ih past ⊢
    rw [runningSum_succ, norm_coneAdd_sq]
    push_cast at ih ⊢
    linear_combination ih + bound n n.lt_succ_self + 2 * past +
      2 * (n + 1) * (near n n.lt_succ_self + inner_add_inner_le y (runningSum ξ n) (ξ n))

theorem dist_runningMean_sq_le (pos : 0 < n) (bound : ∀ k < n, ‖ξ k‖ ^ 2 ≤ C)
    (past : ∀ k < n, ⟪runningSum ξ k, ξ k⟫ ≤ ⟪runningSum ξ k, y⟫ + k * ε)
    (near : ∀ k < n, ‖y‖ ^ 2 ≤ ⟪y, ξ k⟫ + ε) : dist (runningMean ξ n) y ^ 2 ≤ C / n + 2 * ε := by
  have h := dist_runningSum_sq_le bound past near
  rw [← smul_runningMean, dist_smul_smul, mul_pow, NNReal.coe_natCast] at h
  refine le_of_mul_le_mul_left (h.trans ?_) (by positivity)
  field_simp
  linarith [sq_nonneg ‖y‖]

end Cone

section Count

variable {L : Type*} [Lattice L] [BoundedOrder L] (V : ℕ → L)

def atLeast : (n j : ℕ) → L
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | n + 1, j + 1 => atLeast n (j + 1) ⊔ atLeast n j ⊓ V n

@[simp] theorem atLeast_zero (n : ℕ) : atLeast V n 0 = ⊤ := by cases n <;> rfl

@[simp] theorem atLeast_zero_succ (j : ℕ) : atLeast V 0 (j + 1) = ⊥ := rfl

theorem atLeast_succ (n j : ℕ) : atLeast V (n + 1) j = atLeast V n j ⊔ atLeast V n (j - 1) ⊓ V n := by
  cases j <;> simp [atLeast]

theorem atLeast_of_lt {n j : ℕ} (h : n < j) : atLeast V n j = ⊥ := by
  induction n generalizing j with
  | zero => cases j <;> simp_all
  | succ n ih => rw [atLeast_succ, ih (by omega), ih (by omega)]; simp

theorem antitone_atLeast (n : ℕ) : Antitone (atLeast V n) := by
  induction n with
  | zero => exact antitone_nat_of_succ_le (by simp)
  | succ n ih =>
    intro j k le
    rw [atLeast_succ, atLeast_succ]; exact sup_le_sup (ih le) (inf_le_inf_right _ (ih (by omega)))

variable {V} in
theorem atLeast_induction {p : L → Prop} (bot : p ⊥) (top : p ⊤) (sup : ∀ a b, p a → p b → p (a ⊔ b))
    (inf : ∀ a b, p a → p b → p (a ⊓ b)) {n : ℕ} (h : ∀ k < n, p (V k)) (j : ℕ) : p (atLeast V n j) := by
  induction n generalizing j with
  | zero => cases j <;> simpa
  | succ n ih =>
    have ih := ih fun k _ => h k (by omega)
    rw [atLeast_succ]; exact sup _ _ (ih _) (inf _ _ (ih _) (h n (by omega)))

theorem map_atLeast {M : Type*} [Lattice M] [BoundedOrder M] (f : BoundedLatticeHom L M) (n j : ℕ) :
    f (atLeast V n j) = atLeast (fun k => f (V k)) n j := by
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih => simp [atLeast_succ, ih]

variable {V} in
theorem sum_le_sum_atLeast {p : L → Prop} (bot : p ⊥) (top : p ⊤) (sup : ∀ a b, p a → p b → p (a ⊔ b))
    (inf : ∀ a b, p a → p b → p (a ⊓ b)) {f : L → ℝ} (hf : ∀ a b, p a → p b → f a + f b ≤ f (a ⊔ b) + f (a ⊓ b))
    {n : ℕ} (h : ∀ k < n, p (V k)) :
    ∑ k ∈ Finset.range n, f (V k) ≤ ∑ j ∈ Finset.range n, f (atLeast V n (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mem := atLeast_induction bot top sup inf (n := n) fun k _ => h k (by omega)
    have key (m : ℕ) : ∑ j ∈ Finset.range m, f (atLeast V n (j + 1)) + f (V n) ≤
        ∑ j ∈ Finset.range m, f (atLeast V (n + 1) (j + 1)) + f (atLeast V n m ⊓ V n) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have := hf _ _ (mem (m + 1)) (inf _ _ (mem m) (h n (by omega)))
        rw [← inf_assoc, inf_of_le_left (antitone_atLeast V n m.le_succ), ← atLeast] at this
        simp only [Finset.sum_range_succ]; linarith
    rw [Finset.sum_range_succ, Finset.sum_range_succ, atLeast, atLeast_of_lt V n.lt_succ_self, bot_sup_eq]
    linarith [key n, ih fun k _ => h k (by omega)]

theorem sum_val_atLeast [ValuedLattice L] (n : ℕ) :
    ∑ j ∈ Finset.range n, val (atLeast V n (j + 1)) = ∑ k ∈ Finset.range n, val (V k) := by
  have (c : ℝ) := sum_le_sum_atLeast (V := V) (n := n) (p := fun _ => True) (f := fun a => c * val a) trivial trivial
    (by simp) (by simp) (by simp [← mul_add, val_sup_add_val_inf]) (by simp)
  simp only [← Finset.mul_sum] at this
  linarith [this 1, this (-1)]

end Count

section Steps

open RealFiltration

variable {L : Type*} [CompleteMetricLattice L]

theorem step_coneAdd_indicator (x : RealFiltration L) (V : L) (a : ℝ) :
    (x ∔ .indicator V).step a = x.step a ⊔ x.step (a - 1) ⊓ V := by
  have up (b : ℝ) := x.step_coneAdd_le_sup (.indicator V) b (a - b)
  have low (b : ℝ) := x.step_inf_step_le_step_coneAdd (.indicator V) b (a - b)
  simp only [add_sub_cancel, step_indicator] at up low
  refine le_antisymm ?_ (sup_le (by simpa using low a) (by simpa [one_pos.not_ge] using low (a - 1)))
  rw [inf_comm, ← sup_inf_assoc_of_le _ (x.antitone_step (by linarith))]
  refine le_inf (ge_of_tendsto ((x.tendsto_step_nhdsLT a).sup_nhds tendsto_const_nhds) ?_)
    (ge_of_tendsto (x.tendsto_step_nhdsLT _) ?_) <;>
  refine eventually_nhdsWithin_of_forall fun b (lt : b < _) => (up b).trans ?_ <;>
  split_ifs <;> first | linarith | simp

theorem step_runningSum_indicator (V : ℕ → L) (n : ℕ) (a : ℝ) :
    (runningSum (fun k => RealFiltration.indicator (V k)) n).step a = atLeast V n ⌈a⌉₊ := by
  induction n generalizing a with
  | zero =>
    rw [runningSum_zero, step_zero]
    split_ifs with h
    · rw [Nat.ceil_eq_zero.2 h, atLeast_zero]
    · rw [atLeast_of_lt V (Nat.ceil_pos.2 (not_le.1 h))]
  | succ n ih => rw [runningSum_succ, step_coneAdd_indicator, ih, ih, atLeast_succ, Nat.ceil_sub_one]

theorem step_runningMean_indicator (V : ℕ → L) {n : ℕ} (pos : 0 < n) (a : ℝ) :
    (runningMean (fun k => RealFiltration.indicator (V k)) n).step a = atLeast V n ⌈a * n⌉₊ := by
  rw [runningMean, step_smul (by positivity), step_runningSum_indicator]; simp

theorem lovasz_runningSum_indicator (χ : L → ℝ) (V : ℕ → L) (n : ℕ) :
    (runningSum (fun k => RealFiltration.indicator (V k)) n).lovasz χ =
      ∑ j ∈ Finset.range n, (χ (atLeast V n (j + 1)) - χ ⊥) := by
  have e (a : ℝ) : layerCakeIntegrand χ (runningSum (fun k => RealFiltration.indicator (V k)) n).step a =
      ∑ j ∈ Finset.range n, (Ioc (j : ℝ) (j + 1)).indicator (fun _ => χ (atLeast V n (j + 1)) - χ ⊥) a := by
    have mem (j : ℕ) : a ∈ Ioc (j : ℝ) (j + 1) ↔ ⌈a⌉₊ = j + 1 := by simp [Nat.ceil_eq_iff]
    simp only [layerCakeIntegrand, step_runningSum_indicator, indicator_apply, mem, ← Nat.ceil_eq_zero]
    obtain _ | m := ⌈a⌉₊
    · simp
    · simp +contextual [atLeast_of_lt]
  simp only [lovasz, e]
  rw [MeasureTheory.integral_finset_sum _ fun _ _ => Real.integrable_indicator_Ioc_const ..]
  simp

theorem inner_runningSum_indicator (V : ℕ → L) (n : ℕ) (y : RealFiltration L) :
    ⟪runningSum (fun k => RealFiltration.indicator (V k)) n, y⟫ =
      ∑ j ∈ Finset.range n, ⟪RealFiltration.indicator (atLeast V n (j + 1)), y⟫ := by
  rw [inner_eq_lovasz, lovasz_runningSum_indicator]; simp [inner_indicator_bot]

theorem mean_runningSum (ξ : ℕ → RealFiltration L) (n : ℕ) :
    (runningSum ξ n).mean = ∑ k ∈ Finset.range n, (ξ k).mean := by
  induction n <;> simp [runningSum_succ, mean_coneAdd, Finset.sum_range_succ, *]

end Steps

end FontaineMazurTheory
