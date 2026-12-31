import Mathlib

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Cavity
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {E G T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B B' : Finset ℕ} {l α κ m : ℝ}

def centre (B : Finset ℕ) (a : ℕ → E) : E := (#B : ℝ)⁻¹ • ∑ v ∈ B, a v

theorem sum_eq_centre (B : Finset ℕ) (a : ℕ → E) : ∑ v ∈ B, a v = (#B : ℝ) • centre B a := by
  obtain rfl | n := B.eq_empty_or_nonempty; · simp
  exact (smul_inv_smul₀ (by simpa using n.ne_empty) _).symm

theorem sum_sq (B : Finset ℕ) (a : ℕ → E) (g : E) : ∑ v ∈ B, ‖a v - g‖ ^ 2 = ∑ v ∈ B, ‖a v - centre B a‖ ^ 2 + #B * ‖centre B a - g‖ ^ 2 := by
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, sum_eq_centre B a, real_inner_smul_left, sum_const,
    nsmul_eq_mul, real_inner_self_eq_norm_sq]
  ring

theorem sum_sum_sq (B B' : Finset ℕ) (a : ℕ → E) : ∑ w ∈ B', ∑ v ∈ B, ‖a v - a w‖ ^ 2 =
    #B' * ∑ v ∈ B, ‖a v - centre B a‖ ^ 2 + #B * ∑ v ∈ B', ‖a v - centre B' a‖ ^ 2 + #B * #B' * ‖centre B' a - centre B a‖ ^ 2 := by
  rw [sum_congr rfl fun w _ => sum_sq B a (a w)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, norm_sub_rev (centre B a) (a _)]
  rw [sum_sq B' a (centre B a)]; ring

variable [MeasurableSpace T] {ν : Measure T}

theorem integral_cover_le {F : Type*} [MeasurableSpace F] {f : T → F} (mf : Measurable f) {h : T → ℝ} (i : Integrable h ν) {U : G → Set F}
    (u : ∀ g, MeasurableSet (U g)) {c : ℝ} {A : Finset G} (le : ∀ g ∈ A, ∀ W ⊆ U g, MeasurableSet W → ∫ t in f ⁻¹' W, h t ∂ν ≤ c) :
    ∫ t in f ⁻¹' ⋃ g ∈ A, U g, h t ∂ν ≤ #A * c := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | insert g A n ih =>
    have k := A.measurableSet_biUnion fun g _ => u g
    rw [set_biUnion_insert, ← Set.sdiff_union_self, Set.preimage_union,
      setIntegral_union (Set.disjoint_sdiff_left.preimage f) (mf k) i.integrableOn i.integrableOn, card_insert_of_notMem n]
    push_cast; linarith [ih fun g m => le g (mem_insert_of_mem m), le g (mem_insert_self ..) _ Set.sdiff_subset ((u g).diff k)]

variable [TopologicalSpace T] [CompactSpace T] [OpensMeasurableSpace T]

theorem integrable_cont [IsFiniteMeasure ν] {f : T → ℝ} (c : Continuous f := by fun_prop) : Integrable f ν :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, c⟩).integrable ν

variable [IsProbabilityMeasure ν] {x : T → ℕ → E} (c : Continuous x) (d : Disjoint B B') (e : #B = l) (e' : #B' = l) (two : 2 ≤ l)
  (pairs : ∀ v ∈ B ∪ B', ∀ w ∈ B ∪ B', v ≠ w → ∫ t, ‖x t v - x t w‖ ^ 2 ∂ν ∈ Set.Icc (m - α ^ 2) m) (m0 : 0 ≤ m)

@[fun_prop] theorem continuous_centre : Continuous (centre (E := E) B) := by unfold centre; fun_prop

include c d e e' two pairs m0

theorem moments : 2 * ∫ t, ∑ v ∈ B, ‖x t v - centre B (x t)‖ ^ 2 ∂ν ≤ l * m ∧ l * ∫ t, ‖centre B' (x t) - centre B (x t)‖ ^ 2 ∂ν ≤ m + l * α ^ 2 := by
  have key (B B' : Finset ℕ) : ∑ w ∈ B', ∑ v ∈ B, ∫ t, ‖x t v - x t w‖ ^ 2 ∂ν = #B' * ∫ t, ∑ v ∈ B, ‖x t v - centre B (x t)‖ ^ 2 ∂ν +
      #B * ∫ t, ∑ v ∈ B', ‖x t v - centre B' (x t)‖ ^ 2 ∂ν + #B * #B' * ∫ t, ‖centre B' (x t) - centre B (x t)‖ ^ 2 ∂ν := by
    simp only [← integral_const_mul]
    rw [← integral_add integrable_cont integrable_cont, ← integral_add integrable_cont integrable_cont]
    simp only [← sum_sum_sq]
    rw [integral_finsetSum _ fun _ _ => integrable_cont]
    exact sum_congr rfl fun _ _ => (integral_finsetSum _ fun _ _ => integrable_cont).symm
  have up {C : Finset ℕ} (s : C ⊆ B ∪ B') : ∑ w ∈ C, ∑ v ∈ B, ∫ t, ‖x t v - x t w‖ ^ 2 ∂ν ≤ ∑ w ∈ C, ∑ v ∈ B, m :=
    sum_le_sum fun w a => sum_le_sum fun v b => (eq_or_ne v w).elim (by simp +contextual [m0]) fun n => (pairs v (by simp [b]) w (s a) n).2
  have down {C : Finset ℕ} (s : C ⊆ B ∪ B') : #C * ((#C - 1) * (m - α ^ 2)) ≤ ∑ w ∈ C, ∑ v ∈ C, ∫ t, ‖x t v - x t w‖ ^ 2 ∂ν := by
    rw [← nsmul_eq_mul]; refine card_nsmul_le_sum _ _ _ fun w a => ?_
    rw [← sum_erase (a := w) _ (by simp), ← cast_card_erase_of_mem a, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v b => (pairs v (s (mem_of_mem_erase b)) w (s a) (ne_of_mem_erase b)).1
  have h₁ := up subset_union_left; have h₂ := up subset_union_right; have h₃ := down subset_union_left; have h₄ := down subset_union_right
  simp only [key, e, e', sum_const, nsmul_eq_mul, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero] at h₁ h₂ h₃ h₄
  constructor <;> refine le_of_mul_le_mul_left ?_ (by linarith : 0 < l)
  · linarith
  · nlinarith [mul_nonneg (by linarith : 0 ≤ l) (sq_nonneg α)]

theorem exists_direction [MeasurableSpace E] [BorelSpace E] (α0 : 0 < α) (ma : m ≤ α) (la : 1 ≤ l * α) (ρ : G → E) {A : Finset G}
    (net : ∀ t, ∑ v ∈ B, ‖x t v - centre B (x t)‖ ^ 2 ≤ l * α → ∃ g ∈ A, ‖centre B (x t) - ρ g‖ ≤ κ * α) :
    ∃ g ∈ A, ∃ W, MeasurableSet W ∧ (5 * #A : ℝ)⁻¹ ≤ ν.real {t | centre B (x t) ∈ W} ∧ ∃ p ∈ B'.offDiag,
      ∫ t in {t | centre B (x t) ∈ W}, (‖x t p.1 - ρ g‖ ^ 2 + ‖x t p.2 - ρ g‖ ^ 2 - ‖x t p.1 - x t p.2‖ ^ 2) ∂ν ≤
        8 * (8 + κ ^ 2) * α ^ 2 * ν.real {t | centre B (x t) ∈ W} := by
  obtain ⟨h₁, h₂⟩ := moments c d e e' two pairs m0
  have l0 : 0 < l := by linarith
  replace h₂ : ∫ t, ‖centre B' (x t) - centre B (x t)‖ ^ 2 ∂ν ≤ 2 * α ^ 2 := le_of_mul_le_mul_left (by nlinarith) l0
  have mf : Measurable fun t => centre B (x t) := Continuous.measurable (by fun_prop)
  have val (Y : Set T) : ∫ t in Y, (8 * α ^ 2 - ‖centre B' (x t) - centre B (x t)‖ ^ 2) ∂ν =
      ν.real Y * (8 * α ^ 2) - ∫ t in Y, ‖centre B' (x t) - centre B (x t)‖ ^ 2 ∂ν := by rw [integral_sub integrable_cont integrable_cont]; simp
  obtain ⟨g, a, W, s, w, h⟩ : ∃ g ∈ A, ∃ W ⊆ Metric.closedBall (ρ g) (κ * α), MeasurableSet W ∧
      (5 * #A : ℝ)⁻¹ * (8 * α ^ 2) < ∫ t in {t | centre B (x t) ∈ W}, (8 * α ^ 2 - ‖centre B' (x t) - centre B (x t)‖ ^ 2) ∂ν := by
    by_contra! n
    have h := integral_cover_le mf integrable_cont (fun _ => measurableSet_closedBall) n
    have o := mf (A.measurableSet_biUnion fun g _ => measurableSet_closedBall (x := ρ g) (ε := κ * α))
    set O := (fun t => centre B (x t)) ⁻¹' ⋃ g ∈ A, Metric.closedBall (ρ g) (κ * α)
    have markov := mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := fun t => ∑ v ∈ B, ‖x t v - centre B (x t)‖ ^ 2)
      (.of_forall fun _ => by positivity) integrable_cont (l * α)
    have sub : Oᶜ ⊆ {t | l * α ≤ ∑ v ∈ B, ‖x t v - centre B (x t)‖ ^ 2} := fun t k =>
      le_of_not_ge (α := ℝ) fun l => k (by simpa [O, dist_eq_norm] using net t l)
    grw [← measureReal_mono sub, probReal_compl_eq_one_sub o] at markov
    have half : 1 / 2 ≤ ν.real O := le_of_mul_le_mul_left (by nlinarith) (mul_pos l0 α0)
    have fifth : #A * (5 * #A : ℝ)⁻¹ ≤ 1 / 5 := by rw [mul_inv]; linarith [mul_inv_le_one (a := (#A : ℝ))]
    grw [val, setIntegral_le_integral integrable_cont (.of_forall fun _ => by positivity), h₂, ← half, ← mul_assoc (#A : ℝ), fifth] at h
    nlinarith
  rw [val] at h
  set Y := {t | centre B (x t) ∈ W}
  have p0 : 0 ≤ ν.real Y := measureReal_nonneg
  have f0 : 0 ≤ ∫ t in Y, ‖centre B' (x t) - centre B (x t)‖ ^ 2 ∂ν := by positivity
  have card : (#B'.offDiag : ℝ) = l * l - l := by rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; simp [e']
  refine ⟨g, a, W, w, le_of_mul_le_mul_right (by linarith) (by positivity : 0 < 8 * α ^ 2),
    exists_le_of_sum_le (card_pos.1 (Nat.cast_pos (α := ℝ) |>.1 (by nlinarith))) ?_⟩
  rw [← integral_finsetSum _ fun _ _ => integrable_cont, sum_const, nsmul_eq_mul, card]
  calc _ ≤ ∫ t in Y, 4 * l ^ 2 * (‖centre B' (x t) - centre B (x t)‖ ^ 2 + (κ * α) ^ 2) ∂ν :=
        setIntegral_mono_on (integrable_cont (ν := ν.restrict Y)) (integrable_cont (ν := ν.restrict Y)) (mf w) fun t k => ?_
    _ ≤ l ^ 2 / 2 * (8 * (8 + κ ^ 2) * α ^ 2 * ν.real Y) := by
        rw [integral_const_mul, integral_add integrable_cont integrable_cont, setIntegral_const, smul_eq_mul]
        linear_combination 4 * l ^ 2 * (h.le + (by positivity : 0 ≤ (5 * #A : ℝ)⁻¹ * (8 * α ^ 2)))
    _ ≤ _ := by gcongr; nlinarith
  refine (sum_le_sum_of_subset_of_nonneg (t := B' ×ˢ B') (by grind) fun p _ _ => by simp [show p.1 = p.2 by grind]).trans ?_
  have tri : ‖centre B' (x t) - ρ g‖ ^ 2 ≤ (‖centre B' (x t) - centre B (x t)‖ + κ * α) ^ 2 := by
    grw [norm_sub_le_norm_sub_add_norm_sub _ (centre B (x t)), mem_closedBall_iff_norm.1 (s k)]
  simp only [sum_product_right, sum_sub_distrib, sum_add_distrib, sum_sum_sq, sum_const, nsmul_eq_mul, ← mul_sum, e', sub_self, norm_zero]
  rw [sum_sq B' _ (ρ g), e']
  linear_combination 2 * l ^ 2 * (tri + sq_nonneg (‖centre B' (x t) - centre B (x t)‖ - κ * α))

end GaussianFoundations.Nullstellensatz.Cavity
