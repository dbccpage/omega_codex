import Gln.Reciprocity.FontaineMazur.JetTransfer.Basic

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

open MeasureTheory

theorem le_of_second_order {g ψ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i j, 0 ≤ i → i ≤ j → j ≤ s → g j - g i ≤ (j - i) * (ψ j - ψ i)) : g s ≤ g 0 := by
  rw [← sub_nonpos]
  refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (s * (ψ s - ψ 0))) ((eventually_gt_atTop 0).mono fun N pos => ?_)
  have e : N * (s / N) = s := by field_simp
  have := sum_le_sum fun k (hk : k ∈ range N) => h (k * (s / N)) ((k + 1 : ℕ) * (s / N)) (by positivity) (by gcongr; simp)
    (le_of_le_of_eq (by gcongr; exact mem_range.1 hk) e)
  simp only [show ∀ k : ℕ, (k + 1 : ℕ) * (s / N) - k * (s / N) = s / N from fun k => by push_cast; ring] at this
  rw [← mul_sum, sum_range_sub fun k : ℕ => g (k * (s / N)), sum_range_sub fun k : ℕ => ψ (k * (s / N))] at this
  simpa [e, div_mul_eq_mul_div] using this

theorem integral_antitone_mem {φ : ℝ → ℝ} (h : Antitone φ) {i j : ℝ} (le : i ≤ j) :
    (∫ x in 0..j, φ x) - ∫ x in 0..i, φ x ∈ Set.Icc ((j - i) * φ j) ((j - i) * φ i) := by
  simp only [intervalIntegral.integral_interval_sub_left h.intervalIntegrable h.intervalIntegrable,
    ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact ⟨intervalIntegral.integral_mono_on le intervalIntegrable_const h.intervalIntegrable fun _ m => h m.2,
    intervalIntegral.integral_mono_on le h.intervalIntegrable intervalIntegrable_const fun _ m => h m.1⟩

variable [Fintype T] {a u ε s t r : ℝ} {J : T → ℝ → G.Sub} {Γ A B Z : G.Sub} {x : RealFiltration G.Sub} {γ : T}

section Chain
variable (hJ : IsJets a u J) (τ : Tensor G.toBundle G.toBundle G.toBundle) {X : ℝ → G.Sub} (hX : Monotone X) (hs : 0 ≤ s) (le : s ≤ a)
include hJ hX hs le

theorem IsJets.relVal_le_integral (last : τ.left (J γ s) ≤ Z) (h : ∀ j, τ.left (J γ j) ⊓ τ.right (X j) ≤ Z) (Γ : G.Sub) :
    relVal (τ.right Γ) Z ≤ u * ∫ j in 0..s, relVal Γ (X j) := by
  have hu := hJ.pos
  have key := le_of_second_order (g := fun j => -relVal (τ.left (J γ j) ⊓ τ.right Γ) Z - u * ∫ i in 0..j, relVal Γ (X i))
    (ψ := fun j => -u * relVal Γ (X j)) hs fun i j hi ij hj => by
      have h1 := relVal_triangle (τ.left (J γ i) ⊓ τ.right Γ) (τ.left (J γ i) ⊓ τ.right Γ ⊓ (τ.left (J γ j) ⊔ τ.right (X i))) Z
      nth_rw 1 [inf_comm (τ.left (J γ i) ⊓ τ.right Γ)] at h1
      rw [relVal_inf_eq_of_le le_rfl, τ.relVal_inf_sup, τ.inf_inf_sup, inf_of_le_right (hJ.antitone γ ij),
        relVal_sup_eq_of_le ((inf_le_inf_left _ (τ.right_mono inf_le_right)).trans (h i)), relVal_of_ge (hJ.antitone γ ij),
        hJ.val_eq γ hi (by linarith), hJ.val_eq γ (hi.trans ij) (by linarith)] at h1
      linear_combination h1 + u * (integral_antitone_mem (φ := fun j => relVal Γ (X j)) (fun _ _ h => relVal_mono le_rfl (hX h)) ij).1
  simpa [hJ.eq_top (hs.trans le) γ le_rfl, relVal_eq_zero_iff.2 (inf_le_left.trans last)] using key

theorem IsJets.integral_le_codim (h : ∀ j, Z ≤ τ.left (J γ j) ⊔ τ.right (X j)) :
    u * ∫ j in 0..s, (1 - val (X j)) ≤ 1 - val Z := by
  have hu := hJ.pos
  have key := le_of_second_order (g := fun j => val (Z ⊔ τ.left (J γ j)) + u * ∫ i in 0..j, (1 - val (X i)))
    (ψ := fun j => u * val (X j)) hs fun i j hi ij hj => by
      have h1 := relVal_mono (le_refl (τ.left (J γ i))) (sup_le (h j) le_sup_left)
      rw [← val_sup_sub (τ.left_mono (hJ.antitone γ ij)), τ.relVal_left_sup, relVal_of_ge (hJ.antitone γ ij),
        hJ.val_eq γ hi (by linarith), hJ.val_eq γ (hi.trans ij) (by linarith), G.dim_eq] at h1
      linear_combination h1 + u * (integral_antitone_mem (φ := fun j => 1 - val (X j))
        (fun _ _ h => sub_le_sub_left (val_mono (hX h)) _) ij).2
  simp only [hJ.eq_top (hs.trans le) γ le_rfl, TopHomClass.map_top, sup_top_eq, val_sub_top, intervalIntegral.integral_same] at key
  linarith [val_mono (le_sup_left (a := Z) (b := τ.left (J γ s)))]

end Chain

theorem abs_weight_truncate_sub_le (x : RealFiltration G.Sub) (A : G.Sub) {r : ℝ≥0} (pos : 0 < r) :
    |weight (x.truncate r) A - weight x A| ≤ ‖x‖ ^ 2 / (2 * r) := by
  have total := (x.integral_primitive_law (w := fun a => a) continuous_id x.integrable_mul).2
  simp only [integral_id, zero_pow two_ne_zero, sub_zero, integral_div, x.integral_sq_law] at total
  simp only [weight, RealFiltration.inner_indicator_eq_lovasz_val_inf, RealFiltration.lovasz]
  rw [← integral_sub (RealFiltration.integrable_layerCakeIntegrand_val_inf ..) (x.integrable_layerCakeIntegrand_val_inf A),
    ← div_div, total, ← integral_div, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (x.integrable_mul.div_const _) (.of_forall fun b => ?_)
  have r0 : (0 : ℝ) < r := pos
  have h1 := val_mono (inf_le_left (a := A) (b := x.step b))
  have h2 := val_mono (inf_le_right (a := A) (b := x.step b))
  have h3 := val_mono (bot_le (a := A ⊓ x.step b))
  have h4 := val_mono (le_top (a := A ⊔ x.step b))
  have h5 := val_sup_add_val_inf A (x.step b)
  rw [le_div_iff₀ r0, Real.norm_eq_abs, ← abs_of_pos r0, ← abs_mul, abs_le]
  simp only [layerCakeIntegrand, RealFiltration.step_truncate, sub_sub_sub_cancel_right]
  split_ifs <;> simp only [inf_top_eq, inf_bot_eq, Bundle.val_bot] at * <;> constructor <;> nlinarith

theorem sub_le_weights_truncate (x : RealFiltration G.Sub) (A B : G.Sub) {r : ℝ≥0} (pos : 0 < r) :
    weight x A + weight x B - x.mean - 3 * (‖x‖ ^ 2 / (2 * r)) ≤
      weight (x.truncate r) A + weight (x.truncate r) B - (x.truncate r).mean := by
  have h (A) := abs_le.1 (abs_weight_truncate_sub_le x A pos)
  simp only [← RealFiltration.inner_indicator_top]
  linarith [(h A).1, (h B).1, (h ⊤).2]

theorem ae_le_of_step (h : x.step t = ⊤) : ∀ᵐ b ∂x.law, t ≤ b :=
  (mem_ae_iff_prob_eq_one measurableSet_Ici).2 (by simp [x.law_Ici, h])

theorem IsJets.val_along (hJ : IsJets a u J) (ha : 0 ≤ a) (h : x.step (t - a) = ⊤) :
    val (G.tensor.along x fun b => J γ (t - b)) = 1 - u * ∫ b, max (t - b) 0 ∂x.law := by
  rw [Tensor.val_along _ _ fun _ _ h => hJ.antitone γ (by linarith),
    integral_congr_ae ((ae_le_of_step h).mono fun b hb => hJ.val_max ha γ (t := t - b) (by linarith)), integral_sub, integral_const_mul]
  · simp
  exacts [integrable_const _, ((integrable_const t).sub (x.memLp_law.integrable one_le_two)).pos_part.const_mul u]

theorem IsJets.le_codim_along (hJ : IsJets a u J) (ha : 0 ≤ a) (h : x.step (t - a) = ⊤) :
    u * (t - x.mean) ≤ 1 - val (G.tensor.along x fun b => J γ (t - b)) := by
  have int := x.memLp_law.integrable one_le_two
  have := integral_mono ((integrable_const t).sub int) ((integrable_const t).sub int).pos_part fun _ => le_max_left ..
  rw [hJ.val_along ha h, sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left (by simpa [integral_sub _ int, x.integral_law] using this) hJ.pos.le

theorem IsJets.relVal_right_le (hJ : IsJets a u J) (hx : x.IsBounded r) (r0 : 0 ≤ r) (rt : r ≤ t) (le : t + r ≤ a) (B : G.Sub) :
    relVal (G.tensor.right B) (G.tensor.along x fun b => J γ (t - b)) ≤ u * (t * val B - weight x B) := by
  have each (j) : G.tensor.left (J γ j) ⊓ G.tensor.right (x.step (t - j)) ≤ G.tensor.along x fun b => J γ (t - b) := by
    simpa using G.tensor.le_along x (fun b => J γ (t - b)) (t - j)
  refine (hJ.relVal_le_integral G.tensor (x.monotone_step_sub t) (by linarith) le
    (by simpa [hx.top _ le_rfl] using each (t + r)) each B).trans_eq (congrArg _ ?_)
  have int : Integrable ((Set.Ioc 0 t).indicator fun _ => val B) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  rw [intervalIntegral.integral_comp_sub_left (fun b => relVal B (x.step b)), intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc, weight, RealFiltration.inner_indicator_eq_lovasz_val_inf, RealFiltration.lovasz,
    show t * val B = ∫ b, (Set.Ioc 0 t).indicator (fun _ => val B) b by simp [r0.trans rt],
    ← integral_sub int (x.integrable_layerCakeIntegrand_val_inf B)]
  congr with b
  simp only [Set.indicator_apply, Set.mem_Ioc, sub_zero, sub_add_cancel_left, layerCakeIntegrand, relVal]
  obtain h | h := le_or_gt b (-r)
  · simp [hx.top b h, show b ≤ 0 by linarith, show ¬0 < b by linarith]
  obtain h' | h' := lt_or_ge t b
  · simp [hx.bot b (by linarith), h'.not_ge, show ¬b ≤ 0 by linarith]
  obtain h0 | h0 := le_or_gt b 0
  · simp [h, h', h0, h0.not_gt]
  · simp [h, h', h0, h0.not_ge]

theorem val_sup_sup_le (X Y Z : G.Sub) : val (X ⊔ (Y ⊔ Z)) ≤ relVal X Z + relVal Y Z + val Z := by
  linarith [relVal_eq_val_sup_sub X (Y ⊔ Z), relVal_eq_val_sup_sub Y Z, relVal_mono (le_refl X) (le_sup_right (a := Y) (b := Z))]

theorem Follows.le_codim (h : Follows a u ε (J γ) Γ A x) (hJ : IsJets a u J) (half : val B = 1 / 2) {t : ℝ} (pos : 0 < t)
    (le : t ≤ a) : u * (weight x A + weight x B - x.mean - 6 * ‖x‖ ^ 2 / t - ε) ≤
      1 - val (Γ ⊔ (G.tensor.left (J γ t) ⊔ G.tensor.right B)) := by
  obtain ⟨r, r0, rfl⟩ : ∃ r : ℝ≥0, 0 < r ∧ 2 * (r : ℝ) = t := ⟨⟨t / 2, by positivity⟩, half_pos pos, mul_div_cancel₀ t two_ne_zero⟩
  have hu := hJ.pos
  have bounded := x.isBounded_truncate r
  have h1 := h r r le_rfl (by linarith)
  have h2 := hJ.relVal_right_le (γ := γ) bounded r.coe_nonneg le_rfl (by linarith) B
  have h3 := hJ.le_codim_along (γ := γ) (t := r) (by linarith) (bounded.top _ (by linarith))
  have last : G.tensor.left (J γ (2 * r)) ≤ G.tensor.along (x.truncate r) fun b => J γ (r - b) := by
    simpa [bounded.top _ le_rfl, two_mul] using G.tensor.le_along (x.truncate r) (fun b => J γ (r - b)) (-r)
  have h4 := (val_mono (sup_le_sup_left (sup_le_sup_left last (G.tensor.right B)) Γ)).trans (val_sup_sup_le ..)
  have h5 : 0 ≤ ‖x‖ ^ 2 / (2 * r) := by positivity
  rw [sup_comm (G.tensor.left _)]
  rw [half] at h2
  linear_combination h1 + h2 + h3 + h4 + u * sub_le_weights_truncate x A B r0 + 3 * u * h5

end FontaineMazurTheory.Transfer
