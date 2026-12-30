import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Smith.BalancedBoxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.CellLength

noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {B : Banded k Z G} {r ε : ℝ} {m : ℕ}
variable {M : B.Rep L} {b : ℝ} (U : Subgroup G)
variable [ContinuousSMul G Z] [IsTopologicalGroup G] [CompactSpace U]

set_option maxHeartbeats 800000 in
theorem Below.exists_balancedTo {r₀} (h : B.Below r₀ m (‖M.ρ ·‖)) (diffuse : B.IsAtomless U) (large : 2 * r₀ ≤ r) (p : 0 < ε) :
    ∃ (N : ℕ) (φ : ℕ → C(Z, ℝ)), (∀ j, IsShape U (φ j)) ∧ (∀ j, integral B.μ (φ j) ≤ 3 / r) ∧
    (∀ f : C(Z, ℝ), (∀ σ, |f σ| ≤ 1) → (∀ g ∈ U, ∀ σ, f (g • σ) = f σ) →
      |integral (B.length (‖M.ρ ·‖)) f - r / (N + 1) * ∑ j ∈ range (N + 1), integral B.μ (φ j * f : C(Z, ℝ))| ≤ ε) ∧
    ∀ {V : ℕ → Values} (W : ∀ j, B.Rep (V j).L), (∀ j, (W j).IsBox m (φ j)) → ∀ (x : B.ring) γ, (∀ g ∈ U, |‖M.ρ x‖ - ‖(M.twist g).ρ x‖| ≤ γ) →
      |‖M.ρ x‖ - r / (N + 1) * ∑ j ∈ range (N + 1), integral B.μ (φ j) * ‖(W j).ρ x‖| ≤ γ + ε := by
  wlog tiny : ε ≤ 1 / 2 generalizing ε
  · obtain ⟨N, φ, a, b, c, d⟩ := this one_half_pos le_rfl
    exact ⟨N, φ, a, b, fun f x y => (c f x y).trans (le_of_not_ge tiny), fun W x y γ z => (d W x y γ z).trans (by linarith)⟩
  obtain ⟨r, rfl⟩ : ∃ s, r = 2 * s := ⟨r / 2, by ring⟩
  replace large : r₀ ≤ r := by linarith
  replace h : B.Below r m (‖M.ρ ·‖) := fun x => ⟨(h x).1.trans (by gcongr), (h x).2.trans (mul_le_mul_of_nonneg_right large (sub_nonneg.2 (Laurent.rank_le_one _)))⟩
  have rp := one_pos.trans_le h.one_le
  obtain ⟨n, big⟩ := exists_nat_gt (18 * r / ε)
  have thin : r / (n + 1) ≤ ε / 18 := by rw [div_lt_iff₀ p] at big; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨δ, eq⟩ : ∃ δ : ℝ≥0, (n + 1) * δ = m + 1 := ⟨_, mul_div_cancel₀ _ (by simp)⟩
  have d : 0 < δ := pos_of_ne_zero (right_ne_zero_of_mul (eq.trans_ne (by simp)))
  have real : (m + 1 : ℝ) = (n + 1) * δ := mod_cast eq.symm
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (18 * (n + 3) * (r + 1))
  obtain ⟨w, anti, mem, near⟩ := exists_weights U (ℓ := fun i => M.layer (i * δ) δ) (fun i => let ⟨_, _, e⟩ := h.exists_drop (i * δ) δ δ; by
    rw [← e, Nat.cast_succ, add_one_mul]; exact Measure.le_add_left le_rfl) (fun _ => h.layer_le' (eq ▸ le_mul_of_one_le_left zero_le le_add_self) _) (n + 1) (ε := ε / 18) (by positivity)
  rw [Real.coe_toNNReal _ (by positivity), real, mul_div_mul_right _ _ (NNReal.coe_pos.2 d).ne'] at near
  obtain ⟨φ, def'⟩ : ∃ φ : ℕ → C(Z, ℝ), ∀ j σ, φ j σ = (∑ s ∈ range (n + 1), clamp ((n + 1) * w s σ - j)) / (n + 1) := ⟨fun j => ⟨fun σ => (∑ s ∈ range (n + 1), clamp ((n + 1) * w s σ - j)) / (n + 1), by fun_prop⟩, fun _ _ => rfl⟩
  have unit j σ : φ j σ ∈ Set.Icc 0 1 := def' j σ ▸ unitInterval.div_mem (sum_nonneg fun _ _ => (clamp_mem _).1) (by positivity)
    ((sum_le_card_nsmul _ _ _ fun _ _ => (clamp_mem _).2).trans (by simp))
  have key (F : ℕ → C(Z, ℝ)) a e (b : ∀ i σ, |F i σ| ≤ 1) (k : ∀ g ∈ U, |a - ∑ i ∈ range (n + 1), integral (M.layer (i * δ) δ) (F i <| g⁻¹ • ·)| ≤ e) :
      |a - r / (n + 1) * ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1), integral B.μ fun σ => clamp ((n + 1) * φ j σ - i) / (n + 1) * F i σ| ≤ e + ε / 18 + r / (n + 1) := by
    refine (abs_sub_le ..).trans (add_le_add (near F a e b k) ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), sum_comm, ← sum_sub_distrib]
    refine mul_le_of_le_one_right (by positivity) ((abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (1 / (n + 1 : ℝ)) fun i l => ?_).trans (by simp [mul_inv_le_one])))
    rw [← integral_finsetSum _ fun _ _ => integrable (by fun_prop), ← integral_sub (integrable (map_continuous _)) (integrable (by fun_prop)), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1 / (n + 1)) (.of_forall fun σ => ?_)).trans (by simp)
    have := abs_conjugate (w := fun s => (n + 1) * w s σ) (N := n + 1) (fun _ _ l => mul_le_mul_of_nonneg_left (anti l σ) (by positivity))
      ⟨mul_nonneg (by positivity) (mem i σ).1.1, by grw [(mem i σ).1.2]; simp⟩ (mem_range.1 l)
    have z : (0 : ℝ) < n + 1 := by positivity
    grw [← sum_mul, ← sum_div, ContinuousMap.mul_apply, ← sub_mul, Real.norm_eq_abs, abs_mul, b, mul_one, abs_sub_comm, div_sub' z.ne', abs_div, abs_of_pos z]
    gcongr; simpa only [def', mul_div_cancel₀ _ z.ne']
  have flat (F : C(Z, ℝ)) {φ : C(Z, ℝ)} (unit : ∀ σ, φ σ ∈ Set.Icc 0 1) :
      ∑ i ∈ range (n + 1), integral B.μ (fun σ => clamp ((n + 1) * φ σ - i) / (n + 1) * F σ) = integral B.μ (φ * F : C(Z, ℝ)) := by
    rw [← integral_finsetSum _ fun _ _ => integrable (by fun_prop)]; congr 1 with σ
    rw [← sum_mul, ← sum_div, sum_clamp, Nat.cast_succ, min_eq_right (mul_le_of_le_one_right (by positivity) (unit σ).2), max_eq_right (mul_nonneg (by positivity) (unit σ).1)]; dsimp; field_simp
  have total (k : ℕ) : ∑ i ∈ range k, M.layer (i * δ) δ + M.between ⊥ (tail M.ρ (k * δ)) = B.length (‖M.ρ ·‖) := by
    induction k with
    | zero => simpa only [sum_range_zero, zero_add, Nat.cast_zero, zero_mul, h.tail_zero] using h.between_top
    | succ k ih => rw [← ih, sum_range_succ, Nat.cast_succ, add_one_mul, ← h.between_add .bot (h.isSub_tail (k * δ + δ)) (h.isSub_tail (k * δ)) bot_le (h.anti le_self_add), add_assoc, add_comm (M.layer ..)]
  specialize total (n + 1)
  rw [Nat.cast_succ, h.tail_last eq.ge, ← (h.isPart_iff (ℓ := 0) .bot .bot le_rfl).1 ⟨inferInstance, by simp, by simp⟩, add_zero] at total
  have same (f : C(Z, ℝ)) (fix : ∀ g ∈ U, ∀ σ, f (g • σ) = f σ) g (m : g ∈ U) :
      |integral (B.length (‖M.ρ ·‖)) f - ∑ i ∈ range (n + 1), integral (M.layer (i * δ) δ) (f <| g⁻¹ • ·)| ≤ 0 := by
    rw [← total, integral_finsetSum_measure fun _ _ => by fun_prop]; simp [fix _ (inv_mem m)]
  have mass := (abs_le.1 (key (fun _ => 1) _ 0 (by simp) (same 1 (by simp)))).1
  simp only [flat _ (unit _), mul_one, show integral (B.length (‖M.ρ ·‖)) (1 : C(Z, ℝ)) = 1 by simp [Pi.one_def]] at mass
  obtain ⟨ψ, shape, light, cut⟩ := diffuse.exists_family (φ := φ) (fun j σ => ⟨unit j σ, fun g m => by simp only [def', (mem _ σ).2 g m]⟩) (b := 3 / (2 * r)) (by positivity)
    (n := n + 1) (N := 2 * n + 1 + 1) (le_of_mul_le_mul_left (by
      rw [show r / (n + 1) * ((↑(2 * n + 1 + 1) - ↑(n + 1)) * (3 / (2 * r))) = 3 / 2 by push_cast; field_simp; ring]; linarith) (show 0 < r / (n + 1) by positivity)) one_pos
  replace key (F : ℕ → C(Z, ℝ)) a e (b : ∀ i σ, |F i σ| ≤ 1) (k : ∀ g ∈ U, |a - ∑ i ∈ range (n + 1), integral (M.layer (i * δ) δ) (F i <| g⁻¹ • ·)| ≤ e) :
      |a - r / (n + 1) * ∑ j ∈ range (2 * n + 1 + 1), ∑ i ∈ range (n + 1), integral B.μ fun σ => clamp ((n + 1) * ψ j σ - i) / (n + 1) * F i σ| ≤ e + ε / 18 + r / (n + 1) + r / (n + 1) := by
    refine (abs_sub_le ..).trans (add_le_add (key F a e b k) ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), sum_comm, sum_comm (s := range (2 * n + 1 + 1)), ← sum_sub_distrib]
    refine mul_le_of_le_one_right (by positivity) ((abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (1 / (n + 1 : ℝ)) fun i _ => ?_).trans (by simp [mul_inv_le_one])))
    simp only [div_mul_eq_mul_div, integral_div, ← sum_div, ← sub_div, abs_div, abs_of_pos (n.cast_add_one_pos (α := ℝ))]; gcongr
    exact cut (fun x => clamp ((n + 1) * x - i)) (F i) ⟨by fun_prop, by simp [clamp], fun _ => clamp_mem _, b i⟩
  clear cut mass unit def' φ; rename' ψ => φ
  have unit j σ := (shape j σ).1
  have weight : 2 * r / (↑(2 * n + 1) + 1) = r / (n + 1) := by push_cast; field_simp; ring
  have slab (x : ℝ) (i : ℕ) : min x ((↑(i * δ) + δ) / (m + 1)) - min x (↑(i * δ) / (m + 1)) = clamp ((n + 1) * x - i) / (n + 1) := by
    have : clamp ((n + 1) * x - i) = min ((n + 1) * x) (i + 1) - min ((n + 1) * x) i := by generalize (n + 1 : ℝ) * x = y, (i : ℝ) = z; clear * -; grind [clamp]
    rw [this, sub_div, ← min_div_div_right (by positivity), ← min_div_div_right (by positivity), real]; push_cast; congr 2 <;> field_simp
  refine ⟨2 * n + 1, φ, shape, light, fun f b fix => ?_, fun W box x γ fix => ?_⟩
  · simpa only [flat _ (unit _), weight] using (key (fun _ => f) _ 0 (fun _ => b) (same f fix)).trans (by linarith)
  rw [weight]
  obtain ⟨v, l, -⟩ := exists_ladder (B := B) 1 d q
  have one := key (fun i => ⟨B.miss x (v (i + 2)), by fun_prop⟩) ‖M.ρ x‖ _ (fun _ _ => (abs_of_nonneg miss_mem.1).trans_le miss_mem.2) fun g m =>
    (abs_sub_le _ ‖(M.twist g).ρ x‖ _).trans (add_le_add (fix g m) (show _ ≤ (n + 3) * (r + 1) * η + 3 * r / (n + 1) by simpa only [h.layer_twist] using! (h.twist g).abs_rank_sub l q eq x))
  refine (abs_sub_le ..).trans ((add_le_add one ?_).trans (show _ + r / (n + 1) * #(range (2 * n + 1 + 1)) • (2 * (n + 3) * η + 3 / (n + 1)) ≤ γ + ε by
    rw [card_range, nsmul_eq_mul, ← mul_assoc, show r / (n + 1) * ↑(2 * n + 1 + 1) = 2 * r by push_cast; field_simp; ring]
    linear_combination 11 * thin + 5 / 18 * small + p / 18 + 4 * (n + 3) * q))
  grw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← sum_sub_distrib, abs_sum_le_sum_abs]; gcongr
  refine sum_le_card_nsmul _ _ _ fun j _ => ?_
  simp only [← slab, ← (box j).layer, ← mul_sum, ← mul_sub]
  obtain z | pos := (integral_nonneg (μ := B.μ) (f := φ j) (unit j · |>.1)).eq_or_lt
  · rw [← z, zero_mul, abs_zero]; positivity
  have le : integral B.μ (φ j) ≤ 1 := by simpa using integral_le (ν := B.μ) (unit j · |>.2)
  grw [abs_mul, abs_of_pos pos, abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (((box j).below pos).abs_rank_sub l q eq x) pos.le).trans ?_
  linear_combination ((n + 3) * η + 3 / (n + 1)) * mul_inv_cancel₀ pos.ne' + (n + 3) * η * le

theorem Below.eventually_twist (h : B.Below r m (‖M.ρ ·‖)) (p : 0 < ε) : ∀ᶠ g : G in 𝓝 1, ∀ x, |‖M.ρ x‖ - ‖(M.twist g).ρ x‖| ≤ ε := by
  obtain ⟨n, big⟩ := exists_nat_gt (18 * r / ε)
  have thin : 3 * r / (n + 1) ≤ ε / 6 := by rw [div_lt_iff₀ p] at big; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨δ, eq⟩ : ∃ δ : ℝ≥0, (n + 1) * δ = m + 1 := ⟨_, mul_div_cancel₀ _ (by simp)⟩
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (6 * (n + 3) * (r + 1))
  obtain ⟨v, l, -⟩ := exists_ladder (B := B) 1 (pos_of_ne_zero (right_ne_zero_of_mul (eq.trans_ne (by simp))) : 0 < δ) q
  have each (t) : ∀ᶠ g : G in 𝓝 1, ∀ F : C(Z, ℝ), (∀ σ, |F σ| ≤ 1) → |integral (M.layer t δ) F - integral (M.layer t δ) (F <| g⁻¹ • ·)| ≤ ε / 3 / (n + 1) := by
    have ac : M.layer t δ ≪ B.μ := Measure.absolutelyContinuous_of_le_smul (h.layer_le' (eq ▸ le_mul_of_one_le_left zero_le le_add_self) t)
    obtain ⟨f, int, e⟩ : ∃ f : Z → ℝ, Integrable f B.μ ∧ ∀ F : Z → ℝ, integral (M.layer t δ) F = integral B.μ fun σ => f σ * F σ :=
      ⟨_, Measure.integrable_toReal_rnDeriv, fun _ => (integral_rnDeriv_smul ac).symm⟩
    filter_upwards [eventually_translate (B := B) int (show 0 < ε / 3 / (n + 1) by positivity)] with g near F le
    have keeps : MeasurePreserving (g • · : Z → Z) B.μ B.μ := B.invariant g
    have int' := keeps.integrable_comp_of_integrable int
    have mul {f} (i : Integrable f B.μ) : Integrable (fun σ => f σ * F σ) B.μ := i.mul_bdd F.2.aestronglyMeasurable (.of_forall le)
    rw [e, e, ← keeps.integral_comp (Homeomorph.smul g).measurableEmbedding fun σ => f σ * F (g⁻¹ • σ)]
    simp only [inv_smul_smul]
    exact (congrArg abs (integral_sub (mul int) (mul int'))).ge.trans ((norm_integral_le_of_norm_le (G := ℝ) (int.sub int').abs (.of_forall fun σ => by
      rw [← sub_mul, norm_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (le σ))).trans near)
  filter_upwards [(range (n + 1)).eventually_all.2 fun (i : ℕ) _ => each (i * δ)] with g near x
  have one := h.abs_rank_sub l q eq x; have two := (h.twist g).abs_rank_sub l q eq x
  have three := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun i o => near i o ⟨B.miss x (v (i + 2)), by fun_prop⟩ fun _ => (abs_of_nonneg miss_mem.1).trans_le miss_mem.2)
  simp only [h.layer_twist] at two
  rw [card_range, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ (by positivity), sum_sub_distrib] at three
  simp only [ContinuousMap.coe_mk, abs_le] at one two three ⊢
  constructor <;> linarith only [one, two, three, thin, small]

end FormsAsCovers.Summit.Prime.Banded
