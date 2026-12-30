import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Smith.TorsionLengths

noncomputable section

namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {B : Banded k Z G} {r ε : ℝ} {m : ℕ}
variable {M : B.Rep L} {δ : ℝ≥0} {n : ℕ}

namespace Below
variable (h : B.Below r m (‖M.ρ ·‖))
include h

theorem eventually_lower (t δ a) (p : 0 < ε) :
    ∀ᶠ u in B.eqs t, exc (M.ρ a).range (tail M.ρ t) + integral (M.layer t δ) (B.miss a u) ≤ exc (M.ρ a).range (tail M.ρ (t + δ)) + ε := by
  filter_upwards [eventually_unit, (((tendsto_excess₂ (h.tendsto t) (tendsto_const_nhds (x := tail M.ρ t))).add (tendsto_excess₂ (tendsto_const_nhds (x := tail M.ρ (δ + t))) (h.tendsto_shift δ t))).add
    (tendsto_excess₂ (h.tendsto_head t) (tendsto_const_nhds (x := head M.ρ t)))).eventually_le_const (u := ε) (by simpa)] with u unit l
  obtain ⟨j, e, big⟩ := exists_solution a unit
  have sub : img (M.ρ u) (img (M.ρ j) ⊤) ≤ (M.ρ a).range := by rw [← img_mul, ← map_mul, ← e, map_mul, img_mul]; exact img_le_range
  have x := excess_triangle₄ (img (M.ρ j) ⊤) ((M.ρ u).ker ⊔ tail M.ρ δ) (head M.ρ t ⊔ tail M.ρ δ)
  grw [h.excess_img_top_eq_rankAt, excess_sup_sup, excess_self₃, ← excess_img_img, excess_triangle₄ (img (M.ρ u) _) (tail M.ρ (δ + t)), excess_triangle₄ (img (M.ρ u) _) ((M.ρ a).range ⊓ tail M.ρ t), excess_inf_le₂,
    excess_eq_zero₂.2 sub, excess_mono₃ img_le_range (le_refl (tail M.ρ t)), ← (h.isPart_layer t δ).le, ← integral_le big] at x
  rw [excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_assoc, inf_eq_right.2 (h.anti le_add_self)] at x
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, add_comm t]; linarith

theorem eventually_upper (t δ a) (p : 0 < ε) :
    ∀ᶠ u in B.eqs (t + δ), rk (img (M.ρ a) (head M.ρ (t + δ))) ≤ rk (img (M.ρ a) (head M.ρ t)) + integral (M.layer t δ) (B.miss a u) + ε := by
  filter_upwards [eventually_unit, (tendsto_excess₂ (tendsto_const_nhds (x := head M.ρ (t + δ))) (h.tendsto_head (t + δ))).eventually_le_const (u := ε) (by simpa)] with u unit l
  obtain ⟨j, e, -⟩ := exists_solution a unit
  have k := h.between_head t δ ▸ h.isPart (h.isSub_head _) (h.isSub_head _) (h.head_le δ t)
  have x := Stable.exc_img_img_le (M.ρ a) (head M.ρ (t + δ)) (img (M.ρ (colon a u)) (head M.ρ (t + δ)) ⊔ head M.ρ t)
  rw [excess_of_ge₂ (sup_le (h.keeps_head ..) (h.head_le δ t)), img_sup, ← img_mul, ← map_mul, e, map_mul, img_mul] at x
  replace x := (rk_le_rk_add_excess ..).trans (add_le_add (rk_sup_le ..) x)
  have y := rk_mono (img_mono (a := M.ρ u) (h.keeps_head j (t + δ))); have z := k.le (colon a u)
  rw [← pre_bot, ← Stable.exc_img_eq_exc_pre, excess_bot₂] at l; rw [exc] at z
  rw [show integral _ (B.miss a u) = _ from lack_eq (ν := M.layer t δ) _, k.mass, _root_.map_one, img_one, excess_of_ge₂ (h.head_le δ t)]; linarith

theorem abs_rank_sub {v} (l : B.IsLadder δ ε v) (p : 0 < ε) (eq : (n + 1) * δ = m + 1) (a) :
    |‖M.ρ a‖ - ∑ i ∈ range (n + 1), integral (M.layer (i * δ) δ) (B.miss a (v (i + 2)))| ≤ (n + 3) * (r + 1) * ε + 3 * r / (n + 1) := by
  have r0 := zero_le_one.trans h.one_le
  have lo (k : ℕ) : ∑ i ∈ range k, integral (M.layer (↑(i + 3) * δ) δ) (B.miss a (v (i + 2))) ≤ exc (M.ρ a).range (tail M.ρ (↑(k + 3) * δ)) + k * (r + 1) * ε := by
    induction k with
    | zero => simp [exc_nonneg]
    | succ k ih =>
      obtain ⟨u, unit, near, le⟩ := (eventually_unit.and ((l (k + 2)).2.1.and (h.eventually_lower _ δ a p))).exists
      have := miss_le_add a (h.layer_le (↑(k + 3) * δ) δ) unit (l _).1 near
      simp only [sum_range_succ, Nat.cast_succ, add_one_mul, Real.coe_toNNReal _ r0] at ih le this ⊢; linarith
  have hi (k : ℕ) : rk (img (M.ρ a) (head M.ρ (k * δ))) ≤ ∑ i ∈ range k, integral (M.layer (i * δ) δ) (B.miss a (v (i + 2))) + k * (r + 1) * ε := by
    induction k with
    | zero => simpa [h.tail_last le_rfl, h.tail_zero, rankAt, excess_of_ge₂] using Eq.trans_le (Stable.rk_img (M.ρ a) _) (sub_le_self _ (rk_nonneg _)) |>.trans_eq <|
        show rk (head M.ρ 0) = 0 by simpa [h.tail_last le_rfl, h.tail_zero, rankAt, excess_of_ge₂] using h.excess_img_top_eq_rankAt 1 (m + 1) 0
    | succ k ih =>
      obtain ⟨u, unit, near, le⟩ := (eventually_unit.and (Eventually.and (by simpa [add_one_mul] using (l (k + 2)).2.2 :
        ∀ᶠ u in B.eqs (k * δ + δ), integral B.μ (B.miss (v (k + 2)) u) ≤ ε) (h.eventually_upper _ δ a p))).exists
      have := miss_le_add a (h.layer_le (k * δ) δ) (l _).1 unit near
      simp only [sum_range_succ, Nat.cast_succ, add_one_mul, Real.coe_toNNReal _ r0] at this ⊢; linarith
  let w (i : ℕ) := (M.layer (i * δ) δ).real .univ
  have top i : w i ≤ r / (n + 1) := by
    have := h.corankAt_le (δ := δ) (i * δ) 0 (eq ▸ le_mul_of_one_le_left zero_le le_add_self)
    rw [show (m + 1 : ℝ) = (n + 1) * δ from mod_cast eq.symm, mul_div_mul_right _ _ (NNReal.coe_ne_zero.2 (right_ne_zero_of_mul (eq.trans_ne (by simp))))] at this
    simpa [w, (h.isPart_layer ..).mass, rankAt, corankAt, lack] using this
  have drop (i : ℕ) : integral (M.layer (i * δ) δ) (B.miss a (v (i + 2))) ≤ integral (M.layer (↑(i + 3) * δ) δ) (B.miss a (v (i + 2))) +
      (w i + w (i + 1) + w (i + 2) - (w (i + 1) + w (i + 1 + 1) + w (i + 1 + 2))) := by
    obtain ⟨ν, _, e⟩ := h.exists_drop (i * δ) ((3 : ℕ) * δ) δ
    rw [← add_mul, ← Nat.cast_add] at e
    have : w i = ν.real .univ + w (i + 3) := by simp only [w]; rw [← e, measureReal_add_apply]
    grw [← e, integral_add_measure (by fun_prop) (by fun_prop), integral_le (ν := ν) (g := fun _ => 1) fun _ => miss_mem.2, integral_const, smul_eq_mul]; linarith
  replace drop := sum_le_sum (s := range (n + 1)) fun i _ => drop i
  rw [sum_add_distrib, sum_range_sub' fun i => w i + w (i + 1) + w (i + 2)] at drop
  specialize lo (n + 1); specialize hi (n + 1)
  rw [Nat.cast_succ, eq, show head M.ρ (m + 1) = ⊤ by
    simpa only [h.tail_last le_rfl, h.tail_last le_add_self, rankAt, _root_.map_one, img_one, excess_self₃, excess_eq_zero₂, sup_bot_eq, top_le_iff] using h.excess_img_top_eq_rankAt 1 (m + 1) (m + 1), img_top] at hi
  grw [excess_le_rk₂] at lo
  have z i : 0 ≤ w i := measureReal_nonneg
  rw [Op.rk_range, Nat.cast_succ (R := ℝ)] at lo hi; rw [abs_le, mul_div_assoc]
  constructor <;> linarith [top 0, top 1, top 2, z 0, z (n + 1), z (n + 1 + 1), z (n + 1 + 2), mul_nonneg r0 p.le]

theorem layer_twist [ContinuousSMul G Z] (g t δ) (f : Z → ℝ) : integral ((M.twist g).layer t δ) f = integral (M.layer t δ) (f <| g⁻¹ • ·) := by
  have k := h.isPart_layer t δ
  let e := (Homeomorph.smul (α := Z) g⁻¹).toMeasurableEquiv
  refine .trans (congrArg (integral · f) (((h.twist g).isPart_iff ((h.twist g).isSub_tail _) ((h.twist g).isSub_tail _) ((h.twist g).anti le_self_add)).1 ?_).symm) (integral_map_equiv e f)
  rw [h.tail_twist]
  refine ⟨inferInstance, by simpa [map_measureReal_apply e.measurable, rankAt] using k.mass, fun x => le_of_eq_of_le ?_ (k.le (B.conj g x))⟩
  rw [integral_map_equiv]; congr 1 with σ
  simpa using! (B.res_act g (g⁻¹ • σ) x).symm

end Below
end FormsAsCovers.Summit.Prime.Banded
