import Mathlib

noncomputable section
namespace GaussianFoundations.Galois.Normal
open Filter Topology Set Metric MeasureTheory
variable {G : Type*} [Group G]

theorem exists_metric (G : Type*) [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] :
    ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧ IsIsometricSMul G G ∧ IsIsometricSMul Gᵐᵒᵖ G := by
  let _ := TopologicalSpace.metrizableSpaceMetric G
  let f : C(G, C(G × G, G)) := .curry ⟨fun p => p.2.1 * p.1 * p.2.2, by fun_prop⟩
  have l (a b x y : G) : dist (f (a * x * b)) (f (a * y * b)) ≤ dist (f x) (f y) := (ContinuousMap.dist_le dist_nonneg).2 fun p => by
    simpa [f, mul_assoc] using ContinuousMap.dist_apply_le_dist (f := f x) (g := f y) (p.1 * a, b * p.2)
  have e (a b x y : G) := (l a b x y).antisymm (by simpa [mul_assoc] using l a⁻¹ b⁻¹ (a * x * b) (a * y * b))
  have i : IsEmbedding f := (f.continuous.isClosedEmbedding fun x y h => by simpa [f] using congr($h 1)).isEmbedding
  have left (a x y : G) : dist (f (a * x)) (f (a * y)) = dist (f x) (f y) := by simpa using e a 1 x y
  have right (a x y : G) : dist (f (x * a)) (f (y * a)) = dist (f x) (f y) := by simpa using e 1 a x y
  let m := i.comapMetricSpace f
  exact ⟨m, rfl, ⟨fun a => .of_dist_eq (left a)⟩, ⟨fun a => .of_dist_eq (right a.unop)⟩⟩

theorem exists_haar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant ∧ μ.IsMulRightInvariant := by
  let μ : Measure G := .haarMeasure ⊤
  have p : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  refine ⟨μ, p, inferInstance, ⟨fun g => ?_⟩⟩
  have : IsProbabilityMeasure (μ.map (· * g)) := ⟨by simp [Measure.map_apply (measurable_mul_const g)]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ..

variable [MetricSpace G] {m : Set G → ℝ} {δ ε η : ℝ}

structure NearAdditive (δ : ℝ) (m : Set G → ℝ) : Prop where
  mono : Monotone m
  empty : m ∅ = 0
  univ : m univ = 1
  union (V V') : m (V ∪ V') ≤ m V + m V'
  mul (V g) : m ((· * g) ⁻¹' V) = m V
  add {V V' U} : V ⊆ U → V' ⊆ U → (∀ g ∈ V, ∀ g' ∈ V', δ ≤ dist g g') → m V + m V' ≤ m U + δ

theorem NearAdditive.nonneg (h : NearAdditive δ m) (V) : 0 ≤ m V := h.empty ▸ h.mono (empty_subset V)
theorem NearAdditive.le_one (h : NearAdditive δ m) (V) : m V ≤ 1 := h.univ ▸ h.mono (subset_univ V)

theorem exists_ball (p : 0 < ε) (q : 0 < η) : ∃ δ > 0, ∀ m : Set G → ℝ, NearAdditive δ m → ∀ c, ∃ B, ball c (ε / 2) ⊆ B ∧ B ⊆ ball c ε ∧
    ∀ V, m (V ∩ B) + m (V \ B) ≤ m V + η := by
  obtain ⟨N, big⟩ := exists_lt_nsmul (half_pos q) 1
  obtain ⟨δ, d, thin, small⟩ := (show ∀ᶠ δ in 𝓝 (0 : ℝ), 2 * N * δ < ε / 2 ∧ 2 * δ < η / 2 from .and
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)) (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  refine ⟨δ, d, fun m h c => ?_⟩
  let f (k : ℕ) := m (ball c (ε / 2 + 2 * k * δ - δ))
  obtain ⟨k, l, light⟩ := Finset.exists_lt_of_sum_lt (s := .range N) (f := fun k => f (k + 1) - f k) (g := fun _ => η / 2) <| by
    rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range]; exact ((sub_le_self _ (h.nonneg _)).trans (h.le_one _)).trans_lt big
  have l : (k : ℝ) < N := by simpa using l
  simp only [f] at light
  set r := ε / 2 + 2 * k * δ with e
  refine ⟨ball c r, ball_subset_ball (le_add_of_nonneg_right (by positivity)), ball_subset_ball (by nlinarith), fun V => ?_⟩
  have far {r s g g'} (l : r + δ ≤ s) (a : g ∈ ball c r) (b : g' ∉ ball c s) : δ ≤ dist g g' := by
    rw [mem_ball] at a b; linarith [dist_triangle_left g' c g]
  have a := h.add (V := ball c (r - δ)) (V' := ball c (r + δ) \ ball c r) (U := ball c (ε / 2 + 2 * ↑(k + 1) * δ - δ))
    (ball_subset_ball (by push_cast; linarith)) (sdiff_le.trans (ball_subset_ball (by push_cast; linarith))) fun _ a _ b => far (by simp) a b.2
  have b := h.add (V := V ∩ ball c r) (V' := V \ ball c (r + δ)) inter_subset_left sdiff_le fun _ a _ b => far le_rfl a.2 b.2
  have := (h.mono (show V \ ball c r ⊆ _ by grind)).trans (h.union (V \ ball c (r + δ)) (ball c (r + δ) \ ball c r))
  linarith

theorem exists_uniform [IsTopologicalGroup G] [CompactSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (p : 0 < ε) :
    ∃ δ > 0, ∀ m : Set G → ℝ, NearAdditive δ m → ∀ V, m V ≤ μ.real (cthickening ε V) + ε := by
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun c : G => ball c (ε / 2)) fun _ => ball_mem_nhds _ (half_pos p)
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p s.card
  refine (exists_ball (G := G) p q).imp fun δ ⟨d, H⟩ => ⟨d, fun m h V => ?_⟩
  have key (s : Finset G) : ∀ U ⊆ ⋃ c ∈ s, ball c (ε / 2), ∃ f : G → ℝ, Integrable f μ ∧
      ∫ g, f g ∂μ ≤ μ.real (cthickening ε V) * (m U + s.card * η) ∧ ∀ g, m (U ∩ (· * g) ⁻¹' V) ≤ f g := by
    induction s using Finset.cons_induction with
    | empty => exact fun U l => ⟨0, integrable_zero .., by simp [show U = ∅ by simpa using l, h.empty]⟩
    | cons c s _ ih =>
      intro U l
      obtain ⟨B, lo, hi, cut⟩ := H m h c
      obtain ⟨f, i, int, le⟩ := ih (U \ B) fun g k => by simpa [mt (@lo g) k.2, -mem_ball] using l k.1
      have ms : MeasurableSet (cthickening ε V) := isClosed_cthickening.measurableSet
      have j := ((integrable_const (μ := μ) (m (U ∩ B))).indicator ms).comp_mul_left c
      refine ⟨_, i.add j, ?_, fun g => ?_⟩
      · rw [integral_add' i j, integral_mul_left_eq_self ((cthickening ε V).indicator _), integral_indicator_const _ ms, smul_eq_mul]
        grw [int, ← mul_add]; gcongr _ * ?_; rw [Finset.card_cons]; push_cast; linarith [cut U]
      refine (h.mono (by grind)).trans ((h.union _ (U ∩ B ∩ (· * g) ⁻¹' V)).trans (add_le_add (le g) ?_))
      obtain e | ⟨x, a, b⟩ := (U ∩ B ∩ (· * g) ⁻¹' V).eq_empty_or_nonempty
      · rw [e, h.empty]; exact indicator_nonneg (fun _ _ => h.nonneg _) _
      · simpa [mem_cthickening_of_dist_le (c * g) _ ε V b (by simpa using (mem_ball'.1 (hi a.2)).le)] using h.mono inter_subset_left
  obtain ⟨f, i, int, le⟩ := key s univ cover.ge
  have : m V ≤ ∫ g, f g ∂μ := by simpa using integral_mono (integrable_const (m V)) i fun g => by simpa [h.mul] using le g
  rw [h.univ] at int
  linarith [mul_le_of_le_one_left (by positivity : 0 ≤ s.card * η) (measureReal_le_one (μ := μ) (s := cthickening ε V))]

end GaussianFoundations.Galois.Normal
