import Mathlib

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Gluing
open MeasureTheory Filter Topology
variable {X Y T : Type} [MeasurableSpace X] {m m' : Set X → T → ℝ} {g g' : X → T → ℝ}

structure IsCharge (m : Set X → T → ℝ) : Prop where
  union {U V} : MeasurableSet U → MeasurableSet V → Disjoint U V → m (U ∪ V) = m U + m V
  bounded : ∃ c, ∀ U, c ≤ m U

theorem IsCharge.empty (h : IsCharge m) : m ∅ = 0 := by simpa using h.union .empty .empty (by simp)

theorem IsCharge.add (h : IsCharge m) (k : IsCharge m') : IsCharge (m + m') where
  union u v d := by simp [h.union u v d, k.union u v d, add_add_add_comm]
  bounded := let ⟨_, p⟩ := h.bounded; let ⟨_, q⟩ := k.bounded; ⟨_, fun U => add_le_add (p U) (q U)⟩

theorem IsCharge.sum (h : IsCharge m) (f : SimpleFunc X Y) (s : Finset Y) : ∑ y ∈ s, m (f ⁻¹' {y}) = m (f ⁻¹' s) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h.empty]
  | insert y s n k =>
    rw [Finset.sum_insert n, k, ← h.union (f.measurableSet_preimage _) (f.measurableSet_preimage _) (.preimage _ (by simpa))]
    simp [← Set.preimage_union]

def Tame (g : X → T → ℝ) : Prop := Measurable g ∧ ∃ K, IsCompact K ∧ ∀ x, g x ∈ K

variable [Fintype T]

def riemann (m : Set X → T → ℝ) (f : SimpleFunc X (T → ℝ)) : ℝ := ∑ y ∈ f.range, y ⬝ᵥ m (f ⁻¹' {y})

theorem IsCharge.riemann_map (h : IsCharge m) (f : SimpleFunc X Y) (φ) : riemann m (f.map φ) = ∑ y ∈ f.range, φ y ⬝ᵥ m (f ⁻¹' {y}) := by
  classical
  rw [riemann, f.range_map]
  refine Finset.sum_image' _ fun y _ => ?_
  rw [f.map_preimage_singleton, ← h.sum, dotProduct_sum]
  exact Finset.sum_congr (by congr) (by simp +contextual)

theorem abs_dot_le {v w : T → ℝ} {θ} (h : ∀ t, |v t| ≤ θ) : |v ⬝ᵥ w| ≤ θ * ∑ t, |w t| := by
  grw [dotProduct, Finset.abs_sum_le_sum_abs, Finset.mul_sum]; gcongr; grw [abs_mul, h]

theorem IsCharge.lipschitz (h : IsCharge m) :
    ∃ K, ∀ (f f' : SimpleFunc X (T → ℝ)), ∀ ε ≥ 0, (∀ x, dist (f x) (f' x) ≤ ε) → dist (riemann m f) (riemann m f') ≤ K * ε := by
  obtain ⟨c, l⟩ := h.bounded
  refine ⟨∑ t, (m .univ t - 2 * c t), fun f f' ε _ d => ?_⟩
  let p := f.pair f'
  change |riemann m (p.map Prod.fst) - riemann m (p.map Prod.snd)| ≤ _
  grw [h.riemann_map, h.riemann_map, ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs]
  trans ∑ y ∈ p.range, ε * ∑ t, |m (p ⁻¹' {y}) t|
  · refine Finset.sum_le_sum (p.forall_mem_range.2 fun x => ?_)
    rw [← sub_dotProduct]; exact abs_dot_le fun t => (dist_le_pi_dist _ _ t).trans (d x)
  rw [← Finset.mul_sum, Finset.sum_comm, mul_comm]; gcongr with t
  have a := congrFun (h.sum p p.range) t
  have b := (l _).trans (h.sum p {y ∈ p.range | m (p ⁻¹' {y}) t < 0}).ge t
  simp only [Finset.sum_apply, p.coe_range, Set.preimage_range] at a b
  grw [b, ← a, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  gcongr; grind

theorem exists_simple {K : Set (T → ℝ)} (k : IsCompact K) : ∃ φ : ℕ → SimpleFunc (T → ℝ) (T → ℝ),
    ∀ {g : X → T → ℝ} (h : Measurable g), (∀ x, g x ∈ K) → TendstoUniformly (fun n => ⇑((φ n).comp g h)) g atTop := by
  have (n : ℕ) : ∃ φ : SimpleFunc (T → ℝ) (T → ℝ), ∀ y ∈ K, dist y (φ y) < 1 / (n + 1) := by
    refine k.induction_on ⟨0, by simp⟩ (fun _ _ l ⟨φ, h⟩ => ⟨φ, fun y m => h y (l m)⟩) (fun s t ⟨φ, p⟩ ⟨ψ, q⟩ => ?_)
      fun y _ => ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (by positivity)), .const _ y, fun _ => id⟩
    refine ⟨φ.piecewise {y | dist y (φ y) < 1 / (n + 1)} (measurableSet_lt (by fun_prop) measurable_const) ψ, fun y _ => ?_⟩
    rw [SimpleFunc.piecewise_apply]; grind
  choose φ h using this
  refine ⟨φ, fun _ l => Metric.tendstoUniformly_iff.2 fun ε p => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const p] with n q x using (h n _ (l x)).trans q

def HasIntegral (m : Set X → T → ℝ) (g : X → T → ℝ) (I : ℝ) : Prop :=
  ∀ f : ℕ → SimpleFunc X (T → ℝ), TendstoUniformly (fun n => ⇑(f n)) g atTop → Tendsto (fun n => riemann m (f n)) atTop (𝓝 I)

def integral (m : Set X → T → ℝ) (g : X → T → ℝ) : ℝ := Classical.epsilon (HasIntegral m g)

theorem IsCharge.tendsto (h : IsCharge m) {f : ℕ → SimpleFunc X (T → ℝ)} (u : TendstoUniformly (fun n => ⇑(f n)) g atTop) :
    Tendsto (fun n => riemann m (f n)) atTop (𝓝 (integral m g)) := by
  obtain ⟨K, k⟩ := h.lipschitz
  have key {f' : ℕ → SimpleFunc X (T → ℝ)} (v : TendstoUniformly (fun n => ⇑(f' n)) g atTop) :
      Tendsto (fun n : ℕ × ℕ => dist (riemann m (f n.1)) (riemann m (f' n.2))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε p => ?_
    obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p K
    rw [Metric.tendstoUniformly_iff] at u v
    rw [← prod_atTop_atTop_eq]
    filter_upwards [(u _ (half_pos q)).prod_mk (v _ (half_pos q))] with n ⟨a, b⟩
    simpa using (k (f n.1) (f' n.2) δ q.le fun x => by linarith [a x, b x, dist_triangle_left (f n.1 x) (f' n.2 x) (g x)]).trans_lt l
  obtain ⟨I, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0 (u := fun n => riemann m (f n)) |>.2 (key u))
  have : ∃ I, HasIntegral m g I := ⟨I, fun _ v => t.congr_dist (by simpa only [Function.comp_def] using (key v).comp tendsto_atTop_diagonal)⟩
  exact Classical.epsilon_spec this f u

variable (h : IsCharge m) (b : Tame g)
include h b

theorem IsCharge.integral_add (k : IsCharge m') : integral (m + m') g = integral m g + integral m' g := by
  obtain ⟨b, K, c, l⟩ := b
  obtain ⟨φ, u⟩ := exists_simple (X := X) c
  refine tendsto_nhds_unique ((h.add k).tendsto (u b l)) ?_
  simpa [riemann, Finset.sum_add_distrib] using (h.tendsto (u b l)).add (k.tendsto (u b l))

theorem IsCharge.integral_comp (π : (T → ℝ) →L[ℝ] T → ℝ) (e : ∀ v U, π v ⬝ᵥ m U = v ⬝ᵥ m U) : integral m (π ∘ g) = integral m g := by
  obtain ⟨b, K, c, l⟩ := b
  obtain ⟨φ, u⟩ := exists_simple (X := X) c
  refine tendsto_nhds_unique (h.tendsto (f := fun n => ((φ n).comp g b).map π) (π.uniformContinuous.comp_tendstoUniformly (u b l))) ?_
  simp only [h.riemann_map, e]; exact h.tendsto (u b l)

theorem IsCharge.integral_congr (k : IsCharge m') (e : ∀ S, MeasurableSet S → m (g ⁻¹' S) = m' (g ⁻¹' S)) : integral m g = integral m' g := by
  obtain ⟨b, K, c, l⟩ := b
  obtain ⟨φ, u⟩ := exists_simple (X := X) c
  refine tendsto_nhds_unique ((h.tendsto (u b l)).congr fun n => ?_) (k.tendsto (u b l))
  exact Finset.sum_congr rfl fun y _ => congrArg _ (e _ ((φ n).measurableSet_fiber y))

theorem IsCharge.integral_near (p : ∀ U, 0 ≤ m U) {v θ} (n : ∀ U, MeasurableSet U → m U ≠ 0 → ∃ x ∈ U, ∀ t, |g x t - v t| ≤ θ) :
    |integral m g - v ⬝ᵥ m .univ| ≤ θ * ∑ t, m .univ t := by
  obtain ⟨b, K, c, l⟩ := b
  obtain ⟨φ, u⟩ := exists_simple (X := X) c
  refine ge_of_tendsto (x := 𝓝[>] θ) ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _) (eventually_nhdsWithin_of_forall fun η q => ?_)
  refine le_of_tendsto ((h.tendsto (u b l)).sub_const _).abs ((Metric.tendstoUniformly_iff.1 (u b l) _ (sub_pos.2 q)).mono fun i => ?_)
  generalize (φ i).comp g b = f
  intro d
  have a := h.sum f f.range
  rw [f.coe_range, Set.preimage_range] at a
  simp only [← a, Finset.sum_apply]
  grw [riemann, dotProduct_sum, ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.sum_comm, Finset.mul_sum]
  gcongr with y
  by_cases z : m (f ⁻¹' {y}) = 0
  · simp [z]
  obtain ⟨x, rfl, r⟩ := n _ (f.measurableSet_fiber y) z
  grw [← sub_dotProduct, abs_dot_le (θ := η) fun t => ?_]
  · simp [fun U t => abs_of_nonneg (p U t)]
  · have : |g x t - f x t| < _ := (dist_le_pi_dist _ _ t).trans_lt (d x)
    have := r t
    rw [Pi.sub_apply]; grind

end SteinbergRankThree.Bundles.Curves.Gluing
