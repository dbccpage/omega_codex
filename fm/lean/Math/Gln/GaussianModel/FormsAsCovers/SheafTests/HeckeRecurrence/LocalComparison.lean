import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.PatchComparison

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Sheaves Space
variable {P Λ ι : Type} [PseudoMetricSpace Λ] [Fintype ι] {k : ℕ} {Y : Space P} {S V D u : P → ℝ} {c : ℝ} {U : Set P}

def Space.FlatNear (Y : Space P) (V : P → ℝ) (g : P → Λ) (O : Set Λ) (U : Set P) (u : P → ℝ) : Prop :=
  ∀ x ∈ O, ∃ W ∈ 𝓝 x, Y.NearlyFlat V {p ∈ U | g p ∈ W} u

theorem Space.FlatNear.eventually {g : P → Λ} {O K} (h : Y.FlatNear V g O U u) (c : IsCompact K) (l : K ⊆ O) :
    ∀ᶠ η in 𝓝 0, ∀ x ∈ K, Y.NearlyFlat V {p ∈ U | dist (g p) x < η} u := c.eventually_forall_of_forall_eventually fun x m => by
  obtain ⟨W, n, f⟩ := h x (l m)
  obtain ⟨ε, pos, s⟩ := Metric.mem_nhds_iff.1 n
  filter_upwards [(eventually_lt_nhds (half_pos pos)).prod_nhds (Metric.ball_mem_nhds x (half_pos pos))] with z b
  exact f.mono fun p m => ⟨m.1, s (Metric.mem_ball.2 (by linarith [dist_triangle (g p) z.2 x, m.2, b.1, Metric.mem_ball.1 b.2]))⟩

structure CancelsNear (π : ι → Patch Y k Λ) (w : ι → Weight Λ) (r : ι → ℝ) (S V D : P → ℝ) (c : ℝ) (O : ι → Set Λ) : Prop where
  one_le : 1 ≤ c
  ne (α) : r α ≠ 0
  isOpen (α) : IsOpen (O α)
  closed (α) : ∃ C ⊆ O α, IsClosed C ∧ ∀ p, 0 < (π α).e p → w α ((π α).label p) ≠ 0 → (π α).label p ∈ C
  main (α p) : 0 < S p → 0 < D p → 0 < (π α).e p → w α ((π α).label p) ≠ 0 → D p ≤ c * ((π α).e p + (π α).main p)
  sum (β p) : 0 < S p → 0 < D p → c * V p < (π β).e p → (π β).label p ∈ O β → ∑ α with 0 < (π α).e p, r α ^ (k - 1) * w α ((π α).label p) = 0 ∧
    ∀ α, 0 < (π α).e p → w α ((π α).label p) ≠ 0 → (π β).e p ≤ c * (π α).e p
  left (α β i j) : Y.FlatNear V (fun p => ((π α).label p, (π β).label p)) (O α ×ˢ O β)
    {p | (0 < S p ∧ 0 < D p ∧ c * V p < (π β).e p) ∧ (π α).a i p < (π α).e p ∧ (π β).a j p < (π β).e p} ((π α).a i - (r α / r β) • (π β).a j)
  right (α β i j) : Y.FlatNear V (fun p => ((π α).label p, (π β).label p)) (O α ×ˢ O β)
    {p | (0 < S p ∧ 0 < D p ∧ c * V p < (π β).e p) ∧ (π α).b i p < (π α).e p ∧ (π β).b j p < (π β).e p} ((π α).b i - (r α / r β) • (π β).b j)

theorem CancelsNear.exists_cancels {π : ι → Patch Y k Λ} {w r O} (h : CancelsNear π w r S V D c O) (q : 0 ≤ V) :
    ∃ (κ : Type) (_ : Fintype κ) (g : ι → κ → P → ℝ), Cancels π w r S V D c g := by
  classical
  have (α : ι) : ∃ K ⊆ O α, IsCompact K ∧ ∀ p, 0 < (π α).e p → w α ((π α).label p) ≠ 0 → (π α).label p ∈ K :=
    let ⟨C, l, cl, m⟩ := h.closed α; let ⟨K, cp, n⟩ := (π α).isLabel.compact
    ⟨K ∩ C, fun _ m => l m.2, cp.inter_right cl, fun p a b => ⟨n p a, m p a b⟩⟩
  choose K sub cp mem using this
  have e₁ := eventually_all.2 fun x : (ι × ι) × Fin k × Fin k =>
    ((h.left x.1.1 x.1.2 x.2.1 x.2.2).eventually ((cp _).prod (cp _)) (Set.prod_mono (sub _) (sub _))).and
    ((h.right x.1.1 x.1.2 x.2.1 x.2.2).eventually ((cp _).prod (cp _)) (Set.prod_mono (sub _) (sub _)))
  have e₂ : ∀ᶠ η in 𝓝 0, ∀ α, Metric.thickening η (K α) ⊆ O α := eventually_all.2 fun α =>
    let ⟨δ, p, l⟩ := (cp α).exists_thickening_subset_open (h.isOpen α) (sub α)
    (eventually_le_nhds p).mono fun _ b => (Metric.thickening_mono b _).trans l
  obtain ⟨η, pos, e₁, e₂⟩ := (e₁.and e₂).exists_gt
  choose t st ft ct using fun α => (cp α).finite_cover_balls (half_pos pos)
  let ρ (x : Λ) : Weight Λ := (.const 2 - (2 / η) • Weight.mk _ (LipschitzWith.dist_left x).locallyLipschitz).clip
  have hρ (x y) : ρ x y = max (-1) (min 1 (2 - 2 * (dist y x / η))) := by simp [ρ, Weight.clip_apply]; ring_nf
  let g (α) (x : ⋃ α, t α) := weigh (π α).label (if x.1 ∈ K α then ρ x else 0) (π α).e
  have le (α x p) : g α x p ≤ (π α).e p := mul_le_of_le_one_left ((π α).isLabel.nonneg p) (by split <;> simp [hρ])
  have on {α x p} (l : c * V p < g α x p) : x.1 ∈ K α ∧ dist ((π α).label p) x < η := by
    have := pos_of_mul_pos_left ((mul_nonneg (zero_le_one.trans h.one_le) (q p)).trans_lt l) ((π α).isLabel.nonneg p)
    split at this
    · exact ⟨‹_›, (div_lt_one pos).1 (by rw [hρ] at this; grind)⟩
    · simp at this
  have sum {β y p} (s d) (l : c * V p < g β y p) := h.sum β p s d (l.trans_le (le ..)) (e₂ β (Metric.mem_thickening_iff.2 ⟨_, on l⟩))
  have empty {U u} (e : ∀ p, p ∉ U) : Y.NearlyFlat V U u := ⟨0, ⟨⟨0, zero_mem _, fun _ _ => rfl⟩, 0, zero_mem _, fun _ _ => neg_zero⟩, 0, le_rfl, by simp [e]⟩
  refine ⟨_, (Set.finite_iUnion ft).fintype, g, h.one_le, h.ne, fun α _ => (π α).isLabel.weigh_div _ (π α).isLabel.div (.of_le (π α).isLabel.nonneg le_rfl), le,
    fun α p a b => ?_, h.main, fun α β y p s d l a b => (le ..).trans ((sum s d l).2 α a b), fun β y p s d l => (sum s d l).1, fun α β x y i j => ?_, fun α β x y i j => ?_⟩
  · obtain ⟨x, m, d⟩ := Set.mem_iUnion₂.1 (ct α (mem α p a b))
    have : dist ((π α).label p) x / η < 1 / 2 := (div_lt_iff₀ pos).2 (by linarith [Metric.mem_ball.1 d])
    exact ⟨⟨x, Set.mem_iUnion.2 ⟨α, m⟩⟩, by simp only [g, weigh, st α m, ite_true, show ρ x ((π α).label p) = 1 by rw [hρ]; grind, one_mul]⟩
  all_goals
    by_cases m : x.1 ∈ K α ∧ y.1 ∈ K β
    swap
    · exact empty fun p n => m ⟨(on n.2.2.1).1, (on n.2.2.2.1).1⟩
  · exact ((e₁ ((α, β), i, j)).1 (x, y) m).mono fun p ⟨s, d, a, b, e⟩ => ⟨⟨⟨s, d, b.trans_le (le ..)⟩, e⟩, max_lt (on a).2 (on b).2⟩
  · exact ((e₁ ((α, β), i, j)).2 (x, y) m).mono fun p ⟨s, d, a, b, e⟩ => ⟨⟨⟨s, d, b.trans_le (le ..)⟩, e⟩, max_lt (on a).2 (on b).2⟩

end FormsAsCovers.Tests
