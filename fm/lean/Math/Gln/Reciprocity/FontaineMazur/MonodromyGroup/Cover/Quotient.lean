import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Equidistribution.Main
import Gln.Reciprocity.FontaineMazur.Cover.Marks

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric Frobenius

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {𝓜 : Filter (Set K → ℝ → G.Sub)} {Ω C : Set K} {ε : ℝ}

variable {H : Type} [Group H] [SheetGroup H] {f : K →* H} {r : ℝ}

theorem Frobenius.IsCover.exists_places (base : G.HasBaseCurve P) (h : V.IsCover G 𝓠) (bad : Finset ℕ) (continuous : Continuous f)
    (onto : Function.Surjective f) : ∃ (law : Cover.FrobeniusLaw H) (W : Cover.Places P law), law.bad = bad ∧
      ∀ p ∉ bad, law.measure p = (V.law p).map f ∧ ∀ C, W.above p C = V.above p (f ⁻¹' C) := by
  have hf : MeasurePreserving f := f.measurePreserving continuous onto (by simp)
  obtain ⟨law, rfl, eq⟩ : ∃ law : Cover.FrobeniusLaw H, law.bad = bad ∧ ∀ p, law.measure p = if p ∈ bad then 0 else (V.law p).map f := by
    obtain ⟨x, far, lim⟩ := h.equidistributed base
    refine ⟨⟨bad, fun p => if p ∈ bad then 0 else (V.law p).map f, fun p => ?_, x, far, fun D hD support => ?_⟩, rfl, fun _ => rfl⟩
    · by_cases mem : p ∈ bad <;> simp [mem, Measure.map_apply hf.1, V.law_univ]
    obtain ⟨R, bound⟩ := support.isCompact.exists_bound_of_continuousOn Pt.continuous_u.continuousOn
    have zero {u : ℝ} (out : u ∉ Icc (-R) R) (k) : D ⟨u, k⟩ = 0 := by_contra fun ne => out (abs_le.1 (bound _ (subset_tsupport D ne)))
    have keeps : MeasurePreserving fun a : ℝ × K => Pt.mk a.1 (f a.2)⁻¹ :=
      Pt.measurePreserving.comp ((MeasurePreserving.id volume).prod ((Measure.measurePreserving_inv volume).comp hf))
    rw [Cover.deg, ← keeps.map_eq, integral_map keeps.aemeasurable hD.aestronglyMeasurable]
    refine (lim (fun a => D ⟨a.1, (f a.2)⁻¹⟩) (by fun_prop)
      (.intro (isCompact_Icc.prod isCompact_univ) fun a out => zero (fun mem => out ⟨mem, trivial⟩) _)).congr' ?_
    filter_upwards [(eventually_all_finset bad).2 fun p _ => far.eventually_gt_atTop (R + log p)] with n large
    refine tsum_congr fun p => congrArg _ ?_
    have point (g : H) : (Pt.frob p g)⁻¹ * .central (x n) = ⟨x n - log p, g⁻¹⟩ := by ext <;> simp [neg_add_eq_sub]
    simp only [point]
    split_ifs with mem
    · simp [zero (u := x n - log p) fun h => by linarith [h.2, large p mem]]
    · rw [integral_map hf.1.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have chart (p) : ∃ c : Chart Λ (law.weighted p), p ∉ law.bad → ∀ φ, c φ = V.chart p (φ ∘ f) := by
    by_cases mem : p ∈ law.bad
    · exact ⟨⟨fun _ => 0, by simp, by simp, by simp, by simp [Cover.FrobeniusLaw.weighted, eq, mem]⟩, (absurd mem ·)⟩
    · exact ⟨(V.chart p).comp ⟨hf.1, by rw [Measure.map_smul, Cover.FrobeniusLaw.weighted, eq, if_neg mem]; exact hf.1.aemeasurable⟩, fun _ _ => rfl⟩
  choose c hc using chart
  exact ⟨law, ⟨c, fun good => (hc _ good.2 1).trans (V.chart_one _)⟩, rfl, fun p good => ⟨(eq p).trans (if_neg good), fun C => hc p good _⟩⟩

theorem relVal_o_le_overlapMod {κ : Type*} {δ : Λ} {s : Finset κ} {Y : G.Lat} (hδ : 0 ≤ δ) (ne : s.Nonempty) (Z M : κ → G.Sub)
    (le : ∀ k ∈ s, (M k).red δ ≤ Y) :
    relVal G.o Y ≤ overlapMod δ s Z + size δ * (1 - val (s.sup Z) + ∑ k ∈ s, relVal (Z k) (M k)) := by
  obtain ⟨k, hk⟩ := ne
  have h₁ : relVal (Overlap.redSum δ s Z) Y ≤ ∑ k ∈ s, size δ * relVal (Z k) (M k) :=
    (relVal_supOver_le ((Bundle.Sub.le_red ..).trans (le k hk)) le _).trans (Finset.sum_le_sum fun _ _ => lengthMod_le hδ ..)
  have h₂ := relVal_triangle G.o (Overlap.redSum δ s Z) Y
  rw [relVal_of_ge ((Overlap.redSum_le ..).trans (Bundle.Sub.red_le_o hδ _)), show val G.o = 0 by simp] at h₂
  rw [← Finset.mul_sum] at h₁
  rw [overlapMod, Overlap.spanMod, G.dim_eq]
  linarith [mul_le_mul_of_nonneg_left (Overlap.val_le s Z) (size_nonneg hδ)]

theorem measurableSet_preimage_cell (continuous : Continuous f) (N : Cover.Net H r) (κ : H) : MeasurableSet (f ⁻¹' N.cell κ) :=
  continuous.measurable (N.measurable_round (.singleton κ))

theorem Frobenius.Moves.eventually_cells {q : Filter ℕ} (moves : V.Moves q 𝓜) (moving : IsMoving P 𝓜 volume) (continuous : Continuous f)
    (N : Cover.Net H r) (pos : 0 < ε) :
    ∀ᶠ Z in 𝓜, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ g ∈ N.points, ∀ κ ∈ N.points, ∀ u,
      lengthMod ((θ * exp u) • V.above p (f ⁻¹' N.cell g)) (Z (f ⁻¹' N.cell κ) u)
        ({κ' ∈ N.points | dist κ' (g * κ) ≤ 4 * r}.sup fun κ' => Z (f ⁻¹' N.cell κ') (u + log p)) ≤ ε * (θ * exp u * log p) := by
  simp only [eventually_all_finset]
  intro g _ κ _
  have m := measurableSet_preimage_cell continuous N
  have closed := (isClosed_closedBall (x := g) (ε := r)).preimage continuous
  have within {κ k} (h : N.round k = κ) : dist k κ ≤ r := by rw [← h, dist_comm]; exact N.dist_le k
  let s := {κ' ∈ N.points | dist κ' (g * κ) ≤ 4 * r}
  have all := s.measurableSet_biUnion fun κ _ => m κ
  have total := lengthMod_le_of_modLE (V := V) (F := 𝓜) (q := q) (a := fun m => m.index (f ⁻¹' N.cell κ) m.u)
    (b := fun m => s.sup fun κ' => m.index (f ⁻¹' N.cell κ') m.next) closed le_rfl pos fun k (hk : dist (f k) g ≤ r) => by
      refine ((ModLE.of_relVal (.of_tendsto ?_)).trans_zero (moves.modLE moving tendsto_id k all)).trans_zero (.of_relVal (.of_tendsto ?_))
      · refine (moving.onPieces tendsto_id V q k (·.u)).mono (m κ) (measurable_const_mul k all) fun x hx =>
          mem_iUnion₂.2 ⟨N.round (f (k * x)), Finset.mem_filter.2 ⟨N.round_mem _, ?_⟩, rfl⟩
        rw [map_mul]
        linarith [dist_triangle4 (N.round (f k * f x)) (f k * f x) (g * f x) (g * κ), N.dist_le (f k * f x),
          dist_mul_right (f k) g (f x), dist_mul_left g (f x) κ, within hx, dist_nonneg.trans hk]
      · exact ((moving.onPieces tendsto_id V q k (·.next)).biUnion fun κ _ => m κ).le
  filter_upwards [total] with Z h
  filter_upwards [h, self_mem_nhdsWithin] with θ h (hθ : 0 < θ)
  exact h.mono fun p h u => (lengthMod_mono (smul_le_smul_of_nonneg_left
    (V.above_mono p (m g) closed.measurableSet fun _ => within) (by positivity)) le_rfl le_rfl).trans (h u)

theorem Frobenius.Moves.exists_isMarks (moves : V.Moves atTop 𝓜) (moving : IsMoving P 𝓜 volume) {law : Cover.FrobeniusLaw H}
    {W : Cover.Places P law} (exact : ∀ p, law.Good p → Separated P 𝓜 (pure p) ∧ V.Moves (pure p) 𝓜) (continuous : Continuous f) (onto : Function.Surjective f)
    (above : ∀ p, law.Good p → ∀ C, W.above p C = V.above p (f ⁻¹' C)) (N : Cover.Net H r) (pos : 0 < ε) (n : ℕ) (range : Set ℝ) :
    ∃ (h : ℝ) (M : ℝ → H → G.Sub), Cover.IsMarks W range N ε n h M := by
  have := moving.neBot
  have hf : MeasurePreserving f := f.measurePreserving continuous onto (by simp)
  have m := measurableSet_preimage_cell continuous N
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (N.points.card + 3)
  have card : 0 ≤ N.points.card * η := by positivity
  let S := {p ∈ Finset.Iic n | law.Good p}
  have inS {p} (good : law.Good p) (le : p ≤ n) : p ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Iic.2 le, good⟩
  have exact (p) (mem : p ∈ S) := exact p (Finset.mem_filter.1 mem).2
  have span := moving.grading.tendsto_val_finsetSup (s := N.points) fun κ _ => m κ
  rw [eq_univ_of_forall (s := ⋃ κ ∈ N.points, f ⁻¹' N.cell κ) fun k => mem_biUnion (N.round_mem (f k)) rfl, probReal_univ] at span
  obtain ⟨Z, span, cells, large, fixed⟩ := ((eventually_uniformly.1 (span.eventually_const_le (sub_lt_self 1 hη))).and
    (((eventually_all_finset N.points).2 fun κ _ => (moving.eventually_abs_val_sub_le (m κ) hη).and ((moving.tame (m κ)).tame hη)).and
    ((moves.eventually_cells moving continuous N hη).and ((eventually_all_finset S).2 fun p mem =>
      ((exact p mem).2.eventually_cells moving continuous N hη).and ((exact p mem).1.eventually_overlapMod_le (s := N.points) moving
        (fun κ _ => m κ) (pairwiseDisjoint_fiber (N.round ∘ f) _) hη))))).exists
  simp only [eventually_pure] at fixed
  obtain ⟨θ, (hθ : 0 < θ), tame, large, congr⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_all_finset N.points).2 fun κ mem => (cells κ mem).2.eventually).and
    (large.and ((eventually_all_finset S).2 fun p mem => (fixed p mem).1)))).exists
  simp only [eventually_top] at tame
  obtain ⟨p₀, large⟩ := eventually_atTop.1 large
  choose! M near height using fun u κ mem => (tame κ mem (u - log θ)).height
  have scale (u) : θ * exp (u - log θ) = exp u := by rw [exp_sub, exp_log hθ, mul_div_cancel₀ _ hθ.ne']
  have sum (u) {s} (sub : s ⊆ N.points) : ∑ κ ∈ s, relVal (Z (f ⁻¹' N.cell κ) (u - log θ)) (M u κ) ≤ N.points.card * η :=
    (Finset.sum_le_card_nsmul _ _ η fun κ mem => (relVal_le_of_dist_le (near u κ (sub mem))).2).trans (by rw [nsmul_eq_mul]; gcongr)
  obtain ⟨b, one_le, b₁, b₂, b₃⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop θ⁻¹).and
    ((eventually_ge_atTop (θ * θ)⁻¹).and (eventually_ge_atTop (p₀ : ℝ))))).exists
  refine ⟨b, M, one_le, fun u _ κ mem => ?_, fun u _ => ?_, fun u _ κ mem => ⟨(height u κ mem).1, (height u κ mem).2.trans' ?_⟩, ?_,
    fun p good size u _ g hg κ mem => ?_, fun p good le u _ t ht Y hY => ?_⟩
  · rw [← hf.measureReal_preimage (s := N.cell κ) (N.measurable_round (.singleton κ)).nullMeasurableSet]
    linarith [(abs_le.1 ((cells κ mem).1 (u - log θ))).2, (abs_le.1 ((abs_val_sub_val_le ..).trans (near u κ mem))).2]
  · have := (Overlap.relVal_le ..).trans (sum u subset_rfl)
    rw [relVal_eq_val_sup_sub] at this
    linarith [(span (u - log θ)).trans (val_mono (le_sup_left (b := N.points.sup (M u))))]
  · rw [exp_sub, exp_log hθ, div_div, div_eq_inv_mul]; gcongr
  · have step {u v κ} (le : u ≤ v) (close : v - u ≤ b⁻¹) (mem : κ ∈ N.points) : dist (M u κ) (M v κ) ≤ ε :=
      ((dist_triangle4 ..).trans (add_le_add_three (near u κ mem) ((tame κ mem _).dist_le (v - log θ)
        ⟨by linarith, by linarith [inv_le_of_inv_le₀ hθ b₁]⟩) ((dist_comm ..).trans_le (near v κ mem)))).trans (by linarith)
    exact fun u _ v _ close κ mem => (le_total u v).elim (step · (abs_sub_le_iff.1 close).2 mem)
      fun le => (dist_comm ..).trans_le (step le (abs_sub_le_iff.1 close).1 mem)
  · have key := size.elim (fun le => congr p (inS good le) g hg κ mem (u - log θ))
      fun le => large p (mod_cast b₃.trans le) g hg κ mem (u - log θ)
    rw [scale, sub_add_eq_add_sub] at key
    have hδ := smul_nonneg (exp_pos u).le (V.above_nonneg p (m g))
    rw [above p good]
    refine (lengthMod_le_add hδ ..).trans ((add_le_add key (mul_le_mul_of_nonneg_left (add_le_add
      (relVal_le_of_dist_le (near u κ mem)).1 ((Overlap.relVal_le ..).trans (sum _ (Finset.filter_subset ..)))) (size_nonneg hδ))).trans ?_)
    grw [size_smul, V.size_above_le p (m g), ← small]
    linarith [show 0 ≤ η * (exp u * log p) by positivity]
  · refine (relVal_o_le_overlapMod (depth_nonneg P p ht.le) ⟨_, N.round_mem 1⟩ (fun κ => Z (f ⁻¹' N.cell κ) (u - log θ)) _ hY).trans ?_
    have span : 1 - η ≤ val (N.points.sup fun κ => Z (f ⁻¹' N.cell κ) (u - log θ)) := span _
    grw [size_depth good.1, (fixed p (inS good le)).2 _ t ht, sum u subset_rfl, ← span, ← small]
    linarith [show 0 ≤ η * (t * log p) by positivity]

theorem Frobenius.IsExactCover.exists_isMarks (h : V.IsExactCover G 𝓠) {law : Cover.FrobeniusLaw H} {W : Cover.Places P law}
    (separates : ∀ p, law.Good p → V.Separates G p {1}ᶜ) (continuous : Continuous f) (onto : Function.Surjective f)
    (above : ∀ p, law.Good p → ∀ C, W.above p C = V.above p (f ⁻¹' C)) (N : Cover.Net H r) (pos : 0 < ε) (n : ℕ) (range : Set ℝ) :
    ∃ (h : ℝ) (M : ℝ → H → G.Sub), Cover.IsMarks W range N ε n h M :=
  have ⟨_, moving, moves, exact⟩ := h.marks
  moves.exists_isMarks moving (fun p good => exact p good.1 (separates p good)) continuous onto above N pos n range

theorem Frobenius.IsExactCover.hasMarks (base : G.HasBaseCurve P) (h : V.IsExactCover G 𝓠) {bad : Finset ℕ}
    (separates : ∀ p, p.Prime → p ∉ bad → V.Separates G p {1}ᶜ) {H : Type} [Group H] [SheetGroup H] (f : K →* H)
    (continuous : Continuous f) (onto : Function.Surjective f) :
    ∃ (law : Cover.FrobeniusLaw H) (W : Cover.Places P law), law.bad = bad ∧
      (∀ p ∉ bad, law.measure p = (V.law p).map f ∧ ∀ C, MeasurableSet C → W.above p C = V.above p (f ⁻¹' C)) ∧
      G.HasMarks W (Ici 0) := by
  obtain ⟨law, W, rfl, eq⟩ := h.isCover.exists_places base bad continuous onto
  refine ⟨law, W, rfl, fun p good => ⟨(eq p good).1, fun C _ => (eq p good).2 C⟩, fun r pos => ?_⟩
  obtain ⟨s, hs⟩ := exists_rounding H pos
  exact ⟨⟨s.range, s, s.measurable, s.mem_range_self, hs⟩, fun ε hε n =>
    h.exists_isMarks (fun p good => separates p good.1 good.2) continuous onto (fun p good => (eq p good.2).2) _ hε n _⟩

end FontaineMazurTheory.Monodromy
