import Gln.Reciprocity.FontaineMazur.Extension.Metric.FramePairs

open MeasureTheory Set MetricLattice Topology

namespace FontaineMazurTheory.Naming

variable {Λ : DepthSpace} {G : Ground Λ} {μ : Measure ℝ} {D : Grading G.Sub μ} {ι X : Type}

theorem exists_metric [t : TopologicalSpace X] {F : X → ι → ℝ} (emb : IsEmbedding F)
    (le : ∀ x y k l, F y k ≤ F x k + F x l + F y l) (dense : ∀ x, ∀ ε > 0, ∃ k, F x k ≤ ε) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧ ∀ k x y, |F y k - dist x y| ≤ F x k := by
  let d (x y) := ⨆ k, |F x k - F y k|
  have bound (x y l k) : |F x k - F y k| ≤ F x l + F y l := abs_le.2 ⟨by linarith [le x y k l], by linarith [le y x k l]⟩
  have lower (x y k) : |F x k - F y k| ≤ d x y :=
    le_ciSup (f := fun k => |F x k - F y k|) ⟨_, forall_mem_range.2 (bound x y k)⟩ k
  have upper {x y c} (h : ∀ k, |F x k - F y k| ≤ c) : d x y ≤ c :=
    have := (dense x 1 one_pos).nonempty
    ciSup_le h
  have opens (s : Set X) : IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
    refine ⟨fun o x m => ?_, fun h => isOpen_iff_mem_nhds.2 fun x m => ?_⟩
    · by_contra! h
      choose y near out using fun n : ℕ => h _ (Nat.one_div_pos_of_nat (n := n))
      have : Filter.Tendsto y .atTop (𝓝 x) := emb.tendsto_nhds_iff.2 <| tendsto_pi_nhds.2 fun k =>
        tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
          (fun n => (abs_sub_comm (F (y n) k) (F x k)).trans_le ((lower x (y n) k).trans (near n).le))
          tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n, hn⟩ := (this.eventually_mem (o.mem_nhds m)).exists
      exact out n hn
    · obtain ⟨ε, pos, h⟩ := h x m
      obtain ⟨k, hk⟩ := dense x (ε / 3) (by positivity)
      have cont : Continuous (F · k) := (continuous_apply k).comp emb.continuous
      filter_upwards [(cont.tendsto x).eventually_lt_const (show F x k < ε / 2 by linarith)] with y hy
      exact h y (by linarith [upper (bound x y k)])
  refine ⟨.ofDistTopology d (by simp [d]) (fun x y => iSup_congr fun _ => abs_sub_comm _ _)
    (fun x y z => upper fun k => (abs_sub_le _ _ _).trans (add_le_add (lower x y k) (lower y z k))) opens
    (fun x y h => emb.injective (funext fun k => sub_eq_zero.1 (abs_nonpos_iff.1 ((lower x y k).trans h.le)))), rfl, fun k x y => ?_⟩
  change |F y k - d x y| ≤ F x k
  exact abs_le.2 ⟨by linarith [upper (bound x y k)], by linarith [(abs_le.1 (lower x y k)).1]⟩

variable [Countable ι]

theorem DenseFamilyDistances.position_of_coordinates (R : DenseFamilyDistances D ι) [t : TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] {ν : Measure X} [ν.IsOpenPosMeasure] (ξ : Grading G.Sub ν)
    (deg : ∀ {A}, MeasurableSet A → (ξ A).DegGE 0) {F : X → ι → ℝ} (emb : IsEmbedding F)
    (le : ∀ x y k l, F y k ≤ F x k + F x l + F y l) (dense : ∀ x, ∀ ε > 0, ∃ k, F x k ≤ ε)
    (eq : ∀ k {A}, MeasurableSet A → ξ ((F · k) ⁻¹' A) = R.r k A) : Nonempty (G.Position D) := by
  have meas (k) : Measurable (F · k) := ((continuous_apply k).comp emb.continuous).measurable
  obtain ⟨m, rfl, near⟩ := exists_metric emb le dense
  have : IsProbabilityMeasure ν := ⟨by rw [ξ.measure_eq .univ]; simp⟩
  obtain ⟨Γ, -, -, hΓ⟩ := Grading.exists_tensor G.tensor ξ ξ
  have md : Measurable fun x : X × X => dist x.1 x.2 := measurable_dist
  have key {δ : ℝ} (pos : 0 < δ) {B C : Set ℝ} (hB : MeasurableSet B) (hC : MeasurableSet C) {Y : G.Sub}
      (h : ∀ k, G.tensor.left (R.r k (Iic δ)) ⊓ G.tensor.right (R.r k B) ≤ Y) (mem : ∀ b, ∀ c ∈ C, |b - c| ≤ δ → b ∈ B) :
      Γ ((fun x => dist x.1 x.2) ⁻¹' C) ≤ Y := by
    have ms (k) := (meas k (measurableSet_Iic (a := δ))).prod (meas k hB)
    refine (Γ.mono (md hC) (.iUnion ms) fun x hx => mem_iUnion.2 ((dense x.1 δ pos).imp fun k hk =>
      ⟨hk, mem _ _ hx ((near k x.1 x.2).trans hk)⟩)).trans ?_
    rw [Γ.map_iUnion ms]
    exact iSup_le fun k => by rw [hΓ (meas k measurableSet_Iic) (meas k hB), eq k measurableSet_Iic, eq k hB]; exact h k
  have same := eq_of_near (Γ.push (md.measurePreserving _)) D fun a b lt => by
    obtain ⟨δ, pos, rfl⟩ : ∃ δ > 0, δ + (δ + a) = b := ⟨(b - a) / 2, by linarith, by ring⟩
    exact ⟨key pos measurableSet_Iic measurableSet_Iic (fun k => R.upper k δ (δ + a))
        fun b c hc h => mem_Iic.2 (by linarith [mem_Iic.1 hc, (abs_le.1 h).2]),
      key pos measurableSet_Ioi measurableSet_Ioi (fun k => R.lower k δ a)
        fun b c hc h => mem_Ioi.2 (by linarith [mem_Ioi.1 hc, (abs_le.1 h).1])⟩
  exact ⟨{ X, law := ν, ξ, degGE := deg, pair := Γ, pair_prod := fun hA hB => hΓ hA hB, pair_dist := fun hC => same hC }⟩

theorem DenseFamilyDistances.nonempty_position (R : DenseFamilyDistances D ι) : Nonempty (G.Position D) := by
  obtain ⟨ν, Γ, hΓ, -⟩ := Grading.exists_joint (X := fun _ => ℝ) (μ := fun _ => μ) R.r R.commute
  have meas (k : ι) : Measurable fun x : ι → ℝ => x k := measurable_pi_apply k
  have cont (k : ι) : Continuous fun x : ι → ℝ => x k := continuous_apply k
  have : IsProbabilityMeasure ν := ⟨by rw [Γ.measure_eq .univ]; simp⟩
  have pos {x} (hx : x ∈ ν.support) (k l) {A B} (hA : MeasurableSet A) (hB : MeasurableSet B) (a : A ∈ 𝓝 (x k))
      (b : B ∈ 𝓝 (x l)) : 0 < val (R.r k A ⊓ R.r l B) := by
    rw [← hΓ k hA, ← hΓ l hB, ← Γ.map_inter (meas k hA) (meas l hB), ← ENNReal.ofReal_pos,
      ← Γ.measure_eq ((meas k hA).inter (meas l hB))]
    exact (Measure.mem_support_iff_forall x).1 hx _ (Filter.inter_mem ((cont k).tendsto x a) ((cont l).tendsto x b))
  have le {x y} (hx : x ∈ ν.support) (hy : y ∈ ν.support) (k l) : y k ≤ x k + x l + y l := by
    by_contra! lt
    obtain ⟨δ, hδ, lt⟩ : ∃ δ > 0, x k + δ + (x l + δ + (y l + δ)) < y k :=
      ⟨(y k - x k - x l - y l) / 4, by linarith, by linarith⟩
    have n (a : ℝ) : Iic (a + δ) ∈ 𝓝 a := Iic_mem_nhds (by linarith)
    have := val_mono (inf_le_inf (R.lower k (x k + δ) (x l + δ + (y l + δ))) (R.upper l (x l + δ) (y l + δ)))
    rw [G.tensor.inf_inf_inf, G.tensor.val_inf, ← D.map_inter measurableSet_Ioi measurableSet_Iic, Ioi_inter_Iic, Ioc_self,
      D.map_empty, G.val_bot] at this
    exact this.not_gt (mul_pos (pos hx k l measurableSet_Iic measurableSet_Iic (n _) (n _))
      (pos hy k l measurableSet_Ioi measurableSet_Iic (Ioi_mem_nhds lt) (n _)))
  have net (ε : ℝ) (h : 0 < ε) : ∃ N : Finset ι, ν.support ⊆ ⋃ k ∈ N, (fun x : ι → ℝ => x k) ⁻¹' Iic ε :=
    (R.net ε h).imp fun N top => by
      have ms (k) (_ : k ∈ N) := meas k (measurableSet_Iic (a := ε))
      refine Measure.support_subset_of_isClosed (isClosed_biUnion_finset fun k _ => isClosed_Iic.preimage (cont k)) ?_
      refine Filter.Eventually.mono ((Γ.le_iff .univ (N.measurableSet_biUnion ms)).1 ?_) fun _ h => h trivial
      rw [Γ.map_biUnion ms, Γ.map_univ, ← top]
      exact Finset.sup_mono_fun fun k _ => (hΓ k measurableSet_Iic).ge
  have : CompactSpace ν.support := isCompact_iff_compactSpace.1 <| by
    obtain ⟨N, h⟩ := net 1 one_pos
    rw [← inter_eq_left.2 h, inter_iUnion₂]
    refine N.isCompact_biUnion fun l _ => ?_
    obtain e | ⟨x, hx, hl : x l ≤ 1⟩ := (ν.support ∩ (fun x : ι → ℝ => x l) ⁻¹' Iic 1).eq_empty_or_nonempty
    · rw [e]; exact isCompact_empty
    refine (isCompact_univ_pi fun k => isCompact_Icc (a := x k - 2) (b := x k + 2)).of_isClosed_subset
      (Measure.isClosed_support.inter (isClosed_Iic.preimage (cont l))) ?_
    rintro y ⟨hy, hl' : y l ≤ 1⟩ k -
    exact ⟨by linarith [le hy hx k l], by linarith [le hx hy k l]⟩
  have ne : Nonempty ν.support := (Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)).to_subtype
  obtain ⟨ρ, hρ, inv⟩ := (MeasurableEmbedding.subtype_coe (Measure.isClosed_support (μ := ν)).measurableSet).exists_measurable_extend
    measurable_id fun _ => ne
  have ae (A : Set (ι → ℝ)) : ρ ⁻¹' (Subtype.val ⁻¹' A) =ᵐ[ν] A := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    exact congrArg (fun y : ν.support => y.1 ∈ A) (congrFun inv ⟨x, hx⟩)
  have : (ν.map ρ).IsOpenPosMeasure := ⟨fun U o ⟨x, m⟩ => by
    rw [Measure.map_apply hρ o.measurableSet]
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 o
    rw [measure_congr (ae O)]
    exact ((Measure.mem_support_iff_forall x.1).1 x.2 O (hO.mem_nhds m)).ne'⟩
  have deg := Γ.degGE_of_generateFrom (pi_eq_generateFrom_coordinateSets _) (by
    rintro _ ⟨k, A, hA, rfl⟩
    rw [← preimage_compl, hΓ k hA, hΓ k hA.compl]
    exact ⟨R.degGE k hA, R.degGE k hA.compl⟩)
  refine R.position_of_coordinates (Γ.push (hρ.measurePreserving ν)) (fun hA => deg (hρ hA)) IsEmbedding.subtypeVal
    (fun x y => le x.2 y.2) (fun x ε h => ?_)
    fun k A hA => (Γ.congr_ae (hρ (measurable_subtype_coe (meas k hA))) (meas k hA) (ae _)).trans (hΓ k hA)
  obtain ⟨N, h⟩ := net ε h
  obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 (h x.2)
  exact ⟨k, hk⟩

end FontaineMazurTheory.Naming
