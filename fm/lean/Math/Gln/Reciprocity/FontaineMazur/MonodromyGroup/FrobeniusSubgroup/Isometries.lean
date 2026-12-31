import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

section OfMetric

variable (K : Type) [Group K] [MetricSpace K] [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]

theorem isTopologicalGroup_of_isometric : IsTopologicalGroup K where
  continuous_mul := (uniformContinuous_uncurry_of_dist_le (f := fun a b : K => a * b) fun a a' b b' => by
    simpa using dist_triangle (a * b) (a' * b) (a' * b')).continuous
  continuous_inv := isometry_inv.continuous

@[reducible] def CompactGroup.ofMetric [CompactSpace K] [MeasurableSpace K] [BorelSpace K] : CompactGroup K :=
  haveI := isTopologicalGroup_of_isometric K
  haveI prob : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) :=
    ⟨Measure.haarMeasure_self⟩
  { volume := Measure.haarMeasure ⊤
    isProbabilityMeasure := prob
    isHaarMeasure := Measure.isHaarMeasure_haarMeasure ⊤
    isInvInvariant := by
      change (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)).IsInvInvariant
      set μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
      have : μ.IsMulRightInvariant := ⟨fun g =>
        have := Measure.isProbabilityMeasure_map (μ := μ) (measurable_mul_const g).aemeasurable
        Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
      have : IsProbabilityMeasure μ.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
      have : μ.inv.IsHaarMeasure := {}
      exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩ }

end OfMetric

theorem exists_compactGroup_of_isClosed {K : Type} [Group K] [CompactGroup K] (S : Subgroup K) (closed : IsClosed (S : Set K)) :
    ∃ (H : Type) (_ : Group H) (_ : CompactGroup H) (j : H →* K), Isometry j ∧ range j = S := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 closed.isCompact
  have : IsIsometricSMul S S := ⟨fun g => .of_dist_eq fun a b => dist_mul_left g.1 a.1 b.1⟩
  have : IsIsometricSMul Sᵐᵒᵖ S := ⟨fun g => .of_dist_eq fun a b => dist_mul_right a.1 b.1 g.unop.1⟩
  exact ⟨S, inferInstance, .ofMetric S, S.subtype, fun _ _ => rfl, Subtype.range_coe⟩

variable {X : Type} [MetricSpace X] [CompactSpace X]

theorem surjective_of_isometry {f : X → X} (h : Isometry f) : Function.Surjective f := fun x => by
  refine (isCompact_range h.continuous).isClosed.closure_subset (Metric.mem_closure_range_iff.2 fun ε pos => ?_)
  obtain ⟨a, φ, mono, lim⟩ := CompactSpace.tendsto_subseq fun n => f^[n] x
  obtain ⟨n, near⟩ := Metric.cauchySeq_iff.1 lim.cauchySeq ε pos
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_lt (mono n.lt_add_one)
  have iterate (n : ℕ) : Isometry f^[n] := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp h
  have : dist (f^[φ n] x) (f^[φ (n + 1)] x) < ε := near n le_rfl (n + 1) n.le_succ
  rw [eq, add_assoc, Function.iterate_add_apply, (iterate _).dist_eq, Function.iterate_succ_apply'] at this
  exact ⟨_, this⟩

variable (X)

theorem isCompact_isometries : IsCompact {f : C(X, X) | Isometry f} := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ (IsClosed.isCompact ?_)
    (LipschitzWith.uniformEquicontinuous _ 1 fun f => Isometry.lipschitz f.2).equicontinuous
  have : ContinuousMap.toFun '' {f : C(X, X) | Isometry f} = ⋂ (x) (y), {f : X → X | edist (f x) (f y) = edist x y} := by
    ext f
    simp only [mem_iInter]
    exact ⟨fun ⟨_, h, eq⟩ => eq ▸ h, fun h => ⟨⟨f, Isometry.continuous h⟩, h, rfl⟩⟩
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const

theorem exists_isometryGroup : ∃ (K : Type) (_ : Group K) (_ : CompactGroup K) (_ : MulAction K X), ContinuousSMul K X ∧
    IsIsometricSMul K X ∧ FaithfulSMul K X ∧ ∀ f : X → X, Isometry f → ∃ g : K, ∀ x, f x = g • x := by
  let c (g : X ≃ᵢ X) : C(X, X) := ⟨g, g.continuous⟩
  let _ : MetricSpace (X ≃ᵢ X) := .induced c (fun _ _ h => IsometryEquiv.ext (ContinuousMap.congr_fun h)) inferInstance
  let action : MulAction (X ≃ᵢ X) X := { smul g x := g x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have isometry : Isometry c := fun _ _ => rfl
  have full (f : X → X) (h : Isometry f) : ∃ g : X ≃ᵢ X, ∀ x, f x = g x :=
    ⟨⟨.ofBijective f ⟨h.injective, surjective_of_isometry h⟩, h⟩, fun _ => rfl⟩
  have image : c '' univ = {f : C(X, X) | Isometry f} :=
    Set.ext fun f => ⟨fun ⟨g, _, eq⟩ => eq ▸ g.isometry, fun h => (full f h).imp fun _ h => ⟨trivial, (ContinuousMap.ext h).symm⟩⟩
  have : CompactSpace (X ≃ᵢ X) := ⟨isometry.isEmbedding.isCompact_iff.2 (image ▸ isCompact_isometries X)⟩
  have eq (a b : X ≃ᵢ X) : dist a b = ⨆ x, dist (a x) (b x) := ContinuousMap.dist_eq_iSup (f := c a) (g := c b)
  have : IsIsometricSMul (X ≃ᵢ X) (X ≃ᵢ X) := ⟨fun g => .of_dist_eq fun a b => by
    rw [eq, eq]; exact iSup_congr fun _ => g.dist_eq ..⟩
  have : IsIsometricSMul (X ≃ᵢ X)ᵐᵒᵖ (X ≃ᵢ X) := ⟨fun g => .of_dist_eq fun a b => by
    rw [eq, eq]; exact g.unop.surjective.iSup_comp fun x => dist (a x) (b x)⟩
  borelize (X ≃ᵢ X)
  exact ⟨X ≃ᵢ X, inferInstance, .ofMetric _, action, ⟨(isometry.continuous.comp continuous_fst).eval continuous_snd⟩,
    ⟨fun g => g.isometry⟩, ⟨fun h => IsometryEquiv.ext h⟩, full⟩

end FontaineMazurTheory.Monodromy
