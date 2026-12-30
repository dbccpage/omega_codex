import Gln.Results.AllFields.NormalCrossings.Statement
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Resolution
import Gln.Results.Clauses.Schemes.Modifications.OpenInSmoothProjective
import Gln.AlgebraicGeometry.Resolution.Resolution.KollarPrincipalization
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeqLevels
import Gln.AlgebraicGeometry.Resolution.Blowup.NoSuperfluous
import Gln.AlgebraicGeometry.Resolution.Coordinates.CoordSubscheme
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties Hironaka MainClauses.ArithmeticGeometry.Proper Scheme.IdealSheafData

namespace MainClauses.ArithmeticGeometry.Resolution

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : Y ⟶ Spec (.of k)} {n m d : ℕ}

theorem supports {I : Y.IdealSheafData} (s : MarkedSeq p I []) (i : ℕ) : i ≤ s.length → ∀ x : s.toBlowupSeq.obj i,
    s.structMap i x ∈ I.support ↔ x ∈ (s.ideal i).support ∨ ∃ D ∈ s.boundary i, x ∈ D.support := by
  induction i with
  | zero =>
    intro _ x
    rw [s.ideal_zero, s.boundary_zero, mem_support_comap]
    simp
  | succ i ih =>
    intro hi x
    have key : s.blowupMap i x ∈ (s.ideal i).support ↔ x ∈ (s.exceptional i).support ∨ x ∈ (s.ideal (i + 1)).support := by
      rw [← mem_support_comap, ← s.ideal_succ i hi]
      rfl
    rw [s.structMap_succ, Scheme.Hom.comp_apply, ih (Nat.le_of_succ_le hi), key, s.boundary_succ_eq i hi]
    constructor
    · rintro ((h | h) | ⟨D, hD, h⟩)
      · exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩
      · exact .inl h
      · by_cases e : x ∈ (s.exceptional i).support
        · exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), e⟩
        · obtain ⟨y, rfl⟩ := (D.comap (s.blowupMap i)).range_subschemeι.ge (mem_support_comap.2 h)
          exact .inr ⟨_, List.mem_append_left _ (List.mem_map_of_mem hD),
            (strictTransformImmersion (s.blowupMap i) (s.center i) D).range_subset_ker_support ⟨⟨y, e⟩, rfl⟩⟩
    · rintro (h | ⟨D, hD, h⟩)
      · exact .inl (.inr h)
      · obtain hD | hD := List.mem_append.1 hD
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hD
          exact .inr ⟨B, hB, mem_support_comap.1 (support_antitone (comap_le_strictTransform _ _ B) h)⟩
        · exact .inl (.inl (List.mem_singleton.1 hD ▸ h))

theorem position [CharZero k] [IsIntegral X] {f : X ⟶ Spec (.of k)} (hf : IsProjective f) (U : X.Opens) (ne : (U : Set X).Nonempty)
    [SmoothOfRelativeDimension d (U.ι ≫ f)] : ∃ (Y : Scheme.{0}) (π : Y ⟶ X) (E : List Y.IdealSheafData), IsIntegral Y ∧ IsVariety d (π ≫ f) ∧ IsIso (π ∣_ U) ∧
      CoordinatesDef2 (π ≫ f) E ∧ ∀ y, π y ∉ U ↔ ∃ D ∈ E, y ∈ D.support := by
  have proper {Z : Scheme.{0}} {z : Z ⟶ Spec (.of k)} (h : IsProjective z) : IsProper z := by
    obtain ⟨n, e, _, rfl⟩ := h
    have := Space.isProper k n
    infer_instance
  have := proper hf
  obtain ⟨Z, ρ, _, hp, _, _⟩ : ∃ (Z : Scheme.{0}) (ρ : Z ⟶ X), IsIntegral Z ∧ IsProjective (ρ ≫ f) ∧ Smooth (ρ ≫ f) ∧ IsIso (ρ ∣_ U) := by
    obtain ⟨R, hR, -⟩ := strongResolutionOfSingularitiesCharZeroRelDim_holds.{0}
    obtain ⟨sm, -, iso, -⟩ := hR k X f
    have := SmoothOfRelativeDimension.smooth d (U.ι ≫ f)
    have le : U ≤ f.smoothLocus := fun x hx =>
      ((U.ι.preimage_smoothLocus_eq f).trans (U.ι ≫ f).smoothLocus_eq_top).ge (show (⟨x, hx⟩ : U.toScheme) ∈ (⊤ : U.toScheme.Opens) from trivial)
    have := SchemeModifications.Cover.isIso_of_le (R k X f).topMap le
    obtain ⟨hZ, hp⟩ := projective_topMap (R k X f) ⟨(SchemeModifications.nonempty_preimage (R k X f).topMap U ne).choose⟩ hf
    exact ⟨_, _, hZ, hp, sm, this⟩
  have := proper hp
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (ρ ≫ f)
  have : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian (ρ ≫ f) }
  have ne' := SchemeModifications.nonempty_preimage ρ U ne
  let I : Z.IdealSheafData := vanishingIdeal (ρ ⁻¹ᵁ U).compl
  have nz : NonzeroOnComponents I := fun T hT sub =>
    sub (hT.2 (IrreducibleSpace.isIrreducible_univ Z) (Set.subset_univ T) trivial) ne'.choose_spec
  obtain ⟨s, hs⟩ : ∃ s : MarkedSeq (ρ ≫ f) I [], s.ideal s.length = ⊤ :=
    ⟨_, isPrincAlg_kollarPrincipalization.final_eq_top k Z _ I nz [] (coordinates_lemma29 _)⟩
  have iso : IsIso (s.structMap s.length ∣_ ρ ⁻¹ᵁ U) := isIso_restrict_topMap_of_centersOver s.toBlowupSeq I.support _ disjoint_compl_right
    fun i hi x hx => (supports s i hi.le x).2 (.inl (support_antitone (s.ideal_vanishes i hi) hx))
  have iso' : IsIso ((s.structMap s.length ≫ ρ) ∣_ U) := by
    rw [morphismRestrict_comp]
    exact inferInstanceAs (IsIso (s.structMap s.length ∣_ ρ ⁻¹ᵁ U ≫ ρ ∣_ U))
  have ne'' := SchemeModifications.nonempty_preimage (s.structMap s.length ≫ ρ) U ne
  obtain ⟨hY, hq⟩ := projective_structMap s.toBlowupSeq hp _ le_rfl ⟨ne''.choose⟩
  have : Smooth (s.structMap s.length ≫ ρ ≫ f) := s.smooth_structMapOver _ le_rfl
  refine ⟨_, s.structMap s.length ≫ ρ, s.boundary s.length, hY, ?_, iso', ?_, fun y => ?_⟩
  · rw [Category.assoc]
    refine ⟨Chow.Dimension.smoothOfRelativeDimension _ d ?_, hq⟩
    rw [← Dimension.opens (s.structMap s.length ≫ ρ ≫ f) _ ((s.structMap s.length ≫ ρ) ⁻¹ᵁ U).2 ne'', ← zero_add d]
    exact Dimension.smooth ((s.structMap s.length ≫ ρ) ∣_ U ≫ U.ι ≫ f) (0 + d) inferInstance ne''.to_subtype
  · rw [Category.assoc]
    exact s.seq_lemma9 (coordinates_lemma29 _) _ le_rfl
  · have h := supports s _ le_rfl y
    rw [hs] at h
    exact h.trans (or_iff_right id)

def HasCharts (p : Y ⟶ Spec (.of k)) (D : Fin n → Y.IdealSheafData) : Prop :=
  ∀ x : Y, ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ (m : ℕ) (c : EtaleChart p U m) (I : Finset (Fin n)) (τ : I → Fin m), Function.Injective τ ∧
    (∀ a ∉ I, (D a).comap U.ι = ⊤) ∧ ∀ a : I, (D a).comap U.ι = c.coordIdeal {τ a}

theorem hasCharts {E : List Y.IdealSheafData} (h : CoordinatesDef2 p E) : HasCharts p E.get := by
  intro x
  obtain ⟨U, hx, m, c, a, inj, no, so⟩ := h.2 x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, le⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact ⟨V, hV, hxV, m, c.restrict le, Finset.univ.filter fun i => (a i).isSome, fun i => (a i.1).get (Finset.mem_filter.1 i.2).2,
    fun i j e => Subtype.ext (Fin.ext (inj _ i.1.2 _ j.1.2 _ (Option.some_get _).symm ((Option.some_get _).symm.trans (congrArg some e.symm)))),
    fun i hi => restrictIdeal_eq_top_of_le _ le (no i i.2 (by simpa using hi)),
    fun i => restrictIdeal_coordIdeal_of_le le c _ _ (so _ i.1.2 _ (Option.some_get _).symm)⟩

theorem chart_dimension {U : Y.Opens} (c : EtaleChart p U m) : SmoothOfRelativeDimension m (U.ι ≫ p) := by
  have := c.isEtale
  rw [← c.comp_struct]
  simpa only [zero_add] using smoothOfRelativeDimension_comp 0 m c.map (affineSpaceStruct k m)

theorem coordIdeal_top {U : Y.Opens} [IsAffine U] (c : EtaleChart p U m) (S : Finset (Fin m)) :
    (c.coordIdeal S).ideal ⟨⊤, isAffineOpen_top U⟩ = Ideal.span ((fun t => c.map.appTop (AffineSpace.coord _ (ULift.up t))) '' S) := by
  rw [c.coordIdeal_eq, comap_ideal_top_eq_map_appTop, coordSubspaceIdeal_eq, ofIdealTop_ideal_top, Ideal.map_span, Set.image_image]

theorem HasCharts.stratum [SmoothOfRelativeDimension d p] {D : Fin n → Y.IdealSheafData} (h : HasCharts p D) (J : Finset (Fin n)) {x : Y} (hx : x ∈ (J.sup D).support) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ (c : EtaleChart p U d) (S : Finset (Fin d)), S.card = J.card ∧ (J.sup D).comap U.ι = c.coordIdeal S := by
  obtain ⟨U, hU, mem, m, c, I, τ, inj, no, so⟩ := h x
  have : IsAffine U := hU
  obtain rfl : m = d := by
    have e := (Dimension.smooth _ m (chart_dimension c) ⟨⟨x, mem⟩⟩).symm.trans (Dimension.smooth (U.ι ≫ p) (0 + d) inferInstance ⟨⟨x, mem⟩⟩)
    rw [zero_add] at e
    exact_mod_cast e
  have sub : J ⊆ I := fun a ha => by_contra fun q => notMem_support_of_comap_ι_eq_top _ (no a q) mem (support_antitone (Finset.le_sup ha) hx)
  suffices ∃ S : Finset (Fin m), S.card = J.card ∧ (J.sup D).comap U.ι = c.coordIdeal S ∧ ∀ a : I, τ a ∈ S → a.1 ∈ J from
    have ⟨S, h₁, h₂, _⟩ := this
    ⟨U, hU, mem, c, S, h₁, h₂⟩
  clear hx
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨∅, rfl, ext_of_isAffine ?_, by simp⟩
    rw [coordIdeal_top]
    simp
  | insert a J ha ih =>
    obtain ⟨S, h₁, h₂, h₃⟩ := ih ((Finset.subset_insert a J).trans sub)
    have hI := sub (Finset.mem_insert_self a J)
    refine ⟨insert (τ ⟨a, hI⟩) S, ?_, ext_of_isAffine ?_, fun b hb => ?_⟩
    · rw [Finset.card_insert_of_notMem fun q => ha (h₃ _ q), Finset.card_insert_of_notMem ha, h₁]
    · rw [Finset.sup_insert, comap_sup, so ⟨a, hI⟩, h₂, ideal_sup, Pi.sup_apply, coordIdeal_top, coordIdeal_top, coordIdeal_top, ← Ideal.span_union, ← Set.image_union,
        Finset.coe_insert, Finset.coe_singleton, Set.singleton_union]
    · obtain e | e := Finset.mem_insert.1 hb
      · exact Finset.mem_insert.2 (.inl (congrArg Subtype.val (inj e)))
      · exact Finset.mem_insert_of_mem (h₃ b e)

theorem HasCharts.isSimpleNormalCrossings [SmoothOfRelativeDimension d p] {D : Fin n → Y.IdealSheafData} (h : HasCharts p D) : IsSimpleNormalCrossings d p D := by
  refine fun J => ⟨?_, fun lt => eq_top_of_forall_notMem_support _ fun x hx => ?_⟩
  · choose U hU mem c S card e using fun z : (J.sup D).subscheme => h.stratum (d := d) J ((J.sup D).range_subschemeι.le ⟨z, rfl⟩)
    have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d - J.card)) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (d - J.card)))
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension (d - J.card)) (fun z => (J.sup D).subschemeι ⁻¹ᵁ U z)
      (top_le_iff.1 fun z _ => Opens.mem_iSup.2 ⟨z, mem z⟩) fun z => ?_
    rw [← card z]
    exact chart_dimension ((c z).restrictToSubscheme (hU z) _ _ (e z))
  · obtain ⟨_, -, -, _, S, card, -⟩ := h.stratum (d := d) J hx
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    omega

theorem mem_iUnion_get {E : List Y.IdealSheafData} {y : Y} : y ∈ ⋃ i, ((E.get i).support : Set Y) ↔ ∃ D ∈ E, y ∈ D.support :=
  Set.mem_iUnion.trans ⟨fun ⟨i, h⟩ => ⟨_, List.get_mem E i, h⟩, fun ⟨_, hD, h⟩ => have ⟨i, e⟩ := List.get_of_mem hD; ⟨i, e ▸ h⟩⟩

theorem normalCrossings : St_NormalCrossings := by
  intro k _ _ X f d U _ hf ne _
  obtain ⟨Y, π, E, hY, var, iso, snc, eq⟩ := position (d := d) hf U ne
  have := var.1
  exact ⟨Y, π, _, E.get, hY, var, iso, (hasCharts snc).isSimpleNormalCrossings, Set.ext fun y => (eq y).trans mem_iUnion_get.symm⟩

end MainClauses.ArithmeticGeometry.Resolution
