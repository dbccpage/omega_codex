import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.AllFields.NormalCrossings.Statement
import Gln.Results.Clauses.Schemes.Modifications.OpenInSmoothProjective
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.SchemeModifications

variable {κ : Type} [Field κ] {X Y : Scheme.{0}}

theorem isIso_restrict_pullback {A : Scheme.{0}} (σ : Y ⟶ X) (i : A ⟶ X) (U : X.Opens) [IsIso (σ ∣_ U)] : IsIso (pullback.snd σ i ∣_ i ⁻¹ᵁ U) := by
  have big := (isPullback_morphismRestrict (pullback.snd σ i) (i ⁻¹ᵁ U)).paste_vert (IsPullback.of_hasPullback σ i).flip
  rw [← morphismRestrict_ι i U] at big
  exact (big.of_bot' (isPullback_morphismRestrict σ U)).isIso_fst_of_isIso

theorem IsPrincipalOpen.preimage {U : X.Opens} (h : IsPrincipalOpen U) (π : Y ⟶ X) : IsPrincipalOpen (π ⁻¹ᵁ U) := fun y => by
  obtain ⟨V, s, hV, hs⟩ := h (π y)
  exact ⟨π ⁻¹ᵁ V, π.app V s, hV, by rw [← Scheme.preimage_basicOpen, hs]; rfl⟩

theorem isClosed_interior {Z : Type} [TopologicalSpace Z] (h : ∀ C ∈ irreducibleComponents Z, IsOpen C) {T : Set Z} (hT : IsClosed T) : IsClosed (interior T) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have o := h _ (irreducibleComponent_mem_irreducibleComponents z)
  refine interior_maximal ((subset_closure_inter_of_isPreirreducible_of_isOpen isIrreducible_irreducibleComponent.2 isOpen_interior
    (mem_closure_iff.1 hz _ o mem_irreducibleComponent)).trans ?_) o mem_irreducibleComponent
  exact hT.closure_subset_iff.2 (Set.inter_subset_right.trans interior_subset)

theorem config (nc : St_NormalCrossings) (chart : St_chart) (krull : St_krull) (comp : St_components) (family : St_family) (bc : SchemeBaseChangeLaws) : St_Config := by
  intro κ _ _ A a N t W aff ne
  obtain ⟨hA, sm, X, f, i, _, hX, hf, rfl, prin⟩ := chart κ A a N t aff
  have smU : SmoothOfRelativeDimension N ((i ''ᵁ W).ι ≫ f) := by
    have : SmoothOfRelativeDimension (0 + (0 + N)) ((i.isoImage W).inv ≫ W.ι ≫ i ≫ f) := inferInstance
    simpa using this
  have neU : ((i ''ᵁ W : X.Opens) : Set X).Nonempty := ne.image i
  obtain ⟨Y, σ, n, D, hY, var, iso, snc, eq⟩ := nc κ X f N (i ''ᵁ W) hX hf neU smU
  obtain ⟨Q, q1, q2, q3, q4⟩ := family κ Y _ N n D var snc
  have := var.isProper
  have := var.1
  have : IsProper f := by
    obtain ⟨m, e, _, rfl⟩ := hf
    have := Space.isProper κ m
    infer_instance
  have : IsProper σ := .of_comp σ f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (σ ≫ f)
  have back : i ⁻¹ᵁ i ''ᵁ W = W := i.preimage_image_eq W
  have w : pullback.fst σ i ≫ σ ≫ f = pullback.snd σ i ≫ i ≫ f := pullback.condition_assoc ..
  have iso' : IsIso (pullback.snd σ i ∣_ W) := by
    rw [← back]
    exact isIso_restrict_pullback σ i _
  obtain ⟨y₀, hy₀⟩ := nonempty_preimage σ _ neU
  have ne' := nonempty_preimage (pullback.snd σ i) W ne
  have : Nonempty (pullback σ i : Scheme.{0}) := ⟨ne'.choose⟩
  have : IsIntegral (pullback σ i) := isIntegral_of_isOpenImmersion (pullback.fst σ i)
  have range (a) (V : (D a).subscheme.Opens) : Set.range (V.ι ≫ (D a).subschemeι) = (D a).subschemeι '' V := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
  refine ⟨Y, pullback σ i, σ ≫ f, Q, pullback.fst σ i, inferInstance, σ ⁻¹ᵁ (i ''ᵁ W), pullback.snd σ i, ⟨⟨fun Z c h => (q1 Z c h).1, q2, q3⟩, fun Z c h => (q1 Z c h).2⟩,
    ?_, ⟨n, _, _, fun a => q4 a ⊤ isClosed_univ, ?_⟩, w, ?_, isRelProj var _ _ w, iso', bc.small _ N W hA sm ne, bc.small _ N _ ‹_› ?_ ne'⟩
  · rw [Scheme.Hom.opensRange_pullbackFst]
    have op (a) : ∀ C ∈ irreducibleComponents (D a).subscheme, IsOpen C := by
      have := (snc {a}).1
      rw [Finset.sup_singleton] at this
      have := this.smooth
      exact comp κ _ ((D a).subschemeι ≫ σ ≫ f)
    refine ⟨n, _, _, fun a => q4 a ⟨_, isOpen_interior⟩ (isClosed_interior (op a) ((σ ⁻¹ᵁ i.opensRange).isOpen.isClosed_compl.preimage (D a).subschemeι.continuous)), ?_⟩
    simp only [range]
    refine subset_antisymm (fun y hy => ?_) (Set.iUnion_subset fun a => Set.image_subset_iff.2 interior_subset)
    obtain ⟨a, C, hC, mem, sub⟩ := krull Y _ n D (prin.preimage σ) (fun a e => eq.ge (Set.mem_iUnion.2 ⟨a, e.ge trivial⟩) hy₀)
      (fun y hy => eq.le fun h => hy (i.image_le_opensRange W h)) y hy
    exact Set.mem_iUnion.2 ⟨a, Set.image_mono (interior_maximal (Set.image_subset_iff.1 sub) (op a C hC)) mem⟩
  · simp only [range, eq, ← Scheme.IdealSheafData.range_subschemeι, TopologicalSpace.Opens.coe_top, Set.image_univ]
  · rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage, back]
  · rw [← w]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + N) (pullback.fst σ i ≫ σ ≫ f))

end MainClauses.ArithmeticGeometry.SchemeModifications
