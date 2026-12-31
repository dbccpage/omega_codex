import Gln.Results.AllFields.NormalCrossings.Krull
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace MainClauses.ArithmeticGeometry.SchemeModifications

theorem components : St_components := by
  intro κ _ Z z _ _ C hC
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian z }
  have : Finite (irreducibleComponents Z) := NoetherianSpace.finite_irreducibleComponents
  exact PerfectRingCohomology.T.comp_open (PerfectRingCohomology.T.stalk_dom z) (fun C : irreducibleComponents Z => C.1) (fun C => C.2)
    (fun x => ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩) ⟨C, hC⟩

theorem isIntegral_of_smooth {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace X] : IsIntegral X := by
  have hd := PerfectRingCohomology.T.stalk_dom f
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have ho : IsOpen (irreducibleComponent x₀) := isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have : IsAffine V.toScheme := hV
    obtain ⟨y, rfl⟩ : ∃ y : V.toScheme, V.ι y = x := ⟨⟨x, hxV⟩, rfl⟩
    have hW := components k V (V.ι ≫ f) _ (irreducibleComponent_mem_irreducibleComponents y)
    have hy : V.ι y ∈ V.ι '' irreducibleComponent y := ⟨y, mem_irreducibleComponent, rfl⟩
    obtain ⟨C, hC, hWC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      ((isIrreducible_irreducibleComponent (x := y)).image _ V.ι.continuous.continuousOn)
    refine ⟨_, ?_, V.ι.isOpenEmbedding.isOpenMap _ hW, hy⟩
    rw [← PerfectRingCohomology.T.comp_eq hd hC (irreducibleComponent_mem_irreducibleComponents x₀) (hWC hy) hx]
    exact hWC
  have hu : irreducibleComponent x₀ = Set.univ := IsClopen.eq_univ ⟨isClosed_irreducibleComponent, ho⟩ ⟨x₀, mem_irreducibleComponent⟩
  have : IrreducibleSpace X := (irreducibleSpace_def X).2 (by rw [Set.top_eq_univ, ← hu]; exact isIrreducible_irreducibleComponent)
  have := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end MainClauses.ArithmeticGeometry.SchemeModifications
