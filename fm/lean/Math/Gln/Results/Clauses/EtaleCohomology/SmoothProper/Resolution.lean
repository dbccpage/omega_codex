import Gln.Results.Clauses.EtaleCohomology.SmoothProper.BlowupSequence
import Gln.Results.Clauses.Motives.ChowGeometry.SchemeDimension
import Gln.AlgebraicGeometry.Resolution.MainTheorem

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution MainClauses.ArithmeticGeometry.Chow.Dimension

namespace MainClauses.ArithmeticGeometry.Proper

theorem exists_dimension {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IrreducibleSpace X] [Smooth f] : ∃ d, SmoothOfRelativeDimension d f := by
  obtain ⟨U, -, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f (genericPoint X)
  let := (f.appLE U V e).hom.toAlgebra
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := hs
  refine ⟨_, smoothOfRelativeDimension f P.dimension ?_⟩
  rw [← dense f V V.isOpen (V.isOpen.dense ⟨_, hx⟩), ← ringKrullDim_of_appLE f _ hx e (P.isStandardSmoothOfRelativeDimension rfl), ← topologicalKrullDim_spec]
  exact IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph

theorem resolution : St_Resolution := fun k _ _ X f _ hf => by
  have : IsProper f := by
    obtain ⟨n, e, _, rfl⟩ := hf
    have := Space.isProper k n
    infer_instance
  obtain ⟨R, hR, -⟩ := Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds.{0}
  obtain ⟨_, -, iso, -⟩ := hR k X f
  have hx := f.genericPoint_mem_smoothLocus_of_perfectField
  obtain ⟨hY, hp⟩ := projective_topMap (R k X f) ⟨(inv ((R k X f).topMap ∣_ f.smoothLocus) ⟨_, hx⟩).1⟩ hf
  obtain ⟨d, hd⟩ := exists_dimension ((R k X f).topMap ≫ f)
  exact ⟨d, _, _, _, hY, ⟨hd, hp⟩, ⟨_, hx⟩, iso⟩

end MainClauses.ArithmeticGeometry.Proper
