import Gln.Results.Clauses.AutomorphicForms.MaassForms.Inflation
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂

namespace Finite

variable {K : Type} [Field K] [CharZero K] {d : ℕ} (r : GaloisRep K ℂ d)

theorem exists_field : ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E) (_ : IsGalois K E) (ι : E →+* AlgebraicClosure K),
    ∀ g : GaloisGroup K, (∀ x, g (ι x) = ι x) → r g = 1 := by
  obtain ⟨U, hU, small⟩ := LocalLanglandsTheory.WeilAux.no_small d
  have c : Continuous fun g => (r g).val := Units.continuous_val.comp (map_continuous r)
  obtain ⟨N, fd, nor, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K) _).1
    (c.continuousAt.preimage_mem_nhds (t := U) (by rwa [map_one]))
  refine ⟨N, inferInstance, inferInstance, fd, {}, algebraMap N _, fun g e => Units.ext (small _ fun k => ?_)⟩
  have m : g ∈ N.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => e ⟨x, hx⟩
  rw [← Units.val_pow_eq_pow_val, ← map_pow]
  exact sub (pow_mem m _)

theorem semisimple : IsSemisimple r.toMonoidHom := fun W hW => by
  obtain ⟨W', c, h⟩ := SatoTateMaximalCompact.Compact.isSemisimple ((Units.coeHom _).comp r.toMonoidHom) (Units.continuous_val.comp (map_continuous r)) W (by
    rintro _ ⟨g, rfl⟩
    exact hW g)
  exact ⟨W', fun g => h _ ⟨g, rfl⟩, c⟩

end Finite

theorem s_finite : St_finite := fun d r => by
  refine ⟨?_, fun r' e => IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ _ d _ _ (Finite.semisimple r) (Finite.semisimple r') fun g => (e g).symm⟩
  obtain ⟨E, _, alg, fd, gal, ι, h⟩ := Finite.exists_field r
  have : CharZero E := ι.charZero
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have nf : NumberField E := {}
  obtain ⟨π, on, c, -⟩ := Inflation.exists_res ι (Subsingleton.elim _ _)
  have ker : π.ker ≤ r.toMonoidHom.ker := fun g m => h g fun x => by
    rw [← c, MonoidHom.mem_ker.1 m]
    rfl
  refine ⟨E, inferInstance, nf, gal, π.liftOfSurjective on ⟨r.toMonoidHom, ker⟩, ι, fun σ s e => ?_⟩
  obtain rfl : π σ = s := AlgEquiv.ext fun x => ι.injective ((c σ x).trans (e x).symm)
  exact (π.liftOfRightInverse_comp_apply _ _ ⟨r.toMonoidHom, ker⟩ σ).symm

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
