import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.KernelConvolution
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFunctors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.FormsOnIsotypicSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.ChangeOfBasis
section

noncomputable section
namespace EichlerShimuraIwahori
namespace SphericalThetaGeneration
open IwahoriHeckeStatements

def SphThF : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] (M : Type)
  [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M), IsUnit (L.q : A) → ∀ x : M,
    ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map fun p =>
      thM L R p.1 - (L.q : A) • thM L R p.2).prod) x ∈
    Submodule.span A {y | ∃ c ∈ Submonoid.closure (Set.range (thM L R)), ∃ x',
      y = c (R.rho (fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0) x')}

theorem ihSphT_of (h : SphThF) : ChangeOfWeight.T.SphericalGenerationOverTorus := by
  intro K _ L m A _ M _ _ R hq _
  refine ⟨1, fun x => ?_⟩
  rw [pow_one]
  exact HeckeMonomialSpan.span_le L R _ (h K L m A M R hq x)

end SphericalThetaGeneration
end EichlerShimuraIwahori
end
end
section

namespace EichlerShimuraIwahori

theorem SphericalGenerationOverTorus (h : IwahoriHeckeStatements.IwahoriHeckeKernelRelations) : ChangeOfWeight.T.SphericalGenerationOverTorus :=
  SphericalThetaGeneration.ihSphT_of fun K _ L m A _ M _ _ R hq x => IwahoriSphericalGeneration.sphTh h K L m A M R hq x

end EichlerShimuraIwahori

end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace EichlerShimuraIwahori.SelfDualLatticeExistence
open DeRhamReciprocity.SelfDualLattice.IntegralConjugation DeRhamReciprocity.SelfDualLattice.ConjugatedForm DeRhamReciprocity.SelfDualLattice.MiddleSelfDualLattice
variable {p n : ℕ} [Fact p.Prime]

theorem latSd {K : Fld} {e : ℤ} {c : G} (R : Rep n (Ol p)) (hR : IsRep (Gal K) R)
    (J : Matrix (Fin n) (Fin n) (Ql p)) (hJs : Jᵀ = J) (hJd : J.det ≠ 0) (cc : c * c = 1)
    (hcK : ∀ g ∈ Gal K, c * g * c ∈ Gal K)
    (hrel : ∀ g ∈ Gal K, eps p g ^ e • ((gen R g).valᵀ * J * (gen R (c * g * c)).val) = J) :
    ∃ (S : Rep n (Ol p)) (P : GL (Fin n) (Ql p)) (C : GL (Fin n) (Ol p)),
      (∀ g ∈ Gal K, gen S g = P⁻¹ * gen R g * P) ∧ DeRhamReciprocity.IsSymmetricUnimodularPairing K e c S C := by
  obtain ⟨P, C, hCs, hCJ, hT⟩ := DeRhamReciprocity.SelfDualLattice.existsMidpointBasis_holds p n J hJs hJd
  have hI : ∀ g ∈ Gal K, HasIntegralEntries₄ (P⁻¹ * gen R g * P).val := fun g hg =>
    hT _ (intg_gen_val R g) (tInt R J hJd cc hcK hrel hg)
  have hinv : ∀ g ∈ Gal K, (P⁻¹ * gen R g * P)⁻¹ = P⁻¹ * gen R g⁻¹ * P := fun g hg => by
    rw [gen_inv hR hg]; group
  have hgen : ∀ g ∈ Gal K, gen (sOf R P) g = P⁻¹ * gen R g * P := fun g hg =>
    gen_sOf (hI g hg) (by rw [hinv g hg]; exact hI _ (inv_mem hg))
  refine ⟨sOf R P, P, C, hgen, hCs, fun g hg => ?_⟩
  rw [hCJ, hgen g hg, hgen _ (hcK g hg), Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, transpose_conj_mul_form_mul_conj]
  conv_rhs => rw [← hrel g hg]
  rw [Matrix.mul_smul, Matrix.smul_mul]

end EichlerShimuraIwahori.SelfDualLatticeExistence
end
end
