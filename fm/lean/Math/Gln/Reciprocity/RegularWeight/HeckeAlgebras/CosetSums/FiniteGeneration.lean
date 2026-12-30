import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.RayRelation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.Idealizer
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.WeylInvariantProducts
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.RightCosetRepresentatives
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.JacquetModule
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace IwahoriDoubleCosetGeneration
open EichlerShimuraIwahori.IwahoriHeckeStatements Classicality.DoubleCosetElementConvolution Classicality.OrbitElementInduction Classicality.DoubleCosetIndicator

section grp
variable {G : Type} [Group G] {I : Subgroup G} {S : Subalgebra ℚ (MonoidAlgebra ℚ G)}

theorem gd_cosetSumElement_of_biinvariant (hI : HasFiniteDoubleCosets I) (T : Finset G) : (∀ s ∈ T, Gd I S (RationalDoubleCosetSum I s)) → ∀ f : G → ℚ,
    (∀ a ∈ I, ∀ b ∈ I, ∀ x, f (a * x * b) = f x) →
    (∀ x, f x ≠ 0 → ∃ s ∈ T, ∃ a ∈ I, ∃ b ∈ I, x = a * s * b) → Gd I S (cosetSumElement I f) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ f _ hs
    have : f = 0 := funext fun x => by
      by_contra h
      obtain ⟨s, hs, _⟩ := hs x h
      simp at hs
    rw [this]
    have e : cosetSumElement I (0 : G → ℚ) = 0 := by simp [cosetSumElement]
    rw [e]; exact memModIdeal_zero
  | insert s T hsT ih =>
    intro hD f hb hsup
    have hind : GoodK I (doubleCosetIndicator₃ (A := ℚ) I s) := good_ind s
    set f' : G → ℚ := f - f s • doubleCosetIndicator₃ (A := ℚ) I s with hf'
    have hbi : ∀ a ∈ I, ∀ b ∈ I, ∀ x, f' (a * x * b) = f' x := by
      intro a ha b hb' x
      simp only [f', Pi.sub_apply, Pi.smul_apply, hb a ha b hb' x, hind.1 a ha b hb' x]
    have hsup' : ∀ x, f' x ≠ 0 → ∃ t ∈ T, ∃ a ∈ I, ∃ b ∈ I, x = a * t * b := by
      intro x hx
      by_cases hxs : ∃ a ∈ I, ∃ b ∈ I, x = a * s * b
      · exfalso; apply hx
        obtain ⟨a, ha, b, hb', rfl⟩ := hxs
        simp only [f', Pi.sub_apply, Pi.smul_apply, hb a ha b hb' s, ind_self s ha hb', smul_eq_mul, mul_one, sub_self]
      · have hfx : f x ≠ 0 := by
          intro h0; apply hx
          simp only [f', Pi.sub_apply, Pi.smul_apply, h0, ind_apply, if_neg hxs, smul_zero, sub_zero]
        obtain ⟨t, ht, rest⟩ := hsup x hfx
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact absurd rest hxs
        · exact ⟨t, ht, rest⟩
    have hg' : GoodK I f' := ⟨hbi, T, hsup'⟩
    have e : cosetSumElement I f = cosetSumElement I f' + f s • RationalDoubleCosetSum I s := by
      rw [doubleCosetSum_eq_cosetSumElement, ← cosetSumElement_smul, ← cosetSumElement_add hI hg' (good_smul _ hind)]
      congr 1; funext x; simp [f']
    rw [e]; exact memModIdeal_add (ih (fun t ht => hD t (Finset.mem_insert_of_mem ht)) f' hbi hsup')
      (memModIdeal_smul _ (hD s (Finset.mem_insert_self s T)))

end grp

variable {L : Fld} [NumberField L] (v : Pl L) (N : ℕ)

def sAlg : Subalgebra ℚ (MonoidAlgebra ℚ (GLv (Fin N) v)) :=
  Algebra.adjoin ℚ (Set.range fun j : {j : ℕ // j + 1 < N} => Classicality.HeckeFiniteGenerationBernstein.tOp L v N j.1)

theorem doubleCosetFinite_iwahori : HasFiniteDoubleCosets (AutomorphicRepresentationsGL.Iw v N) := fun g => UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite SimpleTraceFormula.Iw.I_open SimpleTraceFormula.Iw.I_cpt g

theorem hcI (hR : IwahoriHeckeKernelRelations) : ∀ f g : GLv (Fin N) v → ℚ, GoodK (AutomorphicRepresentationsGL.Iw v N) f → GoodK (AutomorphicRepresentationsGL.Iw v N) g →
    GoodK (AutomorphicRepresentationsGL.Iw v N) (cosetKernelConvolution₂ (AutomorphicRepresentationsGL.Iw v N) f g) := by
  have := (hR (Fv L v) (Classicality.LocalDataIwahori.ld v) N ℚ).1
  rwa [Classicality.LocalDataIwahori.iwahoriSubgroup_eq] at this

theorem permutationElementGL_eq (σ : Equiv.Perm (Fin N)) : (permutationElementGL N σ : GLv (Fin N) v) = NormFunctor.permutationElement₂ v σ := rfl

theorem simpleReflectionGL_eq₂ (j : ℕ) (h : j + 1 < N) :
    (simpleReflectionGL N j : GLv (Fin N) v) = permutationElementGL N (IntegralDuality.PermutationInversionInduction.adjacentTransposition₂ j h) := by
  rw [simpleReflectionGL, dif_pos h]; rfl

theorem iwahori_subgroup_eq : TameTaylorWilesSystems.IwahoriSubgroup₃ v N = AutomorphicRepresentationsGL.Iw v N := EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.iwahori_local_eq_iwahori

theorem maximalCompact_eq_integral_GL : TameTaylorWilesSystems.Kx v N = SymplecticTransfer.IntegralGLSubgroup v (Fin N) := TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃

theorem doubleCosetSum_iwahori_mem_hecke (g : GLv (Fin N) v) : RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) g ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke := by
  rw [doubleCosetSum_eq_cosetSumElement]; exact cosetSumElement_mem_hecke (doubleCosetFinite_iwahori v N) (good_ind g)

theorem gd_doubleCosetSum_permMatrix (hR : IwahoriHeckeKernelRelations) : ∀ σ : Equiv.Perm (Fin N),
    Gd (AutomorphicRepresentationsGL.Iw v N) (sAlg v N) (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (permutationElementGL N σ : GLv (Fin N) v)) := by
  refine IntegralDuality.PermutationInversionInduction.perm_ind _ ?_ ?_
  · have e : (permutationElementGL N (1 : Equiv.Perm (Fin N)) : GLv (Fin N) v) = 1 := by
      rw [permutationElementGL_eq]; exact NormFunctor.ParahoricBruhatDecomposition.permutationElement_one₂
    rw [e]
    refine memModIdeal_congr (memModIdeal_of_mem (sAlg v N).one_mem) ?_
    rw [doubleCosetSum_eq_cosetSumElement]; exact cosetSumElement_indicator_one (doubleCosetFinite_iwahori v N)
  · intro σ j h hasc ih
    have hs : Gd (AutomorphicRepresentationsGL.Iw v N) (sAlg v N) (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (simpleReflectionGL N j : GLv (Fin N) v)) :=
      memModIdeal_of_mem (Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩)
    have geo : ∀ a ∈ AutomorphicRepresentationsGL.Iw v N, ∃ b ∈ AutomorphicRepresentationsGL.Iw v N, ∃ b' ∈ AutomorphicRepresentationsGL.Iw v N,
        (permutationElementGL N σ : GLv (Fin N) v) * a * simpleReflectionGL N j = b * permutationElementGL N (σ * IntegralDuality.PermutationInversionInduction.adjacentTransposition₂ j h) * b' := by
      intro a ha
      rw [← iwahori_subgroup_eq] at ha
      obtain ⟨b, hb, b', hb', e⟩ := IntegralDuality.IwahoriAscentProduct.ascProd (v := v) (j0 := ⟨j, by omega⟩) (j1 := ⟨j + 1, h⟩) rfl hasc ha
      rw [iwahori_subgroup_eq] at hb hb'
      exact ⟨b, hb, b', hb', by rw [simpleReflectionGL_eq₂ v N j h]; exact e⟩
    obtain ⟨c, hc, hcm⟩ := gl (doubleCosetFinite_iwahori v N) (hcI v N hR) geo
    refine memModIdeal_congr (memModIdeal_smul c⁻¹ (memModIdeal_mul ih hs (doubleCosetSum_iwahori_mem_hecke v N _))) ?_
    set P := RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (permutationElementGL N σ : GLv (Fin N) v) * RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (simpleReflectionGL N j : GLv (Fin N) v)
    set Z := RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (permutationElementGL N (σ * IntegralDuality.PermutationInversionInduction.adjacentTransposition₂ j h) : GLv (Fin N) v)
    have e : Z - c⁻¹ • P = -(c⁻¹ • (P - c • Z)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]; abel
    rw [e]
    exact neg_mem (smul_mem_id _ hcm)

theorem iwahori_le_integralGL₇ : AutomorphicRepresentationsGL.Iw v N ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
  rw [← iwahori_subgroup_eq, ← maximalCompact_eq_integral_GL]; exact NormFunctor.ParahoricBruhatDecomposition.iwahori_le_Kx

theorem gd_of_mem_finPart (hR : IwahoriHeckeKernelRelations) {t : MonoidAlgebra ℚ (GLv (Fin N) v)} (ht : t ∈ Classicality.HeckeFiniteGenerationBernstein.finPart L v N) :
    Gd (AutomorphicRepresentationsGL.Iw v N) (sAlg v N) t := by
  obtain ⟨h1, -⟩ := good_fOf ht.1
  refine memModIdeal_congr (gd_cosetSumElement_of_biinvariant (doubleCosetFinite_iwahori v N) (Finset.univ.image fun σ : Equiv.Perm (Fin N) => (permutationElementGL N σ : GLv (Fin N) v))
    ?_ _ h1 ?_) (sub_cosetSumElement_mem_ideal t)
  · intro s hs
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hs
    exact gd_doubleCosetSum_permMatrix v N hR σ
  · intro x hx
    have hmem : ((x : GLv (Fin N) v) : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N) ∈ (piL (AutomorphicRepresentationsGL.Iw v N) t).support :=
      Finsupp.mem_support_iff.2 hx
    have hsub : (piL (AutomorphicRepresentationsGL.Iw v N) t).support ⊆ t.coeff.support.image (QuotientGroup.mk : GLv (Fin N) v → _) :=
      Finsupp.mapDomain_support
    obtain ⟨g, hg, hgx⟩ := Finset.mem_image.1 (hsub hmem)
    have hgK : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := ht.2 g hg
    have hi : g⁻¹ * x ∈ AutomorphicRepresentationsGL.Iw v N := QuotientGroup.eq.1 hgx
    have hxK : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
      have := (SymplecticTransfer.IntegralGLSubgroup v (Fin N)).mul_mem hgK (iwahori_le_integralGL₇ v N hi)
      rwa [mul_inv_cancel_left] at this
    rw [← maximalCompact_eq_integral_GL] at hxK
    obtain ⟨u1, hu1, π, u2, hu2, e⟩ := NormFunctor.ParahoricBruhatDecomposition.bruhat_K hxK
    rw [iwahori_subgroup_eq] at hu1 hu2
    exact ⟨permutationElementGL N π, Finset.mem_image.2 ⟨π, Finset.mem_univ _, rfl⟩, u1, hu1, u2, hu2, e⟩

end IwahoriDoubleCosetGeneration
end IntegralDuality
end
end
section

noncomputable section
namespace Classicality
namespace HeckeFiniteGenerationBernstein

theorem finiteIwahoriMatsumoto_holds (hR : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeKernelRelations) : FiniteIwahoriMatsumoto := fun L _ v N t ht =>
  IntegralDuality.IwahoriDoubleCosetGeneration.gd_of_mem_finPart v N hR ht

end HeckeFiniteGenerationBernstein
end Classicality

end
end
