import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PrimeRepresentatives
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.Compositum
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.FrobeniusTwists
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
namespace RealSubfieldCompositumGalois
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N AuxiliaryFieldsFrattini

theorem galOver_realSubfield_sup₂ {L Mp : Fld} (hL : Fd L) (h : GalOver (kp L) Mp) : GalOver (kp L) (L ⊔ Mp) :=
  ⟨inf_le_left.trans le_sup_left, fun g hg x hx => mem_Gal_sup.2
    ⟨PolarisedDeformation.mh1.conj_mem_gal_of_cm_kp hL.1 hg (mem_Gal_sup.1 hx).1, h.2 g hg x (mem_Gal_sup.1 hx).2⟩⟩

theorem kp_sup_eq_kp_sup_of_TR {L Mp : Fld} (hL : Fd L) (hM : TR Mp) : kp (L ⊔ Mp) = kp L ⊔ Mp := by
  obtain ⟨cm, ⟨E₀, hE, hle, -⟩, -⟩ := hL
  have eL := PolarisedDeformation.ke.cm_eq cm hE hle
  have eN : L ⊔ Mp = (kp L ⊔ Mp) ⊔ E₀ := by
    conv_lhs => rw [← eL]
    rw [sup_right_comm]
  rw [eN]
  exact (TotallyRealModularity.D.s.realSubfield_sup_imaginaryQuadratic (cm.tr.sup hM) hE).1

theorem galOver_realSubfield_realSubfield_sup {L Mp : Fld} (hL : Fd L) (hM : TR Mp) (h : GalOver (kp L) Mp) :
    GalOver (kp L) (kp (L ⊔ Mp)) := by
  rw [kp_sup_eq_kp_sup_of_TR hL hM]
  exact ⟨le_sup_left, fun g hg x hx => mem_Gal_sup.2
    ⟨mul_mem (mul_mem hg (mem_Gal_sup.1 hx).1) (inv_mem hg), h.2 g hg x (mem_Gal_sup.1 hx).2⟩⟩

end RealSubfieldCompositumGalois
end DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
namespace AuxiliaryFieldsReduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N AuxiliaryFieldsFrattini RealSubfieldCompositumGalois DeRhamReciprocity.F.FirstFieldsStatements

theorem existsSplitFieldsOfFrattini_of (hcyc : ExistsTotallyRealFieldOfDegree) : ExistsSplitFieldsOfFrattini := by
  intro hx hC hk hf p c _ K Y B₀ hc1 hK hmu hY np
  set Bs : Finset ℕ := insert p B₀ with hBs
  have := hY.fin
  obtain ⟨L, hL, hLs⟩ := FirstFieldsTower.fTw_of hf hk K Y Y Bs hK hY hY.fin
  have fL : Fd L := hL.fd
  have hKL : K ≤ L := hk.2.2.2.1 K L Y hL
  obtain ⟨Y₂, hY₂, hY₂h⟩ := IrreducibilityAvoidingField.existsAvoidingFieldCyclotomic_of hx p L fL
  have := hY₂.fin
  obtain ⟨X₁, hX₁, hX₁le⟩ := hk.1 L (Y ⊔ Y₂) fL inferInstance
  obtain ⟨S, hSm, hS⟩ := IrreducibilityAvoidingField.fRep_of hf (kp L) Bs fL.1.tr.1
  obtain ⟨Mp, σ, hMtw, hMtr, hMgal, hMdisj, hMrps, hLocalIntertwiningIntegral⟩ :=
    hcyc L X₁ c S fL (by omega) hX₁.le hX₁.fin hX₁.gal hSm
  have fM : Fd (L ⊔ Mp) := DeRhamReciprocity.F.FirstFieldsAndLabels.fdSup_holds L Mp fL hMtr
  have := fM.1.fd
  have hLM : Ext L (L ⊔ Mp) Y := ⟨fM, Relation.ReflTransGen.single (DeRhamReciprocity.F.FirstFieldsAssembly.galOver_sup hMgal),
    hk.2.2.2.2.1 L (L ⊔ Mp) Y X₁ hMdisj (le_sup_left.trans hX₁le)⟩
  have hKM : Ext K (L ⊔ Mp) Y := hk.2.1 K L (L ⊔ Mp) Y Y hL hLM le_rfl
  have hsplit : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off Bs P → Spl L P ∧ loc L P ≤ Gal (L ⊔ Mp) :=
    fun P hP ho => ⟨(hLs P hP ho).1, by
      obtain ⟨P', hP', g, hg, rfl⟩ := hS P hP ho
      exact hLocalIntertwiningIntegral P' hP' g hg⟩
  have hpB : ∀ P : Ideal Zb, (p : Zb) ∈ P → ¬ Off Bs P := fun P hp ho =>
    ho p (Finset.mem_insert_self _ _) Fact.out hp
  refine ⟨L, L ⊔ Mp, σ, hL, hKM, ?_, galOver_realSubfield_realSubfield_sup fL hMtr hMgal⟩
  exact
    { fdL := fL
      fdM := fM
      mu := fun z hz => hKL (hmu z hz)
      twr := hMtw
      gal := DeRhamReciprocity.F.FirstFieldsAssembly.galOver_sup hMgal
      gal' := galOver_realSubfield_sup₂ fL hMgal
      cosetRepresentatives := hMrps
      cyc := hY₂h (L ⊔ Mp) le_sup_left inferInstance
        (hk.2.2.2.2.1 L (L ⊔ Mp) Y₂ X₁ hMdisj (le_sup_right.trans hX₁le))
      np := np
      spl := fun P hP h => hsplit P hP (by
        rcases h with h | h
        · exact fun ho => h fun q hq => ho q (Finset.mem_insert_of_mem hq)
        · exact hpB P h) }

end AuxiliaryFieldsReduction
end DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
namespace AuxiliaryFieldsFromCyclic
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N AuxiliaryFieldsFrattini

theorem existsSplitFieldsOfFrattini_of_cyc (h : CyclicTotallyRealExtension₂ → DeRhamReciprocity.F.FirstFieldsStatements.ExistsTotallyRealFieldOfDegree) : ExistsSplitFieldsOfFrattini := fun hx hC =>
  AuxiliaryFieldsReduction.existsSplitFieldsOfFrattini_of (h hC) hx hC

end AuxiliaryFieldsFromCyclic
end DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels

end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

namespace CyclicTowerConstruction₂

theorem fCyc_of (hC : CyclicTotallyRealExtension₂) : DeRhamReciprocity.F.FirstFieldsStatements.ExistsTotallyRealFieldOfDegree := fun L X d S hL hd hLX hX hXo hS => by
  obtain ⟨Mp, σ, a, b, c, e, f, g⟩ := DeRhamReciprocity.F.CyclicStepExtension.existsTotallyRealTowerOfDegree_holds hC L X d S hL hd hLX hX hXo hS
  exact ⟨Mp, σ, c, a, b, e, f, g⟩

end CyclicTowerConstruction₂

theorem existsSplitFieldsOfFrattini_holds : AuxiliaryFieldsFrattini.ExistsSplitFieldsOfFrattini := AuxiliaryFieldsFromCyclic.existsSplitFieldsOfFrattini_of_cyc CyclicTowerConstruction₂.fCyc_of

theorem nonpolarisedFieldsAndLabels_of_primes_labels (h1 : ExistsDistinctPairPrimes) (h3 : ExistsOrbitPlaceLabels) (hx : FrattiniAvoidFieldKeepsJointImage) : NonpolarisedFieldsAndLabels := AuxiliaryFieldsFrattini.nonpolarisedFieldsAndLabels_of_frattini h1 existsSplitFieldsOfFrattini_holds h3 hx

end DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels

end
end
section

namespace DeRhamReciprocity.N

theorem fldUp_holds : FldUp := FieldConditionAscent.fldUp_main

theorem nonpolarisedFieldsAndLabels_of_fields (h : AuxiliaryFieldsPrimesLabels.ExistsSplitAuxiliaryFields) : NonpolarisedFieldsAndLabels :=
  AuxiliaryFieldsPrimesLabels.nonpolarisedFieldsAndLabels_of AuxiliaryFieldsPrimesLabels.existsDistinctPairPrimes_holds h AuxiliaryFieldsPrimesLabels.existsOrbitPlaceLabels_holds

theorem frattini_preN_of_avoidFieldKeepsJointImage (hx : FrattiniAvoidFieldKeepsJointImage) : NonpolarisedFieldsAndLabels :=
  AuxiliaryFieldsPrimesLabels.nonpolarisedFieldsAndLabels_of_primes_labels AuxiliaryFieldsPrimesLabels.existsDistinctPairPrimes_holds AuxiliaryFieldsPrimesLabels.existsOrbitPlaceLabels_holds hx

end DeRhamReciprocity.N

end
