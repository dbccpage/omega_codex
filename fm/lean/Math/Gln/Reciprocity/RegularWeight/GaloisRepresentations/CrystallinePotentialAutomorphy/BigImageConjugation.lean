import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.DecompositionRootsOfUnity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.FrameRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedMonodromy
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.TensorPurity
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace BigImageChangeOfBasis
variable {p : ℕ} [Fact p.Prime]

def mp (C : GL (Fin 2) (Ol p)) : GL (Fin 2) (Ql p) := Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) C

lemma generic_conj {r r' : Rep 2 (Ol p)} {C : GL (Fin 2) (Ol p)} {g : G} (h : r' g = C⁻¹ * r g * C) :
    gen r' g = (mp C)⁻¹ * gen r g * mp C := by
  simp only [gen, mp, h, map_mul, map_inv]

lemma reduction_conj {r r' : Rep 2 (Ol p)} {C : GL (Fin 2) (Ol p)} {g : G} (h : r' g = C⁻¹ * r g * C) :
    red r' g = (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) C)⁻¹ * red r g *
      Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) C := by
  simp only [red, h, map_mul, map_inv]

lemma trace_conj_generalLinear_two {R : Type} [CommRing R] (c a : GL (Fin 2) R) : (c⁻¹ * a * c).val.trace = a.val.trace := by
  rw [Units.val_mul, Units.val_mul]; exact Matrix.trace_units_conj' c a.val

lemma tau_eq_of_conj {K : Fld} {r r' : Rep 2 (Ol p)} {C : GL (Fin 2) (Ol p)}
    (hr : ∀ g ∈ Gal K, r' g = C⁻¹ * r g * C) {g : G} (hg : g ∈ Gal K) : tau r' g = tau r g := by
  simp only [tau]
  rw [generic_conj (hr g hg), generic_conj (hr g⁻¹ (inv_mem hg)), trace_conj_generalLinear_two, trace_conj_generalLinear_two]

lemma adjointIrreducible_conj {S : Subgroup G} {R R' : Rep 2 (Ql p)} (c : GL (Fin 2) (Ql p))
    (h : ∀ g ∈ S, R' g = c⁻¹ * R g * c) (hA : AdIrr S R) : AdIrr S R' := by
  intro W hW0 hWs
  let L : Matrix (Fin 2) (Fin 2) (Ql p) →ₗ[Ql p] Matrix (Fin 2) (Fin 2) (Ql p) :=
    (LinearMap.mulRight (Ql p) (c : Matrix (Fin 2) (Fin 2) (Ql p))).comp
      (LinearMap.mulLeft (Ql p) ((c⁻¹ : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p)))
  have mem : ∀ X, X ∈ W.comap L ↔ ((c⁻¹ : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p)) * X * (c : Matrix (Fin 2) (Fin 2) (Ql p)) ∈ W := by
    intro X; simp [L, Submodule.mem_comap, mul_assoc]
  have hst : ∀ g ∈ S, ∀ X ∈ W.comap L,
      ((R g : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p)) * X * (((R g)⁻¹ : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p)) ∈ W.comap L := by
    intro g hg X hX
    rw [mem]
    have := hWs g hg _ ((mem X).1 hX)
    rw [h g hg] at this
    convert this using 1
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  rcases hA (W.comap L) (fun X hX => by rw [← Matrix.trace_units_conj' c X]; exact hW0 _ ((mem X).1 hX))
      hst with h0 | hall
  · left
    rw [eq_bot_iff]
    intro X hX
    have hm : (c : Matrix (Fin 2) (Fin 2) (Ql p)) * X * ((c⁻¹ : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p)) ∈ W.comap L := by
      rw [mem]; simpa [mul_assoc] using hX
    rw [h0, Submodule.mem_bot] at hm
    have e : X = ((c⁻¹ : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p)) * ((c : Matrix (Fin 2) (Fin 2) (Ql p)) * X * ((c⁻¹ : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p))) * (c : Matrix (Fin 2) (Fin 2) (Ql p)) := by simp [mul_assoc]
    rw [Submodule.mem_bot, e, hm]; simp
  · right
    intro X hX
    have hm := hall ((c : Matrix (Fin 2) (Fin 2) (Ql p)) * X * ((c⁻¹ : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p))) (by rw [Matrix.trace_units_conj]; exact hX)
    rw [mem] at hm
    simpa [mul_assoc] using hm

lemma charpoly_conj_generalLinear_two {R : Type} [CommRing R] (c a : GL (Fin 2) R) : (c⁻¹ * a * c).val.charpoly = a.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj' c a.val

lemma scalarCondition_conj {S : Subgroup G} {r r' : Rep 2 (Ol p)} {C : GL (Fin 2) (Ol p)}
    (h : ∀ g ∈ S, r' g = C⁻¹ * r g * C) (hS : Scal S r) : Scal S r' := by
  intro g hg
  obtain ⟨c, hc⟩ := hS g hg
  refine ⟨c, ?_⟩
  rw [reduction_conj (h g hg), charpoly_conj_generalLinear_two, hc]

theorem bigImageBasisChangeStable_aux : FieldTowerConjugation.BigImageBasisChangeStable := by
  intro p _ K r r' C hr
  have sub : ∀ {N : Fld}, K ≤ N → Gal N ≤ Gal K := fun h => IntermediateField.fixingSubgroup_antitone h
  refine ⟨?_, fun A => ⟨?_, ?_⟩⟩
  · rintro ⟨h2, N, hKN, hfd, hAd, hSc⟩
    exact ⟨h2, N, hKN, hfd, adjointIrreducible_conj (mp C) (fun g hg => generic_conj (hr g (sub hKN hg))) hAd,
      scalarCondition_conj (fun g hg => hr g (sub hKN hg)) hSc⟩
  · intro hS N hN
    obtain ⟨h, hh, h1, h2⟩ := hS N hN
    refine ⟨h, hh, h1, ?_⟩
    rwa [tau_eq_of_conj hr (sub le_sup_left hh)]
  · intro hS N hN
    obtain ⟨h, hh, h1, h2⟩ := hS N hN
    refine ⟨h, hh, ?_, ?_⟩ <;> rwa [tau_eq_of_conj hr (sub le_sup_left hh)]

end BigImageChangeOfBasis
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FieldTowerConjugation
theorem twrCh_holds : TowerIsGaloisChain := TowerInnerConjugation.twrCh
theorem existsDistinctBlockWeights_holds : ExistsDistinctBlockWeights := DigitNodup.fieldTower_existsDistinctBlockWeights_holds
theorem unramifiedAeConjStable_holds : UnramifiedAeConjStable := TowerInnerConjugation.unramifiedAeConjStable_aux
theorem bigImageBasisChangeStable_holds : BigImageBasisChangeStable := BigImageChangeOfBasis.bigImageBasisChangeStable_aux
theorem conjugationIsInner_holds : ConjugationIsInner := TowerInnerConjugation.fieldTower_conjugationIsInner_holds
end FieldTowerConjugation
end DeRhamReciprocity.N

end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace IrreducibleFrameExtension

theorem frameExistsOfAscent_holds : FrameExistsOfAscent :=
  FrameExistenceAssembly.frameExistsOfAscent_of FieldTowerConjugation.twrCh_holds FieldTowerConjugation.existsDistinctBlockWeights_holds FieldTowerConjugation.unramifiedAeConjStable_holds FieldTowerConjugation.bigImageBasisChangeStable_holds FieldTowerConjugation.conjugationIsInner_holds

end IrreducibleFrameExtension
end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

theorem inducedPairFieldsExist_holds₂ : InducedPairFieldsExist := PairFieldConstruction.inducedPairFieldsExist_holds

end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup ShiftedWeightsNodup InducedLocalCharacter LocalCharacterTransport

theorem inducedRepLocalCharacter_holds : InducedRepLocalCharacter := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k ρ Z B hS hP P hPm hp x hx
  have inn := hS.inn
  have tl := inn.sharedTransfer
  have fr := hS.fr₂
  have xp := hS.xp
  have fM : FiniteDimensional ℚ (M ⊔ Q.L₂ : Fld) := inferInstance
  have fL1 : FiniteDimensional ℚ (M ⊔ Q.L₁ : Fld) := inferInstance
  have le12 : (M ⊔ Q.L₁ : Fld) ≤ M ⊔ Q.L₂ := sup_le_sup_left hS.le₂ M
  have hKM : K ≤ (M ⊔ Q.L₂ : Fld) := tl.avoidFieldsTransfer.2.2.2.1 K _ Y fr.extM
  have hK2 : K ≤ Q.L₂ := tl.avoidFieldsTransfer.2.2.2.1 K _ Y fr.extL
  have hr2 : IsRep (Gal Q.L₂) r := rep_mono (gal_anti hK2) hS.hr.rep
  have hrM : IsRep (Gal (M ⊔ Q.L₂)) r := rep_mono (gal_anti hKM) hS.hr.rep
  have hθ : IsRep (Gal (M ⊔ Q.L₂)) (c1 (D.φ k)) := (fr.chf.aut k).choose_spec.1.att.1
  have hX0 : IsRep (Gal (M ⊔ Q.L₂)) Q.X₀ := rep_mono (gal_anti le12) hS.repX
  have hXk : IsRep (Gal (M ⊔ Q.L₂)) (xTw Q k) :=
    ((inn.weightsSymmetricTwistProductHyp tl.relT p (M ⊔ Q.L₂) fr.splitFieldPair₃.fdM).2.1 Q.d Q.X₀ (D.φ k) Q.ν₀ (fun j => (k * D.t : ℤ) * D.b j) hX0 hθ).1
  have hZ : IsRep (Gal (M ⊔ Q.L₂)) (tn r (xTw Q k)) := PolarisedDeformation.kf.isRep_tensorRep_of_isRep hrM hXk
  refine hasMonodromyWeights_induced inn.jordanTypeFirst _ hS.fd₂ fM fr.splitFieldPair₃.gal hPm hp fr.splitFieldPair₃.cosetRepresentatives hP.1 hP.2.1 hZ fun i => ?_
  have hs : Q.σ₂ i ∈ Gal Q.L₂ := fr.splitFieldPair₃.cosetRepresentatives.1 i
  have hm := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.smul_max (Q.σ₂ i)⁻¹ hPm
  have hq := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.prime_not_mem_smul_ideal (Q.σ₂ i)⁻¹ hp
  have h1 : HasJordanCharacter Q.L₂ ((Q.σ₂ i)⁻¹ • P) r x := hasMonodromyWeights_inv_smul inn.jordanTypeFirst hS.fd₂ hPm hp hs hr2 hx
  have h2 : HasJordanCharacter (M ⊔ Q.L₂) ((Q.σ₂ i)⁻¹ • P) r x := hasMonodromyWeights_mono inn.jordanTypeFirst hS.fd₂ le_sup_right fM hm hq hr2 h1
  have h4 := hasMonodromyWeights_mono inn.jordanTypeFirst fL1 le12 fM hm hq hS.repX (xp.jw _ hm hq)
  have jt := inn.jordanTypeHypothesis inn.jordanTypeFirst inn.lefschetzClebschGordan p (M ⊔ Q.L₂) _ fM hm hq
  have h5 := (jt.2.2.1 Q.d Q.X₀ (D.φ k) _ (rep_loc hX0) (rep_loc hθ) h4).1
  exact jt.1 n Q.d r (xTw Q k) x _ (rep_loc hrM) (rep_loc hXk) h2 h5

end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup

theorem ioRho_holds : CrystallineInducedRep := InducedRepMonodromyAssembly.crystallineInducedRep_of twistedRepOverCompositum_holds inducedTensorRep_holds
theorem ioMon_holds : CrystallineInducedMonodromy := InducedRepMonodromyAssembly.crystallineInducedMonodromy_of inducedRepLocalCharacter_holds blockLocalCharacter_holds

end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace InducedPairPreparation

theorem oneFillerPreparation_holds : OneFillerPreparation :=
  InducedPairAssembly.oneFillerPreparation_of inducedPairFieldsExist_holds₂ InducedPairWeightBound.inducedPairWeightsBounded_holds ioRho_holds ioBlk_holds (InducedRepMonodromyAssembly.crystallineInducedMonodromy_of inducedRepLocalCharacter_holds blockLocalCharacter_holds)
    PairCongruenceProof.ioCong_holds TwistedWeightsDistinct.crystallineInducedWeights_holds WeightBreakShift.inducedPairBreak_holds

end InducedPairPreparation
end DeRhamReciprocity.N

end
end
