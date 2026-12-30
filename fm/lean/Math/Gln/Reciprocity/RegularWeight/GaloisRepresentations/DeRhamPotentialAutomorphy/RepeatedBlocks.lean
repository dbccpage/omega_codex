import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.RepeatedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.PolarisationSymInd
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PairConstruction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamRepeatedBlocks
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.JointDensityFamily DeRhamReciprocity.F.GaloisTranslatesOfPrimes DeRhamReciprocity.F.InducedWeightsAssembly DeRhamReciprocity.N.AttachedFormInertiaLemmas

variable {p : ℕ} [Fact p.Prime]

theorem jointlyDense_conjugate_family (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation) (hC : CjL) {s : ℕ} {I₁ I : Type} [Fintype I₁] [Fintype I]
    {L M : Fld} (hM : FiniteDimensional ℚ M) (σ₁ : I₁ → G) (σ : I → G) (Y : Fin s → Rep 2 (Ol p))
    (θ : G → (Ol p)ˣ) (hG : GalOver L M) (h1L : ∀ i, σ₁ i ∈ Gal L) (hL : ∀ i, σ i ∈ Gal L)
    (hY : ∀ t, IsRep (Gal M) (Y t) ∧ HasBigAdjointImage M (Y t)) (hθ : IsRep (Gal M) (c1 θ))
    (hS : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ₁ i) (Y t)) (cjR (σ₁ i') (Y t'))) :
    IsJointlyZariskiDense M (fam σ₁ Y) (conjugateCharacters σ θ) := by
  refine hJ h0 h1 p M (I₁ × Fin s) I (fam σ₁ Y) (conjugateCharacters σ θ) hM ?_ ?_ ?_
  · intro q
    have := hC p 2 M (σ₁ q.1) (Y q.2) hM (conj_mem hG (h1L q.1)) (hY q.2).1
    exact ⟨this.1, this.2.1 (hY q.2).2⟩
  · intro i
    rw [c1_chs_eq_cjR_c1]
    exact (hC p 1 M (σ i) (c1 θ) hM (conj_mem hG (hL i)) hθ).1
  · intro q q' hq
    exact hS q.1 q'.1 q.2 q'.2 hq

theorem jointDensity_blocks_of_sep (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation) (hC : CjL) {s : ℕ} {I₁ : Type} [Nonempty I₁] {L M : Fld}
    (hM : FiniteDimensional ℚ M) (σ₁ : I₁ → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ) (hG : GalOver L M)
    (h1L : ∀ i, σ₁ i ∈ Gal L) (hY : ∀ t, IsRep (Gal M) (Y t) ∧ HasBigAdjointImage M (Y t)) (hθ : IsRep (Gal M) (c1 θ))
    (hS : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ₁ i) (Y t)) (cjR (σ₁ i') (Y t'))) :
    IsJointlyZariskiDense M Y (fun _ : Unit => θ) := by
  obtain ⟨i⟩ := ‹Nonempty I₁›
  refine hJ h0 h1 p M (Fin s) Unit Y (fun _ => θ) hM hY (fun _ => hθ) ?_
  intro t t' htt
  have hs : (σ₁ i)⁻¹ ∈ Gal L := inv_mem (h1L i)
  have hA := hC p 2 M (σ₁ i) (Y t) hM (conj_mem hG (h1L i)) (hY t).1
  have hB := hC p 2 M (σ₁ i)⁻¹ (cjR (σ₁ i) (Y t)) hM (conj_mem hG hs) hA.1
  have hne : (i, t) ≠ (i, t') := fun h => htt (Prod.ext_iff.1 h).2
  have := hB.2.2 _ rfl HEq.rfl (cjR (σ₁ i) (Y t')) (hS i i t t' hne)
  simpa [conjRep_inv_conjRep] using this

theorem core (hCI : SemistableCompatibility.T.CharacterRatioInfiniteImage) (hReg : SemistableCompatibility.T.CoReg2) (hIrr : SemistableCompatibility.T.CoIrr2) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation)
    (hC : CjL) (hSP : SeparableCharpolyDetector) (hRM : BlockMonomialRegularity) (hSA : SymmetricPowerBlockAlgebra) (hTr : TrN) (hGn : GenericityFromPurityAnyMonodromy) (hCP : AlgebraicCharacterPure) : RepeatedBlockFillerCore := by
  intro p s D N _ ι L M₁ M _ _ I₁ I _ _ σ₁ σ B₀ U Y πY a b θ χ wθ aθ k eZ eB Z B hF1 hF hle hY1 hBl hSep hAθ hPc
    hCS hZ hInd hB hZr hodd hμ
  have hfL : FiniteDimensional ℚ L := inferInstance
  have hfM : FiniteDimensional ℚ M := inferInstance
  have hY : ∀ t, IsRep (Gal M) (Y t) := fun t => (hBl t).aut.att.1
  have hθ : IsRep (Gal M) (c1 θ) := hAθ.att.1
  have h1L : ∀ i, σ₁ i ∈ Gal L := hF1.cosetRepresentatives.1
  have hne : Nonempty I₁ := nonempty_index_of_rps hF1.cosetRepresentatives
  have jzF := jointlyDense_conjugate_family h0 h1 hJ hC hfM σ₁ σ Y θ hF.gal h1L hF.cosetRepresentatives.1 (fun t => ⟨hY t, (hBl t).big⟩) hθ hSep
  have jzY := jointDensity_blocks_of_sep h0 h1 hJ hC hfM σ₁ Y θ hF.gal h1L (fun t => ⟨hY t, (hBl t).big⟩) hθ hSep
  have hRg : RegularElementsDense L B :=
    hReg hCI hSP hRM hSA p s D N L M₁ M I₁ I σ₁ σ Y θ aθ k eZ eB Z B hfL hfM hF1.gal.1 hle hF1.gal hF.gal
      hF1.cosetRepresentatives hF.cosetRepresentatives hZ hInd hB hZr hY1 hθ hPc hodd jzF hCS
  have hIr : IsIrreducibleOnCyclotomicTower L B :=
    hIrr hCI hSA p s D N L M₁ M I₁ I σ₁ σ Y θ aθ k eZ eB Z B hfL hfM hF1.gal.1 hle hF1.gal hF.gal
      hF1.cosetRepresentatives hF.cosetRepresentatives hF.cyc hZ hInd hB hZr hY1 hθ hPc hodd jzF hCS
  obtain ⟨-, -, Ψz, hAz0, -⟩ := BlockCountInduction.q_all DeRhamReciprocity.F.ProductAutomorphyPolarization.emptyProductEqCharacter_holds DeRhamReciprocity.F.ProductAutomorphyPolarization.productSuccSplit_holds
    DeRhamReciprocity.F.ProductAutomorphyPolarization.symProductIrreducibility_holds hTr hSA s p D ι M Y πY (fun _ => 1) (fun t _ => a t) (fun t _ => b t) θ χ wθ aθ k eZ Z
    hF.fdM (fun t => (hBl t).aut) (attached_of_conjSelfDual_attached hAθ) hZ (nodup_of_ind σ _ (nonempty_index_of_rps hF.cosetRepresentatives) hμ) jzY
  have hAz : IsAttachedToUnitaryCuspForm False M ι (wθ + ∑ t, k t) (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) Z Ψz := by
    convert hAz0 using 2
    simp
  obtain ⟨Ψ, hAΨ, -⟩ := (hTr p ι L hF.fdL).2.2.2 N D M I σ eB _ _ Z B Ψz (pos_of_equiv eZ) hF.fdM
    hF.gal hF.cosetRepresentatives hInd hB hAz hμ (irreducible_of_irreducible_cyclotomicTower hIr)
  refine ⟨Ψ, hAΨ, hRg, hIr, ?_⟩
  intro P hP hpP
  exact hGn p s D N ι L M I σ Y (fun _ => 1) θ wθ k eZ eB Z B P hF.fdL hF.fdM hF.gal hF.cosetRepresentatives hP hpP hZ hInd hB hZr
    hY hθ fun i => ⟨fun t => (hBl t).pure _ (GaloisTranslatesOfPrimes.smul_max _ hP) (prime_not_mem_smul_ideal _ hpP),
      (hCP p ι M wθ aθ θ hF.fdM).1 χ hAθ _ (GaloisTranslatesOfPrimes.smul_max _ hP) (prime_not_mem_smul_ideal _ hpP)⟩

end DeRhamRepeatedBlocks
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.IsomorphicLatticeTransfer
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (StBase)

def StIso : Prop := ∀ (p n₀ m₀ : ℕ) [Fact p.Prime] (K : Fld) (R R' S S' : Rep (n₀ * m₀) (Ol p)), Fd K →
  IsRep (Gal K) R → IsRep (Gal K) R' → IsRep (Gal K) S → IsRep (Gal K) S' → Iso (Gal K) (gen R) (gen S) →
  Iso (Gal K) (gen R') (gen S') → StBase (n₀ := n₀) (m := m₀) R' R → StBase (n₀ := n₀) (m := m₀) S' S

end DeRhamReciprocity.DeRhamPotentialAutomorphy.IsomorphicLatticeTransfer
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamLift
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.N.PairWithSeed DeRhamReciprocity.DeRhamPotentialAutomorphy.IsomorphicLatticeTransfer
open SemistableCompatibility (DrW StBase IsWeilDelignePure)

variable {p : ℕ} [Fact p.Prime]

theorem lift (T : SharedTransferHypotheses) (hLY : SemistableCompatibility.T.LiftingWithMonodromyAtP) (ssl : LatticesWithEqualReductions False) (hD : DrL) (hI : StIso) {n₀ m₀ N : ℕ}
    (h : N = n₀ * m₀) (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p) (w : ℤ) (R R' : Rep N (Ol p))
    (π' : Cusp K (Fin N)) (hN : 1 < N) (hK : Fd K) (hMu : ContainsTwoPRootsOfUnity p K) (hY : IsAvoidField K Y) (rR : IsRep (Gal K) R)
    (rR' : IsRep (Gal K) R') (uR : AutomorphyLifting.UnrAe K R) (hA : IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf N) μ' R' π') (hcong : Cong K R R')
    (hsp : RegularElementsSpan₂ K R R') (hmg : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R')
    (dR : DrW K μ R) (reg : DworkFamily.IsRegularHodgeTate N μ) (dR' : DrW K μ' R') (pR' : IsPureOverP ι K w R')
    (hst : StBase (h ▸ R') (h ▸ R)) :
    ∃ (L : Fld) (_ : NumberField L) (e : ℤ) (Ψ : Cusp L (Fin N)), Ext K L Y ∧ IsAttachedToUnitaryCuspForm False L ι e μ R Ψ := by
  subst h
  obtain ⟨S, S', rS, rS', iS, iS', hcg⟩ := ssl p (n₀ * m₀) K (AutomorphyLifting.E.hf (n₀ * m₀)) R R' hK rR rR' (fun f => f.elim) hcong
  have hnm : 0 < n₀ * m₀ := by omega
  have iso := T.isoL p _ ι K R R' S S' hnm rS rS' rR iS iS' hK
  have iso' := T.isoL p _ ι K S' S' R' R' hnm rR' rR' rS' (iso_symm iS') (iso_symm iS') hK
  have hA' : IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf (n₀ * m₀)) μ' S' π' := iso'.2.2.2.2.2.2.2 K False _ _ π' le_rfl hA
  have dS : DrW K μ S := (((hD p ι K hK).1 _ R μ rR dR).2.1 S rS iS).1
  have dS' := ((hD p ι K hK).1 _ R' μ' rR' dR').2.1 S' rS' iS'
  have pS' : IsPureOverP ι K w S' := dS'.2 w pR'
  have stS : StBase (n₀ := n₀) (m := m₀) S' S := hI p n₀ m₀ K R R' S S' hK rR rR' rS rS' iS iS' hst
  obtain ⟨L, hL, e, Ψ, ext, haut⟩ := hLY p n₀ m₀ ι K Y μ μ' S S' π' hN hK hMu hY rS (iso.1 uR) hA' hcg.1
    (iso.2.1 hsp) (fun P hP hp => ⟨iso.2.2.1 P (hmg P hP hp).1, iso.2.2.2.1 P (hmg P hP hp).2⟩) dS reg dS'.1
    (fun P j hP hp hj => by
      obtain ⟨H, -, -, hH⟩ := pS' P hP hp j hj
      exact ⟨H, w, hH⟩) stS
  exact ⟨L, hL, e, Ψ, ext, iso.2.2.2.2.2.2.2 L False e _ Ψ (FieldChainAgreement.chain_le ext.chain) haut⟩

end DeRhamLift
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace PairWithInitialRepProof
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.N.PairWithSeed DeRhamReciprocity.DeRhamPotentialAutomorphy.IsomorphicLatticeTransfer
open SemistableCompatibility (DrW StBase IsWeilDelignePure)

theorem pts (T : SharedTransferHypotheses) (hLY : SemistableCompatibility.T.LiftingWithMonodromyAtP) (ssl : LatticesWithEqualReductions False) (trn : TrN) (hD : DrL) (hI : StIso) : PairWithGivenInitialRep := by
  intro p n m n₀ m₀ _ ι K Y _ μ μ' ν e ρ B A π α h hn hm hK hMu hY rρ uρ dρ hμc hB dB pB hspan hmon hsd hcong
    hnod hst
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have rB : IsRep (Gal K) B := hB.att.1
  have rA : IsRep (Gal K) A := hsd.aut.att.1
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have sp := T.spanT p m n K A ρ B hm0 fK rA rρ rB
  have jd := T.jd1 T.jd0 p m (n + n) K A (repDirectSum ρ B) fK rA sp.2.2.1 hsd.big
  have hdens : Dens K A (repDirectSum ρ B) := jd.1 (by omega)
  have hspT : RegularElementsSpan₂ K (tn ρ A) (tn B A) := sp.2.1 hdens hspan
  have tρ := T.auxiliaryHypothesis₃ p n m K ρ B A hK rρ rB rA
  have tB := T.auxiliaryHypothesis₃ p n m K B B A hK rB rB rA
  have rT : IsRep (Gal K) (tn ρ A) := tρ.1
  have rTB : IsRep (Gal K) (tn B A) := tB.1
  have irrTB : Irr (Gal K) (gen (tn B A)) :=
    (T.spanT p m (n * m) K A (tn B A) (tn B A) hm0 fK rA rTB rTB).2.2.2 (RestrictionAndIsomorphism.isIrreducibleOnCyclotomicTower_of_spans hspT.2)
  have irrA : Irr (Gal K) (gen A) := (T.spanT p m m K A A A hm0 fK rA rA rA).2.2.2 jd.2.2.1
  obtain ⟨Ψ, hΨ, -⟩ := (trn p ι K hK).2.1 n m e _ μ' ν B A π α hn0 hm0 hB (automorphicBlock_of_automorphic hsd.aut)
    (fun j => (hnod j).2) irrTB
  obtain ⟨ν', pA, hν'⟩ := hsd.pcr
  rw [hν' trivial] at pA
  have dA : DrW K ν A := fun P hP hp => (pA P hP hp).2
  have pAp : IsPureOverP ι K (AutomorphyLifting.E.hf (n * m) - e) A :=
    ((hD p ι K hK).1 m A ν rA dA).2.2.2.2.2.1 _ ν α hm0 hsd.aut hsd.sph irrA
  have tenρ := ((hD p ι K hK).1 n ρ μ rρ dρ).2.2.1 m A ν rA dA
  have tenB := ((hD p ι K hK).1 n B μ' rB dB).2.2.1 m A ν rA dA
  have pTB := tenB.2 e _ pB pAp
  have he : e + (AutomorphyLifting.E.hf (n * m) - e) = AutomorphyLifting.E.hf (n * m) := add_sub_cancel _ _
  rw [he] at hΨ pTB
  have isoA := T.isoL p m ι K A A A A hm0 rA rA rA RestrictionAndIsomorphism.iso_refl RestrictionAndIsomorphism.iso_refl hK
  have unrA : AutomorphyLifting.UnrAe K A := isoA.2.2.2.2.2.2.1 _ _ _ hsd.aut
  have h1nm : 1 < n * m := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hm0)
  exact DeRhamLift.lift T hLY ssl hD hI h ι K Y _ _ _ (tn ρ A) (tn B A) Ψ h1nm hK hMu hY rT rTB
    (tρ.2.2.2.1 uρ unrA) hΨ hcong hspT
    (fun P hP hp => ⟨tρ.2.2.1 P (hmon P hP hp).1, (hmon P hP hp).2 m K A le_rfl fK rA (hsd.pure P hP hp)⟩)
    tenρ.1 (isRegularHodgeTate_sumset hμc hsd.aut.reg (fun j => (hnod j).1)) tenB.1 pTB hst

end PairWithInitialRepProof
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamAutomorphyImplicationProof
open RegularReciprocity (W0)

open DworkFamily.St in
theorem deRham_automorphy_implication : DeRhamAutomorphyImplication := by
  intro T fdUp utn p n _ F ι μ ρ Fav hF hz hn hreg hirr hcl hfin hle hst
  have B := T.win.basic
  have fF : FiniteDimensional ℚ F := by
    obtain ⟨_, _⟩ := hF
    infer_instance
  obtain ⟨Fr, fFr, hFFr, stFr, hFr⟩ := B.frattiniAvoid p n F fF ρ hreg.rep
  have gal := B.gal
  have fFF : FiniteDimensional ℚ (Fav ⊔ Fr : Fld) := (gal.1 Fav Fr).2.2.1 hfin fFr
  obtain ⟨M, fM, hM, stM⟩ := ((gal.1 ⊥ (Fav ⊔ Fr)).2.2.2 fFF bot_le).2.2.2
  have bot_all : ∀ s : AbsGaloisRat, s ∈ Gal (⊥ : Fld) := fun s => by
    show s ∈ (⊥ : Fld).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]; trivial
  have hFM : F ≤ M := hle.trans (le_sup_left.trans hM)
  have brF := T.brG p n F fF
  have gM : CharactersWithLocalConditions.GalOver F M := ((brF.2.2.2.1 M).1).2 ⟨hFM, fun s _ x hx => stM s (bot_all s) x hx⟩
  obtain ⟨K, fdK, chK, dK⟩ := fdUp F M hF fM gM
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have hFK := FieldChainAgreement.chain_le chK
  have brK := T.brG p n K fK
  have gMFr : Gal M ≤ Gal Fr := (gal.1 Fr M).1.2 (le_sup_right.trans hM)
  have hKFr : K ⊓ Fr = F := (gal.2.2.2 F Fr K fFr fK hFFr hFK stFr).2 fun g hg => by
    obtain ⟨h, hh, h'⟩ := dK g hg
    exact ⟨h, hh, gMFr h'⟩
  have lift := hFr K fK hFK hKFr
  have irrK : RegularReciprocity.St.IrrInf K ρ := fun V hV => hirr V fun g hg he v hv => by
    obtain ⟨h, hh, e1, e2⟩ := lift g hg
    rw [← e1]
    exact hV h hh (e2.trans he) v hv
  have ops := B.ops p n F ρ fF hreg.rep
  have repK : DworkFamily.St.IsRep K ρ := (ops.2.2.2.2.2 K fK hFK).1
  have geoK : RegularReciprocity.St.RegGeom .dR K μ ρ := RegularReciprocity.regGeom_iff.2
    ⟨T.win.hodge.res p n .dR F K μ ρ fK hFK (RegularReciprocity.regGeom_iff.1 hreg).1, (RegularReciprocity.regGeom_iff.1 hreg).2⟩
  obtain ⟨r, rr, iso⟩ := brK.2.1 ρ repK
  have hMu : ContainsTwoPRootsOfUnity p K := fun z hz' => hFK (hz z hz')
  obtain ⟨unrr, pcr, rg, irrH⟩ := SemistableCompatibility.geoDr T p n μ K ρ r (by omega) fdK geoK irrK rr iso
  have inv : ∀ j, ∀ g ∈ Gal K, μ (j.comp (g : Qb →+* Qb)) = μ j := fun j g hg =>
    ((T.win.hodge.uniq p n .dR .dR K μ μ ρ fK (RegularReciprocity.regGeom_iff.1 geoK).1 (RegularReciprocity.regGeom_iff.1 geoK).1).2 j
      (j.comp (g : Qb →+* Qb)) fun x hx => by
        have hx' : g x = x := (mem_fixingSubgroup_iff _).1 hg x hx
        show j x = j (g x)
        rw [hx']).symm
  have fKM : FiniteDimensional ℚ (K ⊔ M : Fld) := (gal.1 K M).2.2.1 fK fM
  obtain ⟨Y, fY, hY, stY⟩ := ((gal.1 ⊥ (K ⊔ M)).2.2.2 fKM bot_le).2.2.2
  have fkp : FiniteDimensional ℚ (PolarisedDeformation.kp K) := fdK.1.tr.1
  have hkpK : PolarisedDeformation.kp K ≤ K := inf_le_left
  have hKY : K ≤ Y := le_sup_left.trans hY
  have avY : IsAvoidField K Y := ⟨fY, hKY,
    (((T.brG p n _ fkp).2.2.2.1 Y).1).2 ⟨hkpK.trans hKY, fun s _ x hx => stY s (bot_all s) x hx⟩⟩
  have isoK := (B.ops p n K ρ fK repK).2.2.2.2.1 (AutomorphyLiftingStatement.gen r) iso
  obtain ⟨L, e, s, ext, aw⟩ := utn p n ι K Y μ r (by omega) fdK hMu avY rr unrr pcr rg inv irrH
  have fL : FiniteDimensional ℚ L := ext.fd.1.fd
  have hKL := FieldChainAgreement.chain_le ext.chain
  have gLK : Gal L ≤ Gal K := (gal.1 K L).1.2 hKL
  have gYFav : Gal Y ≤ Gal Fav := (gal.1 Fav Y).1.2 (le_sup_left.trans (hM.trans (le_sup_right.trans hY)))
  have gMFav : Gal M ≤ Gal Fav := (gal.1 Fav M).1.2 (le_sup_left.trans hM)
  refine ⟨L, ((T.brG p n L fL).2.2.1 ext.fd).1, ((brF.2.2.2.1 L).2).mp (chK.trans ext.chain), ?_, s, e, ?_, aw.wt,
    fun h => by cases h⟩
  · refine (gal.2.2.2 F Fav L hfin fL hle (hFK.trans hKL) hst).2 fun g hg => ?_
    obtain ⟨h, hh, h1⟩ := dK g hg
    obtain ⟨h', hh', h2⟩ := ext.disj h hh
    refine ⟨h', hh', ?_⟩
    have := (Gal Fav).mul_mem (gYFav h2) (gMFav h1)
    simpa [mul_assoc] using this
  · obtain ⟨Bs, hB⟩ := aw.mt
    refine ⟨Bs, fun P hP hO f hf => ?_⟩
    rw [← (isoK.2.2.2.2.2.2 f⁻¹ (gLK ((Gal L).inv_mem hf.1))).2]
    exact hB P hP hO f hf

end DeRhamAutomorphyImplicationProof
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

theorem coreS_of (hCI : SemistableCompatibility.T.CharacterRatioInfiniteImage) (hReg : SemistableCompatibility.T.CoReg2) (hIrr : SemistableCompatibility.T.CoIrr2) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation)
    (hC : CjL) (hSP : SeparableCharpolyDetector) (hRM : BlockMonomialRegularity) (hSA : SymmetricPowerBlockAlgebra) (hTr : TrN) (hGn : GenericityFromPurityAnyMonodromy) (hCP : AlgebraicCharacterPure) : RepeatedBlockFillerCore :=
  DeRhamRepeatedBlocks.core hCI hReg hIrr h0 h1 hJ hC hSP hRM hSA hTr hGn hCP

theorem pts_of (T : SharedTransferHypotheses) (hLY : SemistableCompatibility.T.LiftingWithMonodromyAtP) (ssl : LatticesWithEqualReductions False) (trn : TrN) (hD : DrL) (hI : IsomorphicLatticeTransfer.StIso) :
    PairWithGivenInitialRep :=
  PairWithInitialRepProof.pts T hLY ssl trn hD hI

theorem deRhamAutomorphyImplication_holds : DeRhamAutomorphyImplication := DeRhamAutomorphyImplicationProof.deRham_automorphy_implication

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.SemistableTypeKroneckerChain
open SemistableCompatibility SemistableCompatibility.RestrictedTypeWeight SemistableCompatibility.TensorRepresentationFamily
variable {p : ℕ} [Fact p.Prime]

theorem kronecker_zero_one_int {n m : ℕ} : reindexedKronecker₂ (0 : Matrix (Fin n) (Fin n) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) = 0 := by
  ext i j; simp [reindexedKronecker₂, Matrix.kroneckerMap]

theorem semistable_type_of_isTen (hS : T.SemistableLocalLaws) {n₀ m : ℕ} {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ}
    {χ : Fin n₀ → Γ p → (Qp p)ˣ} {a : Γ p → Fin n₀ → ℤ} (sC : SSt H C) (iC : IsIntegralRepOn H C) (tC : TyL J H C)
    (hc : PhiModuleTheory.P.Chr H χ a) (ic : IsIntegralRepOn H (dgL χ)) {τ : LRep p (n₀ * m)} (hτ : IsTensorOn Set.univ (dgL χ) C τ) :
    SSt H τ ∧ TyL (reindexedKronecker₂ 1 J) H τ ∧ IsIntegralRepOn H τ := by
  obtain ⟨hN, hD, -, -, -, -, -⟩ := hS p
  have ho : IsOpen (H : Set (Γ p)) := sC.1.1
  have cr : Crys H (dgL χ) := ((PadicHodge.local_admissibility_laws p).diag n₀ H χ ho).1.2 fun l => (hc l).1
  obtain ⟨s0, t0⟩ := semistable_and_type_zero_of_crystalline hN PadicHodge.weilDeligne_laws hD cr
  obtain ⟨s1, t1⟩ := TensorRepresentationFamily.semistable_and_type_tensorRepRight (PadicHodge.local_admissibility_laws p) hN hD ho le_rfl sC tC s0 t0
  rw [kronecker_zero_one_int, zero_add] at t1
  rw [eq_tR hτ]
  exact ⟨s1, t1, fun g hg i j => norm_kro_le_one (ic g hg) (iC g hg) i j⟩

theorem start (hS : T.SemistableLocalLaws) {N : ℕ} {J : Matrix (Fin N) (Fin N) ℤ} {ρ τ : LRep p N} {H : Subgroup (Γ p)}
    (s : SSt H τ) (t : TyL J H τ) (i : IsIntegralRepOn H τ) (h : OrbitConnected J ρ τ) : ∃ H' : Subgroup (Γ p), SSt H' ρ ∧ TyL J H' ρ := by
  obtain ⟨-, -, hR, -⟩ := hS p
  obtain ⟨H', -, s', t', -, -⟩ := hR.wt N J τ ρ H s t i (hR.symm N J ρ τ h)
  exact ⟨H', s', t'⟩

theorem step (hS : T.SemistableLocalLaws) {N : ℕ} {J : Matrix (Fin N) (Fin N) ℤ} {K : Fld} (hK : PolarisedDeformation.Fd K)
    {R S : Rep N (Ol p)} {P : Ideal Zb} {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) (hI : Iso (Gal K) (gen R) (gen S))
    {τ : LRep p N} {H : Subgroup (Γ p)} (s : SSt H τ) (t : TyL J H τ) (i : IsIntegralRepOn H τ)
    (h : OrbitConnected J (localPullbackRep j R) τ) : OrbitConnected J (localPullbackRep j S) τ := by
  obtain ⟨-, -, hR, -⟩ := hS p
  obtain ⟨H0, s0, t0⟩ := start hS s t i h
  obtain ⟨X, hX⟩ := hI
  have : FiniteDimensional ℚ K := hK.1.fd
  have ho : IsOpen ((H0 ⊓ localGaloisComap j K P : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact s0.1.1.inter (LarsenPink.isOpen_localGaloisSubgroup hj K)
  have R0 := localConditions_restrict_subgroup (ρ := localPullbackRep j R) (PadicHodge.local_admissibility_laws p) ho inf_le_left
  have c : AreLatticesInSemistableOfType J (localPullbackRep j R) (localPullbackRep j S) :=
    ⟨_, X, R0.1 s0, R0.2.2.1 _ t0, integral_pullback₅ _ _, integral_pullback₅ _ _, fun γ hγ => hX _ ((LarsenPink.mem_localGaloisSubgroup_iff hj).1 hγ.2)⟩
  exact (hR.symm N J _ _ (Relation.ReflTransGen.single (Or.inl c))).trans h

end DeRhamReciprocity.DeRhamPotentialAutomorphy.SemistableTypeKroneckerChain
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.IsomorphicLatticeTransfer

theorem stIso_of (hS : SemistableCompatibility.T.SemistableLocalLaws) : StIso := by
  intro p n₀ m₀ _ K R R' S S' hK _ _ _ _ hI hI' hB P j hP hp hj
  obtain ⟨H, C, J, G, χ, χ', hC, ht, ht', hrel⟩ := hB P j hP hp hj
  refine ⟨H, C, J, G, χ, χ', hC, ht, ht', fun τ τ' e e' => ?_⟩
  obtain ⟨r1, r2⟩ := hrel τ τ' e e'
  obtain ⟨a, hc, ic, -⟩ := ht
  obtain ⟨a', hc', ic', -⟩ := ht'
  obtain ⟨sC, iC, tC, -⟩ := hC
  obtain ⟨s, t, i⟩ := SemistableTypeKroneckerChain.semistable_type_of_isTen hS sC iC tC hc ic e
  obtain ⟨s', t', i'⟩ := SemistableTypeKroneckerChain.semistable_type_of_isTen hS sC iC tC hc' ic' e'
  exact ⟨SemistableTypeKroneckerChain.step hS hK hj hI s t i r1, SemistableTypeKroneckerChain.step hS hK hj hI' s' t' i' r2⟩

end DeRhamReciprocity.DeRhamPotentialAutomorphy.IsomorphicLatticeTransfer

end
end
