import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.WeightChangeLifting
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.ChangeOfBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PairPurityAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.DecompositionRootsOfUnity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.PolarisedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SymmetricPowerBases
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.TensorClauses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.SL2Triples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p n : ℕ} [Fact p.Prime]
namespace PairWithSeed

theorem iso_symm {H : Subgroup G} {r r' : Rep n (Ql p)} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; simp [mul_assoc]⟩

theorem sumset_card_eq (s t : Multiset ℤ) : (multisetSumset s t).card = s.card * t.card := by
  simp [multisetSumset, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]

theorem isRegularHodgeTate_sumset {m : ℕ} {μ ν : HodgeTateWeightFamily p} (h1 : ∀ j, (μ j).card = n) (h2 : DworkFamily.IsRegularHodgeTate m ν)
    (h3 : ∀ j, (multisetSumset (μ j) (ν j)).Nodup) : DworkFamily.IsRegularHodgeTate (n * m) (fun j => multisetSumset (μ j) (ν j)) := fun j =>
  ⟨h3 j, by rw [sumset_card_eq, h1 j, (h2 j).2]⟩

theorem automorphicBlock_of_automorphic {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    {π : Cusp K (Fin n)} (h : Aut K ι e μ r π) : IsAttachedToUnitaryCuspForm False K ι e μ r π :=
  ⟨h.conjSelfDual₂.1, fun f => f.elim, h.att, h.reg, h.inf⟩

end PairWithSeed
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
open PairWithSeed PairPurityOverP

theorem exists_pair_with_initial_datum (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) : PairWithSeed₂ := by
  intro T liftY ssl trn brkL localPotDiagonalizable₂ p n m _ ι K Y _ μ μ' ν e ρ B A π α hn hm hK hMu hY rρ uρ pρ hμc hB hπs pB qB hspan
    hmon hsd hcong hnod nbρ nbB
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
  obtain ⟨Ψ, hΨ, hΨs⟩ := (trn p ι K hK).2.1 n m e _ μ' ν B A π α hn0 hm0 hB (automorphicBlock_of_automorphic hsd.aut)
    (fun j => (hnod j).2) irrTB
  have irrA : Irr (Gal K) (gen A) := (T.spanT p m m K A A A hm0 fK rA rA rA).2.2.2 jd.2.2.1
  have qT := isPureOverP_tn hL (isPureOverP_of_q (hL p).2.2.2.1 fK qB) (isPureOverP_aut hL hX hK hm0 hsd.aut hsd.sph irrA)
  have he : e + (AutomorphyLifting.E.hf (n * m) - e) = AutomorphyLifting.E.hf (n * m) := add_sub_cancel _ _
  rw [he] at hΨ qT
  have sphΨ : IsSphericalOverP p Ψ := fun P hP hp => hΨs P hP (hπs P hP hp) (hsd.sph P hP hp)
  obtain ⟨S, S', rS, rS', iS, iS', hcg⟩ :=
    ssl p (n * m) K (AutomorphyLifting.E.hf (n * m)) (tn ρ A) (tn B A) hK rT rTB (fun f => f.elim) hcong
  have hnm : 0 < n * m := Nat.mul_pos hn0 hm0
  have iso := T.isoL p (n * m) ι K (tn ρ A) (tn B A) S S' hnm rS rS' rT iS iS' hK
  have iso' := T.isoL p (n * m) ι K S' S' (tn B A) (tn B A) hnm rTB rTB rS' (iso_symm iS') (iso_symm iS') hK
  have hΨ' : IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf (n * m)) (fun j => multisetSumset (μ' j) (ν j)) S' Ψ :=
    iso'.2.2.2.2.2.2.2 K False _ _ Ψ le_rfl hΨ
  have isoA := T.isoL p m ι K A A A A hm0 rA rA rA RestrictionAndIsomorphism.iso_refl RestrictionAndIsomorphism.iso_refl hK
  have unrA : AutomorphyLifting.UnrAe K A := isoA.2.2.2.2.2.2.1 _ _ _ hsd.aut
  obtain ⟨ν', pA, hν'⟩ := hsd.pcr
  rw [hν' trivial] at pA
  have relρ := T.relT p n K ρ ρ μ hK rρ rρ pρ pρ (fun _ _ _ _ _ => Relation.ReflTransGen.refl)
  have relB := T.relT p n K B B μ' hK rB rB pB pB (fun _ _ _ _ _ => Relation.ReflTransGen.refl)
  have pT := (relρ.2.1 m A ν rA pA)
  have pTB := (relB.2.1 m A ν rA pA)
  have pS := (T.relT p (n * m) K (tn ρ A) (tn ρ A) _ hK rT rT pT.1 pT.1 pT.2.2).2.2 S S rS rS iS iS
  have pS' := (T.relT p (n * m) K (tn B A) (tn B A) _ hK rTB rTB pTB.1 pTB.1 pTB.2.2).2.2 S' S' rS' rS' iS' iS'
  have nbS : IsBreakFreeDiagonalisable S := (brkL localPotDiagonalizable₂ T.relT p).2 (n * m) K (tn ρ A) S _ hK rT rS pT.1 iS nbρ
  have nbS' : IsBreakFreeDiagonalisable S' := (brkL localPotDiagonalizable₂ T.relT p).2 (n * m) K (tn B A) S' _ hK rTB rS' pTB.1 iS' nbB
  have h1nm : 1 < n * m := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hm0)
  obtain ⟨L, hLn, e', π2, ext, haut, hsph⟩ := liftY p (n * m) ι K Y (fun j => multisetSumset (μ j) (ν j))
    (fun j => multisetSumset (μ' j) (ν j)) S S' Ψ h1nm hK hMu hY rS (iso.1 (tρ.2.2.2.1 uρ unrA)) hΨ' sphΨ hcg.1
    (iso.2.1 hspT) (fun P hP hp => ⟨iso.2.2.1 P (tρ.2.2.1 P (hmon P hP hp).1),
      iso.2.2.2.1 P ((hmon P hP hp).2 m K A le_rfl fK rA (hsd.pure P hP hp))⟩)
    pS.1 (isRegularHodgeTate_sumset hμc hsd.aut.reg (fun j => (hnod j).1)) pS'.1 nbS nbS' (fun P j hP hp hj => by
      obtain ⟨H, -, -, hH⟩ := isPureOverP_iso (hL p).2.2.2.1 fK ι _ iS' qT P hP hp j hj
      exact ⟨H, _, hH⟩)
  exact ⟨L, hLn, e', π2, ext, iso.2.2.2.2.2.2.2 L False e' _ π2 (FieldChainAgreement.chain_le ext.chain) haut, hsph⟩

end DeRhamReciprocity.N
end
end
section

namespace DeRhamReciprocity.N
namespace PairWithSeedAssembly

theorem all_of (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) : PairWithSeed₂ ∧ PotCrystallineAutomorphyImplication ∧ RankTwoBlockInclusionAndAscent := ⟨exists_pair_with_initial_datum hL hX, potCrystallineAutomorphyImplication_holds, polarisedBlocks_holds⟩

end PairWithSeedAssembly
end DeRhamReciprocity.N

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
namespace DeRhamClosure
def DeRhamBaseChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
  ∀ M', M ≤ M' → Fd M' → DrW M' μ r ∧ ∀ w, IsPureOverP ι M w r → IsPureOverP ι M' w r
def DeRhamOfIso : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
  ∀ r' : Rep m (Ol p), IsRep (Gal M) r' → Iso (Gal M) (gen r) (gen r') → DrW M μ r' ∧ ∀ w, IsPureOverP ι M w r → IsPureOverP ι M w r'
def DeRhamTensor : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
  ∀ (m' : ℕ) (r' : Rep m' (Ol p)) μ', IsRep (Gal M) r' → DrW M μ' r' → DrW M (fun j => multisetSumset (μ j) (μ' j)) (tn r r') ∧
      ∀ w w', IsPureOverP ι M w r → IsPureOverP ι M w' r' → IsPureOverP ι M (w + w') (tn r r')
def DeRhamTwist : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
  ∀ (θ : G → (Ol p)ˣ) (a : (Qb →+* Ql p) → ℤ), IsRep (Gal M) (c1 θ) → DrW M (fun j => {a j}) (c1 θ) →
      DrW M (fun j => (μ j).map (· + a j)) (TensorProductLifting.tw r θ)
def DeRhamConjugate : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
  ∀ s : G, (∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) → DrW M (fun j => μ (j.comp (s : Qb →+* Qb))) (cjR s r)
def DrAut : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
  ∀ e ν (α : Cusp M (Fin m)), 0 < m → Aut M ι e ν r α → IsSphericalOverP p α → Irr (Gal M) (gen r) → IsPureOverP ι M e r
def DeRhamWeightBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
  ∃ C : ℤ, ∀ j, ∀ x ∈ μ j, |x| ≤ C
def DeRhamInduction : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
  ∀ (L : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (N : ℕ) (e : Fin N ≃ I × Fin m) (B : Rep N (Ol p)),
      SplitFieldPair p L M σ B₀ → IsInducedInBasis L M σ e r B → IsRep (Gal L) B → DrW L (inducedWeights σ μ) B ∧ (∀ w, IsPureOverP ι M w r → IsPureOverP ι L w B) ∧
      (0 < m → AutomorphyLifting.UnrAe M r → DworkFamily.IsRegularHodgeTate m μ → (∀ j, (inducedWeights σ μ j).Nodup) → IsIrreducibleOnCyclotomicTower M r → IsIrreducibleOnCyclotomicTower L B)
def DeRhamSymPower : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (k : ℕ) (a b : ℤ) (Y : Rep 2 (Ol p)) (S : Rep (k + 1) (Ol p)), IsRep (Gal M) Y → IsSym k (Gal M) Y S →
    IsRep (Gal M) S → DrW M (fun _ => {a, b}) Y → DrW M (fun _ => symPowerWeights k a b) S
def DeRhamSymProduct : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  ∀ (s D : ℕ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)) (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ) (Y : Fin s → Rep 2 (Ol p))
    (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)) (U : Fin s → Set (Ideal Zb)) (a b : Fin s → ℤ)
    (π : Fin s → Cusp M (Fin 2)), Aut M ι wθ (fun j => {aθ j}) (c1 θ) χ → IsSphericalOverP p χ → IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ) →
    (∀ t, RankTwoBlockWithMonodromy ι M (U t) (a t) (b t) (Y t) (π t)) → IsRep (Gal M) Z → IsPrd (Gal M) θ Y k e Z →
    DrW M (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) Z ∧ IsPureOverP ι M (wθ + ∑ t, k t) Z
theorem deRhamProperties_of_clauses (h0 : DeRhamBaseChange) (h1 : DeRhamOfIso) (h2 : DeRhamTensor) (h3 : DeRhamTwist) (h4 : DeRhamConjugate) (h5 : DrAut) (h6 : DeRhamWeightBound) (h7 : DeRhamInduction) (h8 : DeRhamSymPower) (h9 : DeRhamSymProduct) : DrL := by
  intro p _ ι M _ hM
  exact ⟨fun m r μ hr hd => ⟨h0 p ι M hM m r μ hr hd, h1 p ι M hM m r μ hr hd, h2 p ι M hM m r μ hr hd,
    h3 p ι M hM m r μ hr hd, h4 p ι M hM m r μ hr hd, h5 p ι M hM m r μ hr hd, h6 p ι M hM m r μ hr hd,
    h7 p ι M hM m r μ hr hd⟩, h8 p ι M hM, h9 p ι M hM⟩
end DeRhamClosure
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
namespace DeRhamClosure
namespace DeRhamTensorWeights
variable {p : ℕ} [Fact p.Prime]

theorem deRham_tensor_sumM {M : Fld} {P : Ideal Zb} {m m' : ℕ} {r : Rep m (Ol p)} {r' : Rep m' (Ol p)} {μ μ' : HodgeTateWeightFamily p}
    (hd : PadicHodge.deRhamWithHodgeTateWeights m p M P r μ) (hd' : PadicHodge.deRhamWithHodgeTateWeights m' p M P r' μ') :
    PadicHodge.deRhamWithHodgeTateWeights (m * m') p M P (tn r r') (fun j => multisetSumset (μ j) (μ' j)) := by
  refine PadicHodge.dR_of_forall_deR_hasHT hd.1.at fun j hj => ?_
  have e : ∀ g ∈ PadicHodge.localGaloisComap j M P, (PadicHodge.localPullbackRep j (tn r r') g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((PadicHodge.localPullbackRep j r g).val ⊗ₖ (PadicHodge.localPullbackRep j r' g).val) := fun g _ => JordanTypeClauses.NilpotentExpTrivial.generic_tensor_val_eq_reindex_kronecker r r' (PadicHodge.res j g)
  have T := (PadicHodge.local_admissibility_laws p).tens m m' _ _ _ _ e
  have a := hd.2 j hj
  have a' := hd'.2 j hj
  exact ⟨T.2.1 a.1 a'.1, (T.2.2 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ a.1) ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ a'.1)).2 1 _ _ a.2 a'.2⟩

theorem deRhamWeights_tensor {M : Fld} {m m' : ℕ} {r : Rep m (Ol p)} {r' : Rep m' (Ol p)} {μ μ' : HodgeTateWeightFamily p}
    (h : DrW M μ r) (h' : DrW M μ' r') : DrW M (fun j => multisetSumset (μ j) (μ' j)) (tn r r') :=
  fun P hP hpP => deRham_tensor_sumM (h P hP hpP) (h' P hP hpP)

end DeRhamTensorWeights

theorem deRhamSymPower_holds : DeRhamSymPower := fun p _ _ M _ _ k a b Y S _ hS hSr hW P hP hpP => by
  have hd := hW P hP hpP
  exact PadicHodge.dR_of_forall_deR_hasHT hd.1.at fun j hj => InducedRepProperties.SymPowerLocalRep.loc_sym (InducedRepProperties.SymPowerLocalRep.isRepL_loc hj hd.1.1 le_rfl hSr)
    (fun g hg => InducedRepProperties.SymPowerLocalRep.gen_sym (hS _ hg.2)) (hd.2 j hj).1 (hd.2 j hj).2

end DeRhamClosure
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
namespace DeRhamClosure
namespace PurityTensor
variable {p : ℕ} [Fact p.Prime]

theorem pure_le (hP : SemistableCompatibility.T.PurityLaws p) {ι : Ql p ≃+* ℂ} {w : ℤ} {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    (h : IsWeilDelignePure ι w H ρ) (le : H' ≤ H) (o : IsOpen (H' : Set (PadicHodge.Γ p))) : IsWeilDelignePure ι w H' ρ :=
  ((hP.res ι w n H H' ρ ρ 1 1 o (fun g hg => by simpa using le hg) (fun g _ => by simp)).1 h)

theorem isPureOverP_tn (hL : SemistableCompatibility.T.SemistableLocalLaws) {ι : Ql p ≃+* ℂ} {M : Fld} {m m' : ℕ} {r : Rep m (Ol p)} {r' : Rep m' (Ol p)}
    {w w' : ℤ} (h : IsPureOverP ι M w r) (h' : IsPureOverP ι M w' r') : IsPureOverP ι M (w + w') (tn r r') := by
  intro P hP hpP j hj
  obtain ⟨H, hH, oH, pH⟩ := h P hP hpP j hj
  obtain ⟨H', -, oH', pH'⟩ := h' P hP hpP j hj
  have o : IsOpen ((H ⊓ H' : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact oH.inter oH'
  refine ⟨H ⊓ H', inf_le_left.trans hH, o, SemistableCompatibility.pureTensorProduct_of_weilDeligneLaws (hL p).2.1 ι w w' m m' (H ⊓ H') _ _ _ ?_
    (pure_le (hL p).2.2.2.1 pH inf_le_left o) (pure_le (hL p).2.2.2.1 pH' inf_le_right o)⟩
  intro g _
  exact JordanTypeClauses.NilpotentExpTrivial.generic_tensor_val_eq_reindex_kronecker r r' (PadicHodge.res j g)

end PurityTensor

theorem deRhamTensor_of (hL : SemistableCompatibility.T.SemistableLocalLaws) : DeRhamTensor := fun p _ ι M _ _ m r μ _ hd m' r' μ' _ hd' =>
  ⟨DeRhamTensorWeights.deRhamWeights_tensor hd hd', fun _ _ h h' => PurityTensor.isPureOverP_tn hL h h'⟩

end DeRhamClosure
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace SymProductPurity
open SemistableCompatibility (IsWeilDelignePure)

def SymProductIsPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (s D : ℕ) (k : Fin s → ℕ)
  (e : Fin D ≃ ∀ t, Fin (k t + 1)) (K : Subgroup (PadicHodge.Γ p)) (χ : PadicHodge.LRep p 1) (y : Fin s → PadicHodge.LRep p 2)
  (τ : PadicHodge.LRep p D) (w₀ : ℤ) (w : Fin s → ℤ), IsOpen (K : Set (PadicHodge.Γ p)) → IsWeilDelignePure ι w₀ K χ →
  (∀ t, IsWeilDelignePure ι (w t) K (y t)) →
  (∀ g ∈ K, (τ g).val = (χ g).val 0 0 • DeRhamReciprocity.N.InducedRepProperties.SymTensorMatrix.prM k e (fun t => (y t g).val)) →
  IsWeilDelignePure ι (w₀ + ∑ t, (k t : ℤ) * w t) K τ

end SymProductPurity
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open DeRhamReciprocity.N.InducedRepProperties.SymTensorMatrix
namespace DeRhamClosure
namespace RankOneIrreducible
variable {p : ℕ} [Fact p.Prime]

theorem sub_one {A : Type} [Field A] (V : Submodule A (Fin 1 → A)) : V = ⊥ ∨ V = ⊤ := by
  rcases eq_or_ne V ⊥ with h | h
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff V).1 h
    have h0 : x 0 ≠ 0 := fun h0 => hx0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
    rw [eq_top_iff]
    intro y _
    have e : y = (y 0 / x 0) • x := funext fun i => by rw [Subsingleton.elim i 0]; simp [h0]
    rw [e]
    exact V.smul_mem _ hx

theorem irr_one (H : Subgroup G) (r : Rep 1 (Ql p)) : Irr H r := fun V _ => sub_one V

end RankOneIrreducible

theorem deRhamSymProduct_of_pure (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) (hPP : SymProductPurity.SymProductIsPure) : DeRhamSymProduct := by
  intro p _ ι M _ hM s D θ χ wθ aθ Y k e Z U a b π haut hsph hpcr hblk hZ hPr
  refine ⟨fun P hP hpP => ?_, fun P hP hpP j hj => ?_⟩
  · have hdθ := (hpcr P hP hpP).2
    have e' : ∀ (j : Qb →+* Ql p), ∀ g ∈ PadicHodge.localGaloisComap j M P, (PadicHodge.localPullbackRep j Z g).val =
        (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 θ) g).val 0 0 • prM k e (fun t => (PadicHodge.localPullbackRep j (Y t) g).val) :=
      fun j g hg => InducedRepProperties.SymProductWeights.generic_product_val_eq_smul hPr hg.2
    refine PadicHodge.dR_of_forall_deR_hasHT hdθ.1.at fun j hj => ?_
    have hZL := InducedRepProperties.SymPowerLocalRep.isRepL_loc hj hdθ.1.1 le_rfl hZ
    have hdY : ∀ t, PadicHodge.deRhamWithHodgeTateWeights 2 p M P (Y t) fun _ => {a t, b t} := fun t => (hblk t).dr P hP hpP
    refine ⟨⟨hZL, InducedRepProperties.SymProductAdmissibleBasis.admissible_twisted_symProduct k e _ (e' j) (fun t => ((hdY t).2 j hj).1.2) (hdθ.2 j hj).1.2⟩, ?_⟩
    choose d hd0 hd1 hdb using fun t => InducedRepProperties.SymProductWeights.exists_hodgeTateBasis_of_weights_pair ((hdY t).2 j hj).1 ((hdY t).2 j hj).2
    obtain ⟨c', hc', hb'⟩ := PadicHodge.W.exists_hodgeTateBasis_of_isHodgeTateLocal ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hdθ.2 j hj).1) (hdθ.2 j hj).2
    rw [InducedRepProperties.TwistEigenbasis.one_cases hc'] at hb'
    have := (InducedRepProperties.SymProductAdmissibleBasis.hodgeTateBasis_twisted_symProduct k e hZL.1 (e' j) hdb hb').has hZL
    simp only [hd0, hd1] at this
    rwa [InducedRepProperties.SymProductWeights.weights_eq_symmetricProductWeights] at this
  · obtain ⟨Hθ, hHθ, h0⟩ := hX p 1 ι M wθ (fun j => {aθ j}) (PolarisedDeformation.c1 θ) χ one_pos hM haut
      (RankOneIrreducible.irr_one _ _) P hP hpP (hsph P hP hpP) j hj
    have pθ := (hL p).2.2.2.1.of0 ι wθ 1 Hθ _ h0
    have oθ : IsOpen (Hθ : Set (PadicHodge.Γ p)) := by
      obtain ⟨R, hW, -⟩ := h0
      obtain ⟨H', -, hO, hle, -⟩ := hW.2
      exact Subgroup.isOpen_mono hle hO
    have hY : ∀ t, ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧
        IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j (Y t)) := fun t => by
      obtain ⟨H, h1, h2, h3, -⟩ := (hblk t).pure_over_p P hP hpP j hj
      exact ⟨H, h1, h2, h3⟩
    choose HY _hYle oY pY using hY
    let K : Subgroup (PadicHodge.Γ p) := Hθ ⊓ ⨅ t, HY t
    have oK : IsOpen (K : Set (PadicHodge.Γ p)) := by
      change IsOpen ((Hθ : Set (PadicHodge.Γ p)) ∩ ((⨅ t, HY t : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)))
      rw [Subgroup.coe_iInf]
      exact oθ.inter (isOpen_iInter_of_finite oY)
    have hPur := hPP p ι s D k e K (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 θ)) (fun t => PadicHodge.localPullbackRep j (Y t)) (PadicHodge.localPullbackRep j Z) wθ
      (fun _ => 1) oK (PurityTensor.pure_le (hL p).2.2.2.1 pθ inf_le_left oK)
      (fun t => PurityTensor.pure_le (hL p).2.2.2.1 (pY t) (inf_le_right.trans (iInf_le _ t)) oK)
      (fun g hg => InducedRepProperties.SymProductWeights.generic_product_val_eq_smul hPr (hHθ hg.1).2)
    refine ⟨K, inf_le_left.trans hHθ, oK, ?_⟩
    convert hPur using 2
    simp
end DeRhamClosure
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
