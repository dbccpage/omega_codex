import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.GenericityStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.ParahoricGenericity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.RepeatedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Substatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Untensoring
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.GenericityOfLifts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.StabiliserLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.AvoidedField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.WeightBounds
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.GridArithmetic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedData
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP.GenericityFieldClass

open DworkFamily.St in
theorem cls_of_fd (k : RegularReciprocity.St.Kind) (𝒞 : RegularReciprocity.Cls) (T : SharedTransferHypotheses) (fdUp : FdUp) (up : 𝒞.Up) (h : GenericForLattices k 𝒞) : GenericForClass k 𝒞 := by
  intro p _ n F ι μ ρ x hF hz hn hreg hirr hcl hx hp
  have B := T.win.basic
  have fF : FiniteDimensional ℚ F := by
    obtain ⟨_, _⟩ := hF
    infer_instance
  obtain ⟨Fr, fFr, hFFr, stFr, hFr⟩ := B.frattiniAvoid p n F fF ρ hreg.rep
  have gal := B.gal
  obtain ⟨M, fM, hM, stM⟩ := ((gal.1 ⊥ Fr).2.2.2 fFr bot_le).2.2.2
  have bot_all : ∀ s : AbsGaloisRat, s ∈ Gal (⊥ : Fld) := fun s => by
    show s ∈ (⊥ : Fld).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]; trivial
  have hFM : F ≤ M := hFFr.trans hM
  have brF := T.brG p n F fF
  have gM : CharactersWithLocalConditions.GalOver F M := ((brF.2.2.2.1 M).1).2 ⟨hFM, fun s _ x hx => stM s (bot_all s) x hx⟩
  obtain ⟨K, fdK, chK, dK⟩ := fdUp F M hF fM gM
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have hFK := FieldChainAgreement.chain_le chK
  have brK := T.brG p n K fK
  have gMFr : Gal M ≤ Gal Fr := (gal.1 Fr M).1.2 hM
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
  have geoK : RegularReciprocity.St.RegGeom k K μ ρ := RegularReciprocity.regGeom_iff.2
    ⟨T.win.hodge.res p n k F K μ ρ fK hFK (RegularReciprocity.regGeom_iff.1 hreg).1, (RegularReciprocity.regGeom_iff.1 hreg).2⟩
  have niceF : RegularReciprocity.Nice F := ((B.cm.2.2.2.2 F fF).2.2.1.mp hF).1
  have niceK : RegularReciprocity.Nice K := ((B.cm.2.2.2.2 K fK).2.2.1.mp (brK.2.2.1 fdK).1).1
  have cK : 𝒞 p n ι μ K ρ := up p n ι μ F K ρ niceF niceK hFK hcl
  obtain ⟨r, rr, iso⟩ := brK.2.1 ρ repK
  have hMu : ContainsTwoPRootsOfUnity p K := fun z hz' => hFK (hz z hz')
  exact GenericityDescent.local_generic_of_isGenericAt x (hx.le.trans hFK) iso
    (h p n ι μ K ρ r x.P (by omega) fdK hMu geoK irrK cK rr iso x.max hp)

theorem fd_of_fil (k : RegularReciprocity.St.Kind) (𝒞 : RegularReciprocity.Cls) (b : Prop) (kit : AvoidFieldsAndWitnesses) (fil : FilC k 𝒞 potCrystallineLocalTheory b) (gn : NormFunctor.C.FillerGenericity) :
    GenericForLattices k 𝒞 := by
  intro p n _ ι μ K ρ r P hn hK hMu geo irr cl rr iso hP hp
  obtain ⟨e, -, out⟩ := fil p n ι μ K ρ r hn hK hMu geo irr cl rr iso
  obtain ⟨Y, av, -⟩ := kit.1 K K hK hK.1.fd
  obtain ⟨c, L, M, _, _, σ, θ, a, χ, W, ν, B, π, hc, eL, -, -, mt, -⟩ := out Y av
  have le := FieldChainAgreement.chain_le eL.chain
  exact GenericityDescent.isGenericAt_of_le le (GenericityDescent.isGenericAt_left_of_tensor hc (gn p (n * c) ι L _ _ B π P
    (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hc)) eL.fd (fun z hz => le (hMu z hz)) mt hP hp))

end DeRhamReciprocity.GenericityAwayFromP.GenericityFieldClass
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace RegularReciprocity.GenericityFromLifting
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity
def LiftingGenericAtPlace : Prop := ∀ (p n₀ m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
  (R R' : Rep (n₀ * m) (Ol p)) (π' : Cusp K (Fin (n₀ * m))) (P₀ : Ideal Zb), 1 < n₀ * m → Fd K → ContainsTwoPRootsOfUnity p K → IsRep (Gal K) R →
  AutomorphyLifting.UnrAe K R → IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf (n₀ * m)) μ' R' π' → (∀ g ∈ Gal K, red R g = red R' g) → RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R') →
  SemistableCompatibility.DrW K μ R → DworkFamily.IsRegularHodgeTate (n₀ * m) μ → SemistableCompatibility.DrW K μ' R' →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H w, SemistableCompatibility.IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) → SemistableCompatibility.StBase R' R →
  P₀.IsMaximal → (p : Zb) ∉ P₀ → NormFunctor.IsGenericAt K P₀ R
end RegularReciprocity.GenericityFromLifting
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace RegularReciprocity.GenericityFromLifting
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.N.PairWithSeed DeRhamReciprocity.DeRhamPotentialAutomorphy.IsomorphicLatticeTransfer
open SemistableCompatibility (DrW StBase IsWeilDelignePure)

section
variable {p : ℕ} [Fact p.Prime]

theorem isGenericAt_of_lifting (T : SharedTransferHypotheses) (hLY : LiftingGenericAtPlace) (ssl : LatticesWithEqualReductions False) (hD : DrL) (hI : StIso) {n₀ m₀ N : ℕ}
    (h : N = n₀ * m₀) (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p) (w : ℤ) (R R' : Rep N (Ol p))
    (π' : Cusp K (Fin N)) (hN : 1 < N) (hK : Fd K) (hMu : ContainsTwoPRootsOfUnity p K) (rR : IsRep (Gal K) R)
    (rR' : IsRep (Gal K) R') (uR : AutomorphyLifting.UnrAe K R) (hA : IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf N) μ' R' π') (hcong : Cong K R R')
    (hsp : RegularElementsSpan₂ K R R') (hmg : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R')
    (dR : DrW K μ R) (reg : DworkFamily.IsRegularHodgeTate N μ) (dR' : DrW K μ' R') (pR' : IsPureOverP ι K w R')
    (hst : StBase (h ▸ R') (h ▸ R)) (P₀ : Ideal Zb) (hP₀ : P₀.IsMaximal) (hp₀ : (p : Zb) ∉ P₀) :
    NormFunctor.IsGenericAt K P₀ R := by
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
  have gn := hLY p n₀ m₀ ι K μ μ' S S' π' P₀ hN hK hMu rS (iso.1 uR) hA' hcg.1
    (iso.2.1 hsp) (fun P hP hp => ⟨iso.2.2.1 P (hmg P hP hp).1, iso.2.2.2.1 P (hmg P hP hp).2⟩) dS reg dS'.1
    (fun P j hP hp hj => by
      obtain ⟨H, -, -, hH⟩ := pS' P hP hp j hj
      exact ⟨H, w, hH⟩) stS hP₀ hp₀
  exact DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.isGenericAt_of_iso iS gn

end

def PotentialTensorGenericAtPlace : Prop := ∀ (p n m n₀ m₀ : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ μ' ν : HodgeTateWeightFamily p) (e : ℤ)
  (ρ B : Rep n (Ol p)) (A : Rep m (Ol p)) (π : Cusp K (Fin n)) (α : Cusp K (Fin m)) (h : n * m = n₀ * m₀) (P₀ : Ideal Zb),
  1 < n → 2 * n + 1 < m → Fd K → ContainsTwoPRootsOfUnity p K → IsRep (Gal K) ρ → AutomorphyLifting.UnrAe K ρ → DrW K μ ρ → (∀ j, (μ j).card = n) →
  IsAttachedToUnitaryCuspForm False K ι e μ' B π → DrW K μ' B → IsPureOverP ι K e B → RegularElementsSpan₂ K ρ B →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P ρ B ∧ IsGenericAfterTensoring ι K P B) →
  IsInitialAutomorphicRep True K ι (AutomorphyLifting.E.hf (n * m) - e) ν A α → Cong K (tn ρ A) (tn B A) →
  (∀ j, (pairwiseSums (μ j) (ν j)).Nodup ∧ (pairwiseSums (μ' j) (ν j)).Nodup) → StBase (h ▸ tn B A) (h ▸ tn ρ A) →
  P₀.IsMaximal → (p : Zb) ∉ P₀ → NormFunctor.IsGenericAt K P₀ ρ

theorem potentialTensorGenericAtPlace_of_lifting (T : SharedTransferHypotheses) (hLY : LiftingGenericAtPlace) (ssl : LatticesWithEqualReductions False) (trn : TrN) (hD : DrL) (hI : StIso) : PotentialTensorGenericAtPlace := by
  intro p n m n₀ m₀ _ ι K _ μ μ' ν e ρ B A π α h P₀ hn hm hK hMu rρ uρ dρ hμc hB dB pB hspan hmon hsd hcong
    hnod hst hP₀ hp₀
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
  exact DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.isGenericAt_left_of_tensor hm0 <| isGenericAt_of_lifting T hLY ssl hD hI h ι K _ _ _ (tn ρ A) (tn B A) Ψ h1nm hK hMu rT rTB
    (tρ.2.2.2.1 uρ unrA) hΨ hcong hspT
    (fun P hP hp => ⟨tρ.2.2.1 P (hmon P hP hp).1, (hmon P hP hp).2 m K A le_rfl fK rA (hsd.pure P hP hp)⟩)
    tenρ.1 (isRegularHodgeTate_sumset hμc hsd.aut.reg (fun j => (hnod j).1)) tenB.1 pTB hst P₀ hP₀ hp₀

end RegularReciprocity.GenericityFromLifting
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace RegularReciprocity.GenericityFromLifting
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem indR_reindex_equiv {A I I' : Type} [CommRing A] {N d : ℕ} {L M : Fld} {σ : I → G} (ε : I' ≃ I)
    {e : Fin N ≃ I × Fin d} {Z : Rep d A} {B : Rep N A} (h : IsInducedInBasis L M σ e Z B) :
    IsInducedInBasis L M (σ ∘ ε) (e.trans (Equiv.prodCongr ε.symm (Equiv.refl _))) Z B := by
  intro g hg s t
  simpa using h g hg s t

theorem fd_all (i : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) (gd : SemistableCompatibility.T.RegularDeRhamDictionary) (fu : DeRhamReciprocity.DeRhamPotentialAutomorphy.FrUp) (fx : DeRhamReciprocity.DeRhamPotentialAutomorphy.FrEx) (xl : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamAuxiliaryInduction) (pre : DeRhamInducedPairPreparation.OneFillerPreparation)
    (hY : DeRhamUntensorStatements.IuY) (pt : PotentialTensorGenericAtPlace) (gi : DeRhamReciprocity.GenericityAwayFromP.GenericOfInduced) (𝒞 : RegularReciprocity.Cls) : DeRhamReciprocity.GenericityAwayFromP.GenericForLattices .dR 𝒞 := by
  intro p n _ ι μ K ρ r P hn hK hMu geo irr _ rr iso hP hp
  have T := i.old.sharedTransfer
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨unr, dr, rg, irrH⟩ := gd T p n μ K ρ r hn hK geo irr rr iso
  have inv : ∀ j, ∀ g ∈ Gal K, μ (j.comp (g : Qb →+* Qb)) = μ j := fun j g hg =>
    ((T.win.hodge.uniq p n .dR .dR K μ μ ρ fK (RegularReciprocity.regGeom_iff.1 geo).1 (RegularReciprocity.regGeom_iff.1 geo).1).2 j
      (j.comp (g : Qb →+* Qb)) fun x hx => by
        have hx' : g x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx
        show j x = j (g x)
        rw [hx']).symm
  obtain ⟨Y, av, -⟩ := T.avoidFieldsTransfer.1 K K hK fK
  obtain ⟨Y₀, av₀, H, -⟩ := hY T p n K Y μ r hn hK av rr unr dr rg inv irrH
  obtain ⟨D, L, M₁, M, _, _, σ₁, σ₂, fr⟩ := fx p n ι K Y₀ r μ hn hK hMu av₀ rr unr dr
  obtain ⟨Y', av', -⟩ := T.avoidFieldsTransfer.1 L L fr.fl1.fdL fr.fl1.fdL.1.fd
  obtain ⟨L₂, _, _, _, σ₁₂, σ₂₂, Q, -, -, fr₂, ps, -⟩ := pre i fu xl p n ι K Y₀ Y' μ r D L M₁ M σ₁ σ₂ 0 Empty
    (fun x => x.elim) (fun x => x.elim) H fr av' (fun x => x.elim)
  obtain ⟨π, hπ⟩ := ps.autB
  obtain ⟨α, hα⟩ := ps.sd
  obtain ⟨h, hst⟩ := ps.st
  have gn := pt p Q.N Q.m Q.n₀ Q.m₀ ι L₂ Q.μρ Q.μB Q.νA Q.eB Q.ρ Q.B Q.A π α h P ps.n1 ps.m2 fr₂.fl1.fdL
    fr₂.fl1.mu ps.rep ps.unr ps.dr ps.card hπ ps.drB ps.secondBlockPure ps.span ps.mon hα ps.cong ps.nod hst hP hp
  have le := FieldChainAgreement.chain_le fr₂.extL.chain
  have r₂ : IsRep (Gal L₂) r := ⟨fun a ha b hb => rr.1 a (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti le ha) b (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti le hb),
    rr.2.mono (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti le)⟩
  have ε : Fin (D.c * (2 * (D.c * D.rk))) ≃ DeRhamInducedPairPreparation.InductionIndex D := finProdFinEquiv.symm
  exact DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.isGenericAt_of_le le (gi p n Q.d (D.c * (2 * (D.c * D.rk))) Q.N L₂ (M ⊔ L₂) (prG σ₁₂ σ₂₂ ∘ ε)
    (Q.eN.trans (Equiv.prodCongr ε.symm (Equiv.refl _))) r Q.X Q.ρ P (by have := ps.n1; omega)
    (fun x => fr₂.fl2.cosetRepresentatives.1 (ε x)) r₂ (indR_reindex_equiv ε ps.ind) gn)

end RegularReciprocity.GenericityFromLifting
end
end
section

noncomputable section
namespace RegularReciprocity.GenericityFromLifting
open DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem genericForClass_of (i : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) (gd : SemistableCompatibility.T.RegularDeRhamDictionary) (f : DeRhamReciprocity.FdUp) (h0 : FrUpOf) (h1 : FrExOf) (h2 : XLoopOf)
    (pre : DeRhamInducedPairPreparation.OneFillerPreparation) (hY : DeRhamUntensorStatements.IuY) (hI : IsomorphicLatticeTransfer.StIso) (gi : DeRhamReciprocity.GenericityAwayFromP.GenericOfInduced) (up : RegularReciprocity.clsAll.Up) (lift : LiftingGenericAtPlace) :
    DeRhamReciprocity.GenericityAwayFromP.GenericForClass .dR RegularReciprocity.clsAll :=
  DeRhamReciprocity.GenericityAwayFromP.GenericityFieldClass.cls_of_fd .dR RegularReciprocity.clsAll i.old.sharedTransfer f up
    (fd_all i gd (h0 i) (h1 i) (h2 i (h0 i)) pre hY (potentialTensorGenericAtPlace_of_lifting i.old.sharedTransfer lift i.old.ssl i.old.transferHypothesis i.drL hI) gi RegularReciprocity.clsAll)

theorem genericity_deRham_of_inputs (i : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) (gd : SemistableCompatibility.T.RegularDeRhamDictionary) (f : DeRhamReciprocity.FdUp) (h0 : FrUpOf) (h1 : FrExOf) (h2 : XLoopOf)
    (pre : DeRhamInducedPairPreparation.OneFillerPreparation) (hY : DeRhamUntensorStatements.IuY) (hI : IsomorphicLatticeTransfer.StIso) (gi : DeRhamReciprocity.GenericityAwayFromP.GenericOfInduced) (up : RegularReciprocity.clsAll.Up) (lift : LiftingGenericAtPlace) :
    RegularReciprocity.LocalGlobal₂.GnC .dR :=
  fun p _ n F ι μ ρ x hF hz hn hreg hirr _ hx hp =>
    genericForClass_of i gd f h0 h1 h2 pre hY hI gi up lift p n F ι μ ρ x hF hz hn hreg hirr trivial hx hp

end RegularReciprocity.GenericityFromLifting
end
end
section

noncomputable section
namespace RegularReciprocity.GenericityFromLifting
open DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem genericity_deRham_of_laws (i : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) (f : DeRhamReciprocity.FdUp) (h0 : FrUpOf) (h1 : FrExOf) (h2 : XLoopOf) (lift : LiftingGenericAtPlace) :
    RegularReciprocity.LocalGlobal₂.GnC .dR :=
  genericity_deRham_of_inputs i SemistableCompatibility.geoDr f h0 h1 h2 DeRhamInducedPairPreparation.oneFillerPreparation_holds DeRhamUntensorAvoidance.iuY_holds (IsomorphicLatticeTransfer.stIso_of i.locS) DeRhamReciprocity.GenericityAwayFromP.genericOfInduced_holds
    (RegularReciprocity.clsUp i.old.sharedTransfer.win.basic).2.2.1 lift

theorem genericity_deRham_of_liftingGenericAtPlace (i : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) (lift : LiftingGenericAtPlace) : RegularReciprocity.LocalGlobal₂.GnC .dR :=
  genericity_deRham_of_laws i DeRhamReciprocity.fdUp_holds frUpOf_holds (frExOf_of DeRhamBaseFrame.baseFrameExists_holds) (xLoopOf_of DeRhamExtensionStep.xStepF_holds) lift

end RegularReciprocity.GenericityFromLifting

end
end
