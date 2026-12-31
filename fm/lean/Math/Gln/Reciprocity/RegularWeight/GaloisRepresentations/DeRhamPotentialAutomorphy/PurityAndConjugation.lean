import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PairConstruction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.StableEigenlines
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SymmetricPowerBases
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.ProductPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedMatrices
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.JordanTypeAtP
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
namespace DeRhamAutomorphicConjugate

theorem drAut_of (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) : DeRhamClosure.DrAut := by
  intro p _ ι M _ hM m r μ hr hd e ν α hm ha hs hi P hP hp j hj
  obtain ⟨H, hH, h0⟩ := hX p m ι M e ν r α hm hM ha hi P hP hp (hs P hP hp) j hj
  refine ⟨H, hH, ?_, (hL p).2.2.2.1.of0 ι e m H _ h0⟩
  obtain ⟨R, hW, -⟩ := h0
  obtain ⟨H', -, hO, hle, -⟩ := hW.2
  exact Subgroup.isOpen_mono hle hO

theorem deRhamConjugate_holds : DeRhamClosure.DeRhamConjugate := by
  intro p _ ι M _ hM m r μ hr hd s hs
  exact SemistableCompatibility.DeRhamWeightConjugate.deRhamWeights_conjRep hs hd

end DeRhamAutomorphicConjugate
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped TensorProduct Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.W

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamTwistProof
open DeRhamReciprocity.N.InducedRepProperties

theorem deRhamTwist_of : DeRhamClosure.DeRhamTwist := by
  intro p _ ι M _ hM m r μ hr hW θ a hθ hWθ P hP hpP
  have hd := hW P hP hpP
  have hdθ := hWθ P hP hpP
  have hT := TwistCrystalline.isRep_tw hr hθ
  have e : ∀ (j : Qb →+* Ql p) (k : Fld) (g : Γ p), g ∈ localGaloisComap j k P →
      (localPullbackRep j (TensorProductLifting.tw r θ) g).val = (localPullbackRep j (PolarisedDeformation.c1 θ) g).val 0 0 • (localPullbackRep j r g).val :=
    fun j k g _ => TwistCrystalline.gen_tw r θ _
  refine dR_of_forall_deR_hasHT hd.1.at fun j hj => ?_
  have hTL := SymPowerLocalRep.isRepL_loc hj hd.1.1 le_rfl hT
  refine ⟨⟨hTL, TwistEigenbasis.adm_tw _ (e j M) (hd.2 j hj).1.2 (hdθ.2 j hj).1.2⟩, ?_⟩
  obtain ⟨c, hc, hb⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hd.2 j hj).1) (hd.2 j hj).2
  obtain ⟨c', hc', hb'⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hdθ.2 j hj).1) (hdθ.2 j hj).2
  rw [TwistEigenbasis.one_cases hc'] at hb'
  have := (TwistEigenbasis.hodgeTateBasis_twist hTL.1 (e j M) hb hb').has hTL
  rwa [TwistEigenbasis.map_univ_add_const, hc] at this

end DeRhamTwistProof
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW)
namespace DeRhamBoundProof

theorem isHom_gen {p m : ℕ} [Fact p.Prime] {M : Fld} {r : Rep m (Ol p)} (hr : IsRep (Gal M) r) :
    IsHom (Gal M) (gen r) :=
  fun a ha b hb => by simp only [gen, hr.1 a ha b hb, map_mul]

theorem loc_eq {p : ℕ} [Fact p.Prime] {M : Fld} (fd : FiniteDimensional ℚ M) {P : Ideal Zb}
    {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) : PadicHodge.localGaloisComap j M P = (Gal M).comap (PadicHodge.res j) :=
  ((PadicHodge.trans p).op P j M hj fd).2.1

theorem isHT_gen_of_drW {p m : ℕ} [Fact p.Prime] {M : Fld} (fd : FiniteDimensional ℚ M) {r : Rep m (Ol p)} {μ : HodgeTateWeightFamily p}
    (hW : DrW M μ r) : PadicHodge.isHodgeTateAboveEll M (gen r) := fun j => by
  obtain ⟨P, hP, hp, hj⟩ := (PadicHodge.trans p).ind j
  have hd := ((hW P hP hp).2 j hj).1
  rw [loc_eq fd hj] at hd
  exact (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hd

theorem mu_eq {p m : ℕ} [Fact p.Prime] {M : Fld} (fd : FiniteDimensional ℚ M) {r : Rep m (Ol p)} {μ : HodgeTateWeightFamily p}
    (hr : IsRep (Gal M) r) (hW : DrW M μ r) (j : Qb →+* Ql p) :
    μ j = PadicHodge.ht M (gen r) (j.comp (algebraMap M Qb)) := by
  obtain ⟨P, hP, hp, hj⟩ := (PadicHodge.trans p).ind j
  have hd := ((hW P hP hp).2 j hj).2
  rw [loc_eq fd hj] at hd
  exact hd.uniq (PadicHodge.ht_spec (PadicHodge.local_admissibility_laws p) (isHom_gen hr) (isHT_gen_of_drW fd hW) j fun _ => rfl)

theorem deRhamWeightBound_holds : DeRhamClosure.DeRhamWeightBound := by
  intro p _ ι M _ hM m r μ hr hW
  have fd : FiniteDimensional ℚ M := hM.1.fd
  obtain ⟨C, -, hC⟩ := WeightBoundRestriction.bd_of_res M fd μ fun j j' h => by
    rw [mu_eq fd hr hW j, mu_eq fd hr hW j']
    congr 1
    ext a
    exact h a a.2
  exact ⟨C, hC⟩

end DeRhamBoundProof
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
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
namespace DeRhamClosure
namespace DeRhamBaseChangeIso
variable {p n : ℕ} [Fact p.Prime]

theorem gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem iso_refl (H : Subgroup G) (r : Rep n (Ol p)) : Iso H (gen r) (gen r) := ⟨1, fun _ _ => by simp⟩

theorem drW_of_iso_of_le {K K' : Fld} (hK : K ≤ K') (fK' : FiniteDimensional ℚ K') {μ : HodgeTateWeightFamily p} {r r' : Rep n (Ol p)}
    (hI : Iso (Gal K') (gen r) (gen r')) (h : DrW K μ r) : DrW K' μ r' := by
  intro P hP hp
  obtain ⟨X, hX⟩ := hI
  exact PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws p) fK' (fun g hg => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1,
    gal_le hK (Subgroup.mem_inf.1 hg).2⟩) ⟨X, fun g hg => hX g (Subgroup.mem_inf.1 hg).2⟩ (h P hP hp)

theorem isPureOverP_of_iso_of_le (hPL : SemistableCompatibility.T.PurityLaws p) {K K' : Fld} (fK' : FiniteDimensional ℚ K') (ι : Ql p ≃+* ℂ) (w : ℤ)
    {r r' : Rep n (Ol p)} (hI : Iso (Gal K') (gen r) (gen r')) (h : IsPureOverP ι K w r) : IsPureOverP ι K' w r' := by
  intro P hP hp j hj
  obtain ⟨H, -, ho, hpu⟩ := h P hP hp j hj
  obtain ⟨X, hX⟩ := hI
  have o' := LarsenPink.isOpen_localGaloisSubgroup hj K'
  have oH : IsOpen ((H ⊓ PadicHodge.localGaloisComap j K' P : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact ho.inter o'
  refine ⟨H ⊓ PadicHodge.localGaloisComap j K' P, inf_le_right, oH, ?_⟩
  refine (hPL.res ι w n H _ (PadicHodge.localPullbackRep j r) (PadicHodge.localPullbackRep j r') X 1 oH ?_ ?_).1 hpu
  · intro g hg; simpa using (Subgroup.mem_inf.1 hg).1
  · intro g hg
    have hg2 : PadicHodge.res j g ∈ loc K' P := (Subgroup.mem_inf.1 hg).2
    simp only [inv_one, one_mul, mul_one]
    exact hX _ (Subgroup.mem_inf.1 hg2).2

theorem deRhamBaseChange' (hL : SemistableCompatibility.T.SemistableLocalLaws) : DeRhamBaseChange := by
  intro p _ ι M _ hM m r μ hr hd M' hMM' hM'
  have f' : FiniteDimensional ℚ M' := hM'.1.fd
  exact ⟨drW_of_iso_of_le hMM' f' (iso_refl _ r) hd,
    fun w hw => isPureOverP_of_iso_of_le (hL p).2.2.2.1 f' ι w (iso_refl _ r) hw⟩

theorem deRhamOfIso' (hL : SemistableCompatibility.T.SemistableLocalLaws) : DeRhamOfIso := by
  intro p _ ι M _ hM m r μ hr hd r' hr' hI
  have f : FiniteDimensional ℚ M := hM.1.fd
  exact ⟨drW_of_iso_of_le le_rfl f hI hd, fun w hw => isPureOverP_of_iso_of_le (hL p).2.2.2.1 f ι w hI hw⟩

end DeRhamBaseChangeIso
end DeRhamClosure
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
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
namespace DeRhamClosure
namespace DeRhamInductionProof
open DeRhamReciprocity.N.InducedRepProperties

theorem irr (T : DeRhamReciprocity.SharedTransferHypotheses) {p N d : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (L M : Fld) (σ : I → G)
    (B₀ : Finset ℕ) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep N (Ol p)) (hF : SplitFieldPair p L M σ B₀)
    (hZ : IsRep (Gal M) Z) (hB : IsInducedInBasis L M σ e Z B) (hB' : IsRep (Gal L) B) (ν : HodgeTateWeightFamily p) (hdr : DrW M ν Z)
    (hd : 0 < d) (hU : AutomorphyLifting.UnrAe M Z) (hR : DworkFamily.IsRegularHodgeTate d ν) (hN : ∀ j, (inducedWeights σ ν j).Nodup) (hI : IsIrreducibleOnCyclotomicTower M Z) :
    IsIrreducibleOnCyclotomicTower L B := by
  have h1 := T.win.basic
  have h2 := T.win.hodge
  have h3 := T.brG
  have fL : FiniteDimensional ℚ L := hF.fdL.1.fd
  have fM : FiniteDimensional ℚ M := hF.fdM.1.fd
  have bM := h3 p d M fM
  have bL := h3 p N L fL
  have hLM : L ≤ M ∧ RegularReciprocity.Stable (Gal L) M := ((bL.2.2.2.1 M).1).1 hF.gal
  have hZr : DworkFamily.St.IsRep M (gen Z) := ((bM.1 Z).1).1 hZ
  have hBr : DworkFamily.St.IsRep L (gen B) := ((bL.1 B).1).1 hB'
  have hiZ : RegularReciprocity.St.IrrInf M (gen Z) := ((bM.1 Z).2.2.2.2.1 hd hZ).1 hI
  have hgZ : RegularReciprocity.Geo .dR M ν (gen Z) :=
    ⟨hZr, ((bM.1 Z).2.1).1 hU, fun P hP hp => ⟨trivial, fun j hj => (hdr P hP hp).2 j hj⟩, fun j => (hR j).2⟩
  have hind0 : RegularReciprocity.IsInd L M σ (gen Z) (gen B) := bL.2.2.2.2 M I d σ e Z B hLM.1 hF.cosetRepresentatives hB hZ.1
  obtain ⟨x, hxH, hxM⟩ := InducedIrreducible.reps L M σ hF.cosetRepresentatives hF.cyc
  have hI0 := (h1.ind p d L M I σ (gen Z) fM hLM.1 hZr).2 N (gen B) hBr hind0
  have hind1 := hI0.2.2.2.2.2.2 L x le_rfl (fun i => ⟨(hxH i).1, by
    have := inv_mem (hxM i); rwa [mul_inv_rev, inv_inv] at this⟩)
  rw [sup_eq_right.2 hLM.1] at hind1
  obtain ⟨j⟩ := InducedIrreducible.emb p
  have hreg : ∃ j : Qb →+* Ql p, (∑ i, ν (j.comp (x i : Qb →+* Qb))).Nodup := by
    refine ⟨j, ?_⟩
    have he : ∀ i, ν (j.comp (x i : Qb →+* Qb)) = ν (j.comp (σ i : Qb →+* Qb)) := fun i =>
      (h2.uniq p d .dR .dR M ν ν (gen Z) fM hgZ hgZ).2 _ _ (InducedIrreducible.comp_eq M (x i) (σ i) (hxM i) j)
    simp only [he]
    exact hN j
  have hN0 : 0 < N := by
    have := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at this
    have hi0 : Nonempty I := by
      obtain ⟨i, -⟩ := (hF.cosetRepresentatives.2 1 (one_mem _)).exists
      exact ⟨i⟩
    rw [this]; exact Nat.mul_pos Fintype.card_pos hd
  have hfin := InducedIrreducibleInfinite.irrInf h1 h2 L M x (gen Z) (gen B) ν fM hLM.1 hLM.2 (fun i => (hxH i).2) hd hiZ hgZ hBr
    hind1 hreg hN0
  exact ((bL.1 B).2.2.2.2.1 hN0 hB').2 hfin

theorem deRhamInduction' (T : DeRhamReciprocity.SharedTransferHypotheses) (hL : SemistableCompatibility.T.SemistableLocalLaws) : DeRhamInduction := by
  intro p _ ι M _ hM m r μ hr hd L I _ σ B₀ N e B hF hB hB'
  have fL : FiniteDimensional ℚ L := hF.fdL.1.fd
  have hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M :=
    fun Q hQ hq => (hF.spl Q hQ (Or.inr hq)).2
  exact ⟨fun P hP hp => InducedDeRham.deRham_induced L M σ e r B hF.cosetRepresentatives hB hspl μ hd P hP hp fL,
    fun w hw => InducedPurity.isPureOverP_induced (hL p).2.2.2.1 (hL p).2.2.2.2.1 ι w L M σ e r B hF.cosetRepresentatives hB hspl fL hw,
    fun hm hU hreg hN hI => irr T L M σ B₀ e r B hF hr hB hB' μ hd hm hU hreg hN hI⟩

end DeRhamInductionProof
end DeRhamClosure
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
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
namespace DeRhamClosure

theorem deRhamBaseChange_of (hL : SemistableCompatibility.T.SemistableLocalLaws) : DeRhamBaseChange := DeRhamBaseChangeIso.deRhamBaseChange' hL
theorem deRhamOfIso_of (hL : SemistableCompatibility.T.SemistableLocalLaws) : DeRhamOfIso := DeRhamBaseChangeIso.deRhamOfIso' hL
theorem deRhamInduction_of (T : DeRhamReciprocity.SharedTransferHypotheses) (hL : SemistableCompatibility.T.SemistableLocalLaws) : DeRhamInduction := DeRhamInductionProof.deRhamInduction' T hL

end DeRhamClosure
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem deRhamProperties_of_hypotheses (T : DeRhamReciprocity.SharedTransferHypotheses) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) : DrL :=
  DeRhamClosure.deRhamProperties_of_clauses (DeRhamClosure.deRhamBaseChange_of hL) (DeRhamClosure.deRhamOfIso_of hL) (DeRhamClosure.deRhamTensor_of hL) DeRhamTwistProof.deRhamTwist_of
    DeRhamAutomorphicConjugate.deRhamConjugate_holds (DeRhamAutomorphicConjugate.drAut_of hL hX) DeRhamBoundProof.deRhamWeightBound_holds (DeRhamClosure.deRhamInduction_of T hL) DeRhamClosure.deRhamSymPower_holds
    (DeRhamClosure.deRhamSymProduct_of hL hX)

end DeRhamReciprocity.DeRhamPotentialAutomorphy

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

namespace FrameLabelBaseChange
open BaseFrameConstruction DeRhamBaseFrame
variable {p n : ℕ} [Fact p.Prime]

theorem labelledPlacesWithP_compositum (hJ : JTa) (hJp : JTp) {c s : ℕ} {r : Rep n (Ol p)} {M₀ L M L' : Fld} {σ σ' : Fin c → G}
    {B₀ : Finset ℕ} {k : Fin s → ℕ} {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)}
    (lab : LabelledPlacesWithP r M₀ L M σ B₀ k Ub Uw) (hr : IsRep (Gal L) r) (fL : Fd L) (fL' : Fd L') (LL : L ≤ L') (fM : Fd M)
    (fML : Fd (M ⊔ L')) (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) : LabelledPlacesWithP r M₀ L' (M ⊔ L') σ' B₀ k Ub Uw := by
  have hb : ∀ t : Fin s, ∀ m ∈ Gal M, ∀ P ∈ Ub t.succ, m • P ∈ Ub t.succ := fun t => spec_inv (lab.spb t) lab.le
  have hw : ∀ t, ∀ m ∈ Gal M, ∀ P ∈ Uw t, m • P ∈ Uw t := fun t => spec_inv (lab.spw t) lab.le
  have h0 : ∀ m ∈ Gal M, ∀ P ∈ Ub 0, m • P ∈ Ub 0 := fun m hm P hP => lab.plE.inv P hP m (Gal_anti lab.le hm)
  have hB : ∀ t, ∀ m ∈ Gal M, ∀ P ∈ Ub t, m • P ∈ Ub t := by
    intro t
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
    · exact h0
    · exact hb t'
  refine ⟨lab.bf, lab.mu, lab.le.trans le_sup_left, lab.odd, lab.plE, fun t => spec_up (lab.spb t) fM fML,
    fun t => spec_up (lab.spw t) fM fML, ?_, ?_, ?_, ?_⟩
  · intro i i' hii
    obtain ⟨P, hP, hp, h1, h2⟩ := lab.sepE i i' hii
    exact ⟨P, hP, hp, (move h0 (hσ i) P).2 h1, fun h => h2 ((move h0 (hσ i') P).1 h)⟩
  · intro t P hP hp i i' hii
    obtain ⟨Q, hQ, h1, h2⟩ := lab.separated_block t P hP hp i i' hii
    exact ⟨Q, hQ, (move (hb t) (hσ i) Q).2 h1, fun h => h2 ((move (hb t) (hσ i') Q).1 h)⟩
  · intro t P hP hp i i' hii
    obtain ⟨Q, hQ, h1, h2⟩ := lab.separationOverP t P hP hp i i' hii
    exact ⟨Q, hQ, (move (hw t) (hσ i) Q).2 h1, fun h => h2 ((move (hw t) (hσ i') Q).1 h)⟩
  · intro P hP x hx
    have e := lab.tc P hP x (hasMonodromyCharacter_descend hJ hJp hr fL fL' LL hP hx)
    have e1 : ∀ i, wz Uw k ((σ' i)⁻¹ • P) = wz Uw k ((σ i)⁻¹ • P) := fun i => by
      rw [CosetRepresentativeAscent.smul_eq (σ i) (σ' i)]
      exact CosetRepresentativeAscent.placeWeight_inv_smul _ _ _ _ (fun t Q hQ => ⟨hw t _ (hσ i) Q hQ, hw t _ (inv_mem (hσ i)) Q hQ⟩)
    have e2 : ∀ i, wz Ub (curveFirstExponents n k) ((σ' i)⁻¹ • P) = wz Ub (curveFirstExponents n k) ((σ i)⁻¹ • P) := fun i => by
      rw [CosetRepresentativeAscent.smul_eq (σ i) (σ' i)]
      exact CosetRepresentativeAscent.placeWeight_inv_smul _ _ _ _ (fun t Q hQ => ⟨hB t _ (hσ i) Q hQ, hB t _ (inv_mem (hσ i)) Q hQ⟩)
    simp only [e1, e2]
    exact e

theorem pt1_up (hI : In) {ι : Ql p ≃+* ℂ} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n} {L M₁ L' : Fld} [NumberField M₁]
    [NumberField (M₁ ⊔ L' : Fld)] {σ₁ σ₁' : Fin D.c → G} (h : FramePartOverSubfield ι r D L M₁ σ₁) (hr : IsRep (Gal L) r) (fL' : Fd L')
    (LL : L ≤ L') (fML : Fd (M₁ ⊔ L')) (rps' : IsCosetRepresentativeSystem L' (M₁ ⊔ L') σ₁')
    (cyc' : ∀ g ∈ Gal L', ∃ x ∈ CyclotomicTowerGalois p L', x⁻¹ * g ∈ Gal (M₁ ⊔ L')) (hσ : ∀ i, (σ₁ i)⁻¹ * σ₁' i ∈ Gal M₁) :
    FramePartOverSubfield ι r D L' (M₁ ⊔ L') σ₁' := by
  refine ⟨h.c1, fieldConditions_compositum h.fl1 fL' LL fML rps' cyc',
    labelledPlacesWithP_compositum hI.old.jordanTypeFirst hI.jordanTypeAtP h.lab hr h.fl1.fdL fL' LL h.fl1.fdM fML hσ, fun t => ?_, fun i i' t t' hne => ?_, h.nod⟩
  · obtain ⟨hne, π, hb⟩ := h.blk t
    obtain ⟨π', hb'⟩ := (hI.blkEx p ι).2 M₁ _ _ _ _ π h.fl1.fdM hb (M₁ ⊔ L') fML le_sup_left
    exact ⟨hne, π', hb'⟩
  · obtain ⟨_, π, hb⟩ := h.blk t
    obtain ⟨_, π', hb'⟩ := h.blk t'
    have h1 := hI.old.sepCj p L M₁ L' (σ₁ i) (σ₁ i') ((σ₁ i)⁻¹ * σ₁' i) ((σ₁ i')⁻¹ * σ₁' i') _ _ h.fl1.gal
      (h.fl1.cosetRepresentatives.1 i) (h.fl1.cosetRepresentatives.1 i') (hσ i) (hσ i') hb.aut.att.1 hb'.aut.att.1 (CosetRepresentativeAscent.fd_fin fL') (h.sep i i' t t' hne)
    simpa only [mul_inv_cancel_left] using h1

end FrameLabelBaseChange
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
