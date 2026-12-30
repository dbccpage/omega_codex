import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PurityAndConjugation
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.ShapeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.MonodromyEquality
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.RestrictionConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedMonodromy
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedWeights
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

namespace FrameWeightsBaseChange
open BaseFrameConstruction DeRhamBaseFrame
variable {p n : ℕ} [Fact p.Prime]

theorem mv (hI : In) {L M Y : Fld} {I : Type} {σ : I → G} {B₀ : Finset ℕ} (fl : SplitFieldPair p L M σ B₀)
    (fY : FiniteDimensional ℚ Y) : ∃ Z : Fld, IsAvoidField L Z ∧ Y ≤ Z ∧ M ≤ Z ∧ ∀ Y' L' : Fld, Z ≤ Y' → Ext L L' Y' →
      (∀ g ∈ Gal L', ∃ h ∈ CyclotomicTowerGalois p L', h⁻¹ * g ∈ Gal (M ⊔ L')) ∧ ∀ x ∈ Gal L, ∃ τ ∈ Gal L', τ⁻¹ * x ∈ Gal M := by
  have fL := fl.fdL
  have fM := fl.fdM
  have := CosetRepresentativeAscent.fd_fin fM
  have := fY
  have fN : FiniteDimensional ℚ (M ⊔ Y : Fld) := inferInstance
  obtain ⟨Z, avZ, hNZ, hZ⟩ := hI.old.sharedTransfer.frattiniAvoidField₂ p L Empty (fun _ => 0) (fun i => i.elim) (M ⊔ Y) fL
    (fun i => i.elim) fN
  refine ⟨Z, avZ, le_sup_right.trans hNZ, le_sup_left.trans hNZ, fun Y' L' hZY hLL => ⟨?_, ?_⟩⟩
  · intro g hg
    have LL : L ≤ L' := GaloisChainAscent.chain_le hLL.chain
    obtain ⟨h0, ⟨h0L, h0e⟩, hm⟩ := fl.cyc g (Gal_anti LL hg)
    obtain ⟨h, hh, he, hN, -⟩ := hZ L' LL (CosetRepresentativeAscent.fd_fin hLL.fd) (PolarisedDeformation.hf.disj_mono hLL.disj hZY) h0 h0L
    refine ⟨h, ⟨hh, he.trans h0e⟩, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem hh) hg⟩⟩
    simpa [mul_assoc] using mul_mem (Gal_anti le_sup_left hN) hm
  · intro x hx
    obtain ⟨τ, hτ, e⟩ := hLL.disj x hx
    exact ⟨τ, hτ, Gal_anti ((le_sup_left.trans hNZ).trans hZY) e⟩

theorem comp_mul' (j : Qb →+* Ql p) (g h : G) :
    j.comp ((g * h : G) : Qb →+* Qb) = (j.comp (g : Qb →+* Qb)).comp (h : Qb →+* Qb) := by
  ext x; rfl

theorem b_eq {M : Fld} {w : ℤ} {b : (Qb →+* Ql p) → ℤ} (hw : AutomorphyLifting.X.IsConjugateSymmetricWeights M w fun j => {b j}) (j : Qb →+* Ql p)
    {a a' : G} (h : a⁻¹ * a' ∈ Gal M) : b (j.comp (a' : Qb →+* Qb)) = b (j.comp (a : Qb →+* Qb)) := by
  have e : a' = a * (a⁻¹ * a') := by group
  rw [e, comp_mul']
  exact Multiset.singleton_inj.mp ((hw (j.comp (a : Qb →+* Qb))).1 _ h)

theorem weightsSeparateCycles_up {L M₁ M L' : Fld} {o : ℕ} {a : (Qb →+* Ql p) → ℤ} (h : WeightsSeparateCycles L M₁ M o a) (hL : Gal L' ≤ Gal L) :
    WeightsSeparateCycles L' (M₁ ⊔ L') (M ⊔ L') o a := by
  intro g hg s hs s' hs' hss hn
  exact h g (hL hg) s (hL hs) s' (hL hs') (Gal_anti le_sup_left hss) (fun t ht =>
    hn t (mem_Gal_sup.2 ⟨ht, mul_mem (inv_mem (mul_mem (pow_mem hg t) hs)) hs'⟩))

theorem wtS_sup_of_gal_le {c c₂ m : ℕ} {L M₁ M L' : Fld} {σ₁ σ₁' : Fin c → G} {σ₂ σ₂' : Fin c₂ → G}
    {bu bg bd : (Qb →+* Ql p) → ℤ} (h : BasicCharacterWeights L M₁ M σ₁ σ₂ m bu bg bd) (fM : Fd M) (fML : Fd (M ⊔ L'))
    (hmv : ∀ x, (prG σ₁ σ₂ x)⁻¹ * prG σ₁' σ₂' x ∈ Gal M) (hL : Gal L' ≤ Gal L) :
    BasicCharacterWeights L' (M₁ ⊔ L') (M ⊔ L') σ₁' σ₂' m bu bg bd := by
  have eu : ∀ (j : Qb →+* Ql p) x, bu (j.comp (prG σ₁' σ₂' x : Qb →+* Qb)) = bu (j.comp (prG σ₁ σ₂ x : Qb →+* Qb)) :=
    fun j x => b_eq h.wu j (hmv x)
  have eg : ∀ (j : Qb →+* Ql p) x, bg (j.comp (prG σ₁' σ₂' x : Qb →+* Qb)) = bg (j.comp (prG σ₁ σ₂ x : Qb →+* Qb)) :=
    fun j x => b_eq h.wg j (hmv x)
  have ed : ∀ (j : Qb →+* Ql p) x, bd (j.comp (prG σ₁' σ₂' x : Qb →+* Qb)) = bd (j.comp (prG σ₁ σ₂ x : Qb →+* Qb)) :=
    fun j x => b_eq h.wd j (hmv x)
  refine ⟨AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le h.wu fM fML le_sup_left, AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le h.wg fM fML le_sup_left,
    AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le h.wd fM fML le_sup_left, fun P hP hp => ?_, fun a b e hb he => weightsSeparateCycles_up (h.sep a b e hb he) hL⟩
  obtain ⟨u, hu, h1, j₁, j₂, hj1, hj2, h3⟩ := h.loc P hP hp
  refine ⟨u, hu, fun j hj i => ?_, j₁, j₂, hj1, hj2, fun x => ?_⟩
  · simp only [eu, eg, ed]
    exact h1 j hj i
  · simp only [ed]
    exact h3 x

theorem chS_of_field_le (hI : In) {ι : Ql p ≃+* ℂ} {M M' : Fld} [NumberField M] [NumberField M'] {m : ℕ}
    {bu bg bd : (Qb →+* Ql p) → ℤ} {t : ℕ} {θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ} (h : ResiduallyTrivialCharacters ι M m bu bg bd t θ) (fM : Fd M)
    (fM' : Fd M') (le : M ≤ M') : ResiduallyTrivialCharacters ι M' m bu bg bd t θ := by
  have H : DeRhamReciprocity.N.CharacterPowerConstruction.Hyp := ⟨hI.old.chr0, hI.old.chp, hI.old.sharedTransfer.bc, hI.old.twistDatum₃, hI.old.sharedTransfer.relT,
    hI.old.sharedTransfer.avoidFieldsTransfer, hI.old.fl, hI.old.sharedTransfer.win, hI.old.sharedTransfer.brG, hI.old.sharedTransfer.brA⟩
  refine ⟨h.pos, fun a b e g hg => h.red a b e g (Gal_anti le hg), fun a b e => ?_, fun a b e => ?_,
    fun g hg => h.zero g (Gal_anti le hg)⟩
  · obtain ⟨χ, hA, hS⟩ := h.aut a b e
    obtain ⟨χ', hA', hs⟩ := hI.old.sharedTransfer.bc p 1 ι M M' _ _ _ χ one_pos fM fM' le hA (PolarisedDeformation.hi.irr_one _ _)
    exact ⟨χ', hA', fun P hP hp => hs P hP (hS P hP hp)⟩
  · obtain ⟨χ, hA, -⟩ := h.aut a b e
    exact DeRhamReciprocity.N.CharacterPowerConstruction.potCrystallineBaseChange_holds H p 1 M M' _ _ fM fM' le hA.att.1 (h.pcr a b e)

end FrameWeightsBaseChange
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
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace FrameBaseChangeExistence
open BaseFrameConstruction DeRhamBaseFrame FrameLabelBaseChange FrameWeightsBaseChange
variable {p n : ℕ} [Fact p.Prime]

theorem nf_of_fd' {M : Fld} (h : Fd M) : NumberField M := by
  have : FiniteDimensional ℚ M := h.1.fd
  exact NumberField.mk

theorem frUp (hI : In) : FrUp := by
  intro p n _ ι K Y r D L M₁ M _ _ σ₁ σ₂ hr hY hF
  have fl2 := hF.fl2
  obtain ⟨Z, avZ, YZ, MZ, hZ⟩ := mv hI fl2 hY
  refine ⟨Z, avZ, YZ, MZ, fun Y' L' _ _ hZY hLL => ?_⟩
  obtain ⟨cyc, dsj⟩ := hZ Y' L' hZY hLL
  have LL : L ≤ L' := GaloisChainAscent.chain_le hLL.chain
  have fL' := hLL.fd
  have fL := hF.fl1.fdL
  have fM₁ := hF.fl1.fdM
  have fM := fl2.fdM
  have LM₁ : L ≤ M₁ := GaloisChainAscent.le_of_tower₇ hF.fl1.twr
  have LM : L ≤ M := GaloisChainAscent.le_of_tower₇ fl2.twr
  have hL : Gal L' ≤ Gal L := Gal_anti LL
  have gM : Gal M ≤ Gal M₁ := Gal_anti hF.le
  have fML₁ : Fd (M₁ ⊔ L') := PolarisedDeformation.hf.fd_sup fL fM₁ fL' LM₁ LL
  have fML : Fd (M ⊔ L') := PolarisedDeformation.hf.fd_sup fL fM fL' LM LL
  choose τ₁ hτ₁ e₁ using fun i => dsj (σ₁ i) (hF.fl1.cosetRepresentatives.1 i)
  have s2L : ∀ y, σ₂ y ∈ Gal L := fun y => Gal_anti LM₁ (hF.cosetRepresentatives.1 y)
  choose τ₂ hτ₂ e₂ using fun y => dsj (σ₂ y) (s2L y)
  have h1 : ∀ i, (σ₁ i)⁻¹ * τ₁ i ∈ Gal M := fun i => by
    have := inv_mem (e₁ i); rwa [mul_inv_rev, inv_inv] at this
  have h2 : ∀ y, (σ₂ y)⁻¹ * τ₂ y ∈ Gal M := fun y => by
    have := inv_mem (e₂ y); rwa [mul_inv_rev, inv_inv] at this
  have t2 : ∀ y, τ₂ y ∈ Gal (M₁ ⊔ L') := fun y => by
    refine mem_Gal_sup.2 ⟨?_, hτ₂ y⟩
    have e : τ₂ y = σ₂ y * ((σ₂ y)⁻¹ * τ₂ y) := by group
    rw [e]; exact mul_mem (hF.cosetRepresentatives.1 y) (gM (h2 y))
  have hmv : ∀ x, (prG σ₁ σ₂ x)⁻¹ * prG τ₁ τ₂ x ∈ Gal M := by
    rintro ⟨i, y⟩
    show (σ₁ i * σ₂ y)⁻¹ * (τ₁ i * τ₂ y) ∈ Gal M
    have hm := fl2.gal.2 _ (inv_mem (s2L y)) _ (h1 i)
    have e : (σ₁ i * σ₂ y)⁻¹ * (τ₁ i * τ₂ y) =
        ((σ₂ y)⁻¹ * ((σ₁ i)⁻¹ * τ₁ i) * (σ₂ y)⁻¹⁻¹) * ((σ₂ y)⁻¹ * τ₂ y) := by group
    rw [e]; exact mul_mem hm (h2 y)
  have rps1 : IsCosetRepresentativeSystem L' (M₁ ⊔ L') τ₁ := rps_sup_of_inv_mul_mem_gal hF.fl1.cosetRepresentatives hL le_rfl hτ₁ (fun i => gM (e₁ i))
  have rps12 : IsCosetRepresentativeSystem (M₁ ⊔ L') (M ⊔ L') τ₂ := rps_sup_of_inv_mul_mem_gal hF.cosetRepresentatives (Gal_anti le_sup_left) (Gal_anti le_sup_right) t2 e₂
  have rps2 : IsCosetRepresentativeSystem L' (M ⊔ L') (prG τ₁ τ₂) := rps_sup_of_inv_mul_mem_gal fl2.cosetRepresentatives hL le_rfl
    (fun x => mul_mem (hτ₁ x.1) (hτ₂ x.2)) (fun x => by
      have := inv_mem (hmv x); rwa [mul_inv_rev, inv_inv] at this)
  have cyc₁ : ∀ g ∈ Gal L', ∃ h ∈ CyclotomicTowerGalois p L', h⁻¹ * g ∈ Gal (M₁ ⊔ L') := fun g hg => by
    obtain ⟨h, hh, e⟩ := cyc g hg
    exact ⟨h, hh, Gal_anti (sup_le_sup_right hF.le L') e⟩
  have hrL : IsRep (Gal L) r := isRep_mono' hr (Gal_anti (GaloisChainAscent.chain_le hF.extL.chain))
  have P : FramePartOverSubfield ι r D L M₁ σ₁ := ⟨hF.c1, hF.fl1, hF.lab, hF.blk, hF.sep, hF.nod⟩
  have P' := pt1_up hI P hrL fL' LL fML₁ rps1 cyc₁ (fun i => gM (h1 i))
  have YY : Y ≤ Y' := YZ.trans hZY
  have extL' := CosetRepresentativeAscent.ext_L hF.extL hLL YY
  refine ⟨τ₁, τ₂, ⟨fun i => gM (h1 i), hmv⟩, ⟨P'.c1, extL',
    CosetRepresentativeAscent.ext_M hF.extM extL' hLL fL fM LM LL (MZ.trans hZY) YY (CosetRepresentativeAscent.galOver_L fl2.gal LL), P'.fl1,
    sup_le_sup_right hF.le L', rps12, fieldConditions_compositum fl2 fL' LL fML rps2 cyc, P'.lab, P'.blk, P'.sep,
    wtS_sup_of_gal_le hF.wts fM fML hmv hL, chS_of_field_le hI hF.residuallyTrivialCharacters₂ fM fML le_sup_left, P'.nod⟩⟩

theorem frEx_of (hB : BaseFrameExists) (hI : In) : FrEx := by
  intro p n _ ι K Y r μ hn fK mu av hr unr dr
  obtain ⟨D, L, M₁, Y₁, _, σ₁, eL, eM₁, avY, YY, MY, P⟩ := hB hI p n ι K Y r μ hn fK mu av hr unr dr
  have c0 : 0 < D.c := by have := P.c1; omega
  have rk0 : 0 < D.c * D.rk := Nat.mul_pos c0 (Nat.mul_pos (by omega) (Finset.prod_pos fun t _ => Nat.succ_pos _))
  obtain ⟨L', M, _, σ₁', σ₂, bu, bg, bd, t, θ, eL', eM, hσ, le, fl1, cosetRepresentatives, fl2, wts, chs⟩ :=
    hI.chrS p D.c (D.c * D.rk) ι L M₁ Y₁ σ₁ D.B₀ rk0 P.fl1 avY MY
  have LL : L ≤ L' := GaloisChainAscent.chain_le eL'.chain
  have := nf_of_fd' fl1.fdM
  have hrL : IsRep (Gal L) r := isRep_mono' hr (Gal_anti (GaloisChainAscent.chain_le eL.chain))
  have P' := pt1_up hI P hrL fl1.fdL LL fl1.fdM fl1.cosetRepresentatives fl1.cyc hσ
  let D' : DeRhamFrameParameters p n := { D with bu := bu, bg := bg, bd := bd, t := t, θ := θ }
  exact ⟨D', L', M₁ ⊔ L', M, inferInstance, inferInstance, σ₁', σ₂, ⟨P'.c1, CosetRepresentativeAscent.ext_L eL eL' YY,
    CosetRepresentativeAscent.ext_L eM₁ eM YY, P'.fl1, le, cosetRepresentatives, fl2, P'.lab, P'.blk, P'.sep, wts, chs, P'.nod⟩⟩

end FrameBaseChangeExistence
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem frUpOf_holds : FrUpOf := fun hI => FrameBaseChangeExistence.frUp hI

theorem frExOf_of (hB : DeRhamBaseFrame.BaseFrameExists) : FrExOf := fun hI => FrameBaseChangeExistence.frEx_of hB hI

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
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
namespace DeRhamInducedPairSetup

theorem ioBlk_holds : DeRhamInducedBlock := by
  intro p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ Q _ _ _ _ _ _ a b e' hS hB hnod
  have fr := hS.fr₂
  have inn := hS.inn
  obtain ⟨χ, hχ, hχs⟩ := fr.residuallyTrivialCharacters₂.aut a b e'
  have hθ : IsRep (Gal (M ⊔ Q.L₂)) (c1 (D.θ a b e')) := hχ.att.1
  have hFd1 : Fd (M₁ ⊔ Q.L₂ : Fld) := fr.fl1.fdM
  have hFd : Fd (M ⊔ Q.L₂ : Fld) := fr.fl2.fdM
  have hY1 : ∀ t, IsRep (Gal (M₁ ⊔ Q.L₂)) (D.Yb t) := fun t => (fr.blk t).2.choose_spec.aut.att.1
  have hbl : ∀ t, ∃ π', RankTwoBlockWithMonodromy ι (M ⊔ Q.L₂) (D.Ub t) (D.ab t) (D.bb t) (D.Yb t) π' := fun t =>
    (inn.blkEx p ι).2 (M₁ ⊔ Q.L₂) (D.Ub t) (D.ab t) (D.bb t) (D.Yb t) _ hFd1 (fr.blk t).2.choose_spec
      (M ⊔ Q.L₂) hFd fr.le
  choose πY hπY using hbl
  have hY : ∀ t, IsRep (Gal (M ⊔ Q.L₂)) (D.Yb t) := fun t => (hπY t).aut.att.1
  have hle : (M₁ ⊔ Q.L₁ : Fld) ≤ M ⊔ Q.L₂ := sup_le_sup hS.fr.le hS.le₂
  have hPZ : IsPrd (Gal (M ⊔ Q.L₂)) (D.θ a b e') D.Yb (curveFirstExponents n D.k) Q.eZ (zTw Q a b e') :=
    SeparationBaseChange.isSymProduct_twist (fun g hg => hS.Z₀.1 g (SeparationBaseChange.gal_le hle hg))
  obtain ⟨⟨Z', hZ', hZ'r, B, hB', hBr⟩, -⟩ := inn.old.repC p (D.s + 1) D.rk (nN D) D.c Q.L₂ (M ⊔ Q.L₂)
    (DeRhamInducedPairPreparation.InductionIndex D) (prG Q.σ₁₂ Q.σ₂₂) (D.θ a b e') D.Yb (curveFirstExponents n D.k) Q.eZ Q.eN Q.σ₁₂ hS.fd₂ le_sup_right
    inferInstance fr.fl2.cosetRepresentatives hθ hY
  have heq := SeparationBaseChange.auxiliary_eq hZ' hPZ
  have hBi : IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) (prG Q.σ₁₂ Q.σ₂₂) Q.eN (zTw Q a b e') B := SeparationBaseChange.isInducedRep_congr heq hB'
  have hZr : IsRep (Gal (M ⊔ Q.L₂)) (zTw Q a b e') := SeparationBaseChange.rep_congr hZ'r heq
  have hsep : ∀ i i' t t', (i, t) ≠ (i', t') →
      Sep (M ⊔ Q.L₂) (cjR (Q.σ₁₂ i) (D.Yb t)) (cjR (Q.σ₁₂ i') (D.Yb t')) := fun i i' t t' h =>
    SeparationBaseChange.sep_up (fr.sep i i' t t' h)
  have hpos : (0 : ℤ) < ((D.t * b : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos fr.residuallyTrivialCharacters₂.pos hB.1
  have norms_le_uniformBound : ((D.t * b : ℕ) : ℤ) * (2 * ((D.c * D.rk : ℕ) : ℤ)) * ((D.c * (2 * (D.c * D.rk)) : ℕ) : ℤ) <
      ((D.t * e' : ℕ) : ℤ) := by exact_mod_cast hB.2
  have hcs0 := fr.wts.sep ((D.t * a : ℕ) : ℤ) ((D.t * b : ℕ) : ℤ) ((D.t * e' : ℕ) : ℤ) hpos norms_le_uniformBound
  have hc : Fintype.card (DeRhamInducedPairPreparation.InductionIndex D) = D.c * (2 * (D.c * D.rk)) := by simp [DeRhamInducedPairPreparation.InductionIndex]
  have hcs : WeightsSeparateCycles Q.L₂ (M₁ ⊔ Q.L₂) (M ⊔ Q.L₂) (Fintype.card (DeRhamInducedPairPreparation.InductionIndex D)) (thetaCharacterWeight D a b e') := by
    rw [hc]; exact hcs0
  have hodd : ∃ t, ¬ 2 ∣ curveFirstExponents n D.k t := by
    obtain ⟨t, ht⟩ := fr.lab.odd
    exact ⟨t.succ, by simpa [curveFirstExponents] using ht⟩
  obtain ⟨Ψ, hΨ, hreg, hirr, hgn⟩ := inn.core p (D.s + 1) D.rk (nN D) ι Q.L₂ (M₁ ⊔ Q.L₂) (M ⊔ Q.L₂) (Fin D.c)
    (DeRhamInducedPairPreparation.InductionIndex D) Q.σ₁₂ (prG Q.σ₁₂ Q.σ₂₂) D.B₀ D.Ub D.Yb πY D.ab D.bb (D.θ a b e') χ 0 (thetaCharacterWeight D a b e')
    (curveFirstExponents n D.k) Q.eZ Q.eN (zTw Q a b e') B fr.fl1 fr.fl2 fr.le hY1 hπY hsep hχ (fr.residuallyTrivialCharacters₂.pcr a b e') hcs hPZ hBi
    hBr hZr hodd hnod
  have dl := inn.drL p ι (M ⊔ Q.L₂) hFd
  have prod := dl.2.2 (D.s + 1) D.rk (D.θ a b e') χ 0 (thetaCharacterWeight D a b e') D.Yb (curveFirstExponents n D.k) Q.eZ (zTw Q a b e') D.Ub
    D.ab D.bb πY hχ hχs (fr.residuallyTrivialCharacters₂.pcr a b e') hπY hZr hPZ
  have ind := (dl.1 D.rk (zTw Q a b e') (muZ D a b e') hZr prod.1).2.2.2.2.2.2.2 Q.L₂ (DeRhamInducedPairPreparation.InductionIndex D)
    (prG Q.σ₁₂ Q.σ₂₂) D.B₀ (nN D) Q.eN B fr.fl2 hBi hBr
  have hp : IsPureOverP ι (M ⊔ Q.L₂) (deRhamExponentSum D) (zTw Q a b e') := by
    convert prod.2 using 2
    simp [deRhamExponentSum]
  refine ⟨B, hBi, hBr, hZr, ⟨Ψ, ?_⟩, ind.1, ind.2.1 _ hp, hreg, hirr, hgn⟩
  convert hΨ using 2 <;> first | rfl | simp [deRhamExponentSum]

end DeRhamInducedPairSetup
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamPairBlocks

theorem ioBlk_final : DeRhamInducedPairSetup.DeRhamInducedBlock := DeRhamInducedPairSetup.ioBlk_holds

end DeRhamPairBlocks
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
open RegularReciprocity (W0)
namespace DeRhamInducedPairSetup

namespace DeRhamInducedTwist
variable {p : ℕ} [Fact p.Prime]

theorem tensor_twist_eq_twist_tensor {m d : ℕ} (σ : Rep d (Ol p)) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    tn σ (TensorProductLifting.tw r θ) g = TensorProductLifting.tw (tn σ r) θ g := by
  apply Units.ext
  ext i j
  simp [tn, TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul, Matrix.kroneckerMap_apply, Matrix.GeneralLinearGroup.kronecker]
  ring

theorem sumset_translate_right (s t : Multiset ℤ) (c : ℤ) : multisetSumset s (t.map (· + c)) = (multisetSumset s t).map (· + c) := by
  simp only [multisetSumset, Multiset.map_bind, Multiset.map_map]
  congr 1
  funext a
  congr 1
  funext y
  simp [add_assoc]

theorem card_sumset_eq_card_mul_card (s t : Multiset ℤ) : (multisetSumset s t).card = s.card * t.card := by
  simp [multisetSumset, Multiset.card_bind]

theorem nodup_left_of_nodup_sumset {s t : Multiset ℤ} (h : (multisetSumset s t).Nodup) (ht : t ≠ 0) : s.Nodup := by
  unfold multisetSumset at h
  rw [Multiset.nodup_bind] at h
  rw [Multiset.nodup_iff_pairwise]
  obtain ⟨l, hl, hp⟩ := h.2
  refine ⟨l, hl, hp.imp fun {a b} hab e => ?_⟩
  subst e
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero ht
  have hm : a + x ∈ t.map (a + ·) := Multiset.mem_map_of_mem _ hx
  exact Multiset.disjoint_left.mp hab hm hm

end DeRhamInducedTwist

open DeRhamInducedTwist

theorem DeRhamInducedTwist.deRhamInducedRep_aux : DeRhamInducedRep := by
  intro p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ Q _ _ _ _ _ _ a b e' hS _ hN
  have inn := hS.inn
  have tl := inn.old.sharedTransfer
  have fr := hS.fr₂
  have xp := hS.xp
  have le12 : (M₁ ⊔ Q.L₁ : Fld) ≤ M ⊔ Q.L₂ := sup_le_sup hS.fr.le hS.le₂
  have le1 : (M ⊔ Q.L₁ : Fld) ≤ M ⊔ Q.L₂ := sup_le_sup_left hS.le₂ M
  have fM : FiniteDimensional ℚ (M ⊔ Q.L₂ : Fld) := inferInstance
  have fdM := fr.fl2.fdM
  have fd₁ := hS.fr₁.fl1.fdM
  obtain ⟨χ, hχ, _⟩ := fr.residuallyTrivialCharacters₂.aut a b e'
  have hθ := hχ.att.1
  have hX : IsRep (Gal (M ⊔ Q.L₂)) Q.X₀ := hS.repX.mono (CharactersWithLocalConditions.Gal_anti le12)
  have PL := (inn.old.weightsSymmetricTwistProductHyp tl.relT p (M ⊔ Q.L₂) fdM).2.1 (dX D) Q.X₀ (D.θ a b e') (fun _ => Q.ν₀) (thetaCharacterWeight D a b e')
    hX hθ
  obtain ⟨α, hα⟩ := xp.aut
  have hd : 0 < dX D := Finset.prod_pos fun t _ => Nat.succ_pos _
  have irr : Irr (Gal (M ⊔ Q.L₂)) (gen Q.X₀) := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.irreducible_of_irreducible_cyclotomicTower (xp.str _ le12 fM)
  have uX : AutomorphyLifting.UnrAe (M ⊔ Q.L₂) Q.X₀ := by
    obtain ⟨B, hB⟩ := hα.att.2
    exact ⟨B, fun P hP ho g hg => (hB P hP ho).2.1 g (inf_le_inf_left _ (CharactersWithLocalConditions.Gal_anti le12) hg)⟩
  have uθ : AutomorphyLifting.UnrAe (M ⊔ Q.L₂) (c1 (D.θ a b e')) := by
    obtain ⟨B, hB⟩ := hχ.att.2
    exact ⟨B, fun P hP ho => (hB P hP ho).2.1⟩
  obtain ⟨π', hπ', _⟩ := tl.bc p (dX D) ι (M₁ ⊔ Q.L₁) (M ⊔ Q.L₂) Q.u₀ (fun _ => Q.ν₀) Q.X₀ α hd fd₁ fdM le12 hα irr
  obtain ⟨π'', hπ'', _⟩ := inn.old.twistDatum₃ p (dX D) ι (M ⊔ Q.L₂) Q.u₀ 0 (fun _ => Q.ν₀) (thetaCharacterWeight D a b e') Q.X₀ (D.θ a b e')
    π' χ hd fdM hπ' hχ irr
  rw [add_zero] at hπ''
  have drl := inn.drL p ι (M ⊔ Q.L₂) fdM
  have dX₂ : DrW (M ⊔ Q.L₂) (fun _ => Q.ν₀) Q.X₀ :=
    (((inn.drL p ι (M₁ ⊔ Q.L₁) fd₁).1 (dX D) Q.X₀ (fun _ => Q.ν₀) hS.repX xp.dr).1 _ le12 fdM).1
  have dθ : DrW (M ⊔ Q.L₂) (fun j => {thetaCharacterWeight D a b e' j}) (c1 (D.θ a b e')) := fun P hP hp => (fr.residuallyTrivialCharacters₂.pcr a b e' P hP hp).2
  have dXt : DrW (M ⊔ Q.L₂) (nuTw Q a b e') (xTw Q a b e') :=
    (drl.1 (dX D) Q.X₀ (fun _ => Q.ν₀) hX dX₂).2.2.2.1 (D.θ a b e') (thetaCharacterWeight D a b e') hθ dθ
  have hF : TensorPreservesIrreducible (M ⊔ Q.L₂) (xTw Q a b e') r :=
    PL.2.2.2.2 n r ⟨tensor_twist_eq_twist_tensor r Q.X₀ (D.θ a b e'), fun N hN fN => hS.freeR N (le1.trans hN) fN⟩
  have hKM : K ≤ (M ⊔ Q.L₂ : Fld) := tl.avoidFieldsTransfer.2.2.2.1 K _ Y fr.extM
  have hr : IsRep (Gal (M ⊔ Q.L₂)) r := hS.hr.rep.mono (CharactersWithLocalConditions.Gal_anti hKM)
  have hZ : IsRep (Gal (M ⊔ Q.L₂)) (tn r (xTw Q a b e')) := PolarisedDeformation.kf.isRep_tensorRep_of_isRep hr PL.1
  have iL := inn.old.indL tl.win.basic tl.win.hodge tl.brG tl.relT p (nN D) D.rk Q.L₂ (M ⊔ Q.L₂) (DeRhamInducedPairPreparation.InductionIndex D)
    (prG Q.σ₁₂ Q.σ₂₂) D.B₀ Q.eN (tn r (xTw Q a b e')) fr.fl2 hZ
  obtain ⟨ρ, hρ, hρr⟩ := iL.1
  have I2 := iL.2 ρ hρ hρr
  have uX' := PL.2.1 uX uθ
  have uZ : AutomorphyLifting.UnrAe (M ⊔ Q.L₂) (tn r (xTw Q a b e')) := by
    obtain ⟨B, hB⟩ := hS.hr.unr
    obtain ⟨B', hB'⟩ := uX'
    exact ⟨B ∪ B', fun P hP hO g hg => DeRhamReciprocity.N.InducedTensorWeights.tensor_apply_eq_one_of_both r _ g
      (hB P hP (fun q hq => hO q (Finset.mem_union_left _ hq)) g (inf_le_inf_left _ (CharactersWithLocalConditions.Gal_anti hKM) hg))
      (hB' P hP (fun q hq => hO q (Finset.mem_union_right _ hq)) g hg)⟩
  have dr : DrW (M ⊔ Q.L₂) μ r := PhiModuleTheory.G.RestrictionConjugationLocal.deRhamWithWeights_restrict hS.hr.fd.1.fd fM hKM hS.hr.rep hS.hr.dr
  have dZ : DrW (M ⊔ Q.L₂) (fun j => multisetSumset (μ j) (nuTw Q a b e' j)) (tn r (xTw Q a b e')) :=
    ((drl.1 n r μ hr dr).2.2.1 (dX D) (xTw Q a b e') (nuTw Q a b e') PL.1 dXt).1
  have ID := (drl.1 D.rk (tn r (xTw Q a b e')) _ hZ dZ).2.2.2.2.2.2.2 Q.L₂ (DeRhamInducedPairPreparation.InductionIndex D) (prG Q.σ₁₂ Q.σ₂₂) D.B₀
    (nN D) Q.eN ρ fr.fl2 hρ hρr
  have nd0 : ∀ j, (multisetSumset (μ j) Q.ν₀).Nodup := fun j => by
    refine nodup_left_of_nodup_sumset (hS.nS j j).1 ?_
    intro h0
    have h1 := hS.cA j
    rw [h0, Multiset.card_zero] at h1
    have := hS.mb.1
    omega
  have reg : DworkFamily.IsRegularHodgeTate D.rk (fun j => multisetSumset (μ j) (nuTw Q a b e' j)) := fun j => by
    show (multisetSumset (μ j) (Q.ν₀.map (· + thetaCharacterWeight D a b e' j))).Nodup ∧ (multisetSumset (μ j) (Q.ν₀.map (· + thetaCharacterWeight D a b e' j))).card = D.rk
    rw [sumset_translate_right]
    exact ⟨(nd0 j).map fun x y h => by simpa using h,
      by rw [Multiset.card_map, card_sumset_eq_card_mul_card, (hS.hr.reg j).2, (hS.rX j).2]; rfl⟩
  have irZ : IsIrreducibleOnCyclotomicTower (M ⊔ Q.L₂) (tn r (xTw Q a b e')) := hF _ le_rfl fM (hS.hr.irr _ hKM fM fr.extM.disj)
  have hrk : 0 < D.rk := Nat.mul_pos (by have := hS.hr.one; omega) hd
  exact ⟨ρ, hρ, hρr, I2.1 uZ, ID.1, ID.2.2 hrk uZ reg hN irZ, PL.1, ⟨π'', hπ''⟩, dXt,
    fun N hN fN => (PL.2.2.2.1 N hN).mpr (xp.str N (le12.trans hN) fN), hF,
    fun l => PL.2.2.2.2 _ (τ l) ⟨tensor_twist_eq_twist_tensor (τ l) Q.X₀ (D.θ a b e'), fun N hN fN => (xp.free l) N (le1.trans hN) fN⟩⟩

end DeRhamInducedPairSetup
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
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamInducedPairSetup

namespace DeRhamPairCongruence
open DeRhamReciprocity.N.ResidualTensorTwist

theorem mv_sup {c c₂ : ℕ} {M₁ M L₁ L₂ : Fld} {σ₁ σ₁' : Fin c → G} {σ₂ σ₂' : Fin c₂ → G} (h : RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂')
    (r₁ : ∀ x, prG σ₁ σ₂ x ∈ Gal L₁) (r₂ : ∀ x, prG σ₁' σ₂' x ∈ Gal L₂) (le : L₁ ≤ L₂) :
    ∀ x, (prG σ₁ σ₂ x)⁻¹ * prG σ₁' σ₂' x ∈ Gal (M ⊔ L₁) := fun x => by
  rw [CharactersWithLocalConditions.Gal_sup]
  exact ⟨h.2 x, (Gal L₁).mul_mem ((Gal L₁).inv_mem (r₁ x)) (CharactersWithLocalConditions.Gal_anti le (r₂ x))⟩

end DeRhamPairCongruence
open DeRhamPairCongruence DeRhamReciprocity.N.ResidualTensorTwist

theorem DeRhamPairCongruence.deRhamInducedCongruence_aux : DeRhamInducedCongruence := by
  intro p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ Q _ _ _ _ _ _ a b e' ρ B S _ pr
  obtain ⟨hi, hrep, hBi, hBr, _, _⟩ := pr
  have hF : ((M ⊔ Q.L₁ : Fld) ⊔ Q.L₂ : Fld) = M ⊔ Q.L₂ := by rw [sup_assoc, sup_eq_right.2 S.le₂]
  have tl := S.inn.old.sharedTransfer
  obtain ⟨α, hα⟩ := S.sd
  have rA : IsRep (Gal Q.L₂) Q.A := hα.aut.att.1
  have hG : Gal Q.L₂ ≤ Gal Q.L₁ := CharactersWithLocalConditions.Gal_anti S.le₂
  have hA0 : Cong Q.L₂ (tn Q.ρ₀ Q.A) (tn Q.B₀ Q.A) :=
    (tl.auxiliaryHypothesis₃ p _ _ Q.L₂ Q.ρ₀ Q.B₀ Q.A S.fr₂.fl2.fdL (S.ρ₀.2.mono hG) (S.B₀.2.mono hG) rA).2.2.2.2 Q.L₁ Q.Mr S.le₂
      S.ρ₀.2 S.B₀.2 S.ab S.mr.2
  have hK : K ≤ M ⊔ Q.L₁ := tl.avoidFieldsTransfer.2.2.2.1 K (M ⊔ Q.L₁) Y S.fr₁.extM
  have le1 : (M₁ ⊔ Q.L₁ : Fld) ≤ M ⊔ Q.L₁ := sup_le_sup_right S.fr.le Q.L₁
  have rr : IsRep (Gal (M ⊔ Q.L₁)) r := S.hr.rep.mono (CharactersWithLocalConditions.Gal_anti hK)
  have rX : IsRep (Gal (M ⊔ Q.L₁)) Q.X₀ := S.repX.mono (CharactersWithLocalConditions.Gal_anti le1)
  have rZ₁ : IsRep (Gal (M ⊔ Q.L₁)) (tn r Q.X₀) := PolarisedDeformation.kf.isRep_tensorRep_of_isRep rr rX
  have cosetRepresentatives : IsCosetRepresentativeSystem Q.L₂ ((M ⊔ Q.L₁ : Fld) ⊔ Q.L₂) (prG Q.σ₁₂ Q.σ₂₂) := by
    rw [hF]
    exact S.fr₂.fl2.cosetRepresentatives
  have mv : ∀ x, (prG Q.σ₁₁ Q.σ₂₁ x)⁻¹ * prG Q.σ₁₂ Q.σ₂₂ x ∈ Gal (M ⊔ Q.L₁) :=
    mv_sup S.mv₂ S.fr₁.fl2.cosetRepresentatives.1 S.fr₂.fl2.cosetRepresentatives.1 S.le₂
  have cρ : Cong Q.L₂ ρ Q.ρ₀ := by
    have il := S.inn.old.indL tl.win.basic tl.win.hodge tl.brG tl.relT p (nN D) D.rk Q.L₁ (M ⊔ Q.L₁)
      (DeRhamInducedPairPreparation.InductionIndex D) (prG Q.σ₁₁ Q.σ₂₁) D.B₀ Q.eN (tn r Q.X₀) S.fr₁.fl2 rZ₁
    refine (il.2 Q.ρ₀ S.ρ₀.1 S.ρ₀.2).2.2.2.2 Q.L₂ (prG Q.σ₁₂ Q.σ₂₂) (tn r (xTw Q a b e')) ρ S.le₂ cosetRepresentatives mv
      (fun g hg => ?_) ?_
    · rw [hF] at hg
      have e1 := red_tw Q.X₀ (D.θ a b e') (S.fr₂.residuallyTrivialCharacters₂.red a b e' g hg)
      have h3 : tn (red r) (red (xTw Q a b e')) g = tn (red r) (red Q.X₀) g := by
        unfold tn xTw
        rw [e1]
      exact (reduction_tensor r (xTw Q a b e') g).trans (h3.trans (reduction_tensor r Q.X₀ g).symm)
    · rw [hF]
      exact hi
  have cB : Cong Q.L₂ B Q.B₀ := by
    have rZ : IsRep (Gal (M ⊔ Q.L₁)) Q.Z₀ := S.Z₀.2.mono (CharactersWithLocalConditions.Gal_anti le1)
    have il := S.inn.old.indL tl.win.basic tl.win.hodge tl.brG tl.relT p (nN D) D.rk Q.L₁ (M ⊔ Q.L₁)
      (DeRhamInducedPairPreparation.InductionIndex D) (prG Q.σ₁₁ Q.σ₂₁) D.B₀ Q.eN Q.Z₀ S.fr₁.fl2 rZ
    refine (il.2 Q.B₀ S.B₀.1 S.B₀.2).2.2.2.2 Q.L₂ (prG Q.σ₁₂ Q.σ₂₂) (zTw Q a b e') B S.le₂ cosetRepresentatives mv
      (fun g hg => ?_) ?_
    · rw [hF] at hg
      exact red_tw Q.Z₀ (D.θ a b e') (S.fr₂.residuallyTrivialCharacters₂.red a b e' g hg)
    · rw [hF]
      exact hBi
  exact cong_trans (congruent_tensor cρ fun g _ => rfl) (cong_trans hA0 (congruent_tensor (cong_symm cB) fun g _ => rfl))

end DeRhamInducedPairSetup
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
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamInducedPairSetup

theorem ioRho_holds : DeRhamInducedRep := DeRhamInducedTwist.deRhamInducedRep_aux
theorem ioCong_holds : DeRhamInducedCongruence := DeRhamPairCongruence.deRhamInducedCongruence_aux

end DeRhamInducedPairSetup
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
