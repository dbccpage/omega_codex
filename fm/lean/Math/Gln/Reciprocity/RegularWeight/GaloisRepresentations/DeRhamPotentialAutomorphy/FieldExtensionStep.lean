import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Untensoring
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
namespace FieldExtensionStep

variable {p : ℕ} [Fact p.Prime]

theorem deRhamPolarisedFactor_mono (i : In) {d : ℕ} {ι : Ql p ≃+* ℂ} {M₁ M M₁' M' : Fld} [NumberField M₁] [NumberField M₁']
    (hle : M₁ ≤ M₁') (hle' : M ≤ M') (hMd : Fd M₁) (hM'd : Fd M₁') {X : Rep d (Ol p)} {u : ℤ} {ν : Multiset ℤ}
    {x : Ideal Zb → Multiset ℤ} {κ : ℤ} {J : Type} {e : J → ℕ} {τ : ∀ l, Rep (e l) (Ol p)} (hd : 0 < d)
    (h : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamPolarisedFactor ι M₁ M X u ν x κ τ) : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamPolarisedFactor ι M₁' M' X u ν x κ τ := by
  have T := i.old.sharedTransfer
  obtain ⟨α, ha⟩ := h.aut
  have hrep : IsRep (Gal M₁) X := (F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι M₁ u _ X α hd hMd ha).1
  have hrep' : IsRep (Gal M₁') X := FillerWeightSums.rep_mono hle hrep
  have hfin : FiniteDimensional ℚ M₁ := inferInstance
  have hfin' : FiniteDimensional ℚ M₁' := inferInstance
  have hirr : Irr (Gal M₁') (gen X) :=
    (T.spanT p d d M₁' X X X hd hfin' hrep' hrep' hrep').2.2.2 (h.str M₁' hle hfin')
  obtain ⟨π', ha', -⟩ := T.bc p d ι M₁ M₁' u _ X α hd hMd hM'd hle ha hirr
  refine ⟨⟨π', ha'⟩, ((i.drL p ι M₁ hMd).1 d X _ hrep h.dr).1 M₁' hle hM'd |>.1,
    fun N hN hf => h.str N (hle.trans hN) hf, h.gap, fun Q hQ => ?_, fun l N hN hf hi => h.free l N (hle'.trans hN) hf hi⟩
  have hw := h.jw Q hQ
  unfold HasMonodromyCharacter at hw ⊢
  by_cases hpQ : (p : Zb) ∈ Q
  · rw [if_pos hpQ] at hw ⊢
    exact ((((i.jordanTypeAtP p M₁ Q hfin hQ hpQ).1 d X hrep).2.2.1 M₁' hle hfin' (x Q)).mp hw)
  · rw [if_neg hpQ] at hw ⊢
    obtain ⟨β, hjt, hw⟩ := hw
    exact ⟨β, ((i.old.jordanTypeFirst p).2.2.1 d M₁ M₁' Q X β hfin hle hfin' hQ hpQ
      (AuxiliaryRepAscent.rep_sub inf_le_right hrep)).mp hjt, hw⟩

end FieldExtensionStep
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
namespace FieldExtensionStep₂

variable {p : ℕ} [Fact p.Prime]

theorem xStepF : DeRhamExtensionStep.XStepF := by
  intro i fu p n d _ ι K Y Y' r D L₀ L M₁ M _ _ σ₁ σ₂ t₀ X u ν x κ C κ' J _ e τ hd hr hY fr av hL hτ xi
  have kit := i.old.sharedTransfer.avoidFieldsTransfer
  have T := i.old.sharedTransfer
  have fdL : FiniteDimensional ℚ L := fr.fl1.fdL.1.fd
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fdL }
  have fd1 : Fd M₁ := fr.fl1.fdM
  have fd2 : Fd M := fr.fl2.fdM
  have hXM : IsRep (Gal M) X := FillerWeightSums.rep_mono fr.le xi.rep
  have uXM : AutomorphyLifting.UnrAe M X := FillerWeightSums.unr_mono fr.le xi.unr
  have drXM : DrW M (fun _ => ν) X := (((i.drL p ι M₁ fd1).1 d X _ xi.rep xi.xp.dr).1 M fr.le fd2).1
  have hTl : ∀ l, ∃ νl : HodgeTateWeightFamily p, IsRep (Gal M) (tn (τ l) X) ∧ AutomorphyLifting.UnrAe M (tn (τ l) X) ∧ DrW M νl (tn (τ l) X) ∧
      ∃ c : ℤ, ∀ j, ∀ y ∈ νl j, |y| ≤ c := by
    intro l
    obtain ⟨h1, h2, μl, hμl⟩ := hτ l
    have dM := i.drL p ι M fd2
    have htr := T.auxiliaryHypothesis₃ p (e l) d M (τ l) (τ l) X fd2 h1 h1 hXM
    have hdr := ((dM.1 (e l) (τ l) μl h1 hμl).2.2.1 d X _ hXM drXM).1
    exact ⟨_, htr.1, htr.2.2.2.1 h2 uXM, hdr, (dM.1 _ _ _ htr.1 hdr).2.2.2.2.2.2.1⟩
  choose νl hTr hTu hTd Cl hCl using hTl
  have hCt : ∀ l, Cl l ≤ ∑ l, |Cl l| := fun l =>
    (le_abs_self _).trans (Finset.single_le_sum (fun l _ => abs_nonneg (Cl l)) (Finset.mem_univ l))
  have hCt0 : 0 ≤ ∑ l, |Cl l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  obtain ⟨Z, hZ, -, hMZ, hup⟩ := fu p n ι K Y r D L M₁ M σ₁ σ₂ hr hY fr
  have : FiniteDimensional ℚ Z := hZ.fin
  have : FiniteDimensional ℚ Y' := av.fin
  obtain ⟨Yv, hYv, hle⟩ := kit.1 L (Z ⊔ Y') fr.fl1.fdL inferInstance
  have hfieldLeYv : M₁ ≤ Yv := fr.le.trans (hMZ.trans (le_sup_left.trans hle))
  obtain ⟨L', hN1, a, b, Yn, πn, π', ext1, fd1', hab, hgap, blk, aut, -⟩ :=
    (i.blkEx p ι).1 D.M₀ L M₁ Yv (Fin D.c) σ₁ D.B₀ (D.Uw t₀) (|κ'| + 2 * |C| + 2 * ∑ l, |Cl l|) fr.lab.bf
      fr.lab.mu fr.lab.le fr.fl1 (fr.lab.spw t₀) hYv hfieldLeYv (fr.lab.separationOverP t₀)
  have : NumberField (M ⊔ L' : Fld) := by
    have heq : (M ⊔ L' : Fld) = M ⊔ (M₁ ⊔ L') := by rw [← sup_assoc, sup_eq_left.mpr fr.le]
    rw [heq]
    exact { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hLL' : L ≤ L' := kit.2.2.2.1 _ _ _ ext1
  have hext : Ext L₀ L' Y' := AuxiliaryRepFieldStep.ext_two kit hL ext1 (le_sup_right.trans hle)
  obtain ⟨σ₁', σ₂', hmv, fr'⟩ := hup Yv L' (le_sup_left.trans hle) ext1
  have fd2' : Fd (M ⊔ L') := fr'.fl2.fdM
  have h12 : (M₁ ⊔ L' : Fld) ≤ M ⊔ L' := sup_le_sup_right fr.le _
  have xi' : DeRhamExtensionStep.DeRhamInductionInvariant ι (M₁ ⊔ L') (M ⊔ L') X u ν x κ C τ :=
    ⟨FieldExtensionStep.deRhamPolarisedFactor_mono i le_sup_left le_sup_left fd1 fd1' hd xi.xp, FillerWeightSums.rep_mono le_sup_left xi.rep,
      FillerWeightSums.unr_mono le_sup_left xi.unr, xi.bd⟩
  have fw := F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι (M₁ ⊔ L') 1 _ Yn π' (by norm_num) fd1' aut
  obtain ⟨πu, blk2⟩ := (i.blkEx p ι).2 (M₁ ⊔ L') (D.Uw t₀) a b Yn πn fd1' blk (M ⊔ L') fd2' h12
  have habs : |a - b| = b - a := by
    rw [abs_sub_comm]; exact abs_of_pos (by linarith [abs_nonneg κ', abs_nonneg C])
  have dX : Dens (M₁ ⊔ L') Yn X :=
    i.dens p d (M₁ ⊔ L') Yn X a b C (fun _ => ν) fd1' fw.1 blk.big blk.dr xi'.rep xi'.unr fw.2.1 xi'.xp.dr
      (fun _ y hy => xi.bd y hy) (by rw [habs]; linarith [le_abs_self C, abs_nonneg κ'])
  have dT : ∀ l, Dens (M ⊔ L') Yn (tn (τ l) X) := fun l =>
    i.dens p _ (M ⊔ L') Yn (tn (τ l) X) a b (Cl l) (νl l) fd2' (FillerWeightSums.rep_mono h12 fw.1) blk2.big blk2.dr
      (FillerWeightSums.rep_mono le_sup_left (hTr l)) (FillerWeightSums.unr_mono le_sup_left (hTu l)) (FillerWeightSums.unr_mono h12 fw.2.1)
      (((i.drL p ι M fd2).1 _ _ _ (hTr l) (hTd l)).1 (M ⊔ L') le_sup_left fd2').1 (hCl l)
      (by rw [habs]; linarith [hCt l, abs_nonneg κ', abs_nonneg C])
  have th : DeRhamExtensionStep.AreUnramifiedDeRhamReps (M ⊔ L') τ := fun l => by
    obtain ⟨h1, h2, μl, hμl⟩ := hτ l
    exact ⟨FillerWeightSums.rep_mono le_sup_left h1, FillerWeightSums.unr_mono le_sup_left h2,
      μl, (((i.drL p ι M fd2).1 _ _ _ h1 hμl).1 (M ⊔ L') le_sup_left fd2').1⟩
  exact ⟨L', hN1, inferInstance, σ₁', σ₂', a, b, Yn, πn, π', hLL', hext, hmv, fr', hab,
    by linarith [le_abs_self κ', abs_nonneg C], blk, aut, xi', dX, dT, th⟩

end FieldExtensionStep₂
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
