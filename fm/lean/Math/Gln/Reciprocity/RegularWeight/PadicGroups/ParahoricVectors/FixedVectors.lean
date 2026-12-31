import Gln.Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.GaleRyser
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.CuspidalSupport
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyReal
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.WeightMonodromyVariants
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

open AutomorphicComparison (Rp GLv)
noncomputable section
namespace NormFunctor.IwahoriParahoricFixedVectors
open NormFunctor.GaleRyserInequalities

theorem cl_of_rec {x : WeilDeligneTheory.Pt} {m m' : ℕ} {ρ : Rp (GLv (Fin m) x.v)} {ρ' : Rp (GLv (Fin m') x.v)} (g : ρ.Good)
    (g' : ρ'.Good) (h : AutomorphicRepresentationsGL.rec' x _ ρ = AutomorphicRepresentationsGL.rec' x _ ρ') : LocalHarmonicAnalysis.LinkedSegments.cl ρ = LocalHarmonicAnalysis.LinkedSegments.cl ρ' := by
  have R := (LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 x
  have hm : m = m' := by
    have a := R.dim _ ρ g
    have b := R.dim _ ρ' g'
    rw [h, b] at a
    simpa using a.symm
  subst hm
  obtain ⟨e, he⟩ := R.inj _ ρ ρ' g g' h
  refine LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨Equiv.refl _, e, fun g y => ?_⟩
  have : (AutomorphicRepresentationsGL.reidx (Equiv.refl (Fin m)) ρ).π g = ρ.π g := by
    simp only [AutomorphicRepresentationsGL.reidx, Matrix.reindexAlgEquiv_refl]; rfl
  rw [this]; exact he g y

theorem mem_sum_map {α β : Type*} (s : Multiset α) (f : α → Multiset β) {a : α} (ha : a ∈ s) {b : β}
    (hb : b ∈ f a) : b ∈ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp at ha
  | cons c s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_add]
    rcases Multiset.mem_cons.1 ha with rfl | h
    · exact Or.inl hb
    · exact Or.inr (ih h)

theorem supp_nu_of_unr {x : WeilDeligneTheory.Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (hn : 0 < n)
    (hu : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.rec' x _ ρ))) :
    ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl ρ), ∃ z, c = BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z) := by
  intro c hc
  have cu : LocalHarmonicAnalysis.LinkedSegments.Cu c := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simpa using hn) c hc
  obtain ⟨a, ha⟩ := LocalLanglandsCorrespondence.exp.core LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal cu
  have hmem : ((a, 0), LocalHarmonicAnalysis.GeometricLemma.nx c) ∈ SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.rec' x _ ρ) := by
    rw [← SolubleTowers.SmallParameters.sum_R LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal g hn]
    exact mem_sum_map _ SolubleTowers.SmallParameters.R hc (by rw [SolubleTowers.SmallParameters.R, ha]; exact Multiset.mem_singleton_self _)
  have ua : WeilDeligneTheory.IsUnramifiedIrreducible a := (hu _ hmem).2
  obtain ⟨z, hz⟩ := AutomorphicRepresentationsGL.Lc.exists_unramifiedPoint_eq ua (LocalHarmonicAnalysis.GeometricLemma.nx c)
  refine ⟨z, ?_⟩
  obtain ⟨m, σ, ⟨m0, gσ, -⟩, hσ⟩ := cu
  have e1 : AutomorphicRepresentationsGL.rec' x _ σ = {AutomorphicRepresentationsGL.Lc.un x z} := by
    rw [← SolubleTowers.SmallParameters.rec_cl LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal gσ, hσ, SolubleTowers.SmallParameters.R, ha, hz]
  have g1 := AutomorphicRepresentationsGL.Lc.good_tw (AutomorphicRepresentationsGL.Lc.good_triv (x := x) (ι := Fin 1)) z
  have e2 := (SolubleTowers.SmallParameters.rec_cl LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal g1).symm.trans
    ((congrArg SolubleTowers.SmallParameters.R (BaseChangeAndInduction.CuspFormLocalComponents₂.cl_triv_tw (x := x) (ι := Fin 1) (by simp) z)).trans (RegularReciprocity.IwahoriCuspidalSupport.R_nu LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal x z))
  rw [← hσ, ← BaseChangeAndInduction.CuspFormLocalComponents₂.cl_triv_tw (x := x) (ι := Fin 1) (by simp) z]
  exact cl_of_rec gσ g1 (e1.trans e2.symm)

theorem fixes_iwahori_of_unramified {L : Fld} [NumberField L] {n : ℕ} (π : Cusp L (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hn : 0 < n) (hu : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphyLifting.MonodromyCompatibility.recT π P hP))) :
    AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt L P hP).v) (AutomorphicRepresentationsGL.Iw (PolarisedDeformation.pt L P hP).v n) := by
  have g := (BaseChangeAndInduction.Main.glob L n π (PolarisedDeformation.pt L P hP).v hn).1
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup]
  refine (AutomorphicTensorProduct.ParahoricSubgroups.iwahori_fixed_iff_unramified_support (x := PolarisedDeformation.pt L P hP) hn g).2 (supp_nu_of_unr g hn ?_)
  have e : AutomorphyLifting.MonodromyCompatibility.recT π P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (PolarisedDeformation.pt L P hP) π) :=
    AutomorphyLifting.TrivialMonodromyCompatibility.LocalGlobalTotallyRealAssembly.normalizedParameter_eq_shift (⟨L, inferInstance, π⟩ : AutomorphicRepresentationsGL.FC n) P hP
  rw [e, SymmetricPowerDeduction.Loc.sup_shift, SymmetricPowerDeduction.Loc.unr_shift] at hu
  exact hu

theorem jordanTypePowerRank_map {r : ℕ} (l : Fin r → ℕ) (k : ℕ) : jordanTypePowerRank (Finset.univ.val.map l) k = ∑ j, (l j - k) := by
  unfold jordanTypePowerRank; rw [Multiset.map_map]; rfl

theorem jordanTypePowerRank_le_of_parahoricFixed {L : Fld} [NumberField L] {n : ℕ} (π : Cusp L (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hn : 0 < n) (lam : Multiset ℕ) (hs : lam.sum = n) (h : PolarisedDeformation.HasParahoricFixedVector π P (conjugatePartitionParts lam)) :
    ∀ k, jordanTypePowerRank (AutomorphyLifting.MonodromyCompatibility.parameterJordanType (AutomorphyLifting.MonodromyCompatibility.recT π P hP)) k ≤ jordanTypePowerRank lam k := by
  have fI := AutomorphyLifting.Y.GaleRyserZeroOneMatrices.fixes_iwahori_of_parahoricFixed h hP
  obtain ⟨g, w, -⟩ := BaseChangeAndInduction.Main.glob L n π (PolarisedDeformation.pt L P hP).v hn
  obtain ⟨r, l, sg⟩ := AutomorphicTensorProduct.exists_segments_of_generic hn g w
  obtain ⟨sl, q⟩ := AutomorphyLifting.Y.GaleRyserZeroOneMatrices.ineq_of BaseChangeAndInduction.Main.glob hn h hP sg
  have hj : AutomorphyLifting.MonodromyCompatibility.parameterJordanType (AutomorphyLifting.MonodromyCompatibility.recT π P hP) = Finset.univ.val.map l :=
    (AutomorphyLifting.MonodromyCompatibility.JordanTypeOfParameter.parameterJordanType_global_eq_local π P hP g).trans (AutomorphyLifting.MonodromyCompatibility.JordanTypeOfParameter.parameterJordanType_unlinked_segments _ g sg fI)
  intro k
  rw [hj, jordanTypePowerRank_map]
  exact (ineq_iff l lam (sl.trans hs.symm)).1 q k

theorem parahoricFixed_of_jordanTypePowerRank_le {L : Fld} [NumberField L] {n : ℕ} (π : Cusp L (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hn : 0 < n) (lam : Multiset ℕ) (hs : lam.sum = n)
    (hu : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphyLifting.MonodromyCompatibility.recT π P hP)))
    (hr : ∀ k, jordanTypePowerRank (AutomorphyLifting.MonodromyCompatibility.parameterJordanType (AutomorphyLifting.MonodromyCompatibility.recT π P hP)) k ≤ jordanTypePowerRank lam k) : PolarisedDeformation.HasParahoricFixedVector π P (conjugatePartitionParts lam) := by
  have fI := fixes_iwahori_of_unramified π P hP hn hu
  obtain ⟨g, w, -⟩ := BaseChangeAndInduction.Main.glob L n π (PolarisedDeformation.pt L P hP).v hn
  obtain ⟨r, l, sg⟩ := AutomorphicTensorProduct.exists_segments_of_generic hn g w
  have hj : AutomorphyLifting.MonodromyCompatibility.parameterJordanType (AutomorphyLifting.MonodromyCompatibility.recT π P hP) = Finset.univ.val.map l :=
    (AutomorphyLifting.MonodromyCompatibility.JordanTypeOfParameter.parameterJordanType_global_eq_local π P hP g).trans (AutomorphyLifting.MonodromyCompatibility.JordanTypeOfParameter.parameterJordanType_unlinked_segments _ g sg fI)
  have sl : ∑ j, l j = n := AutomorphicTensorProduct.HasUnlinkedSegmentLengths.sum sg fI
  refine AutomorphyLifting.Y.GaleRyserZeroOneMatrices.of_ineq BaseChangeAndInduction.Main.glob hn hP fI sg (conjugatePartitionParts_pos lam) (by rw [sum_conjugatePartitionParts, hs]) sl
    ((ineq_iff l lam (sl.trans hs.symm)).2 fun k => ?_)
  have := hr k
  rwa [hj, jordanTypePowerRank_map] at this

theorem par_le {L : Fld} [NumberField L] {n : ℕ} (v : Pl L) (β : SymplecticTransfer.Blocks n) :
    (AutomorphicTensorProduct.Par v β : Subgroup (GL (Fin n) (Fv L v))) ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) :=
  (Subgroup.closure_le _).2 fun g hg => hg.1

theorem principalCongruenceSubgroup_one_le_parahoric {L : Fld} [NumberField L] {n : ℕ} (v : Pl L) (β : SymplecticTransfer.Blocks n) :
    SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) 1 ≤ (AutomorphicTensorProduct.Par v β : Subgroup (GL (Fin n) (Fv L v))) := fun g hg => by
  have hc := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg
  refine Subgroup.subset_closure ⟨hc.1, fun a b hab => ?_⟩
  have := hc.2 a b
  have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
  rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, pow_one] at this
  exact this.trans_lt (SymplecticTransfer.inv_residueCard_lt_one₂ v)

theorem par_open {L : Fld} [NumberField L] {n : ℕ} (v : Pl L) (β : SymplecticTransfer.Blocks n) :
    IsOpen ((AutomorphicTensorProduct.Par v β : Subgroup (GL (Fin n) (Fv L v))) : Set (GL (Fin n) (Fv L v))) :=
  Subgroup.isOpen_mono (principalCongruenceSubgroup_one_le_parahoric v β) (SymplecticTransfer.principalCongruenceSubgroupGL_open 1)

end NormFunctor.IwahoriParahoricFixedVectors

end
