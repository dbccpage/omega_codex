import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.InductionBaseChangeTensor
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ExactLifts
import Gln.Functoriality.Statements.ArchimedeanExactness.WeakLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters

open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false

namespace ReciprocityAllWeights.AdmissibleFields₃

open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open SolubleTowers.N.DeepCharacterCandidates

variable {K K' : Fld} [NumberField K] [NumberField K']

theorem induced_of_weilSystem_eq_inducedSystem (h : K ≤ K') {A : Isob K} {B : Isob K'} (e : wS A = IndS K K' (wS B)) : TotallyRealFunctoriality.IsWeilInduction h B A := by
  intro v
  have hP := (ptV K v).max
  have sB := (SolubleTowers.M.ws K' B 0).1
  have sA := (SolubleTowers.M.ws K A 0).1
  have hv : (PolarisedDeformation.pt K _ hP).v = v :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt K _ hP).ov.symm.trans (ptV K v).ov)
  funext g
  rw [← weilSystem_placePoint_eq_localChar]
  by_cases hg : g ∈ WW K (ptV K v).P
  · have D := SystemsOfFormsBasic.decomp_g h _ hP (fun w => mv (ptV K v) (ptV K' w)) (fun w hw => by
      rw [hv] at hw
      have m := mv_spec h v w hw
      exact ⟨m.1, by rw [← m.2]; exact (ptV K' w).ov⟩) (wS B) sB.2.2 hg
    rw [hv] at D
    rw [e]
    show ∑ᶠ t : Gal K ⧸ (Gal K').subgroupOf (Gal K), _ = _
    rw [D, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    have m := mv_spec h v w hw
    have hg' : g ∈ (ptV K v).W := hg
    rw [restrictConjCharacter_of_mem hg', inv_inv, ← m.2, weilSystem_placePoint_eq_localChar]
    rfl
  · rw [isCharacterSystem_eq_zero_of_not_mem sA hP hg, Finset.sum_apply]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    have hg' : g ∉ (ptV K v).W := hg
    simp [restrictConjCharacter, subgroupExtendByZero₃, hg']

theorem exactInduction : AdmissibleField.In.AutomorphicInductionClause := by
  intro K K' _ _ h a a' σ
  have uσ : AutomorphicTensorProduct.Unit {TotallyRealFunctoriality.ofUnitaryCusp σ} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp σ
  obtain ⟨A, x⟩ := (SolubleTowers.M.mx SolubleTowers.M.s1 K K' (mixAdm K K' h a a')).1 _ uσ
  obtain ⟨S, -, us, f, r, c⟩ := TotallyRealFunctoriality.dict SolubleTowers.M.Z K A
  have e : TotallyRealAndCMFunctoriality.isobaricLocalParameters S = AdmissibleField.In.isobaricFamily A := AdmissibleField.WeakLiftExact.fam_eq f r c
  have infinite := ArchimedeanWeilGroup.infAll.1 K K' h _ A uσ x.1 ((SolubleTowers.M.xw K K' h A _).1 uσ x)
  rw [AdmissibleField.WeakLiftExact.fam_one, ← e] at infinite
  exact ⟨S, us x.1, fun v => (f v).trans (TotallyRealFunctoriality.x2.par_ind SolubleTowers.M.Z (TotallyRealFunctoriality.smf SolubleTowers.M.I) SolubleTowers.N.ExactTensorProducts.rs h σ A x.1 (induced_of_weilSystem_eq_inducedSystem h x.2) v), infinite⟩

theorem exact : Exact := fun F _ a π => by
  have base : SolubleTowers.Adm FontaineMazurTheory.Automorphy.Parameters.rationals :=
    AdmissibleField.LowRankTransfers.adm_model (.refl _) (AdmissibleField.checkFields.1 _ (.inl inferInstance))
  obtain ⟨S, unitary, finite, real, -⟩ := exactInduction _ F bot_le base (AdmissibleField.LowRankTransfers.adm_model (.refl _) a) π
  exact ⟨S, unitary, finite, fun v => by first | exact real v | convert real v⟩

end ReciprocityAllWeights.AdmissibleFields₃
