import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TaylorWilesPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace TaylorWilesDataTransfer
variable {L : Fld} [NumberField L]

theorem w_eq {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) : w = TaylorWilesPrimePlace.placeUnder (L := L) P hO.1 :=
  IsDedekindDomain.HeightOneSpectrum.ext hO.2.symm

theorem dvd_norm {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) {φ : G} {l n : ℕ} [Fact l.Prime]
    (hφ : IsFrob (PolarisedDeformation.kp L) P φ) (hs : loc (PolarisedDeformation.kp L) P ≤ Gal L ⊓ Gal (cyc (l ^ (n + 2))))
    (hl : (l : Zb) ∉ P) : IsFrob L P φ ∧ l ^ (n + 2) ∣ Ideal.absNorm w.asIdeal - 1 := by
  have := hO.1
  have hm := hs (WeilDeligneTheory.frob_loc hφ)
  obtain ⟨-, hφL⟩ := FrobeniusAtSplitPlace.frob_up TaylorWilesPrimePlace.totallyRealSubfield_le₂ hφ hm.1
  refine ⟨hφL, ?_⟩
  have lp := (Fact.out : l.Prime)
  have NP : ((l ^ (n + 2) : ℕ) : Zb) ∉ P := by
    rw [Nat.cast_pow]; exact fun h => hl (hO.1.isPrime.mem_of_pow_mem _ h)
  have h1 : 1 < l ^ (n + 2) := Nat.one_lt_pow (by omega) lp.one_lt
  rw [w_eq hO, TaylorWilesPrimePlace.absNorm_placeUnder]
  exact FrobeniusAtSplitPlace.dvd_qq_sub_one_of_isFrob h1 NP hφL hm.2

end TaylorWilesDataTransfer
end NormFunctor

namespace WeightedShifting
open NormFunctor

theorem taylorWilesData_transfer_holds : WeightedShifting.TaylorWilesDataComparison := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm hfd hG hF htw T hQ hS hD
  have hO : ∀ i, TameTaylorWilesSystems.Ov (Y.w i) (Q.P i) := htw.ov
  have hwS : ∀ i, Y.w i ∉ S := fun i => (hS _ _ (hO i)).1 (hQ.out i)
  have hlP : ∀ i, (l : Zb) ∉ Q.P i := fun i => by
    have h := hwS i
    rw [TaylorWilesDataTransfer.w_eq (hO i)] at h
    exact TaylorWilesPrimePlace.nat_notMem (hQ.max i) (fun h' => h (hG.ell _ h'))
  have hT : ∀ i, IsFrob L (Q.P i) (Q.φ i) ∧ l ^ (n + 2) ∣ Ideal.absNorm (Y.w i).asIdeal - 1 := fun i =>
    TaylorWilesDataTransfer.dvd_norm (hO i) (hQ.frob i) (hQ.split i) (hlP i)
  have hτL : ∀ i, Q.τ i ∈ Ine (Q.P i) ⊓ Gal L := fun i =>
    ⟨(hQ.tame i).1.1, hD i (Ine_le_Dec _ (hQ.tame i).1.1)⟩
  have htl : ∀ i, TaylorWilesLocalData₂ (l ^ n) (TaylorWilesLocalData.unitOf (TameTaylorWilesSystems.rc (Y.w i) (Q.P i) (Q.φ i)⁻¹))
      (TaylorWilesLocalData.unitOf (TameTaylorWilesSystems.rc (Y.w i) (Q.P i) (Q.τ i))) := fun i =>
    TaylorWilesLocalData.twLoc (hO i) TaylorWilesPrimePlace.totallyRealSubfield_le₂ (fun g hg => hD i hg.1) l n (hT i).1 (hQ.tame i)
      ((pow_dvd_pow l (by omega)).trans (hT i).2)
  have eϖ : ∀ i, Y.ϖ i = TaylorWilesLocalData.unitOf (TameTaylorWilesSystems.rc (Y.w i) (Q.P i) (Q.φ i)⁻¹) := fun i =>
    Units.ext ((htw.uni i).trans (TaylorWilesLocalData.coe_unitOf₃ (TaylorWilesLocalData.rc_ne' (hO i) (hT i).1)).symm)
  have eu : ∀ i, Y.u i = TaylorWilesLocalData.unitOf (TameTaylorWilesSystems.rc (Y.w i) (Q.P i) (Q.τ i)) := fun i =>
    Units.ext ((htw.dia i).trans (TaylorWilesLocalData.coe_unitOf₃ (TaylorWilesLocalData.rc_ne (hO i) (hτL i))).symm)
  obtain ⟨-, -, -, sm, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict L hF.fd
  have hB := hF.bl.1
  have hsp : ∀ i, UnitarySimilitudeShimura.SplitE E₀ (Y.w i) := fun i => by
    have e : (UnitarySimilitudeShimura.FromSplitPrimes.pk L (Q.P i) (hQ.max i)).v = Y.w i := IsDedekindDomain.HeightOneSpectrum.ext (hO i).2
    have := UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec hB.iq hB.le (hQ.max i) ((hD i).trans (Gal_anti hB.le))
    rw [e] at this
    exact this
  have hne : ∀ i, UnitaryLift.cP (Y.w i) ≠ Y.w i := fun i e => by
    obtain ⟨x, h1, -, h2⟩ := hsp i
    exact h2 (by change x ∈ (UnitaryLift.cP (Y.w i)).asIdeal; rw [e]; exact h1)
  refine ⟨⟨fun i => ⟨hwS i, hne i, ?_⟩, fun i j h => hQ.inj i j ((sm _ _ _ _ (hO i) (hO j)).2 (Or.inl h.symm)),
    fun i => by rw [eϖ i, eu i]; exact htl i,
    fun i => ⟨hO i, (hT i).1, hτL i, htw.uni i, htw.dia i⟩⟩,
    fun i => ⟨hsp i, UnitarySimilitudeShimura.E.splitE_c hB.iq (hsp i), (hT i).2, by rw [TaylorWilesPrimePlace.absNorm_cP₂]; exact (hT i).2⟩⟩
  rintro ⟨j, hj⟩
  obtain rfl := hQ.inj i j ((sm _ _ _ _ (hO i) (hO j)).2 (Or.inr hj))
  exact hne i hj.symm

end WeightedShifting

end
