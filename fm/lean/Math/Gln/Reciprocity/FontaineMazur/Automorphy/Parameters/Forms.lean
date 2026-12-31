import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Tensor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Hypotheses

open NumberField Filter FontaineMazurTheory.Local.Parameters SymmetricPowerDeduction.Loc

namespace FontaineMazurTheory.Automorphy.Parameters

variable [Correspondence] {P Q : Parameter chosen} {π : AutomorphicRepresentationsGL.UC rationals}

theorem dim_parameter_finite (π : AutomorphicRepresentationsGL.UC rationals) (v) : parameterDim ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) = π.1.1 := by
  exact (((LocalCoefficients.recs Correspondence.supercuspidal).1 (WeilDeligneTheory.ptV rationals v)).dim _ _ (LocalCoefficients.locF_holds _ _ π.1.2 v).1.1).trans (Fintype.card_fin _)

theorem dim_parameter_real (π : AutomorphicRepresentationsGL.UC rationals) (w) : parameterDim (l := WeilDeligneTheory.locR) ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re w) = π.1.1 := by
  exact AutomorphicRepresentationsGL.parR_dim ((((LocalCoefficients.locInf _ _ π.1.2).1 w).1 _).2 rfl)

theorem eventually_unr (π : AutomorphicRepresentationsGL.UC rationals) : ∀ᶠ v in cofinite, Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) := by
  filter_upwards [(LocalHarmonicAnalysis.flathAll _ _ π.1.2).unr] with v spherical
  have loc := (LocalCoefficients.locF_holds _ _ π.1.2 v).1
  exact ((LocalLanglandsCorrespondence.recs.locP Correspondence.supercuspidal).cas (WeilDeligneTheory.ptV rationals v) _ _ loc.1).1 (spherical _ loc)

theorem sat_of_heckeM {v α} (h : AutomorphicRepresentationsGL.HeckeM (π.1.2.loc v) α) : Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ∧ sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) = AutomorphicRepresentationsGL.ms α := by
  exact AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP Correspondence.supercuspidal) (x := WeilDeligneTheory.ptV rationals v) (LocalCoefficients.locF_holds _ _ π.1.2 v).1.1 h

theorem isBounded_of_mem (mem : P ∈ cuspidal) : P.IsBounded (1 / 2) := by
  obtain ⟨π, tempered, h⟩ := mem
  exact h.isBounded tempered.1 (tempered.2.1 _) (fun v => (dim_parameter_finite π v).trans (dim_parameter_real π _).symm) (eventually_unr π)

omit [Correspondence] in
theorem exists_writes_sum {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum rationals} (unitary : TotallyRealAndCMFunctoriality.Unitary S) (fin : ∀ v, IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v))
    (re : ∀ w, ∀ a ∈ (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re w, a.2 = 0) : ∃ R ∈ AddSubmonoid.closure cuspidal, Writes R (TotallyRealAndCMFunctoriality.isobaricLocalParameters S) := by
  induction S using Multiset.induction with
  | empty => exact ⟨0, zero_mem _, fun _ => .zero, rfl⟩
  | cons x S ih =>
    obtain ⟨zero, unitary⟩ := Multiset.forall_mem_cons.1 unitary
    have e (v) : (TotallyRealAndCMFunctoriality.isobaricLocalParameters (x ::ₘ S)).fin v = (TotallyRealAndCMFunctoriality.cuspidalLocalParameters x.1).fin v + (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v := by simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, zero, shift]
    have e' (w) : (TotallyRealAndCMFunctoriality.isobaricLocalParameters (x ::ₘ S)).re w = (TotallyRealAndCMFunctoriality.cuspidalLocalParameters x.1).re w + (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re w := by simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, zero]
    simp only [e, e', IsTemperedParameter₂, Multiset.mem_add] at fin re
    obtain ⟨R, mem, hR⟩ := ih unitary (fun v a k => fin v a (.inr k)) fun w a k => re w a (.inr k)
    obtain ⟨P, hP⟩ := exists_writes (TotallyRealAndCMFunctoriality.cuspidalLocalParameters x.1)
    exact ⟨P + R, add_mem (AddSubmonoid.subset_closure ⟨x.1, ⟨fun v a k => fin v a (.inl k), fun w a k => re w a (.inl k),
      fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)).elim⟩, hP⟩) mem,
      fun p => e _ ▸ (hP.finite p).add (hR.finite p), by rw [e', Multiset.map_add, ← hP.real, ← hR.real]; rfl⟩

theorem exists_product (mem : P ∈ cuspidal) (mem' : Q ∈ cuspidal) : ∃ R ∈ AddSubmonoid.closure cuspidal,
    R.completed = (P.tensor Q).completed ∧ ∀ p j g, HasDegree j g → R.trace p j g = P.trace p j g * Q.trace p j g := by
  have temp {l : SymmetricPowerDeduction.Loc} {φ ψ : l.Par} (h : IsTemperedParameter₂ φ) (h' : IsTemperedParameter₂ ψ) : IsTemperedParameter₂ (tenP φ ψ) := by
    simp only [IsTemperedParameter₂, tenP, Multiset.mem_bind, Multiset.mem_map]
    rintro _ ⟨a, ha, b, hb, c, -, rfl⟩
    simp [h a ha, h' b hb]
  obtain ⟨π, t, hP⟩ := mem
  obtain ⟨π', t', hQ⟩ := mem'
  obtain ⟨S, -, -, same⟩ := Correspondence.transfers.c2 rationals π π'
  obtain ⟨unitary, fin, re⟩ := same (.inl (.of_forall t.1))
  obtain ⟨R, mem, hR⟩ := exists_writes_sum unitary (fun v => fin v ▸ temp (t.1 v) (t'.1 v))
    fun w => re w ▸ temp (l := WeilDeligneTheory.locR) (t.2.1 w) (t'.2.1 w)
  exact ⟨R, mem, hP.tensor hQ hR fin (re _)⟩

end FontaineMazurTheory.Automorphy.Parameters
