import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.PeriodBasis
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.Defs

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

set_option maxHeartbeats 400000

open PeriodRingTheory (GalK)
open Topology FontaineMazurTheory.Traces.Galois

theorem isRepL (cont : Continuous R) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : PadicHodge.IsRepL ((CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e)) (localRep R e) := by
  refine ⟨F.fixingSubgroup_isOpen.preimage (LarsenPink.res_cont e), fun a ha b hb => Units.ext ?_, fun g mem => ?_⟩
  · rw [Units.val_mul, localRep_val ha, localRep_val hb, localRep_val (mul_mem ha hb), map_mul]
    exact (isExtended_matrixOf R).mul _ ha _ hb
  obtain ⟨s, hs⟩ := (range_inclusion F).ge mem
  have at_s : ContinuousAt (matrixOf R) (PadicHodge.res e g) := hs ▸ (isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb F).continuousAt_iff.1
    ((Units.continuous_val.comp cont).congr fun s => (matrixOf_apply R s).symm).continuousAt
  exact (at_s.comp (LarsenPink.res_cont e).continuousAt).continuousWithinAt.congr (fun _ m => localRep_val m) (localRep_val mem)

theorem isWeilDeligneAt_of_isFontaine {α} (hα : IsToFontaine (ℓ := ℓ) α) (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R)
    (along : PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P) (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V) : IsFontaineWeilDeligneAt R e V := by
  obtain ⟨e₀, along₀, Ω, near, mono, clause⟩ := exists_fullBasis cont dR hV (neg_ne_zero.2 (NeZero.ne (ℓ : PadicAlgCl ℓ)))
  refine IsFontaineWeilDeligneAt.move ?_ (WeilDeligneTheory.ptV F v).max along₀ along
  obtain ⟨O, sub, isOpen, one⟩ := eventually_nhds_iff.1 (near.and (eventually_mem F e₀))
  obtain ⟨H, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  have mul (A B : Matrix (Fin r) (Fin r) (PeriodRing ℓ)) : (A * B).map α = A.map α * B.map α := Matrix.map_mul (f := α.toRingHom)
  have scalars (A : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) : (up A).map α = A.map (algebraMap _ _) := Matrix.ext fun _ _ => α.commutes _
  have action (g) (mem : PadicHodge.res e₀ g ∈ CharactersWithLocalConditions.Gal F) : PadicHodge.act PadicHodge.σS (localRep R e₀) g (Ω.val.map α) =
      (up (matrixOf R (Periods.restrict e₀ g)) * Ω.val.map (act g)).map α := by
    rw [PadicHodge.act, localRep_val mem, res_eq, mul, scalars]
    exact congrArg _ (Matrix.ext fun _ _ => (hα.act ..).symm)
  have iterate (a : ℕ) (x) : (PadicHodge.algClosureTensorMap PadicHodge.φS)^[a] (α x) = α ((frob ℓ ^ a) x) := by
    induction a generalizing x with
    | zero => rfl
    | succ a ih => rw [Function.iterate_succ_apply, ← hα.frob, ih, pow_succ, AlgHom.mul_apply]
  have iterate' (a : ℕ) (A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)) : (A.map α).map (PadicHodge.algClosureTensorMap PadicHodge.φS)^[a] = (A.map ⇑(frob ℓ ^ a)).map α :=
    Matrix.ext fun _ _ => iterate ..
  have inside {g} (m : g ∈ H.toSubgroup) : PadicHodge.res e₀ g ∈ CharactersWithLocalConditions.Gal F := res_eq e₀ g ▸ (sub g (le m)).2
  obtain ⟨W, hW⟩ : ∃ W : GL (Fin r) (FontaineRing ℓ), W.val = Ω.val.map α := ⟨GeneralLinearGroup.map α.toRingHom Ω, rfl⟩
  refine ⟨isRepL cont e₀, H.toSubgroup, W, H.isOpen, fun _ => inside, fun g m => ?_, ?_, fun g m a b deg => ?_⟩ <;> rw [hW]
  · rw [action g (inside m), (sub g (le m)).1]
  · rw [← scalars, ← mul, ← mono]
    exact Matrix.ext fun _ _ => (hα.der _).trans (map_smul α ..).symm
  · rw [action g m, iterate', iterate', clause g (res_eq e₀ g ▸ m) a b deg, mul, scalars, ← res_eq]
    rfl

end ReciprocityAllWeights.LocalGlobalCompatibility
