import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open DoubleCosetOrbitIsotypic SphericalHeckeSystem in
theorem endOf_holds : EndOf := by
  intro hCI hW _ hPar hTop
  have Q : UnitaryTraceFormula.AllK fun E _ _ => ∀ N, 0 < N → ∀ σ, ParabolicCohomologyVanishing E N 1 σ := by
    intro E _ _ N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN σ
      have hTopE := hTop E N hN (fun σ h => hPar E N (fun N' hlt hp σ => ih N' hlt hp σ) σ h)
      intro S m a δ _ _ W θ k hm ha hA hn
      by_cases hσ : ∃ j ∈ σ, 0 < j ∧ j < N
      · exact hPar E N (fun N' hlt hp σ => ih N' hlt hp σ) σ hσ S m a δ W θ k hm ha hA (fun h => hn (iso_mono h))
      · refine dies_cohW_parabolic_of_eq_top hCI (parS_eq_top_of_not_exists E N σ hσ) a _ W k (dies_cohW_of_algebraic hCI hW a θ k (fun l Wl hWl => ?_) W hA)
        by_contra hnd
        have hLv := levG_levP₂ (N := N) UnitaryTraceFormula.os0 hm
        obtain ⟨-, Pi, hPi, hloc⟩ := hTopE l.a _ (matRep Wl) (principalLevel₂ N m) S (TS S N) a θ (sOf E N S) k (isWt_of l Wl hWl) hLv
          (sOf_sph a ha) hnd (fun h => hn (by rw [← sOf_sys]; exact iso_mono h))
        exact hn (by
          have := iso_of UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds hN a θ (sOf E N S) hLv (sOf_sph a ha) hPi hloc
          rwa [sOf_sys] at this)
  have hT : UnitaryTraceFormula.AllK fun E _ _ => ∀ N, 0 < N → Top E N := fun E _ _ N hN =>
    hTop E N hN (fun σ h => hPar E N (fun N' hlt hp σ => Q E N' hp σ) σ h)
  refine ⟨?_, ?_⟩
  · intro E _ _ N wt V _ _ ρ L S T _ _ a hN hwt hL θ s k x hs hx he hnI
    refine hT E N hN wt V ρ L S T a θ s k hwt hL hs ?_ hnI
    rintro ⟨t, ht, hk⟩
    have e := he t
    rw [hk x] at e
    apply hx
    have hθ : θ t ≠ 0 := fun z => ht (RingHom.mem_ker.2 z)
    have := congrArg (fun u => algebraMap ℂ T (θ t)⁻¹ • u) e
    simpa [smul_smul, ← map_mul, inv_mul_cancel₀ hθ] using this.symm
  · intro E _ _ N wt V _ _ ρ L S T _ _ a hN hwt hL θ s k hs hor
    by_contra hnd
    have h2 : ¬ IsIsobaricEigensystem N 2 S (fun v j => θ (s v j)) := by
      rcases hor with h | h
      · exact fun q => h (iso_mono q)
      · exact h.1
    obtain ⟨hr, Pi, hPi, hloc⟩ := hT E N hN wt V ρ L S T a θ s k hwt hL hs hnd h2
    rcases hor with h | ⟨-, h⟩
    · exact h (iso_of UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds hN a θ s hL hs hPi hloc)
    · omega
end AutomorphicCohomology
