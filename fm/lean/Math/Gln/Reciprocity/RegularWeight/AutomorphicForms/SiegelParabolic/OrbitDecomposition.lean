import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LatticeRestriction

open CategoryTheory
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FunctionDecompositionAssembly
open FunctionDecompositionStatements OrbitFunctionStatements OrbitStabilizerRep EvaluationGluing

set_option maxHeartbeats 1000000 in
theorem funDec_of (hO : OrbDec) (hH : OrbHypC) (hI : IndFnC) : FunDec := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h0 hU hLoc hD hUU hGL hLC hix
    O' A Z₁ σ _ _ _ _ _ b J h η c Pk₁ Pk₀ τC τ P hZ hη hl hK hAt hI' n a f ha hf
  have hH' := hH L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h0 hU hLoc hD hUU hGL hLC hix
  beta_reduce at hH'
  obtain ⟨ι, hι, hcomm, hdense⟩ := hH'
  have hI'' :=
    hI L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h0 hU hLoc hD hUU hGL hLC hix
      O' A Z₁ σ b J h η c Pk₁ Pk₀ τC τ P hZ hη hl hK hAt hI' n a f ha hf
  beta_reduce at hI''
  obtain ⟨Λc, _, W, G₁, G₀, i₁, i₀, r₀, r₁, a₁, a₀, cm, htriv, hlat⟩ := hI''
  have hc : ∀ (u : 𝒢.prA.ker) (x : Classicality.hU l S Jt) (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)), u • x • z = x • u • z :=
    fun u x z => Subtype.ext (mul_assoc _ _ _).symm
  have hO' := hO Λc 𝒢.π.ker 𝒢.prA.ker (Classicality.hU l S Jt) (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) ι (UnitaryLevelSubgroup l S Jt) (UlC 𝒢) W hcomm hc hdense
  obtain ⟨X, zx, hA, hB, hC⟩ := hO'
  have hsm : ∀ (γ : 𝒢.π.ker) (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)), ι γ • z = (γ : siegel L) • z := fun γ z => by
    rw [Subgroup.smul_def, hι]
    rfl
  refine ⟨Λc, X, inferInstance, fun x => levelStabilizer ι (UnitaryLevelSubgroup l S Jt) hc (zx x), fun x => stabilizerModUnipotent ι (UnitaryLevelSubgroup l S Jt) (UlC 𝒢) hcomm hc (zx x),
    fun x => le01 ι (UnitaryLevelSubgroup l S Jt) (UlC 𝒢) hcomm hc (zx x), fun x => Rep.of (stabilizerRep ι (UnitaryLevelSubgroup l S Jt) (UlC 𝒢) W hcomm hc htriv (zx x)),
    evE ι (UnitaryLevelSubgroup l S Jt) W zx G₁, evE ι (UnitaryLevelSubgroup l S Jt) W zx G₀, ?_, ?_⟩
  · exact glue ι (UnitaryLevelSubgroup l S Jt) (UlC 𝒢) W hcomm hc htriv zx hA hB hC ((Rep.resFunctor 𝒢.π.ker.subtype).map f) G₁ G₀ i₁ i₀ r₀ r₁
      (fun γ v z => (a₁ γ γ.2 v z).trans (congrArg (G₁ v) (by rw [hsm γ⁻¹ z, InvMemClass.coe_inv])))
      (fun γ v z => (a₀ γ γ.2 v z).trans (congrArg (G₀ v) (by rw [hsm γ⁻¹ z, InvMemClass.coe_inv]))) cm
  · intro x
    refine hlat (zx x) _ _ (le01 ι (UnitaryLevelSubgroup l S Jt) (UlC 𝒢) hcomm hc (zx x)) (stabilizerRep ι (UnitaryLevelSubgroup l S Jt) (UlC 𝒢) W hcomm hc htriv (zx x)) ?_ ?_ ?_
    · intro c
      show (∃ k : UnitaryLevelSubgroup l S Jt, ι c • zx x = (k : Classicality.hU l S Jt) • zx x) ↔ _
      simp only [hsm]
    · intro c
      show (∃ u ∈ UlC 𝒢, ∃ k : UnitaryLevelSubgroup l S Jt, ι c • zx x = u • (k : Classicality.hU l S Jt) • zx x) ↔ _
      simp only [hsm]
    · intro c u k hu e
      exact stabilizerRep_eq_of_smul_eq ι (UnitaryLevelSubgroup l S Jt) (UlC 𝒢) W hcomm hc htriv c hu (by rw [hsm]; exact e)
end FunctionDecompositionAssembly
end Classicality
