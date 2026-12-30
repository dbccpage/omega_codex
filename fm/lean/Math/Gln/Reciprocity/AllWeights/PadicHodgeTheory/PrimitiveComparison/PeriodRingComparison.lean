import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.IntervalRingWeights
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.PeriodRingQuotient
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.TiltOfIntegers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrices
import Gln.PadicHodgeTheory.DeRham.PeriodRings.DeRhamPeriodRing
import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.Statement
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Fontaine

set_option maxHeartbeats 200000

noncomputable section

open FontaineMazurTheory.Checks.DeRhamExamples

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Tilt

theorem periods {d : Type} [Fintype d] [DecidableEq d] {ρ : DeRhamLocal.PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (h : DeRhamLocal.IsAdmissible ρ) :
    ∃ M N : Matrix d d (FontaineMazurTheory.DeRhamPeriods p), M * N = 1 ∧ ∀ (g : DeRhamLocal.PadicAbsoluteGaloisGroup₃ p) (φ : FontaineMazurTheory.DeRhamPeriods p →+* FontaineMazurTheory.DeRhamPeriods p),
      PeriodRingTheory.IsLift p (PeriodRingTheory.AlgClosureIntegers ℤ_[p] ℚ_[p]) (MulSemiringAction.toRingHom _ _ g) φ →
      (ρ g).map (fun c => PeriodRingTheory.toB p _ (PeriodRingTheory.zp p (PeriodRingTheory.AlgClosureIntegers ℤ_[p] ℚ_[p]) c)) * M.map φ = M :=
  let ⟨M, N, one, fixed⟩ := h
  ⟨M, N, one, fun g φ lift => fixed g φ lift.1 lift.2⟩

end Tilt

theorem exists_bridge (S : Setting p (PadicHodge.Γ p) (PadicHodge.Ainf p)) (σ : ∀ g a, S.σ g a = PadicHodge.σA g a)
    (χ : ∀ g, S.χ g = cyclotomicCharacter (PadicHodge.Qp p) p g.toRingEquiv) (I : S.I = RingHom.ker (PadicHodge.θ p)) :
    ∃ j : PadicHodge.Ainf p →+* DeRhamLocal.ExtendedRobbaInterval p, Bridge S j := by
  obtain ⟨u, onto, ker, linear, natural⟩ := Tilt.exists_ainf (p := p)
  exact ⟨_, Tilt.bridge onto (I.trans PadicHodge.ai.ker) (fun a => I ▸ ker a) linear (fun g a => σ g a ▸ natural g a) χ⟩

theorem adm_of_isAdmissible {d : Type} [Fintype d] [DecidableEq d] {ρ : DeRhamLocal.PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (h : DeRhamLocal.IsAdmissible ρ) :
    Adm (action (ℓ := p)) Set.univ fun g => (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) := by
  obtain ⟨M, N, one, fixed⟩ := Tilt.periods h
  refine ⟨M, (Matrix.isUnit_det_of_right_inverse one).ne_zero, fun g _ => ?_⟩
  refine .trans (congrArg (· * M.map (action g)) (Matrix.ext fun a b => ?_)) (fixed g _ ((isLift_iff g (action g)).2 rfl))
  exact congrArg (PeriodRingTheory.toB p _) (PeriodRingTheory.qp_coe_eq_zp _)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
