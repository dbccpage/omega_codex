import Mathlib
import probability.sk_barriers.hierarchy.HierarchyRegularity
import probability.sk_barriers.scalar.RegularAlgebra
import probability.sk_barriers.calculus.ParameterWeakGrowth
import probability.sk_barriers.calculus.ParameterRecursion
import probability.sk_barriers.calculus.ParameterProduct
import probability.sk_barriers.calculus.ParameterAverage
import probability.sk_barriers.calculus.ParameterFieldMap
import probability.sk_barriers.spin_glass.SpinPressureCurve
import probability.sk_barriers.coverage.EnergyGap
import probability.sk_barriers.dynamics.ClockAsymptotic
import probability.sk_barriers.dynamics.ConflictPacking
import probability.sk_barriers.locking.TentError
import probability.sk_barriers.scalar.ScalarTemperature
import probability.sk_barriers.spin_glass.FiniteSampling
import probability.sk_barriers.parisi.CDFTimeContinuity
import probability.sk_barriers.hierarchy.TimeChainExactPenalty
import probability.sk_barriers.hierarchy.TimeChainOnAnalytic
import probability.sk_barriers.parisi.CDFSupportGap
import probability.sk_barriers.locking.NarrowTimeAnalytic
import probability.sk_barriers.locking.NarrowBlockPenalty
import probability.sk_barriers.replicas.TripleTimeAnalytic
import probability.sk_barriers.dynamics.ForbiddenInterval
import probability.sk_barriers.locking.LockingScales
import probability.sk_barriers.dynamics.ForbiddenMain

namespace OAI

section

noncomputable section
open scoped BigOperators Topology
open Classical MeasureTheory ProbabilityTheory Filter Set
namespace SK

theorem main (β : ℝ) (hβ : 1<β) :
    Tendsto (continuousBadMass β) atTop (𝓝 1) ∧
      Tendsto (discreteBadMass β) atTop (𝓝 1) := by
  have hβ0 : 0<β := zero_lt_one.trans hβ
  obtain ⟨q,hq,hq1,Hcov⟩ := Analytic.stretched_uniform_coverage hβ
  obtain ⟨b,hb,hb1,Hb⟩ := Analytic.signed_small_scale hβ0 hq hq1.le zero_lt_one
  obtain ⟨b',hb',hb'b,Hb'⟩ := Analytic.signed_small_scale hβ0 hb hb1.le hb
  obtain ⟨t,ht,ht1,htpack,htb,htb',htq⟩ := Analytic.choose_dynamics_scale hq hb hb'
  obtain ⟨μ,hμ,hmin,h0,hH,hA,hstrict,hS⟩ := Analytic.exists_scalarCDFParisi_minimizer_locking_data hβ0.ne'
  by_cases hΓ : ∀r∈Ioo (t/2) (3*t),Analytic.scalarCDFOverlap β (cdf (μ : Measure ℝ)) r=r
  · have Hnarrow := Analytic.narrow_annulus_locking hβ0 ht ht1 μ hμ hmin h0 hS hΓ
    have Hstatic := Analytic.lockingUnion_annealed_bound β μ t q b b' Hb Hb' Hnarrow
    exact Analytic.identity_main_of_static_locking β μ ht hb htpack htb htb' (by linarith only [htq,ht]) Hcov Hstatic
  · have Hcont := Analytic.scalarCDFOverlap_continuousOn β (cdf (μ : Measure ℝ))
      (fun x => ⟨cdf_nonneg _ _,cdf_le_one _ _⟩) (Analytic.supported_probability_cdf_one μ hμ)
    obtain ⟨a₀,a₁,d,ha₀,ha,ha₁,hd,Hd⟩ := Analytic.exists_forbidden_interval Hcont (half_pos ht).le ht1.le hΓ
    have ha₀0 : 0<a₀ := (half_pos ht).trans ha₀
    have Hstatic := Analytic.pairStrip_annealed_bound hβ0 μ hμ hmin ha₀0.le hd Hd
    exact Analytic.forbidden_main_of_static_gap β ha₀0 ha (ha₁.trans htq) Hcov Hstatic

end SK

end
end

end OAI
