import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Derivatives of affine maps and local retractions

A varying Fréchet derivative obstructs an affine formula. If the chosen
parameter readout is a differentiable left inverse near the base point,
its derivative is a bounded linear left inverse of the chart derivative.

AuthorityEffect: None.
-/

namespace ProjectionObstruction.LocalDifferentiableRetraction

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem nonconstant_fderiv_obstructs_affine
    {f : E → F} {x y : E} {dx dy : E →L[𝕜] F}
    (hx : HasFDerivAt f dx x) (hy : HasFDerivAt f dy y) (hne : dx ≠ dy) :
    ¬ ∃ (linear : E →L[𝕜] F) (offset : F),
      f = fun p => linear p + offset := by
  rintro ⟨linear, offset, rfl⟩
  exact hne ((hx.unique (linear.hasFDerivAt.add_const offset)).trans
    (hy.unique (linear.hasFDerivAt.add_const offset)).symm)

/-- Two distinct derivatives in an open domain rule out an affine formula there. -/
theorem nonconstant_fderiv_obstructs_affine_on_open
    {f : E → F} {domain : Set E} {x y : E} {dx dy : E →L[𝕜] F}
    (openDomain : IsOpen domain) (x_mem : x ∈ domain) (y_mem : y ∈ domain)
    (hx : HasFDerivAt f dx x) (hy : HasFDerivAt f dy y) (hne : dx ≠ dy) :
    ¬ ∃ (linear : E →L[𝕜] F) (offset : F),
      Set.EqOn f (fun p => linear p + offset) domain := by
  rintro ⟨linear, offset, equal⟩
  have atX : f =ᶠ[𝓝 x] (fun p => linear p + offset) :=
    Filter.Eventually.mono (openDomain.mem_nhds x_mem) (fun _ hp => equal hp)
  have atY : f =ᶠ[𝓝 y] (fun p => linear p + offset) :=
    Filter.Eventually.mono (openDomain.mem_nhds y_mem) (fun _ hp => equal hp)
  have affineDeriv (p : E) : HasFDerivAt (fun q => linear q + offset) linear p :=
    linear.hasFDerivAt.add_const offset
  exact hne ((hx.unique ((affineDeriv x).congr_of_eventuallyEq atX)).trans
    (hy.unique ((affineDeriv y).congr_of_eventuallyEq atY)).symm)

theorem derivative_left_inverse
    {chart : E → F} {readout : F → E} {x : E}
    {dChart : E →L[𝕜] F} {dReadout : F →L[𝕜] E}
    (hc : HasFDerivAt chart dChart x) (hr : HasFDerivAt readout dReadout (chart x))
    (localInverse : readout ∘ chart =ᶠ[𝓝 x] id) :
    dReadout.comp dChart = ContinuousLinearMap.id 𝕜 E :=
  (hr.comp x hc).unique ((hasFDerivAt_id x).congr_of_eventuallyEq localInverse)

/-- The linear projection onto the chart tangent supplied by a bounded left inverse. -/
theorem tangent_projection_of_left_inverse
    (dChart : E →L[𝕜] F) (dReadout : F →L[𝕜] E)
    (leftInverse : dReadout.comp dChart = ContinuousLinearMap.id 𝕜 E) :
    let projection := dChart.comp dReadout
    projection.comp projection = projection ∧
      Set.range projection = Set.range dChart := by
  have fixes (p : E) : dReadout (dChart p) = p :=
    DFunLike.congr_fun leftInverse p
  constructor
  · ext q
    exact congrArg dChart (fixes (dReadout q))
  · ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨dReadout p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨dChart p, congrArg dChart (fixes p)⟩

theorem tangent_range_closed_of_left_inverse
    (dChart : E →L[𝕜] F) (dReadout : F →L[𝕜] E)
    (leftInverse : dReadout.comp dChart = ContinuousLinearMap.id 𝕜 E) :
    IsClosed (Set.range dChart) := by
  let projection := dChart.comp dReadout
  obtain ⟨idempotent, range_eq⟩ :=
    tangent_projection_of_left_inverse dChart dReadout leftInverse
  have fixed : Set.range projection = {q | projection q = q} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact DFunLike.congr_fun idempotent p
    · intro hq
      exact ⟨q, hq⟩
  rw [← range_eq, fixed]
  exact isClosed_eq projection.continuous continuous_id

end ProjectionObstruction.LocalDifferentiableRetraction
