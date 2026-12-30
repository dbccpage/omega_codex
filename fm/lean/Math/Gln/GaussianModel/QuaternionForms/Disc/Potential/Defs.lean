import Gln.GaussianModel.QuaternionForms.Disc.Curve.Theorems

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

namespace SeriesSpace

variable (T : SeriesSpace F) (V : Vars c d Unit)

protected structure Integrable (y : Pt B) (u : Pt R → ℝ≥0∞) : Prop where
  isPot : IsPot (V.space y) u
  lt_top : ∫⁻ p, u p ∂T.gauss V y 1 < ∞

structure IsRiesz (y : Pt B) (u : Pt R → ℝ≥0∞) (b : ℝ≥0) (μ : Measure (Pt R)) : Prop where
  ae_mem : ∀ᵐ p ∂μ, p ∈ V.space y
  regular : (μ.withDensity fun p => min (V.t p) 1).Regular
  lintegral {n ψ} : IsProper (V.space y) V.t n ψ → (∃ M : ℝ≥0, ∀ p ∈ V.space y, ψ p ≤ M) →
    ∫⁻ p, u p ∂(T.variety V).zeros y (fun _ => ψ) = b * n + ∫⁻ p, ψ p ∂μ

open Classical in
def riesz (y : Pt B) (u : Pt R → ℝ≥0∞) : ℝ≥0 × Measure (Pt R) := if h : ∃ q : _ × _, T.IsRiesz V y u q.1 q.2 then h.choose else 0

def boundary (y : Pt B) (u : Pt R → ℝ≥0∞) : ℝ≥0 := (T.riesz V y u).1

def zeros (y : Pt B) (u : Pt R → ℝ≥0∞) : Measure (Pt R) := (T.riesz V y u).2

end SeriesSpace

variable (V : Vars c d Unit) (W : Vars d d' Unit)

abbrev Vars.second : R →ᵣ R' := V.lift (W.alg.comp V.alg) W.var

abbrev Vars.swap : R' →ᵣ R' := W.lift (V.second W) (fun i => W.old (V.var i)) fun a => by rw [← V.alg_const, V.lift_alg]; simp

end QuaternionForms
