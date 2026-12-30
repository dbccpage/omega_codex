import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Defs

noncomputable section

open MeasureTheory Real Set Topology MetricLattice
open Filter hiding map_sup map_inf

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}

def outside (r : ℝ) (c : ℝ → ℝ) : Pt K → ℝ := {x : Pt K | r ≤ dist x.sheet 1}.indicator (base c)

def HasUnevenSubspaces (G : Ground Λ) (V : Places P law) (X : Scales ℕ) [X.IsFar] : Prop := ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ),
  ∃ (c : ℝ → ℝ) (κ s d : ℝ) (S : (Pt K → ℝ) → G.Sub), Weil.IsTest c ∧ 0 ≤ c ∧ (∀ u, c u ≠ 0 → |u| ≤ 1) ∧
    0 < κ ∧ Weil.deg c < d ∧ IsWeakCurve V d S ∧ ∀ u, ∃ R : G.Sub, SlopesGE Sub.deg ⊥ R (-(s * exp u)) ∧
      d * (1 - val (R ⊔ S (outside r (translate u c)))) ≤ ε * κ ∧
      ∀ᶠ ψ in thin K, lengthMod (X.farDepth V (base (translate u c))) (X.old R) (X.farSections S ψ) ≤
        (Weil.deg c - κ) * (deg ψ / d)

end FontaineMazurTheory.Cover
