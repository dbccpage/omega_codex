import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators
import Gln.GaussianModel.SteinbergRankThree.Labels.CutAxioms
import Gln.GaussianModel.Ramanujan.Labels.Defs

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois RankTwoForms SteinbergRankThree MeasureTheory
open scoped Pointwise

variable [SteinbergRankThree.Datum] (K : Lin) [Tensor K] [ValuedField K]

structure ConstLabel (Γ : Type) [Group Γ] {H : Type} [MulAction Γ H] [MeasureSpace H] (Z₀ : Set H) where
  sites : Set Site
  countable : sites.Countable
  cut : Set H → Bop K
  isCut : IsCut Bop.rank (ProbabilityTheory.cond volume Z₀) cut
  on_cut (Z) : (cut Z).On sites
  norm_cut (Z) : ‖cut Z‖ ≤ 1
  move : Γ → Bop K
  on_move (γ) : (move γ).On sites
  norm_move (γ) : ‖move γ‖ ≤ 1
  move_one : move 1 = 1
  move_cut (γ : Γ) {Z} : MeasurableSet Z → move γ * cut Z = cut (γ • Z) * move γ
  move_mul (γ δ : Γ) : move γ * move δ = move (γ * δ) * cut (δ⁻¹ • Z₀)

variable {K} in
def ConstLabel.LiesOverSubfield {Γ H : Type} [Group Γ] [MulAction Γ H] [MeasureSpace H] {Z₀ : Set H} (𝓛 : ConstLabel K Γ Z₀) (k : SubField K) : Prop :=
  (∀ Z, k (Bop.val (𝓛.cut Z)).graph) ∧ ∀ γ, k (Bop.val (𝓛.move γ)).graph

class HasLabels : Prop where
  out (Γ : Type) [Group Γ] [Countable Γ] {H : Type} [MulAction Γ H] [MeasureSpace H] [RamanujanBound.IsAdelic Γ H] [SMulInvariantMeasure Γ H volume]
    {Z₀ : Set H} : MeasurableSet Z₀ → volume Z₀ ≠ 0 → volume Z₀ ≠ ⊤ → Nonempty (ConstLabel K Γ Z₀)

end SteinbergForms
