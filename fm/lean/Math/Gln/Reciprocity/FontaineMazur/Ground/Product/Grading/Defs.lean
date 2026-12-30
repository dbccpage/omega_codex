import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.JointLaws

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {L Ω Ω' : Type*} [CompleteMetricLattice L] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'}

variable (L μ) in
structure Grading where
  toFun : Set Ω → L
  measure_eq : ∀ {A}, MeasurableSet A → μ A = .ofReal (val (toFun A))
  map_univ : toFun univ = ⊤
  map_inter : ∀ {A B}, MeasurableSet A → MeasurableSet B → toFun (A ∩ B) = toFun A ⊓ toFun B

namespace Grading

instance : CoeFun (Grading L μ) fun _ => Set Ω → L := ⟨toFun⟩

attribute [coe] toFun
attribute [simp] map_univ

def Splits (γ : Grading L μ) (S : L) : Prop := ∀ ⦃A⦄, MeasurableSet A → S ≤ S ⊓ γ A ⊔ S ⊓ γ Aᶜ

def Commute (γ : Grading L μ) (γ' : Grading L μ') : Prop := ∀ ⦃B⦄, MeasurableSet B → γ.Splits (γ' B)

end Grading

end FontaineMazurTheory
