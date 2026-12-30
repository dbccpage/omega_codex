import Gln.GaussianModel.Foundations.Galois.CompactGroups.Main

namespace GaussianFoundations.Lie
variable (G : Type*) [Group G] [TopologicalSpace G]

class IsLie : Prop where
  out : Galois.NoSmallSubgroups G

structure IsSimple : Prop where
  noncomm : ∃ a b : G, a * b ≠ b * a
  normal (N : Subgroup G) : N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤

def IsSemisimple [IsTopologicalGroup G] : Prop := Finite (Subgroup.center (Subgroup.connectedComponentOfOne G))

abbrev SpecialOrthogonalThree := Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

def IsQuaternionic : Prop := Subsingleton G ∨ Nonempty (G ≃ₜ* SpecialOrthogonalThree) ∨ Nonempty (G ≃ₜ* SU2)

end GaussianFoundations.Lie
