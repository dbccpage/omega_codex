import Gln.GaussianModel.Ramanujan.Laminations.Germs
import Gln.GaussianModel.Ramanujan.LengthCategory.Defs
import Gln.GaussianModel.Ramanujan.Variety.LocalProperties
import Gln.GaussianModel.Ramanujan.Variety.Koszul.FiniteModuleProducts

namespace RamanujanBound.Variety

variable {k : Type} [CommRing k] {X : Variety k}

variable (X) in
structure Alg where
  B : Type
  [ring : Ring B]
  [algebra : Algebra X.A B]
  [base : Algebra k B]
  [tower : IsScalarTower k X.A B]
  deg : X.G → Submodule k B
  [graded : GradedAlgebra deg]
  algebraMap_mem {g : X.G} {a : X.A} : a ∈ X.deg g → algebraMap X.A B a ∈ deg g

attribute [instance] Alg.ring Alg.algebra Alg.base Alg.tower Alg.graded

abbrev Alg.mod (𝒜 : X.Alg) : X.Mod where
  carrier := 𝒜.B
  deg := 𝒜.deg
  internal := DirectSum.Decomposition.isInternal _
  smul_mem ha hm := by rw [Algebra.smul_def]; exact SetLike.mul_mem_graded (𝒜.algebraMap_mem ha) hm

def Mod.Resolvable (M : X.Mod) : Prop := ∀ n : ℕ, ∃ l : List X.G, l.length = n ∧ M.Resolved l

variable {Γ : Type} [Group Γ] (C : X.Covering Γ) {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) [MulAction Γ Ω] [𝒞.Invariant Γ]

structure Covering.Operators extends X.Alg where
  resolvable : toAlg.mod.Resolvable
  flat : X.FlatOn C.Z B
  colour : 𝒞 → C.Germs B
  colour_mem (A : 𝒞) : colour A ∈ C.formal toAlg.mod 0
  colour_shift (γ : Γ) (A : 𝒞) : C.shift γ (colour (γ • A)) = colour A

end RamanujanBound.Variety
