import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] (v : S.Var)

def HolderAlong (B : Ω.Sub ι) : Prop := ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ α in plateau G (ε ^ C), v.acts α B B ≤ ε

def Holder (B : Ω.Sub ι) : Prop := ∃ C : ℕ, ∀ U ∈ thin G, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ α ∈ U, ε ^ C ≤ α.area ∧ v.acts α B B ≤ ε

def Polynomial (X : Sys Ω) : Prop := ∀ k : ℕ, ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, (X ^ m).hull v.const ((m : ℝ) ^ (C + k)) ≤ (m : ℝ) ^ C

variable {v}

def Symmetries.HasGrowth (R : v.Symmetries Φ) : Prop := ∀ {A : Ω.Sub Unit}, R.field A → ∀ ε > 0,
  ∃ B, R.Bounded B ∧ dist A B ≤ ε ∧ v.Holder B ∧ v.Polynomial (sys ⊤ B)

end SteinbergRankThree.Surface.Var
