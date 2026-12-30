import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

noncomputable section
namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω)

structure Sheaf (Y : Ω.Sub Unit) : Prop where
  field : V.field Y
  finite : Y ≠ ⊤ → V.Finite (sys ⊤ Y)

def poles (Y : Ω.Sub Unit) : V.Cl := V.chern (sys ⊤ Y)

variable {V} (ξ : V.Cl)

def Tilted (u v m : ℝ) (Y : Ω.Sub Unit) : Prop := ∀ X, V.Sheaf X → m ≤ ξ ⬝ V.poles X + u * exc X Y + v * exc Y X

def RaisesSlopes (A : Ω.Sub Unit) (y Λ ε : ℝ) : Prop := ∀ ⦃Y G u v m⦄, u ∈ Set.Icc 0 Λ → v ∈ Set.Icc 0 Λ → V.field Y → Indep Y A → Tilted ξ u v m Y →
  V.Sheaf G → A ≤ G → (1 - rk A) * (m - ε) + y * (1 - rk G) ≤ ξ ⬝ V.poles G + u * exc G (Y ⊔ A) + v * exc Y G

structure Counts (Z A S : Ω.Sub Unit) (y Λ ε : ℝ) : Prop where
  sheaf : V.Sheaf A
  rk_lt : rk A < 1
  indep : Indep Z A
  const : V.const S
  degree : ξ ⬝ V.poles A ≤ (1 - rk A) * (y + ε)
  raisesSlopes_quotient : RaisesSlopes ξ A y Λ ε
  count : ξ ⬝ V.poles (S ⊔ A) + Λ * exc S (Z ⊔ A) ≤ (1 - rk A) * (ξ ⬝ V.poles Z + y * (1 - rk Z) + ε)

def HasPads : Prop := ∀ ⦃Z y Λ ε⦄, V.Sheaf Z → 0 < y → 0 < Λ → 0 < ε → ∃ A S, Counts ξ Z A S y Λ ε

end SteinbergRankThree.Hodge.Variety
