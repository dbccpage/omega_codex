import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergForm
import Gln.GaussianModel.SteinbergRankThree.Shimura.Defs

namespace SteinbergRankThree.Frobenius
open Matrix
noncomputable section

structure Unif (p : ℕ) [Fact p.Prime] where
  val : ℚ_[p]ˣ
  norm_val : ‖val.1‖ = (p : ℝ)⁻¹

namespace Unif
variable {p : ℕ} [Fact p.Prime] (ϖ : Unif p)

def group : Subgroup (GL (Fin 3) ℚ_[p]) := (Subgroup.zpowers ϖ.val).comap GeneralLinearGroup.det

def scale : ϖ.group →* ℝ := ⟨⟨fun g => ‖g.1.1.det‖, by simp⟩, by simp⟩

def K : Subgroup ϖ.group := (maximalAt p).subgroupOf _

def S : ϖ.group := ⟨firstGL ϖ.val⁻¹, -1, by ext; simp [firstGL, Fin.prod_univ_three]⟩

def B : Subgroup ϖ.group := ϖ.K ⊓ ϖ.K.comap (MulAut.conj ϖ.S).toMonoidHom

def n (a : Fin p × Fin p) : ϖ.group :=
  ⟨SpecialLinearGroup.toGL ⟨!![1, 0, 0; (a.1.1 : ℚ_[p]), 1, 0; (a.2.1 : ℚ_[p]), 0, 1], by simp [det_fin_three]⟩, 0, by ext; simp [det_fin_three, SpecialLinearGroup.toGL]⟩

variable {ϖ} {A : Type*} [AddCommMonoid A]

def U (F : ϖ.group → A) (g : ϖ.group) : A := ∑ a, F (g * (ϖ.n a * ϖ.S))

def Fixes {A : Type*} (H : Subgroup ϖ.group) (F : ϖ.group → A) : Prop := ∀ g, ∀ k ∈ H, F (g * k) = F g

structure IsWeight (w : ϖ.group → ℝ) : Prop where
  left (s g) : (s : ϖ.group).1 0 1 = 0 → s.1 0 2 = 0 → w (s * g) = ϖ.scale s * w g
  smooth : ∃ H : Subgroup ϖ.group, IsOpen (H : Set ϖ.group) ∧ Fixes H w

end Unif
end
end SteinbergRankThree.Frobenius
