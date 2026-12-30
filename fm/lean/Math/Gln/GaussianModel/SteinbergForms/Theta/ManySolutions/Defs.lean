import Gln.GaussianModel.SteinbergForms.Theta.Torus.Main
import Gln.GaussianModel.SteinbergForms.Theta.SolutionCounts
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main

noncomputable section
namespace SteinbergForms.Theta
open GaussianFoundations Maass Abelian
open scoped ComplexOrder

variable {V V' ι α : Type} [AddCommGroup V] [AddCommGroup V'] {q : ℕ} {Λ Λ' : Submodule ℤ V} {a b : α → V}

structure IsGrid [AddCommGroup α] (q : ℕ) (Λ : Submodule ℤ V) (a : α → V) : Prop where
  add (i j) : a (i + j) - (a i + a j) ∈ Λ
  zero (i) : a i ∈ Λ → i = 0
  smul (i) : q • a i ∈ Λ
  onto (v) : q • v ∈ Λ → ∃ i, a i - v ∈ Λ

namespace IsGrid
variable [AddCommGroup α]

theorem map (h : IsGrid q Λ a) (e : V' ≃+ V) {Λ' : Submodule ℤ V'} (m : ∀ v, v ∈ Λ' ↔ e v ∈ Λ) : IsGrid q Λ' fun i => e.symm (a i) :=
  ⟨by simpa [m] using h.1, by simpa [m] using h.2, by simpa [m] using h.3, fun v => by simpa [m] using h.4 (e v)⟩

theorem exists_lift (h : IsGrid q Λ a) (l : Λ' ≤ Λ) {p : ℕ} (c : p.Coprime q) (m : ∀ v ∈ Λ, p • v ∈ Λ') : ∃ b, IsGrid q Λ' b ∧ ∀ i, b i - a i ∈ Λ := by
  obtain ⟨x, y, e⟩ := c.isCoprime
  have split (v : V) : x • p • v - v = -(y • q • v) := by linear_combination (norm := module) e • v
  have near (i) : x • p • a i - a i ∈ Λ := split (a i) ▸ neg_mem (zsmul_mem (h.3 i) y)
  refine ⟨fun i => x • p • a i, ⟨fun i j => ?_, fun i k => h.2 i ((Λ.sub_mem_iff_right (l k)).1 (near i)), fun i => ?_, fun v k => (h.4 v (l k)).imp fun i n => ?_⟩, near⟩
  · convert zsmul_mem (m _ (h.1 i j)) x using 1; module
  · convert zsmul_mem (m _ (h.3 i)) x using 1; module
  · convert add_mem (zsmul_mem (m _ n) x) (split v ▸ neg_mem (zsmul_mem k y)) using 1; module

end IsGrid

namespace Polarised
variable [Module ℚ V] [Fintype ι] [Finite α] {A : Torus V ι} {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {y z : Polarised A} {w w' ν ν' : ℝ} {Y : α → L.Sub Unit}

def solutions (y : Polarised A) (w ν : ℝ) (a : α → V) (Y : α → L.Sub Unit) : ℝ := ((y.family W (.id _) w).comap fun k => (a k, ν)).count Y

variable {W} [Nonempty ι] [A.Algebraic] [HasAdic W]

theorem solutions_anti (l : ν' ≤ ν) : y.solutions W w ν a Y ≤ y.solutions W w ν' a Y := by
  classical exact Config.count_comap_le _ fun k => .inr (.inr ⟨k, ker_anti W _ y w (a k) l, le_rfl⟩)

theorem solutions_le (p : 0 < w) (p' : 0 < w') (e : y.Λ = z.Λ) (h : w • y.pol = w' • z.pol) (i : y.ideal = z.ideal) : y.solutions W w ν a Y ≤ z.solutions W w' ν a Y := by
  classical
  refine (below_of_le W _ p p' e (by simpa [h] using Matrix.PosSemidef.zero) a (fun _ n _ => (congrFun i (ν * n)).le) Y).trans_eq ?_
  rw [h, div_self (Torus.vol_pos (z.posDef.smul p')).ne', sub_self, add_zero]; rfl

end Polarised
end SteinbergForms.Theta
