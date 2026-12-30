import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub
variable {k : Type} [Field k] [Ground k] {ι σ τ X : Type} [Finite ι] [Finite σ] [Finite τ] [Variety k X] {L L' : Lin} [Module k L.M] [Linear k L]
  [Module k L'.M] [Linear k L']

variable (k σ L) in
@[ext] structure Divisible where
  div : ℕ+ → LPoint (σ → M k) L
  full (H) : (div H).Full
  mul (H n : ℕ+) : ((div (H * n)).map fun p j => (n : ℕ) • p j) = div H

namespace Divisible
variable (y : Divisible k σ L)

instance (H) : (y.div H).Full := y.full H

theorem div_apply (H n : ℕ+) {E : (σ → M k) → Submodule k (ι → k)} (h : Subbundle E) : y.div H E = y.div (H * n) fun p => E fun j => (n : ℕ) • p j := by
  rw [← y.mul H n, LPoint.map_apply _ _ h]

def map (φ : (σ → M k) → τ → M k) (m : Morphism φ := by fun_prop)
    (h : ∀ (n : ℕ) p j, φ (fun j => n • p j) j = n • φ p j := by intros; simp [M.row, Finset.smul_sum, smul_comm (M := ℕ) (N := GaussianInt)]) : Divisible k τ L where
  div H := (y.div H).map φ
  full _ := inferInstance
  mul H n := by rw [← y.mul H n, LPoint.map_map, LPoint.map_map]; congr; ext; rw [h]

def hom (φ : Hom L L') [φ.KeepsScalars k] : Divisible k σ L' := ⟨fun H => (y.div H).hom φ, fun _ => inferInstance, fun H n => by rw [← LPoint.hom_map, y.mul]⟩

def divide (h : ℕ+) : Divisible k σ L := ⟨fun H => y.div (h * H), fun _ => inferInstance, fun H n => by rw [← mul_assoc, y.mul]⟩

@[simp] theorem map_div (φ : (σ → M k) → τ → M k) (m h H) : (y.map φ m h).div H = (y.div H).map φ m := rfl
@[simp] theorem hom_div (φ : Hom L L') [φ.KeepsScalars k] (H) : (y.hom φ).div H = (y.div H).hom φ := rfl
@[simp] theorem divide_div (h H) : (y.divide h).div H = y.div (h * H) := rfl

end Divisible
end GaussianFoundations.Points.Construction
