import Mathlib

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Kronecker
variable {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]

def rdiag (x : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => x i

@[simp] abbrev dilate (x : ι → ℝ) : Matrix ι ι ℂ := rdiag fun i => Real.exp (x i)

@[simp] theorem rdiag_adjoint (x : ι → ℝ) : (rdiag x)ᴴ = rdiag x := by simp [rdiag]

@[simp] theorem rdiag_one : rdiag (fun _ : ι => 1) = 1 := by simp [rdiag]

theorem rdiag_mul (x y : ι → ℝ) : rdiag x * rdiag y = rdiag fun i => x i * y i := by simp [rdiag]

theorem rdiag_mul' (x y : ι → ℝ) (A : Matrix ι κ ℂ) : rdiag x * (rdiag y * A) = rdiag (fun i => x i * y i) * A := by
  rw [← Matrix.mul_assoc, rdiag_mul]

structure SingularValueDecomposition (g : Matrix ι ι ℂ) where
  (U V : Matrix ι ι ℂ)
  x : ι → ℝ
  hU : Uᴴ * U = 1
  hV : Vᴴ * V = 1
  eq : g = U * dilate x * Vᴴ

open ComplexOrder in
theorem nonempty_singularValueDecomposition {g : Matrix ι ι ℂ} (u : IsUnit g) : Nonempty (SingularValueDecomposition g) := by
  have p : (gᴴ * g).PosDef := .conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 u)
  obtain ⟨V, x, v, e⟩ : ∃ (V : Matrix ι ι ℂ) (x : ι → ℝ), Vᴴ * V = 1 ∧ Vᴴ * (gᴴ * g) * V = dilate fun i => x i + x i := by
    refine ⟨p.1.eigenvectorUnitary, fun i => Real.log (p.1.eigenvalues i) / 2, p.1.eigenvectorUnitary.2.1, ?_⟩
    simpa [dilate, rdiag, Real.exp_log (p.eigenvalues_pos _), star_eq_conjTranspose, Function.comp_def] using
      p.1.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨g * V * dilate (-x), V, x, ?_, v, ?_⟩
  · calc _ = dilate (-x) * (Vᴴ * (gᴴ * g) * V) * dilate (-x) := by simp [mul_assoc]
      _ = 1 := by simp [e, rdiag_mul, ← Real.exp_add]
  · simp [mul_assoc, rdiag_mul, ← Real.exp_add, mul_eq_one_comm.1 v]

namespace SingularValueDecomposition
variable {g : Matrix ι ι ℂ} {k : Matrix κ κ ℂ} (d : SingularValueDecomposition g) (e : SingularValueDecomposition k)

attribute [simp] hU hV
@[simp] theorem hU' : d.U * d.Uᴴ = 1 := mul_eq_one_comm.1 d.hU
@[simp] theorem hV' : d.V * d.Vᴴ = 1 := mul_eq_one_comm.1 d.hV
@[simp] theorem cancelU (A : Matrix ι κ ℂ) : d.Uᴴ * (d.U * A) = A := by simp [← Matrix.mul_assoc]
@[simp] theorem cancelV (A : Matrix ι κ ℂ) : d.Vᴴ * (d.V * A) = A := by simp [← Matrix.mul_assoc]
@[simp] theorem cancelU' (A : Matrix ι κ ℂ) : d.U * (d.Uᴴ * A) = A := by simp [← Matrix.mul_assoc]
@[simp] theorem cancelV' (A : Matrix ι κ ℂ) : d.V * (d.Vᴴ * A) = A := by simp [← Matrix.mul_assoc]

def moment : Matrix ι ι ℂ := d.U * rdiag d.x * d.Uᴴ - d.V * rdiag d.x * d.Vᴴ

def energy : ℝ := ∑ i, d.x i ^ 2

theorem mul_inv : g * (d.V * dilate (-d.x) * d.Uᴴ) = 1 :=
  (congrArg (· * _) d.eq).trans (by simp [mul_assoc, rdiag_mul', ← Real.exp_add])

theorem exists_kronecker : ∃ f : SingularValueDecomposition (g ⊗ₖ k), f.moment = d.moment ⊗ₖ 1 + 1 ⊗ₖ e.moment := by
  have a : (dilate fun i : ι × κ => d.x i.1 + e.x i.2) = dilate d.x ⊗ₖ dilate e.x := by
    simp [rdiag, diagonal_kronecker_diagonal, Real.exp_add]
  have b : (rdiag fun i : ι × κ => d.x i.1 + e.x i.2) = rdiag d.x ⊗ₖ 1 + 1 ⊗ₖ rdiag e.x := by
    simp only [rdiag, ← diagonal_one, diagonal_kronecker_diagonal]; simp
  refine ⟨⟨d.U ⊗ₖ e.U, d.V ⊗ₖ e.V, fun i => d.x i.1 + e.x i.2, ?_, ?_, ?_⟩, ?_⟩
  iterate 3 simp [a, conjTranspose_kronecker, ← mul_kronecker_mul, ← d.eq, ← e.eq]
  simp only [moment, b, mul_add, add_mul, conjTranspose_kronecker, ← mul_kronecker_mul, mul_one, hU', hV']
  ext; simp; ring

theorem exists_blocks : ∃ f : SingularValueDecomposition (fromBlocks g 0 0 k), f.moment = fromBlocks d.moment 0 0 e.moment := by
  have a (x : ι ⊕ κ → ℝ) : rdiag x = fromBlocks (rdiag fun i => x (.inl i)) 0 0 (rdiag fun i => x (.inr i)) := by simp [rdiag]
  refine ⟨⟨fromBlocks d.U 0 0 e.U, fromBlocks d.V 0 0 e.V, Sum.elim d.x e.x, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp [moment, a, fromBlocks_conjTranspose, fromBlocks_multiply, ← d.eq, ← e.eq, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem exists_submatrix (r : κ ≃ ι) : ∃ f : SingularValueDecomposition (g.submatrix r r), f.moment = d.moment.submatrix r r := by
  have a (x : ι → ℝ) : rdiag (fun i => x (r i)) = (rdiag x).submatrix r r := by simp [rdiag]
  refine ⟨⟨d.U.submatrix r r, d.V.submatrix r r, fun i => d.x (r i), by simp, by simp, ?_⟩, ?_⟩
  · simp [a fun i => Real.exp (d.x i), ← d.eq]
  · simp [moment, a, submatrix_sub]

end SingularValueDecomposition

def Balanced (g : S → Matrix ι ι ℂ) : Prop := ∃ d : ∀ s, SingularValueDecomposition (g s), ∑ s, (d s).moment = 0

namespace Balanced
variable {g : S → Matrix ι ι ℂ} {k : S → Matrix κ κ ℂ}

theorem one : Balanced fun _ : S => (1 : Matrix ι ι ℂ) :=
  ⟨fun _ => ⟨1, 1, 0, by simp, by simp, by simp [dilate]⟩, by simp [SingularValueDecomposition.moment]⟩

theorem kronecker : Balanced g → Balanced k → Balanced fun s => g s ⊗ₖ k s := by
  rintro ⟨d, a⟩ ⟨e, b⟩
  choose f h using fun s => (d s).exists_kronecker (e s)
  simp only [← Matrix.ext_iff, Matrix.sum_apply] at a b
  exact ⟨f, by ext; simp [h, Matrix.sum_apply, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, a, b]⟩

theorem blocks : Balanced g → Balanced k → Balanced fun s => fromBlocks (g s) 0 0 (k s) := by
  rintro ⟨d, a⟩ ⟨e, b⟩
  choose f h using fun s => (d s).exists_blocks (e s)
  simp only [← Matrix.ext_iff, Matrix.sum_apply] at a b
  exact ⟨f, by ext (i | i) (j | j) <;> simp [h, Matrix.sum_apply, a, b]⟩

theorem submatrix (r : κ ≃ ι) : Balanced g → Balanced fun s => (g s).submatrix r r := by
  rintro ⟨d, a⟩
  choose f h using fun s => (d s).exists_submatrix r
  simp only [← Matrix.ext_iff, Matrix.sum_apply] at a
  exact ⟨f, by ext; simp [h, Matrix.sum_apply, a]⟩

end Balanced
end GaussianFoundations.SlidingFunctions.Chevalley
