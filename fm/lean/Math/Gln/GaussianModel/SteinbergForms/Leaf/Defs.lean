import Gln.GaussianModel.SteinbergForms.Leaf.RootsOfUnity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Roots (log unity)
open scoped MatrixGroups NNReal
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ}

variable (K n) in
@[ext] structure Shtuka where
  entry : Fin n → Fin n → Roots K
  minor (i i' j j') : log (entry i j) * log (entry i' j') = log (entry i j') * log (entry i' j)

namespace Shtuka
variable (z : Shtuka K n) (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ])

protected def log (i j : Fin n) : K := log (z.entry i j)

theorem exists_log : ∃ α π : Fin n → K, ∀ i j, log (z.entry i j) = α i * π j := by
  by_cases! h : ∀ i j, log (z.entry i j) = 0
  · exact ⟨0, 0, by simpa⟩
  obtain ⟨k, l, h⟩ := h
  exact ⟨fun i => log (z.entry i l), fun j => log (z.entry k j) / log (z.entry k l), fun i j => by field_simp; exact z.minor ..⟩

def site : (Fin n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin n → Roots K := Fintype.linearCombination _ z.entry
theorem site_apply (s j) : z.site s j = ∑ i, s i • z.entry i j := by simp [site, Fintype.linearCombination_apply]

instance : SMul (Matrix (Fin n) (Fin n) ℚ_[ℓ]) (Shtuka K n) := ⟨fun a z => ⟨fun i => z.site (a i), fun i i' j j' => by
  obtain ⟨α, π, h⟩ := z.exists_log
  simp only [site_apply, map_sum, map_smul, h, ← smul_mul_assoc, ← Finset.sum_mul]; ring⟩⟩
theorem entry_smul (i) : (a • z).entry i = z.site (a i) := rfl
theorem site_smul (s) : (a • z).site s = z.site (Matrix.vecMul s a) := by
  funext j; simp only [site_apply, entry_smul, Matrix.vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, mul_smul]; exact Finset.sum_comm

instance : MulAction (Matrix (Fin n) (Fin n) ℚ_[ℓ]) (Shtuka K n) where
  one_smul z := by ext i j : 3; simp [entry_smul, site_apply, Matrix.one_apply]
  mul_smul a b z := by ext i : 2; exact (site_smul ..).symm
instance : MulAction SL(n, ℚ_[ℓ]) (Shtuka K n) := .compHom _ Matrix.SpecialLinearGroup.toGL
theorem sl_smul (γ : SL(n, ℚ_[ℓ])) : γ • z = γ.1 • z := rfl

def transpose : Shtuka K n := ⟨fun i j => z.entry j i, fun _ _ _ _ => (z.minor ..).trans (mul_comm ..)⟩
@[simp] theorem entry_transpose (i j) : z.transpose.entry i j = z.entry j i := rfl
@[simp] theorem transpose_transpose : z.transpose.transpose = z := rfl

def translate : Shtuka K n := (b.transpose • z.transpose).transpose
theorem entry_translate (i j) : (z.translate b).entry i j = ∑ k, b k j • z.entry i k := site_apply z.transpose ..
@[simp] theorem translate_one : z.translate 1 = z := by simp [translate]
theorem translate_mul : z.translate (a * b) = (z.translate a).translate b := by simp [translate, mul_smul]
theorem translate_smul : (a • z).translate b = a • z.translate b := by
  ext i j : 3; simp only [entry_translate, entry_smul, site_apply, Finset.smul_sum, smul_comm (b _ _)]; exact Finset.sum_comm

variable (K) in
def torsion : Shtuka K n := ⟨fun i j => b i j • unity, by simp⟩

def diag (k : Fin n) (y : Roots K) : Shtuka K n := ⟨fun i j => if i = j then if i = k then y else unity else 0, by
  have h (i j : Fin n) : log (if i = j then if i = k then y else unity else 0) = (if i = k then 1 else 0) * (if j = k then 1 else 0) * log y := by
    split_ifs <;> simp_all
  intros; simp only [h]; ring⟩

def up : Shtuka ℂ_[ℓ] n := ⟨fun i j => Roots.up (z.entry i j), fun i i' j j' => by simp only [Roots.log_up, ← map_mul, z.minor i i' j j']⟩
@[simp] theorem entry_up (i j) : z.up.entry i j = Roots.up (z.entry i j) := rfl

def mono (t : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (z : Shtuka K n) : K := ∏ j, ∏ i, z.entry i j (t j i)
theorem mono_eq : mono a z = (∑ j, (a • z).entry j j) 1 := by simp [mono, entry_smul, site_apply]
@[simp] theorem mono_zero : mono 0 z = 1 := by simp [mono]
theorem mono_add : mono (a + b) z = mono a z * mono b z := by simp [mono, Roots.apply_add, Finset.prod_mul_distrib]
theorem mono_smul : mono a (b • z) = mono (a * b) z := by simp only [mono_eq, mul_smul]
theorem mono_translate : mono a (z.translate b) = mono (b * a) z := by
  simp only [mono_eq, ← translate_smul, mul_smul, entry_translate, entry_smul (a • z), site_apply]; rw [Finset.sum_comm]
@[simp] theorem norm_mono : ‖mono a z‖ = 1 := by simp [mono]

def period : Fin n → K := Classical.epsilon fun π => ‖π‖ ≤ 1 ∧ (∃ j, π j = 1) ∧ Submodule.span K (Set.range z.log) ≤ K ∙ π

def first (l : Fin n → ℚ_[ℓ]) : ℝ≥0 := ‖∑ j, l j • z.period j‖₊

variable (n) in
def Poly (𝕜 : Coef) : Subalgebra 𝕜.field (Shtuka Cl n → Cl) :=
  Algebra.adjoin _ (Set.range mono ∪ Set.range fun (p : Fin n × Fin n) z => z.log p.1 p.2)

end Shtuka
end SteinbergForms.Leaf
