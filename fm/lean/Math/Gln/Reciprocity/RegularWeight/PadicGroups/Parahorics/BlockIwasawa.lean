import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.LocalSatakeIwasawa
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
section
open scoped NumberField Matrix
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParabolicIwasawa
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem bool_lt {p q : Prop} [Decidable p] [Decidable q] (h : decide p < decide q) : ¬p ∧ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all
  exact absurd h (by decide)

theorem mem_parabolic_of_upperTriangular {R : Type} [CommRing R] {N a : ℕ} (M : GL (Fin N) R)
    (h1 : ∀ i j : Fin N, j < i → M.val i j = 0) (h2 : ∀ i j : Fin N, j < i → (M⁻¹).val i j = 0) :
    M ∈ AutomorphicCohomology.parJ R N a := by
  refine ⟨fun i j h => h1 i j ?_, fun i j h => h2 i j ?_⟩ <;>
  · obtain ⟨h3, h4⟩ := bool_lt h
    rw [Fin.lt_def]; omega

theorem unitriangular_apply_of_lt {R : Type} [CommRing R] {N : ℕ} {u : GL (Fin N) R} (hu : SymplecticTransfer.UniT u) (i j : Fin N)
    (h : j < i) : u.val i j = 0 := by
  rw [hu i j h.le, one_apply_ne (ne_of_gt h)]

theorem cocharacter_apply_of_lt {N : ℕ} (μ : Fin N → ℤ) (i j : Fin N) (h : j < i) : (SymplecticTransfer.tμ N w μ).val i j = 0 := by
  rw [SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, diagonal_apply_ne _ (ne_of_gt h)]

theorem exists_blockParabolic_iwasawa (N a : ℕ) (g : GL (Fin N) (Fv F w)) :
    ∃ h : AutomorphicCohomology.parJ (Fv F w) N a, h.1⁻¹ * g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := SymplecticTransfer.iwasawa_GL (v := w) g
  have hU : u ∈ AutomorphicCohomology.parJ (Fv F w) N a :=
    mem_parabolic_of_upperTriangular u (unitriangular_apply_of_lt hu) (unitriangular_apply_of_lt hu.inv)
  have hT : SymplecticTransfer.tμ N w μ ∈ AutomorphicCohomology.parJ (Fv F w) N a :=
    mem_parabolic_of_upperTriangular _ (cocharacter_apply_of_lt μ) (by rw [← SymplecticTransfer.tμ_neg]; exact cocharacter_apply_of_lt _)
  refine ⟨⟨u * SymplecticTransfer.tμ N w μ, mul_mem hU hT⟩, ?_⟩
  simpa [mul_assoc] using hk

end ParabolicIwasawa
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralBlockDiagonal
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

def bdiag {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

section ent
variable {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
theorem blockDiag_apply_castAdd_castAdd (i j : Fin a) : bdiag A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [bdiag]
theorem bdiag_lr (i : Fin a) (j : Fin b) : bdiag A B (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  simp [bdiag]
theorem blockDiag_apply_natAdd_castAdd (i : Fin b) (j : Fin a) : bdiag A B (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [bdiag]
theorem blockDiag_apply_natAdd_natAdd (i j : Fin b) : bdiag A B (Fin.natAdd a i) (Fin.natAdd a j) = B i j := by
  simp [bdiag]
theorem bdiag_mul (C : Matrix (Fin a) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    bdiag A B * bdiag C D = bdiag (A * C) (B * D) := by
  simp [bdiag, fromBlocks_multiply]
theorem bdiag_one : bdiag (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  simp [bdiag, fromBlocks_one]
end ent

def blockDiagonalGL₃ {R : Type} [CommRing R] {a b : ℕ} (k₁ : GL (Fin a) R) (k₂ : GL (Fin b) R) : GL (Fin (a + b)) R :=
  ⟨bdiag k₁.val k₂.val, bdiag (k₁⁻¹).val (k₂⁻¹).val, by simp [bdiag_mul, bdiag_one],
    by simp [bdiag_mul, bdiag_one]⟩

theorem blockDiagonalGL_mem_parabolic {R : Type} [CommRing R] {a b : ℕ} (k₁ : GL (Fin a) R) (k₂ : GL (Fin b) R) :
    blockDiagonalGL₃ k₁ k₂ ∈ AutomorphicCohomology.parJ R (a + b) a := by
  have key : ∀ (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R),
      BlockTriangular (bdiag A B) fun x : Fin (a + b) => decide (a ≤ (x : ℕ)) := by
    intro A B i j h
    obtain ⟨h3, h4⟩ := WeightedShifting.ParabolicIwasawa.bool_lt h
    induction i using Fin.addCases with
    | left i => simp at h4; omega
    | right i =>
      induction j using Fin.addCases with
      | left j => exact blockDiag_apply_natAdd_castAdd A B i j
      | right j => simp at h3
  exact ⟨key _ _, key _ _⟩

theorem integralMatrix_blockDiagonal {a b : ℕ} {A : Matrix (Fin a) (Fin a) (Fv F w)} {B : Matrix (Fin b) (Fin b) (Fv F w)}
    (hA : SymplecticTransfer.IsIntegralMatrix₃ w A) (hB : SymplecticTransfer.IsIntegralMatrix₃ w B) : SymplecticTransfer.IsIntegralMatrix₃ w (bdiag A B) := by
  intro i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => rw [blockDiag_apply_castAdd_castAdd]; exact hA i j
    | right j => rw [bdiag_lr]; simp
  | right i => induction j using Fin.addCases with
    | left j => rw [blockDiag_apply_natAdd_castAdd]; simp
    | right j => rw [blockDiag_apply_natAdd_natAdd]; exact hB i j

theorem map_eq (a b : ℕ) (p : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w))
    (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p) :
    ((SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))).comap (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype).map p =
      (SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    intro x hx
    have hx' : x.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)) := hx
    obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx'
    have hi : (p x)⁻¹ = p x⁻¹ := (map_inv p x).symm
    refine Subgroup.mem_prod.2 ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩, SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩⟩
    · rw [(hp x).1 i j]; exact h1 _ _
    · rw [← Prod.fst_inv, hi, (hp x⁻¹).1 i j]; exact h2 _ _
    · rw [(hp x).2 i j]; exact h1 _ _
    · rw [← Prod.snd_inv, hi, (hp x⁻¹).2 i j]; exact h2 _ _
  · rintro ⟨k₁, k₂⟩ hk
    obtain ⟨hk₁, hk₂⟩ := Subgroup.mem_prod.1 hk
    obtain ⟨a1, a2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hk₁
    obtain ⟨b1, b2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hk₂
    refine ⟨⟨blockDiagonalGL₃ k₁ k₂, blockDiagonalGL_mem_parabolic k₁ k₂⟩, ?_, ?_⟩
    · exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨integralMatrix_blockDiagonal a1 b1, integralMatrix_blockDiagonal a2 b2⟩
    · refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
      · rw [(hp _).1 i j]; exact blockDiag_apply_castAdd_castAdd _ _ i j
      · rw [(hp _).2 i j]; exact blockDiag_apply_natAdd_natAdd _ _ i j

end IntegralBlockDiagonal
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting

theorem locIw_holds : LocalIwasawaDecomposition₂ := fun _ _ _ _ a b p hp =>
  ⟨ParabolicIwasawa.exists_blockParabolic_iwasawa (a + b) a, IntegralBlockDiagonal.map_eq a b p hp⟩

theorem levMem_holds : LevMem := fun _ _ _ _ K x => LeftCosetSum.mem_iff K x

end WeightedShifting
end
end
