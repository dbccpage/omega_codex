import Gln.GaussianModel.Ramanujan.Primitive.Hecke

noncomputable section

namespace RamanujanBound.Lat

open Matrix

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {n : ℕ}
  {A B : Lat O K n} {g h : GL (Fin n) K}

def contra : GL (Fin n) K →* GL (Fin n) K where
  toFun g := ⟨(g⁻¹).1ᵀ, g.1ᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one], by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := Units.ext transpose_one
  map_mul' _ _ := Units.ext (transpose_mul ..)

theorem contra_le_contra : contra g • std O K n ≤ contra h • std O K n ↔ h • std O K n ≤ g • std O K n := by
  rw [← smul_le_smul (g := (contra h)⁻¹), ← smul_le_smul (g := g⁻¹) (A := h • _), inv_smul_smul, inv_smul_smul, smul_smul, smul_smul,
    ← map_inv, ← map_mul, smul_std_le, smul_std_le, forall_comm]
  rfl

def dual (A : Lat O K n) : Lat O K n := contra (MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A).choose • std O K n

theorem dual_smul_std (g : GL (Fin n) K) : (g • std O K n).dual = contra g • std O K n :=
  have e := (MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) (g • std O K n)).choose_spec
  le_antisymm (contra_le_contra.2 e.ge) (contra_le_contra.2 e.le)

theorem dual_smul : (g • A).dual = contra g • A.dual := by
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A
  rw [smul_smul, dual_smul_std, dual_smul_std, map_mul, mul_smul]

@[simp] theorem dual_dual (A : Lat O K n) : A.dual.dual = A := by
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A
  rw [dual_smul_std, dual_smul_std]; rfl

@[simps] def dualEquiv : Lat O K n ≃ Lat O K n := ⟨dual, dual, dual_dual, dual_dual⟩

@[simp] theorem dual_le_dual : A.dual ≤ B.dual ↔ B ≤ A := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) B
  rw [dual_smul_std, dual_smul_std, contra_le_contra]

theorem contra_torus (t : Fin n → Kˣ) : contra (torus t) = torus t⁻¹ := Units.ext (diagonal_transpose _)

theorem dual_scale (a : ℤ) : (A.scale a).dual = A.dual.scale (-a) := by
  rw [scale_eq, scale_eq, dual_smul, contra_torus]; simp [Pi.inv_def]

@[simp] theorem level_dual : A.dual.level = -A.level := by
  obtain ⟨g, μ, e, rfl⟩ := exists_adapted (std O K n) A
  have : (diag O K μ).dual = diag O K (-μ) := by rw [diag, dual_smul_std, contra_torus]; simp [diag, Pi.inv_def]
  have s : (std O K n).dual = std O K n := by simpa using dual_smul_std (O := O) (1 : GL (Fin n) K)
  rw [dual_smul, level_smul, level_smul g, ← dual_smul_std, e, this, s]; simp

variable [Finite (IsLocalRing.ResidueField O)]

theorem dual_mem_down {j : ℕ} : B.dual ∈ down j A.dual ↔ B ∈ up j A := by
  rw [mem_down, mem_up, mem_up, scale_le_iff (A := A.dual), ← dual_scale]
  simp only [dual_le_dual, level_dual]; grind

theorem IsEigen.dual {V : Type*} [AddCommGroup V] [Module ℂ V] {f : Lat O K n → V} {α : Fin n → ℂ} (h : IsEigen α f) :
    IsEigen α⁻¹ fun A : Lat O K n => f A.dual := fun j A => by
  rw [← h.down]
  exact Finset.sum_equiv dualEquiv (fun B => dual_mem_down.symm) fun _ _ => rfl

end RamanujanBound.Lat
