import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Level
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

noncomputable section
namespace RamanujanBound
open scoped MatrixGroups
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
  [Field K] [Algebra O K] [IsFractionRing O K] {n : ℕ}

def esym (α : Fin n → ℂ) (j : ℕ) : ℂ := ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i

def heckeValue (q : ℕ) (α : Fin n → ℂ) (j : ℕ) : ℂ := (√(q : ℝ) : ℝ) ^ (j * (n - j)) * esym α j

def IsGeneric (q : ℕ) (α : Fin n → ℂ) : Prop := ∀ i j, α i ≠ q * α j

def Lat.IsEigen {V : Type*} [AddCommGroup V] [Module ℂ V] (α : Fin n → ℂ) (f : Lat O K n → V) : Prop :=
  ∀ j A, ∑ B ∈ Lat.up j A, f B = heckeValue (residues O) α j • f A

structure IsEigenform (Γ : Subgroup SL(n, K)) {Ω : Type} [MulAction Γ Ω] [MeasurableSpace Ω] (α : Fin n → ℂ) (f : Lat O K n → Ω → ℂ) :
    Prop where
  measurable (A) : Measurable (f A)
  bounded (A) : ∃ C, ∀ ω, ‖f A ω‖ ≤ C
  invariant (γ : Γ) (A ω) : f (γ • A) (γ • ω) = f A ω
  eigen : Lat.IsEigen α f

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {α : Fin n → ℂ} {f : Lat O K n → V} {q j k : ℕ}

@[simp] theorem heckeValue_zero : heckeValue q α 0 = 1 := by simp [heckeValue, esym]
theorem heckeValue_of_lt (h : n < j) : heckeValue q α j = 0 := by rw [heckeValue, esym, Finset.powersetCard_eq_empty.2 (by simpa)]; simp

@[simp] theorem heckeValue_top : heckeValue q α n = ∏ i, α i := by
  have := (Finset.univ : Finset (Fin n)).powersetCard_self
  rw [Finset.card_fin] at this
  simp [heckeValue, esym, this]

theorem sum_esym (α : Fin n → ℂ) (x : ℂ) : ∑ j ∈ .range (n + 1), x ^ j * esym α j = ∏ i, (1 + x * α i) := by
  rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_fin]
  refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun s m => ?_)
  simp [Finset.prod_mul_distrib, Finset.mem_powersetCard_univ.1 m]

theorem heckeValue_inv (ne : ∀ i, α i ≠ 0) (h : j + k = n) : heckeValue q α⁻¹ j * ∏ i, α i = heckeValue q α k := by
  rw [heckeValue, heckeValue, mul_assoc, show n - j = k by omega, show n - k = j by omega, mul_comm j, esym, Finset.sum_mul]
  refine congrArg _ (Finset.sum_bijective _ compl_bijective (fun s => ?_) fun s _ => ?_)
  · have := (s.card_add_card_compl).trans (Fintype.card_fin n)
    simp only [Finset.mem_powersetCard_univ]
    omega
  · simp [← s.prod_mul_prod_compl α, Finset.prod_ne_zero_iff.2 fun i _ => ne i]

namespace Lat

theorem IsEigen.map (h : IsEigen α f) (l : V →ₗ[ℂ] W) : IsEigen α fun A => l (f A) := fun j A => by rw [← map_sum, h, map_smul]
theorem IsEigen.scale (h : IsEigen α f) (A : Lat O K n) : f A = (∏ i, α i) • f (A.scale 1) := by simpa using h n (A.scale 1)

theorem IsEigen.ne_zero (h : IsEigen α f) (ne : f ≠ 0) (i) : α i ≠ 0 := fun z =>
  ne <| funext fun A => by rw [h.scale, Finset.prod_eq_zero (Finset.mem_univ i) z, zero_smul]; rfl

theorem isEigen_iff_down (ne : ∀ i, α i ≠ 0) : IsEigen α f ↔ ∀ j A, ∑ B ∈ down j A, f B = heckeValue (residues O) α⁻¹ j • f A := by
  refine ⟨fun h j A => ?_, fun h j A => ?_⟩ <;> obtain l | l := lt_or_ge n j
  · simp [down_of_lt l, heckeValue_of_lt l]
  · rw [down_eq_up (Nat.add_sub_of_le l), h, h.scale A, smul_smul, heckeValue_inv ne (Nat.add_sub_of_le l)]
  · simp [up_of_lt l, heckeValue_of_lt l]
  · have p := h (n - j) (A.scale (-1))
    have q := h n (A.scale (-1))
    simp only [down_eq_up (Nat.sub_add_cancel l), down_top, Finset.sum_singleton, scale_scale, neg_add_cancel, scale_zero] at p q
    rw [p, q, smul_smul, heckeValue_top, ← heckeValue_inv (α := α⁻¹) (by simpa) (Nat.add_sub_of_le l), inv_inv]

end Lat
end RamanujanBound
