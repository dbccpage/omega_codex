import Mathlib

noncomputable section
namespace SteinbergForms.Crossing
open Filter Topology Submodule

variable {W : Type} [Group W] [TopologicalSpace W] {S : Submodule ℂ (W → ℂ)} {φ : W → ℂ}

structure IsBlock (S : Submodule ℂ (W → ℂ)) : Prop where
  finite : FiniteDimensional ℂ S
  continuous {φ : W → ℂ} : φ ∈ S → Continuous φ
  translate {φ : W → ℂ} : φ ∈ S → ∀ a b, (fun g => φ (a * g * b)) ∈ S

namespace IsBlock
variable (b : IsBlock S)
include b

theorem exists_sum (m : φ ∈ S) : ∃ (d : ℕ) (a b : Fin d → W → ℂ), ∀ g h, φ (g * h) = ∑ i, a i g * b i h := by
  have := b.finite
  let e := Module.finBasis ℂ S
  refine ⟨_, fun i g => e.repr ⟨_, b.translate m g 1⟩ i, fun i => (e i).1, fun g h => ?_⟩
  have := congrArg (fun x : S => x.1 h) (e.sum_repr ⟨_, b.translate m g 1⟩)
  simp only [coe_sum, Finset.sum_apply, coe_smul, Pi.smul_apply, smul_eq_mul] at this
  rw [this, mul_one]

end IsBlock

variable [IsTopologicalGroup W] {H : Subgroup W} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℂ)

open Classical in
def extended (g : W) : Matrix ι ι ℂ := if h : g ∈ H then ρ ⟨g, h⟩ else 0

omit [TopologicalSpace W] [IsTopologicalGroup W] in
theorem extended_mul (a b : H) (g : W) : extended ρ (a * g * b) = ρ a * extended ρ g * ρ b := by
  by_cases h : g ∈ H
  · simp only [extended, h, mul_mem (mul_mem a.2 h) b.2, dite_true, ← map_mul]; rfl
  · simp [extended, h, H.mul_mem_cancel_right b.2, H.mul_mem_cancel_left a.2]

theorem continuous_extended (o : IsOpen (H : Set W)) (c : Continuous ρ) : Continuous (extended ρ) := continuous_iff_continuousAt.2 fun g => by
  have e : IsOpenEmbedding fun h : H => h * g := (Homeomorph.mulRight g).isOpenEmbedding.comp o.isOpenEmbedding_subtypeVal
  have k (h : H) : extended ρ (h * g) = ρ h * extended ρ g := by simpa using extended_mul ρ h 1 g
  simpa using (e.continuousAt_iff (x := 1) (g := extended ρ)).1 (by simp only [Function.comp_def, k]; fun_prop)

theorem exists_block [H.FiniteIndex] (o : IsOpen (H : Set W)) (c : Continuous ρ) : ∃ S, IsBlock S ∧
    ∀ φ : W → ℂ, (∀ g, ∃ l : Matrix ι ι ℂ →ₗ[ℂ] ℂ, ∀ h : H, φ (g * h) = l (ρ h)) → φ ∈ S := by
  let E (a b : W) : (Matrix ι ι ℂ →ₗ[ℂ] ℂ) →ₗ[ℂ] W → ℂ := .pi fun g => .applyₗ (extended ρ (a⁻¹ * g * b))
  let S := ⨆ x : (W ⧸ H) × (W ⧸ H), (E x.1.out x.2.out).range
  have mem (a b l) : E a b l ∈ S := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H a
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul H b
    refine mem_iSup_of_mem (a, b) ⟨l ∘ₗ .mulLeftRight ℂ (ρ u, ρ v⁻¹), funext fun g => congrArg l ?_⟩
    simp only [hu, hv, LinearMap.mulLeftRight_apply, ← extended_mul, Subgroup.coe_inv]; congr 1; group
  refine ⟨S, ⟨inferInstance, fun m => ?_, fun {φ} m a b => ?_⟩, fun φ h => ?_⟩
  · refine iSup_induction _ (motive := fun φ : W → ℂ => Continuous φ) m ?_ continuous_const fun _ _ => .add
    rintro x _ ⟨l, rfl⟩
    exact l.continuous_of_finiteDimensional.comp ((continuous_extended ρ o c).comp (by fun_prop))
  · refine iSup_induction _ (motive := fun φ : W → ℂ => (fun g => φ (a * g * b)) ∈ S) m ?_ S.zero_mem fun _ _ => S.add_mem
    rintro x _ ⟨l, rfl⟩
    convert mem (a⁻¹ * x.1.out) (b * x.2.out) l using 1
    ext; simp [E, mul_assoc]
  · choose l h using h
    have := Fintype.ofFinite (W ⧸ H)
    convert S.sum_mem fun (x : W ⧸ H) (_ : x ∈ Finset.univ) => mem x.out 1 (l x.out)
    ext g
    have k (x : W ⧸ H) : x.out⁻¹ * g ∈ H ↔ x = g := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (g : W ⧸ H) (by simp) fun x _ n => by simp [E, extended, k, n]]
    simp [E, extended, k, ← h]

end SteinbergForms.Crossing
