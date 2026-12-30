import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open SiegelFamily (sym siegel pos)
open scoped Real

namespace HtStable
variable {A : Type} [Ring A]

theorem conj_eq {j j₀ f : A} (h : j * j = -1) (h₀ : j₀ * j₀ = -1) (c : Commute (j * j₀) f) : j * f * j = j₀ * f * j₀ := by
  have e : j * (j * j₀ * f) * j₀ = j * (f * (j * j₀)) * j₀ := by rw [c.eq]
  have e1 : j * (j * j₀ * f) * j₀ = j * j * (j₀ * f * j₀) := by noncomm_ring
  have e2 : j * (f * (j * j₀)) * j₀ = j * f * j * (j₀ * j₀) := by noncomm_ring
  rw [e1, e2, h, h₀, neg_one_mul, mul_neg_one] at e
  exact (neg_injective e).symm

theorem commute_of {j j₀ f : A} (h : j * j = -1) (h₀ : j₀ * j₀ = -1) (c : j * f * j = j₀ * f * j₀) : Commute (j * j₀) f := by
  have e : j * (j * f * j) * j₀ = j * (j₀ * f * j₀) * j₀ := by rw [c]
  have e1 : j * (j * f * j) * j₀ = j * j * (f * (j * j₀)) := by noncomm_ring
  have e2 : j * (j₀ * f * j₀) * j₀ = j * j₀ * f * (j₀ * j₀) := by noncomm_ring
  rw [e1, e2, h, h₀, neg_one_mul, mul_neg_one] at e
  exact (neg_injective e).symm

end HtStable
open HtStable

theorem stStable (hC : SiegelSpaceComplexStructures) : StStable := by
  intro g D
  have pol (τ) (h : τ ∈ siegel g) := ((hC g).1 τ h).2
  have h₀ := (pol _ D.mem).sq
  refine ⟨⟨D.mem, fun f _ => by rw [h₀]; exact .neg_one_left _⟩, fun s hs hc τ hτ τ' hτ' hr => ⟨hτ', fun f hf => ?_⟩,
    fun τ hτ => ⟨mul_mem (SymplecticGroup.mem_iff'.2 (pol _ hτ.1).inv) (SymplecticGroup.mem_iff'.2 (pol _ D.mem).inv),
      fun f hf => conj_eq (pol _ hτ.1).sq h₀ (hτ.2 f hf)⟩⟩
  have a1 : ∀ x ∈ Submodule.span ℝ (rat ℝ '' (D.𝒜 : Set (Mx g ℚ))), Commute s x := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hc y hy
    | zero => exact .zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | smul c x _ hx => exact hx.smul_right c
  have a2 : ∀ x ∈ Submodule.span ℝ (rat ℝ '' (D.𝒜 : Set (Mx g ℚ))), Commute s (cx D.τ₀ * x - x * cx D.τ₀) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact a1 _ (D.lie y hy)
    | zero => simp
    | add x y _ _ hx hy => convert hx.add_right hy using 1; noncomm_ring
    | smul c x _ hx => convert hx.smul_right c using 1; rw [smul_sub, mul_smul_comm, smul_mul_assoc]
  have a3 : Commute s (cx D.τ₀ * rat ℝ f * cx D.τ₀) := by
    have e := (((a2 _ (D.lie f hf)).add_right (hc f hf)).add_right (hc f hf)).smul_right (-1 / 2 : ℝ)
    convert e using 1
    simp only [mul_sub, sub_mul, ← mul_assoc, h₀]
    rw [mul_assoc (rat ℝ f), h₀, neg_one_mul, mul_neg_one]
    module
  refine commute_of (pol _ hτ').sq h₀ ?_
  have hu : IsUnit s := (isUnit_iff_isUnit_det s).2 (SymplecticGroup.symplectic_det hs)
  have hr' : cx τ' * s = s * cx τ := hr
  refine hu.mul_right_cancel ?_
  rw [← a3.eq, ← conj_eq (pol _ hτ.1).sq h₀ (hτ.2 f hf), mul_assoc _ _ s, hr', ← mul_assoc, mul_assoc _ _ s, ← (hc f hf).eq,
    ← mul_assoc, hr']
  simp only [mul_assoc]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
