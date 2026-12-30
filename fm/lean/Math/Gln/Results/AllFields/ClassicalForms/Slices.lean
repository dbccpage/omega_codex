import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.ConstantTerms
import Gln.Results.AllFields.ClassicalForms.ScalarMatrices

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory Topology
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Slicing
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk InfAt)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (B : Basic F n)
include B

theorem left (χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) (σ) (h : IsCuspForm χ) : Slice fun g => χ (arch σ * g) where
  smooth := by
    convert smooth_left B ((B.smooth _).1.1 h.finite).1 (jArch (arch σ)) using 1
    exact funext fun g => congrArg χ (by rw [map_mul, infPart_jArch B])
  growth := growth_left h.growth _
  cusp i a b g := by simpa only [mul_assoc] using h.cusp σ i a b g

variable (m : St_mean)
include m

def space : Submodule ℂ (GL (Fin n) (InfiniteAdeleSpace F) → ℂ) where
  carrier := {χ | Slice χ}
  zero_mem' := ⟨smooth_zero B, ⟨0, 0, fun _ => by simp⟩, fun _ _ _ _ => (m F _).1⟩
  add_mem' {χ χ'} h h' := by
    refine ⟨smooth_add B h.smooth h'.smooth, ?_, fun i a b g => ((m F _).2 _ ((continuous_of_up B h.smooth).comp (continuous_uni_mul g)) (h.cusp i a b g)).1 _
      ((continuous_of_up B h'.smooth).comp (continuous_uni_mul g)) (h'.cusp i a b g)⟩
    obtain ⟨C, k, e⟩ := h.growth
    obtain ⟨C', k', e'⟩ := h'.growth
    refine ⟨|C| + |C'|, k + k', fun g => (norm_add_le _ _).trans ?_⟩
    have := one_le_height g
    rw [add_mul]
    exact add_le_add ((e g).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ this (Nat.le_add_right ..)) (by positivity) (abs_nonneg _)))
      ((e' g).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ this (Nat.le_add_left ..)) (by positivity) (abs_nonneg _)))
  smul_mem' c χ h := by
    refine ⟨smooth_smul B c h.smooth, ?_, fun i a b g => ((m F _).2 _ ((continuous_of_up B h.smooth).comp (continuous_uni_mul g)) (h.cusp i a b g)).2.1 c⟩
    obtain ⟨C, k, e⟩ := h.growth
    exact ⟨‖c‖ * C, k, fun g => by
      rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (e g) (norm_nonneg c)⟩

theorem aut_iff (φ : G F n → ℂ) : Aut φ ↔ Invariant φ ∧ OpenLevel φ ∧ (∀ y, Slice (slice φ y)) ∧ KFinite φ ∧ LaplaceFinite φ := by
  refine ⟨fun h => ?_, fun ⟨inv, lev, sl, k, l⟩ => ?_⟩
  · obtain ⟨sm, lev, k⟩ := (B.smooth φ).1.1 h.finite
    refine ⟨h.inv, lev, fun y => ⟨(B.smooth φ).2.2.2.1 sm y, ?_, (cusp_slices B m h.inv lev sm).1 h.cusp y⟩, k, h.laplace⟩
    simpa only [slice, fun g => (B.parts.2.1 g y).2.eq] using h.growth (finiteAdelicInclusion y)
  · have sm := (B.smooth φ).2.2.2.2 fun y => (sl y).smooth
    refine ⟨(B.smooth φ).1.2 ⟨sm, lev, k⟩, inv, l, fun g => ?_, (cusp_slices B m inv lev sm).2 fun y => (sl y).cusp⟩
    simpa only [← slice_parts B φ (g * _), map_mul, infPart_jArch B, finPart_jArch, mul_one] using growth_left (sl (finPart g)).growth (infPart g)

theorem restrict (φ : G F n → ℂ) (y) (h : Aut φ) (c : Central (slice φ y)) : IsCuspForm (slice φ y) := by
  obtain ⟨inv, lev, sl, k, l⟩ := (aut_iff B m φ).1 h
  have r (T) (t : IsOperatorAtInfinity T) (e : T φ = 0) : T (up (slice φ y)) = 0 := by
    rw [t.part, e]
    rfl
  obtain ⟨N, N0, hN⟩ := exists_level lev y
  refine ⟨(B.smooth _).1.2 ⟨(sl y).smooth, openLevel_up B _, kFinite_of B r k⟩, laplaceFinite_of B r l, ⟨N, N0, fun γ hγ g => ?_⟩, c, (sl y).growth, fun σ i a b g => ?_⟩
  · rw [← slice_left B inv γ y g, hN _ (Γ_mem N0 hγ)]
  · simpa only [← slice_left B inv σ ((ratF σ)⁻¹ * y), mul_inv_cancel_left, mul_assoc] using (sl ((ratF σ)⁻¹ * y)).cusp i a b g

def forms : Submodule ℂ (G F n → ℂ) where
  carrier := {φ | Aut φ}
  zero_mem' := by
    have f {I : Type} {T : I → (G F n → ℂ) → G F n → ℂ} (t : ∀ i, IsOperatorAtInfinity (T i)) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i => T i 0)) := by
      rw [Submodule.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact (t i).zero B)]
      infer_instance
    exact (aut_iff B m _).2 ⟨fun _ _ => rfl, openLevel_up B 0, fun _ => (space B m).zero_mem, (kFinite_iff _).2 (f fun κ => isOperatorAtInfinity_rightTranslation B _), f (op_total B).iterate⟩
  add_mem' {φ ψ} h h' := by
    obtain ⟨inv, lev, sl, k, l⟩ := (aut_iff B m _).1 h
    obtain ⟨inv', lev', sl', k', l'⟩ := (aut_iff B m _).1 h'
    refine (aut_iff B m _).2 ⟨fun γ g => congrArg₂ (· + ·) (inv γ g) (inv' γ g), (openLevel_iff _).2 ?_, fun y => (space B m).add_mem (sl y) (sl' y),
      (kFinite_iff _).2 (finite_add ((kFinite_iff _).1 k) ((kFinite_iff _).1 k')), ?_⟩
    · filter_upwards [(openLevel_iff _).1 lev, (openLevel_iff _).1 lev'] with y a b using congrArg₂ (· + ·) a b
    · rw [LaplaceFinite, funext fun i => ((op_total B).iterate i).add φ ψ ((B.smooth _).1.1 h.finite).1 ((B.smooth _).1.1 h'.finite).1]
      exact finite_add l l'
  smul_mem' c φ h := by
    obtain ⟨inv, lev, sl, k, l⟩ := (aut_iff B m _).1 h
    have r (T) (t : IsOperatorAtInfinity T) (e : T φ = 0) : T (c • φ) = 0 := by rw [t.smul c φ ((B.smooth _).1.1 h.finite).1, e, smul_zero]
    refine (aut_iff B m _).2 ⟨fun γ g => congrArg (c * ·) (inv γ g), (openLevel_iff _).2 ?_, fun y => (space B m).smul_mem c (sl y), kFinite_of B r k, laplaceFinite_of B r l⟩
    filter_upwards [(openLevel_iff _).1 lev] with y a using congrArg (c • ·) a

end Slicing
open Slicing

theorem s_slices (m : St_mean) (b : St_basic) : St_slices := fun F _ _ n hn =>
  have B := b F n hn
  ⟨⟨space B m, fun _ => Iff.rfl⟩, left B, fun φ a b c d e => (aut_iff B m φ).2 ⟨a, b, c, d, e⟩, restrict B m, central B, ⟨forms B m, fun _ => Iff.rfl⟩⟩

end MainClauses.ArithmeticGeometry.Congruence
