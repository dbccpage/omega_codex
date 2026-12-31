import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Defs

noncomputable section
namespace SteinbergForms.Legs.Heights
open Abelian NumberField

variable {K K' : Finset Qbar} {x : Qbar}

abbrev fld (K : Finset Qbar) : Subfield Qbar := Subfield.closure K

def fieldIntegers (K : Finset Qbar) : Subring Qbar := (fld K).toSubring ⊓ (integralClosure ℤ Qbar).toSubring

theorem mem_fieldIntegers : x ∈ fieldIntegers K ↔ x ∈ fld K ∧ IsIntegral ℤ x := .rfl
theorem fld_mono (l : K ⊆ K') : fld K ≤ fld K' := Subfield.closure_mono l
theorem integers_mono₅ (l : K ⊆ K') : fieldIntegers K ≤ fieldIntegers K' := fun _ h => ⟨fld_mono l h.1, h.2⟩

theorem eventually_mem (x : Qbar) : ∀ᶠ K in .atTop, x ∈ fld K := (Filter.eventually_ge_atTop {x}).mono fun _ h => Subfield.subset_closure (by simpa using h)

instance (K : Finset Qbar) : NumberField (fld K) where
  to_finiteDimensional := by
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (K : Set Qbar)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
    let j : fld K →+* IntermediateField.adjoin ℚ (K : Set Qbar) := Subfield.inclusion (Subfield.closure_mono Set.subset_union_right)
    exact .of_injective j.toAddMonoidHom.toRatLinearMap j.injective

theorem exists_near_int (K : Finset Qbar) : ∃ C ≥ 1, ∀ x ∈ fld K, ∃ y ∈ fieldIntegers K, ∀ e : Qbar →+* ℂ, ‖e (x - y)‖ ≤ C := by
  let b := integralBasis (fld K)
  refine ⟨max 1 (∑ i, house (b i)), le_max_left .., fun x m => ⟨∑ i, ⌊b.repr ⟨x, m⟩ i⌋ * (b i).1,
    sum_mem fun i _ => mul_mem (intCast_mem ..) ⟨(b i).2, ?_⟩, fun e => le_max_of_le_right ?_⟩⟩
  · rw [integralBasis_apply]; exact (RingOfIntegers.isIntegral_coe _).map (fld K).subtype.toIntAlgHom
  have : x = ∑ i, b.repr ⟨x, m⟩ i * (b i).1 := by simpa only [map_sum, Rat.smul_def, map_mul, map_ratCast, Subfield.subtype_apply] using congr((fld K).subtype $(b.sum_repr ⟨x, m⟩)).symm
  generalize b.repr ⟨x, m⟩ = c at this
  rw [this, ← Finset.sum_sub_distrib, map_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [← sub_mul, map_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_embedding_le_house (b i) (e.comp (fld K).subtype))
  rw [← Rat.cast_intCast, ← Rat.cast_sub, map_ratCast, Complex.norm_ratCast, Int.self_sub_floor]
  exact_mod_cast Int.abs_fract.trans_le (Int.fract_lt_one (c i)).le

theorem exists_house (x : Qbar) : ∃ C ≥ 1, ∀ e : Qbar →+* ℂ, ‖e x‖ ≤ C :=
  let ⟨K, h⟩ := (eventually_mem x).exists
  ⟨max 1 (house (⟨x, h⟩ : fld K)), le_max_left .., fun e => le_max_of_le_right (norm_embedding_le_house (⟨x, h⟩ : fld K) (e.comp (fld K).subtype))⟩

theorem exists_den {J : Type} [Finite J] (x : J → Qbar) : ∃ N : ℕ, 0 < N ∧ ∀ j, IsIntegral ℤ (N * x j) := by
  classical
  have := Fintype.ofFinite J
  have : Algebra.IsAlgebraic ℤ Qbar := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 ((AlgebraicClosure.isAlgebraic ℚ).1 x)⟩
  obtain ⟨y, n, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image x)
  refine ⟨y.natAbs, by simpa, fun j => ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, ← zsmul_eq_mul, mul_smul]; exact (h _ (by simp)).smul _

theorem exists_reduce {E J : Type} [AddCommGroup E] [Module Qbar E] {B : Qbar → Prop} (near : ∀ x ∈ fld K, ∃ y ∈ fieldIntegers K, B (x - y))
    (Λ : Submodule (fieldIntegers K) E) (ev : J → E →ₗ[Qbar] Qbar) (rat : ∀ μ ∈ Λ, ∀ j, ev j μ ∈ fld K) (w : J → ℝ) (S : Finset J)
    (h : ∀ j ∈ S, ∃ μ ∈ Λ, ev j μ = 1 ∧ ∀ l, l ≠ j → w j ≤ w l → ev l μ = 0) {φ : E} (r : ∀ j, ev j φ ∈ fld K) : ∃ μ ∈ Λ, ∀ j ∈ S, B (ev j (φ - μ)) := by
  classical
  induction S using Finset.induction_on_min_value w with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert a S n l ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨μ, m, b⟩ := ih h.2
    obtain ⟨ν, k, o, z⟩ := h.1
    obtain ⟨y, i, c⟩ := near _ (sub_mem (r a) (rat μ m a))
    refine ⟨μ + y • ν, add_mem m (Λ.smul_mem ⟨y, i⟩ k), Finset.forall_mem_insert .. |>.2 ⟨by simpa [o, sub_sub] using c, fun j s => ?_⟩⟩
    simpa [z j (ne_of_mem_of_not_mem s n) (l j s)] using b j s

end SteinbergForms.Legs.Heights
