import Mathlib

open Filter

namespace Weil

variable (F : Type*) [Field F] [Finite F]

instance instFactPrimeRingChar : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩

theorem exists_finrank_eq (r : ℕ) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : Fintype E),
      Module.finrank F E = r + 1 :=
  have f : FiniteField.Extension F _ (r + 1) →ₐ[F] _ := IsAlgClosed.lift
  ⟨_, (Set.finite_range f).fintype,
    f.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans (FiniteField.finrank_extension ..)⟩

variable {σ α : Type} {K : Type*} [NontriviallyNormedField K]

theorem exists_lim (l : Filter α) [l.NeBot] :
    ∃ L : Module.Dual K (α → K), ∀ φ a, Tendsto φ l (nhds a) → L φ = a := by
  obtain ⟨L, zero, one⟩ := LinearMap.exists_extend_of_notMem (p := zeroAtFilterSubmodule K l)
    0 (v := (1 : α → K)) (one_ne_zero ∘ tendsto_const_nhds_iff.1) (1 : K)
  refine ⟨L, fun φ a h ↦ ?_⟩
  have small : Tendsto (φ - a • 1) l (nhds 0) := by simpa [Pi.sub_def, tendsto_sub_nhds_zero_iff]
  simpa [one, sub_eq_zero] using congr($zero ⟨_, small⟩)

theorem exists_lsum : ∃ s : Module.Dual K (α → K), ∀ a x, HasSum a x → s a = x := by
  obtain ⟨L, hL⟩ := exists_lim (K := K) (α := Finset α) atTop
  use L ∘ₗ .pi fun t ↦ ∑ i ∈ t, .proj i
  exact fun a x h ↦ hL _ x (h.congr (by simp))

open MeasureTheory in
theorem summable_prod [Fintype σ] [Countable α] {f : σ → α → ℝ} (hf : ∀ v, Summable (f v)) :
    Summable fun a : σ → α ↦ ∏ v, f v (a v) := by
  let : MeasurableSpace α := ⊤
  refine .of_norm (integrable_count_iff.1 ?_)
  convert Integrable.fintype_prod fun v ↦ integrable_count_iff.2 (hf v).norm
  exact Measure.ext_of_singleton (by simp)

end Weil
