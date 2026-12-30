import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace FormsAsCovers.Tests.Hecke
open Module Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {s t : Submodule K V} {v : V}

theorem finrank_sup_line (h : v ∉ s) : finrank K ↥(s ⊔ K ∙ v) = finrank K s + 1 := by
  have := finrank_sup_add_finrank_inf_eq s (K ∙ v)
  rwa [(disjoint_span_singleton_of_notMem h).eq_bot, finrank_bot, finrank_span_singleton (by rintro rfl; simp at h)] at this

theorem card_complements (h : v ∉ s) : Nat.card {t : Submodule K V // v ∉ t ∧ t ⊔ K ∙ v = s ⊔ K ∙ v} = Nat.card K ^ finrank K s := by
  have zero {t : Submodule K V} (h : v ∉ t) {a : K} (m : a • v ∈ t) : a = 0 := by_contra fun z => h ((t.smul_mem_iff z).1 m)
  let g (φ : Dual K s) := LinearMap.range (s.subtype + φ.smulRight v)
  have mem {φ y} : y ∈ g φ ↔ ∃ x : s, x + φ x • v = y := .rfl
  have line (t : Submodule K V) (a : K) : a • v ∈ t ⊔ K ∙ v := mem_sup_right (smul_mem _ _ (mem_span_singleton_self v))
  have good (φ) : v ∉ g φ ∧ g φ ⊔ K ∙ v = s ⊔ K ∙ v := by
    refine ⟨fun m => ?_, le_antisymm (sup_le (fun y m => ?_) le_sup_right) (sup_le (fun y m => ?_) le_sup_right)⟩
    · obtain ⟨x, e⟩ := mem.1 m
      have e : x = (1 - φ x) • v := by linear_combination (norm := module) e
      have z := zero h (e ▸ x.2)
      simp [show x = 0 by simpa [z] using e] at z
    · obtain ⟨x, rfl⟩ := mem.1 m
      exact add_mem (mem_sup_left x.2) (line _ _)
    · exact (Submodule.add_mem_iff_left _ (line _ _)).1 (mem_sup_left (mem.2 ⟨⟨y, m⟩, rfl⟩))
  rw [← Subspace.dual_finrank_eq, ← natCard_eq_pow_finrank]
  refine (Nat.card_eq_of_bijective (fun φ => ⟨g φ, good φ⟩) ⟨fun φ ψ e => LinearMap.ext fun x => ?_, fun ⟨t, n, e⟩ => ?_⟩).symm
  · obtain ⟨y, e⟩ := mem.1 ((Subtype.mk.inj e).le (mem.2 ⟨x, rfl⟩))
    have z := sub_eq_zero.1 (zero h (a := φ x - ψ y) (by convert sub_mem y.2 x.2 using 1; linear_combination (norm := module) -e))
    rw [z, show y = x by simpa [z] using e]
  · obtain ⟨f, z, k⟩ := t.exists_le_ker_of_notMem n
    refine ⟨-(f v)⁻¹ • f ∘ₗ s.subtype, Subtype.ext (eq_of_le_of_finrank_eq (fun _ m => ?_) (Nat.add_right_cancel (m := 1) ?_))⟩
    · obtain ⟨x, rfl⟩ := mem.1 m
      obtain ⟨y, m, _, l, e⟩ := mem_sup.1 (e.ge (mem_sup_left x.2))
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 l
      simpa [← e, show f y = 0 from k m, mul_comm a, z]
    · rw [← finrank_sup_line n, ← finrank_sup_line (good _).1, e, (good _).2]

theorem sum_eq_zero [Finite K] [Fintype (Submodule K V)] (z : v ≠ 0) {f : Submodule K V → ℝ}
    (h : ∀ s, v ∉ s → f (s ⊔ K ∙ v) = -(Nat.card K ^ finrank K s * f s)) : ∑ s, f s = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := {U | v ∈ U}) (g := (· ⊔ K ∙ v)) fun _ _ => by simpa using mem_sup_right (mem_span_singleton_self v)]
  refine Finset.sum_eq_zero fun U m => ?_
  replace m : K ∙ v ≤ U := by simpa using m
  obtain ⟨s, n, e⟩ : ∃ s, v ∉ s ∧ s ⊔ K ∙ v = U :=
    let ⟨t, c⟩ := (K ∙ v).exists_isCompl
    ⟨U ⊓ t, fun m => (disjoint_span_singleton' z).1 c.disjoint.symm (mem_inf.1 m).2, by rw [inf_sup_assoc_of_le _ m, c.symm.sup_eq_top, inf_top_eq]⟩
  have : (Nat.card K : ℝ) ^ finrank K s ≠ 0 := pow_ne_zero _ (mod_cast Nat.card_pos.ne')
  have c := card_complements n
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype] at c
  rw [show ({t | t ⊔ K ∙ v = U} : Finset _) = insert U ({t | v ∉ t ∧ t ⊔ K ∙ v = U} : Finset _) from ?_, Finset.sum_insert (by simp_all),
    Finset.sum_eq_card_nsmul (b := f s), c, ← e, h s n]
  · simp
  · simp only [Finset.mem_filter_univ]
    refine fun t ⟨a, b⟩ => mul_left_cancel₀ this (neg_injective ?_)
    rw [← h s n, e, ← b, h t a, show finrank K t = finrank K s from Nat.add_right_cancel (by rw [← finrank_sup_line a, ← finrank_sup_line n, b, e])]
  · ext t
    by_cases a : K ∙ v ≤ t
    · simp [sup_of_le_left a, a (mem_span_singleton_self v)]
    · simp [show t ≠ U from fun e => a (e ▸ m), show v ∉ t by simpa using a]

end FormsAsCovers.Tests.Hecke
