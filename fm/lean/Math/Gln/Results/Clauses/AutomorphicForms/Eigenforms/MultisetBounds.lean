import Mathlib

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Eigen

theorem norm_esymm_le {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) (i : ℕ) : ‖a.esymm i‖ ≤ a.card.choose i := by
  rw [Multiset.esymm, ← Multiset.card_powersetCard]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 fun x m => ?_).trans (by simp))
  rw [Multiset.map_map] at m
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 m
  refine (Multiset.prod_induction (fun z : ℂ => ‖z‖ = 1) s (fun a b x y => ?_) norm_one fun z y => h z (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 y)).le
  rw [norm_mul, x, y, mul_one]

theorem squares_le (n : ℕ) {l : Multiset ℂ} (h : ∀ z ∈ l, z.re = 0) : ∃ x : ℝ, ((n : ℝ) ^ 3 - n) / 12 ≤ x ∧ (l.map (· ^ 2)).sum - ((n : ℂ) ^ 3 - n) / 12 = -x := by
  have e : l.map (· ^ 2) = l.map fun z => -((z.im ^ 2 : ℝ) : ℂ) := Multiset.map_congr rfl fun z m => by
    apply Complex.ext <;> simp [pow_two, h z m]
  refine ⟨_ + (l.map fun z => z.im ^ 2).sum, le_add_of_nonneg_right (Multiset.sum_nonneg fun x m => ?_), ?_⟩
  · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
    exact sq_nonneg _
  · have s : (((l.map fun z => z.im ^ 2).sum : ℝ) : ℂ) = (l.map fun z => ((z.im ^ 2 : ℝ) : ℂ)).sum :=
      (map_multiset_sum Complex.ofRealHom _).trans (congrArg _ (Multiset.map_map ..))
    rw [e, Multiset.sum_map_neg, Complex.ofReal_add, s]
    push_cast
    ring

end MainClauses.ArithmeticGeometry.Eigen
