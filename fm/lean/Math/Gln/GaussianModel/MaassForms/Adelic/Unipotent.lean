import Gln.GaussianModel.MaassForms.Adelic.Matrix

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix Set
open scoped MatrixGroups NNReal
variable {ℓ : ℕ} {R : Type} [CommRing R]

theorem Af.isUnit {x : Af ℓ} (a : ∀ p, ev p x ≠ 0) (b : ∀ᶠ p in cofinite, 1 ≤ ‖ev p x‖) : IsUnit x :=
  .of_mul_eq_one (.mk (fun p => (ev p x)⁻¹) (b.mono fun p h => by simpa using inv_le_one_of_one_le₀ h)) (by ext p; simp [a p])

theorem det_entries (g : SL(2, R)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := (det_fin_two _).symm.trans g.2

theorem exists_unipotents (g : SL(2, R)) {x : R} (h : IsUnit (g 1 0 + x * g 0 0)) : ∃ a b c, g = lower (-x) * upper a * lower b * upper c := by
  obtain ⟨y, e⟩ := h.exists_right_inv
  have := det_entries g
  refine ⟨(g 0 0 - 1) * y, g 1 0 + x * g 0 0, (g 1 1 + x * g 0 1 - 1) * y, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind

theorem Af.exists_isUnit {a b c d : Af ℓ} (h : a * d - b * c = 1) : ∃ x, IsUnit (c + x * a) := by
  let x : Af ℓ := .mk (fun p => if ‖ev p a‖ ≤ ‖ev p c‖ then 0 else 1) (.of_forall fun p => by split <;> simp)
  have n p : ‖ev p (c + x * a)‖ = max ‖ev p c‖ ‖ev p a‖ := by
    by_cases l : ‖ev p a‖ ≤ ‖ev p c‖
    · simp [x, l]
    · simpa [x, l] using Padic.add_eq_max_of_ne (not_le.1 l).ne
  have k p : 1 ≤ ‖ev p (c + x * a)‖ * max ‖ev p b‖ ‖ev p d‖ := by
    have := Padic.nonarchimedean (ev p (a * d)) (-ev p (c * b))
    rw [← sub_eq_add_neg, ← map_sub, mul_comm c, h, map_one, norm_one, mul_comm b] at this
    refine this.trans (max_le ?_ ?_) <;> rw [n] <;> simp only [map_mul, norm_neg, norm_mul] <;> gcongr <;> simp
  refine ⟨x, Af.isUnit (fun p e => by have := k p; rw [e] at this; norm_num at this) ?_⟩
  filter_upwards [b.eventually, d.eventually] with p u v
  exact (k p).trans (mul_le_of_le_one_right (norm_nonneg _) (max_le u v))

theorem exists_isUnit_field {K : Type} [Field K] {a b c d : K} (h : a * d - b * c = 1) : ∃ x, IsUnit (c + x * a) := by
  by_cases z : c = 0
  exacts [⟨d, Ne.isUnit (by grind)⟩, ⟨0, by simpa⟩]

theorem closure_unipotent : Subgroup.closure (range upper ∪ range lower) = (⊤ : Subgroup SL(2, 𝔸 ℓ)) := top_unique fun g _ => by
  obtain ⟨x, h⟩ := exists_isUnit_field (congrArg Prod.fst (det_entries g))
  obtain ⟨y, k⟩ := Af.exists_isUnit (congrArg Prod.snd (det_entries g))
  obtain ⟨a, b, c, e⟩ := exists_unipotents g (x := (x, y)) (Prod.isUnit_iff.2 ⟨h, k⟩)
  rw [e]; refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_ <;> apply Subgroup.subset_closure <;> simp only [mem_union, mem_range_self, or_true, true_or]

theorem character_eq_one (χ : SL(2, 𝔸 ℓ) →* ℝ≥0) (g) : χ g = 1 := by
  obtain ⟨h, e⟩ : ∃ h : 𝔸 ℓ, 2 * h = 1 := ⟨algebraMap ℚ _ 2⁻¹, by rw [← map_ofNat (algebraMap ℚ _) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]⟩
  have k (d u) (e : d * u = u * u * u * u * d) : χ u = 1 := by
    have z g : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
    refine (pow_eq_one_iff_of_nonneg (n := 3) zero_le (by simp)).1 (mul_left_cancel₀ (z (d * u)) ?_)
    nth_rw 2 [e]; simp only [map_mul]; ring
  refine (Subgroup.closure_le χ.ker).2 ?_ (closure_unipotent.ge trivial)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact k ⟨!![2, 0; 0, h], by simpa⟩ _ (Subtype.ext (show !![2, 0; 0, h] * (upper x).1 = (_ : SL(2, 𝔸 ℓ)).1 * !![2, 0; 0, h] by simp; grind))
  · exact k ⟨!![h, 0; 0, 2], by simpa [mul_comm] using e⟩ _ (Subtype.ext (show !![h, 0; 0, 2] * (lower x).1 = (_ : SL(2, 𝔸 ℓ)).1 * !![h, 0; 0, 2] by simp; grind))

theorem exists_sq_eq (g : GL (Fin 2) R) : ∃ s : SL(2, R), g.1 ^ 2 = g.1.det • s.1 := by
  obtain ⟨y, e⟩ := (isUnits_det_units g).exists_right_inv
  exact ⟨⟨y • g.1 ^ 2, by simp; grind⟩, by simp [smul_smul, e]⟩

end Maass.Adelic
