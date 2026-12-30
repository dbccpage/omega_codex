import Gln.GaussianModel.SteinbergForms.Local.Kummer.RankMeans
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.LinearAlgebra.Matrix.Polynomial

noncomputable section

namespace SteinbergForms.Local.Kummer

open SteinbergRankThree.Half Filter Topology MeasureTheory Matrix Polynomial
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots Shtuka)

variable [SteinbergRankThree.Datum] {n : ℕ} {α : Fin n → ℚ_[ℓ]}

theorem ae_det (o : Fin n) (z : α ≠ 0) : ∀ᵐ b ∂haar n, ((of fun i j => (b i j : ℚ_[ℓ])).updateCol o α).det ≠ 0 := by
  obtain ⟨c, h⟩ : ∃ c : Deck n, ((of fun i j => (c i j : ℚ_[ℓ])).updateCol o α).det ≠ 0 := by
    obtain ⟨k, z⟩ := Function.ne_iff.1 z
    refine ⟨fun i j => if Equiv.swap o k i = j then 1 else 0, ?_⟩
    convert_to ((updateCol 1 o (α ∘ Equiv.swap o k)).submatrix (Equiv.swap o k) id).det ≠ 0 using 2
    · ext; simp [updateCol_apply, Matrix.one_apply]; split_ifs <;> rfl
    · rw [det_permute, ← cramer_apply, cramer_one]; simpa using z
  have m : Continuous fun b : Deck n => ((of fun i j => (b i j : ℚ_[ℓ])).updateCol o α).det :=
    ((continuous_matrix fun i j => continuous_subtype_val.comp (continuous_apply_apply i j)).matrix_updateCol o continuous_const).matrix_det
  filter_upwards [(measurePreserving_add_left (haar n) c).conservative.ae_mem_imp_frequently_image_mem
    (isClosed_eq m (continuous_const (y := 0))).nullMeasurableSet] with b f e
  refine h ((coeff_det_X_add_C_card _ ((of fun i j => (b i j : ℚ_[ℓ])).updateCol o 0)).symm.trans ?_)
  rw [eq_zero_of_infinite_isRoot (det _) (((Nat.frequently_atTop_iff_infinite.1 (f e)).image Nat.cast_injective.injOn).mono ?_), coeff_zero]
  rintro _ ⟨t, e, rfl⟩
  refine ((evalRingHom (t : ℚ_[ℓ])).map_det _).trans (.trans ?_ ((det_updateCol_smul _ o (t : ℚ_[ℓ]) α).trans (mul_eq_zero_of_right _ e)))
  congr 1; ext i j
  by_cases h : j = o <;> simp [updateCol_apply, h] <;> ring

theorem exists_le_mean {T : Shtuka Cl n → ℝ} (h : Semi T) (a : ℕ) {o : Fin n} {s t : ℝ} (l : s < t) (z : α ≠ 0) {u : ℕ → Roots Cl}
    (c : ∀ k i, ‖u k (α i) - 1‖ < (ℓ : ℝ)⁻¹ ^ 2) (e : ∀ β : Matrix (Fin n) (Fin n) ℚ_[ℓ], (β.updateCol o α).det ≠ 0 → ∀ᶠ k in atTop, ∀ z : Shtuka Cl n,
      (∀ i j, z.entry i j = (if j = o then α i • u k else 0) + β i j • Roots.unity) → t ≤ T z) : ∃ z ∈ core n a, (∃ h, IsRational h z) ∧ s ≤ mean a T z := by
  have g (k : ℕ) (i j : Fin n) : Roots.log (if j = o then α i • u k else 0) = (α i * if j = o then 1 else 0) • Roots.log (u k) := by split_ifs <;> simp
  let y (k : ℕ) : Shtuka Cl n := ⟨fun i j => if j = o then α i • u k else 0, by intros; simp only [g, Algebra.smul_def, map_mul]; ring⟩
  have d := tendsto_integral_of_dominated_convergence (μ := haar n) (F := fun k b => min t (T (shift a (y k) b))) (f := fun _ => t) (fun _ => |t|)
    (fun k => aestronglyMeasurable_const.inf (h.integrable a _).1) (integrable_const _)
    (fun k => .of_forall fun b => by have := h.nonneg (shift a (y k) b); rw [Real.norm_eq_abs]; grind)
    ((ae_det o (smul_ne_zero (show (ℓ ^ a : ℚ_[ℓ]) ≠ 0 by simp) z)).mono fun b d => tendsto_const_nhds.congr' ((e (of fun i j => b i j / ℓ ^ a) fun e => d (by
      refine .trans ?_ ((det_smul _ (ℓ ^ a : ℚ_[ℓ])).trans (mul_eq_zero_of_right _ e))
      congr 1; ext; simp [updateCol_apply, mul_div_cancel₀])).mono fun k h => (min_eq_left (h _ fun _ _ => rfl)).symm))
  obtain ⟨k, d⟩ := (d.eventually_const_le (u := s) (by simpa)).exists
  refine ⟨y k, fun i j => lt_of_le_of_lt ?_ (c k i), ⟨_, α, _, g k⟩,
    d.trans (integral_mono ((integrable_const t).inf (h.integrable a _)) (h.integrable a _) fun _ => min_le_right ..)⟩
  dsimp only [y]; split_ifs
  · exact (u k).norm_mono ((norm_mul ..).trans_le (mul_le_of_le_one_right (norm_nonneg _) (by simpa using (ℓ ^ a : ℤ_[ℓ]).2)))
  · simp

end SteinbergForms.Local.Kummer
