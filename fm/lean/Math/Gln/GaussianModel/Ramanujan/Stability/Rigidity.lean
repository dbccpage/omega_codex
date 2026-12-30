import Gln.GaussianModel.Ramanujan.Stability.Mass

noncomputable section
namespace RamanujanBound.Stability
open CategoryTheory Limits Real Set Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ τ : Stability D} {β δ η : ℝ}

theorem eq_of_eq (h : σ.toSlicing = τ.toSlicing) (z : σ.Z = τ.Z) : σ = τ := by cases σ; cases τ; congr

theorem eq_of_turns (h : σ.Turns τ.toSlicing id π) (z : σ.Z = τ.Z) : σ = τ := by
  have k {σ τ : Stability D} (h : σ.Turns τ.toSlicing id π) (z : σ.Z = τ.Z) (θ E) (p : σ.above θ E) : τ.above θ E := by
    rw [← isZero_lo]; by_contra n
    obtain ⟨m, s, ⟨_, _⟩, e⟩ := σ.proj_sector ⟨(τ.isExt θ E).above₁ p (h.symm.2 (τ.above_hi θ E)), h.symm.1 (τ.below_lo θ E)⟩ n
    obtain ⟨-, t, ⟨_, _⟩, e'⟩ := τ.proj_sector (above.between_lo (E := E) (h.2 p) θ) n
    simp only [proj, ← z] at e e'
    have := mul_left_cancel₀ m.ne' ((e t).symm.trans (e' t))
    rw [sub_self, cos_zero, cos_eq_one_iff_of_lt_of_lt (by angles) (by angles)] at this
    linarith
  exact eq_of_eq (ext_below fun θ E => ⟨below_imp_iff.2 (k h.symm z.symm θ) E, below_imp_iff.2 (k h z θ) E⟩) z

variable [IsTriangulated D]

private theorem isZero_of_apart {a b a' b' : ℝ} {A : D} (z : ∀ E, ‖σ.Z E - τ.Z E‖ ≤ δ * σ.mass E) (p : 0 < η) (p' : η ≤ β) (l : η + β ≤ π)
    (k : δ < sin η * cos (β / 2)) (u : σ.Between a b A) (v : τ.Between a' b' A) (w : b ≤ a + (β - η)) (w' : b' ≤ a' + (β - η))
    (d : a = b' + η ∨ a' = b + η) : IsZero A := by
  by_contra n
  obtain ⟨x, hx, s, ⟨_, _⟩, e⟩ := σ.sector u.1 u.2 (by angles) n
  obtain ⟨y, hy, t, ⟨_, _⟩, e'⟩ := τ.sector v.1 v.2 (by angles) n
  have c {r : ℝ} (_ : η ≤ r) (_ : r ≤ 2 * π - η) : cos r ≤ cos η := (le_total r π).elim (cos_le_cos_of_nonneg_of_le_pi p.le · ‹_›)
    fun _ => cos_two_pi_sub r ▸ cos_le_cos_of_nonneg_of_le_pi p.le (by angles) (by angles)
  have c : cos (s - t) ≤ cos η := d.elim (fun _ => c (by angles) (by angles)) fun _ => cos_neg (s - t) ▸ c (by angles) (by angles)
  have q : sin η * x ≤ ‖σ.Z A - τ.Z A‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [show ‖σ.Z A - τ.Z A‖ ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * cos (s - t) by
      simp [e, e', Complex.sq_norm, Complex.normSq_apply, cos_sub]
      linear_combination x ^ 2 * cos_sq_add_sin_sq s + y ^ 2 * cos_sq_add_sin_sq t, mul_pow, sin_sq]
    linarith [mul_le_mul_of_nonneg_left c (mul_pos hx hy).le, sq_nonneg (y - x * cos η)]
  have m : σ.mass A * cos (β / 2) ≤ x :=
    (σ.mass_mul_cos_le (θ := a + β / 2) u.mono (by angles)).trans ((σ.proj_le ..).trans (by simp [e, abs_of_pos hx]))
  linarith [z A, mul_le_mul_of_nonneg_left m (sin_nonneg_of_nonneg_of_le_pi p.le (by angles)), mul_lt_mul_of_pos_right k (σ.mass_pos n)]

theorem turns_of_close (h : σ.Turns τ.toSlicing id β) (z : ∀ E, ‖σ.Z E - τ.Z E‖ ≤ δ * σ.mass E) (p : 0 < η) (l : η + β ≤ π)
    (k : δ < sin η * cos (β / 2)) : σ.Turns τ.toSlicing id η := by
  rcases le_total β η with q | q
  · exact h.mono
  refine ⟨fun θ E b => isZero_hi.1 ?_, fun θ E a => isZero_lo.1 ?_⟩
  · exact isZero_of_apart z p q l k ⟨h.symm.2 (τ.above_hi (θ + η) E), (τ.isExt (θ + η) E).below₃ (h.symm.1 (τ.below_lo (θ + η) E)) b⟩
      ((h.1 b).between_hi _) (by angles) (by angles) (.inr rfl)
  · exact isZero_of_apart z p q l k ⟨(τ.isExt (θ - η) E).above₁ a (h.symm.2 (τ.above_hi (θ - η) E)), h.symm.1 (τ.below_lo (θ - η) E)⟩
      ((h.2 a).between_lo _) (by angles) (by angles) (.inl (by ring))

def rigidBound (β : ℝ) : ℝ := sin (min 1 (π - β)) * cos (β / 2)

theorem rigidBound_pos (p : 0 ≤ β) (l : β < π) : 0 < rigidBound β :=
  mul_pos (sin_pos_of_pos_of_le_one (by simpa) (min_le_left ..)) (cos_pos_of_mem_Ioo ⟨by angles, by angles⟩)

theorem rigid (h : σ.Turns τ.toSlicing id β) (z : ∀ E, ‖σ.Z E - τ.Z E‖ ≤ δ * σ.mass E) (l : β < π) (p : 0 ≤ δ) (k : δ < rigidBound β) :
    σ.Turns τ.toSlicing id (2 * δ) := by
  obtain rfl | p := p.eq_or_lt
  · rw [eq_of_turns h.mono (funext fun E => by simpa [sub_eq_zero] using z E)]; exact (Turns.refl _).mono
  have h := (turns_of_close h z (by simpa) (by linarith [min_le_right 1 (π - β)]) k).mono (min_le_left ..)
  rcases le_total 1 (2 * δ) with q | q
  · exact h.mono
  refine turns_of_close h z (by linarith) (by linarith [two_le_pi]) ?_
  have s : 3 / 2 * δ ≤ sin (2 * δ) := by nlinarith [sin_gt_sub_cube (x := 2 * δ) (by linarith), mul_pos p p]
  nlinarith [one_sub_sq_div_two_le_cos (x := 1 / 2)]

end RamanujanBound.Stability
