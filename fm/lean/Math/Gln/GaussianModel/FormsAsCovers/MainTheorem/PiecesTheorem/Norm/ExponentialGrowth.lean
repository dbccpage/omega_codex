import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.GraphValue

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open FormsAsCovers.Close NumberField
open GaussianFoundations.Ideles (DegOne)

variable {Y : GaussianFoundations.Flow} {F : Type} [Field F] [NumberField F] {Fr : DegOne F → Y} {ρ : Recurrence F} (cheb : IsChebotarev Fr) (lie : Y.Lie) {r : ℝ} (pos : 0 < r)
include cheb lie pos

variable (ρ) in
theorem exists_abs_le_mul_on_slab (y : ℝ) : ∃ A ≥ (1 : ℝ), ∀ ⦃f x c⦄, ρ.Holds Fr f → (∀ z, |Y.pos z - x| ≤ r → |f z| ≤ c) → ∀ z, |Y.pos z - x| ≤ y → |f z| ≤ A * c := by
  have := ρ.finiteDimensional_solutions cheb lie
  have (r : ℝ) : CompactSpace {z | |Y.pos z - 0| ≤ r} := isCompact_iff_compactSpace.1 (Period.isCompact_abs_pos_sub_le r 0)
  let res (r : ℝ) : ρ.solutions Fr →ₗ[ℝ] C({z | |Y.pos z - 0| ≤ r}, ℝ) := ⟨⟨fun f => ⟨(f.1 ·), f.2.1.comp continuous_subtype_val⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let e := LinearEquiv.ofInjective (res r) <| (injective_iff_map_eq_zero _).2 fun f e =>
    Subtype.ext (Fibres.eq_zero_of_vanishes_on_slab cheb lie f.2 (x := 0) pos fun z l => congr($e ⟨z, l.le⟩))
  obtain ⟨A, A0, le⟩ := SemilinearMapClass.bound_of_continuous (E := (res r).range) (F := C({z | |Y.pos z - 0| ≤ y}, ℝ)) (σ₁₂ := .id ℝ) (res y ∘ₗ e.symm.toLinearMap)
    (LinearMap.continuous_of_finiteDimensional _)
  refine ⟨A + 1, by linarith, fun f x c h small z l => ?_⟩
  have c0 : 0 ≤ c := (abs_nonneg _).trans (small (Y.real x) (by simpa [Y.pos_real] using pos.le))
  have norm : ‖e ⟨_, h.left (Y.real x)⟩‖ ≤ c := (ContinuousMap.norm_le _ c0).2 fun z => small _ (by simpa [Y.pos_mul, Y.pos_real] using! z.2.out)
  have := (ContinuousMap.norm_coe_le_norm _ ⟨(Y.real x)⁻¹ * z, by simpa [Y.pos_mul, Y.pos_real, neg_add_eq_sub] using l⟩).trans ((le _).trans (mul_le_mul_of_nonneg_left norm A0.le))
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at this
  exact le_trans (b := A * c) (by simpa [res] using this) (by linarith)

variable (ρ) in
theorem exists_growth (ℓ y : ℝ) : ∃ A ≥ (1 : ℝ), ∀ ⦃f c⦄ (j : ℤ), ρ.Holds Fr f → (∀ z, |Y.pos z - j * ℓ| ≤ r → |f z| ≤ c) → ∀ z, |Y.pos z| ≤ y → |f z| ≤ A ^ j.natAbs * (A * c) := by
  obtain ⟨A, one, le⟩ := exists_abs_le_mul_on_slab ρ cheb lie pos (max y (r + |ℓ|))
  refine ⟨A, one, fun f c j h small z l => ?_⟩
  have step {i j : ℤ} {c} (e : |i - j| = 1) (small : ∀ z, |Y.pos z - j * ℓ| ≤ r → |f z| ≤ c) (z) (l : |Y.pos z - i * ℓ| ≤ r) := le h small z <| le_max_of_le_right <| by
    grw [abs_sub_le _ (i * ℓ), l, ← sub_mul, abs_mul, show |(i - j : ℝ)| = 1 from mod_cast e, one_mul]
  induction j generalizing c with
  | zero => simpa using le h small z (by simp [l])
  | succ j ih => exact (ih (c := A * c) (step (by simp) small)).trans_eq (by rw [show (j + 1 : ℤ).natAbs = (j : ℤ).natAbs + 1 by omega]; ring)
  | pred j ih => exact (ih (c := A * c) (step (by simp) small)).trans_eq (by rw [show (-j - 1 : ℤ).natAbs = (-j : ℤ).natAbs + 1 by omega]; ring)

end FormsAsCovers.Summit.Strong
