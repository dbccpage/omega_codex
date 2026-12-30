import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Main
import Gln.GaussianModel.QuaternionForms.Spectral.SpectralParts.EscapingPart

noncomputable section
namespace QuaternionForms.Parts
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory

variable {E R : Type} [VField E] [NRing R] {ρ ρ' ρ'' τ : Act R (𝒪 E)} {a b c : R} {s : ℝ} {f : E} {g : 𝔖} {n : ℕ}

theorem unit_dvd : (ρ 1 : E) ∣ f ↔ ρ 1 * f = f := by rw [← mem_img, mem_img_idem Act.coe_unit_mul]
theorem real_univ (ρ : Act R (𝒪 E)) : ρ.measure.real univ = ‖(ρ 1 : E)‖ := by simp [Measure.real, ρ.measure_univ]

theorem one_sub_rks_pad (p : 0 ≤ s) : 1 - rks s (ρ.pad a : E) = ‖(ρ 1 : E)‖ - rks s (ρ a : E) := by linarith [ρ.rks_pad (a := a) p]

theorem exists_pad_pow (p : IsPow a n b) (q : IsPow a n c) (h : b ⫫ ρ) (k : c ⫫ ρ) : ∃ g : 𝔖, ρ.pad c = g • ρ.pad b := by
  obtain ⟨g, rfl⟩ := p.exists_smul q
  obtain ⟨j, e, f⟩ := h.exists_glue (g := g) (h := 1) (by simpa)
  exact ⟨j, e ▸ Act.pad_smul (by simpa using f)⟩

theorem maps_left (m : τ.gen.Maps ρ.gen f) : ρ 1 * f = f := m.left
theorem maps_right (m : τ.gen.Maps ρ.gen f) : f * τ 1 = f := m.right

theorem maps_apply (m : τ.gen.Maps ρ.gen f) (p : a ⫫ τ) (q : a ⫫ ρ) (r : a ⫫ f) : ρ a * f = f * τ a :=
  m.apply (by unfold Act.gen; apart) (by unfold Act.gen; apart) r

section
variable (d : ρ.IsSummandQuotient ρ' ρ'')
include d

theorem quot_one : (ρ'' 1 : E) = ρ 1 - ρ' 1 := by simp [← d.add]
theorem quot_mul_eq_zero (l : ρ 1 * f = f) : ρ'' 1 * f = 0 ↔ ρ' 1 * f = f := by rw [quot_one d, sub_mul, l, sub_eq_zero, eq_comm]
theorem sub_apply (p : a ⫫ ρ) (q : a ⫫ ρ') : (ρ a : E) * ρ' 1 = ρ' a := by simpa using maps_apply d.sub.gen q p (by apart)
theorem quot_apply (p : a ⫫ ρ) (q : a ⫫ ρ'') : (ρ'' 1 : E) * ρ a = ρ'' a := by simpa using (maps_apply d.quot.gen p q (by apart)).symm

end

theorem exists_algebra (ρ : Act R (𝒪 E)) : ∃ (A : Type) (_ : NRing A) (_ : HasConst A) (χ : Act A (𝒪 E)) (φ : R →ᵣ A) (ι : 𝒪 E →ᵣ A),
    (∀ a, a ⫫ (χ, ρ) → ρ a = χ (φ a)) ∧ (∀ c, c ⫫ χ → χ (ι c) = c * χ 1) ∧ ∀ᵐ x ∂χ.measure, x ∈ Pt.above ι :=
  let H := ρ.envelope; ⟨H.A, _, inferInstance, H.χ, H.φ, H.ι, H.apply, H.base, Act.ae_mem_above H.base⟩

end QuaternionForms.Parts
