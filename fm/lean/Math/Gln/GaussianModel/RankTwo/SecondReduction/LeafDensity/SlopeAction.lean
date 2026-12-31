import Gln.GaussianModel.RankTwo.Lattices.IntegralMatrices
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Lattices.IntMat
open scoped MatrixGroups

variable (γ δ : IntMat)

open Classical in
def stretch : FldInt := (if γ ∈ even then auxMu else 1) * γ 1 1 ^ 2

theorem det_mul_stretch : γ.det * γ.stretch = auxMu * γ 1 1 ^ 2 := by unfold det stretch; split <;> ring

@[simp] theorem stretch_eq_zero : γ.stretch = 0 ↔ γ 1 1 = 0 := by unfold stretch; split <;> simp

theorem residue_ne (p : RayPrime) {a} (d : a ∣ auxMu) : p.residue a ≠ 0 := fun e =>
  p.mu_notMem (Ideal.mem_of_dvd _ d (by rwa [RayPrime.asIdeal, ← p.ideal_split, SplitPrime.mem_ideal]))

theorem carry_ne : carry γ δ ≠ 0 := ne_zero_of_dvd_ne_zero auxMu_ne_zero (carry_dvd ..)

theorem mul_entry_ne {γ δ : IntMat} {i j} (h : γ i 0 * δ 0 j + γ i 1 * δ 1 j ≠ 0) : (γ * δ) i j ≠ 0 := right_ne_zero_of_mul (mul_entry γ δ i j ▸ h)

theorem mul_entry_div (j) : ((γ * δ) 0 j / (γ * δ) 1 j : Fld) = (γ 0 0 * δ 0 j + γ 0 1 * δ 1 j : FldInt) / (γ 1 0 * δ 0 j + γ 1 1 * δ 1 j : FldInt) := by
  simp only [← mul_entry, map_mul]; exact (mul_div_mul_left _ _ (by simpa using carry_ne γ δ)).symm

theorem exists_like {a b c d} (e : a * d - b * c = γ.det) (x : γ.det ∣ a) (y : auxMu ∣ c) (z : γ.det ∣ d) : ∃ δ : IntMat, δ.mat = !![a, b; c, d] ∧ δ.leg = γ.leg := by
  by_cases h : γ ∈ even <;> simp only [det, h, ite_true, ite_false] at e x z
  · exact ⟨.of ⟨!![a, b; c, d], by simpa⟩ y, mat_of .., (ite_eq_left (of_mem_even ..)).trans (ite_eq_left h).symm⟩
  obtain ⟨⟨a, rfl⟩, c, rfl⟩ := And.intro x y
  obtain ⟨δ, k⟩ : ∃ δ : SL(2, FldInt), δ.1 = !![-b, a; -d, c] :=
    ⟨⟨_, mul_left_cancel₀ auxMu_ne_zero (by rw [Matrix.det_fin_two_of]; linear_combination e)⟩, rfl⟩
  have m : auxMu ∣ δ 1 0 := by simpa [k]
  exact ⟨.of δ m * .fricke, by simp [k, mul_comm], by simp [leg, h, mul_mem_even]⟩

theorem exists_far {p : RayPrime} [p.Principal] (h : p.residue (γ 1 0) = 0) :
    ∃ (δ : IntMat) (t : FldInt), γ 1 0 = p.gen * t ∧ δ.mat = !![γ 0 0, p.gen * γ 0 1; t, γ 1 1] ∧ ofInt γ * dil p.leg⁻¹ = dil p.leg⁻¹ * ofInt δ := by
  obtain ⟨c, e⟩ := γ.mu_dvd
  obtain ⟨t, rfl⟩ : p.gen ∣ c := by
    rw [e, map_mul, mul_eq_zero_iff_left (residue_ne p dvd_rfl)] at h
    rwa [← Ideal.mem_span_singleton, p.span_gen, ← p.ideal_split, SplitPrime.mem_ideal]
  obtain ⟨δ, m, l⟩ := γ.exists_like (b := p.gen * γ 0 1) (by linear_combination γ.det_eq + γ 0 1 * e) (γ.det_dvd_diag 0) (dvd_mul_right _ t) (γ.det_dvd_diag 1)
  refine ⟨δ, _, e.trans (mul_left_comm ..), m, ?_⟩
  have a := p.leg.root_mul_inv; have b := p.leg.root_mul_self.trans p.val_leg
  apply ext_entries <;> simp only [Lattices.mul_entry, ofInt_apply, coe_dil, m, l] <;> simp [e, ← b, -Leg.root_mul_self] <;> grind only

theorem exists_unit_mul {γ δ : IntMat} (e : γ 0 1 * δ 1 1 = δ 0 1 * γ 1 1) :
    ∃ u, IsUnit u ∧ (∀ i, δ i 1 = u * γ i 1) ∧ ∀ (B : G) i, (B * ofInt δ) i 1 = u * (B * ofInt γ) i 1 := by
  have z : (γ⁻¹ * δ) 0 1 = 0 := mul_left_cancel₀ (carry_ne γ⁻¹ δ) (by rw [mul_entry]; simp; linear_combination -e)
  obtain ⟨u, rfl⟩ := mul_left_surjective γ δ
  rw [inv_mul_cancel_left] at z
  have d := u.det_eq
  rw [z, zero_mul, sub_zero] at d
  have m : u ∈ even := by_contra fun n => by
    have := d ▸ mul_dvd_mul (u.det_dvd_diag 0) (u.det_dvd_diag 1)
    have : IsUnit u.det := isUnit_of_dvd_one ((mul_dvd_mul_iff_left u.det_ne_zero).1 (by simpa))
    rw [det, ite_eq_right n, ← Ideal.span_singleton_eq_top, auxMu, datum.span_mu, ← Ideal.isUnit_iff, IsUnit.prod_univ_iff] at this
    exact (datum.aux none).isPrime.ne_top (Ideal.isUnit_iff.1 (this _))
  refine ⟨u 1 1, .of_mul_eq_one_right _ (d.trans (ite_eq_left m)), fun i => by simp [m, Matrix.mul_apply, z, mul_comm], fun B i => ?_⟩
  rw [map_mul, ← mul_assoc, Lattices.mul_entry (B * _)]; simp only [ofInt_apply, z]; simp [leg, m, mul_comm]

end RankTwoForms.Lattices.IntMat
