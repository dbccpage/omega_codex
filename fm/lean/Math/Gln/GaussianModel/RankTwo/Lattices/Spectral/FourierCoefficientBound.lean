import Gln.GaussianModel.RankTwo.Lattices.AngleTorus

namespace RankTwoForms.Lattices.Spectral
open MeasureTheory Angle
variable {u v : Angle → ℂ} {A B : ℝ} {a : FldInt}

structure CoeffLe (u : Angle → ℂ) (B : ℝ) : Prop where
  continuous : Continuous u
  le (m) : ‖∫ z, u z * angleCharacter m z‖ ≤ B

theorem integrable_angle (c : Continuous u) : Integrable u := c.integrable_of_hasCompactSupport (.of_compactSpace _)
theorem integral_dilate (n : a ≠ 0) (c : Continuous u) : ∫ z, u (a • z) = ∫ z, u z := by
  rw [← integral_map (preserving_smul n).aemeasurable c.aestronglyMeasurable, (preserving_smul n).map_eq]

theorem eq_of_coeff (c : Continuous u) (h : ∀ m ≠ 0, ∫ z, u z * angleCharacter m z = 0) (z) : u z = ∫ z, u z := by
  have e m : ∫ z, (u z - ∫ z, u z) * angleCharacter m z = 0 := by
    simp only [sub_mul]
    rw [integral_sub (integrable_angle (by fun_prop)) (integrable_angle (by fun_prop)), integral_const_mul]
    obtain rfl | n := eq_or_ne m 0 <;> simp [integral_torusCharacter_eq_zero, *]
  have := (hasSum_sq_angleCharacter (f := (u · - ∫ z, u z)) (Continuous.memLp_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))).tsum_eq
  by_contra n
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (f := fun z => ‖u z - ∫ z, u z‖ ^ 2) (x := z) (by fun_prop)
    (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa [sub_eq_zero])).ne (by simpa [e] using this)

namespace CoeffLe
theorem zero : CoeffLe (fun _ => 0) 0 := ⟨by fun_prop, by simp⟩
theorem mono (h : CoeffLe u A) (l : A ≤ B) : CoeffLe u B := ⟨h.1, fun m => (h.2 m).trans l⟩
theorem congr (h : CoeffLe u A) (e : ∀ z, v z = u z) (l : A ≤ B) : CoeffLe v B := funext e ▸ h.mono l
theorem add (h : CoeffLe u A) (k : CoeffLe v B) : CoeffLe (fun z => u z + v z) (A + B) := ⟨h.1.add k.1, fun m => by
  have := h.1; have := k.1
  simp only [add_mul]; rw [integral_add (integrable_angle (by fun_prop)) (integrable_angle (by fun_prop))]
  exact norm_add_le_of_le (h.2 m) (k.2 m)⟩
theorem sum {ι : Type} (s : Finset ι) {u : ι → _} {B : ι → ℝ} (h : ∀ i, CoeffLe (u i) (B i)) : CoeffLe (fun z => ∑ i ∈ s, u i z) (∑ i ∈ s, B i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k
theorem mul (h : CoeffLe u B) (c) : CoeffLe (fun z => c * u z) (‖c‖ * B) := ⟨continuous_const.mul h.1, fun m => by
  simpa only [mul_assoc, integral_const_mul] using norm_mul_le_of_le le_rfl (h.2 m)⟩
theorem re (h : CoeffLe u B) : CoeffLe (fun z => (u z).re) B := by
  have k : CoeffLe (fun z => star (u z)) B := ⟨h.1.star, fun m => by
    rw [← Complex.norm_conj, ← integral_conj]; simpa [torusCharacter_neg] using h.2 (-m)⟩
  convert (h.add k).mul 2⁻¹ using 2 <;> simp [Complex.add_conj]; ring
theorem of_smul (h : CoeffLe (fun z => u (a • z)) B) (n : a ≠ 0) (c : Continuous u) : CoeffLe u B := ⟨c, fun m => by
  rw [← integral_dilate n (by fun_prop)]; simpa only [torusCharacter_smul] using h.2 _⟩
theorem smul (h : CoeffLe u B) (n : a ≠ 0) : CoeffLe (fun z => u (a • z)) B := have := h.1; ⟨by fun_prop, fun m => by
  by_cases d : a ∣ m
  · obtain ⟨k, rfl⟩ := d
    simp only [mul_comm a, ← torusCharacter_smul]
    exact (congrArg norm (integral_dilate n (by fun_prop))).trans_le (h.2 k)
  obtain ⟨w, e, f⟩ : ∃ w : Angle, a • w = 0 ∧ char (m • w) ≠ 0 := by simpa [dvd_iff_char] using d
  have k := integral_add_right_eq_self (μ := volume) (fun z => u (a • z) * angleCharacter m z) w
  simp only [smul_add, e, add_zero, angleCharacter_apply_add, ← mul_assoc, integral_mul_const] at k
  rw [(mul_right_eq_self₀.1 k).resolve_left fun e => f (AddCircle.injective_toCircle one_ne_zero (Circle.ext (e.trans (by simp)))), norm_zero]
  exact (norm_nonneg _).trans (h.2 0)⟩
end CoeffLe

def Bohr (u : Arch → ℂ) (B : ℝ) : Prop := ∃ D : FldInt, D ≠ 0 ∧ ∃ v, CoeffLe v B ∧ ∀ x, u (toArch D * x) = v (ofArch x)

namespace Bohr
variable {u v : Arch → ℂ}
theorem zero : Bohr (fun _ => 0) 0 := ⟨1, by simp, _, .zero, by simp⟩
theorem nonneg (h : Bohr u A) : 0 ≤ A := let ⟨_, _, _, c, _⟩ := h; (norm_nonneg _).trans (c.2 0)
theorem congr (h : Bohr u A) (e : ∀ z, v z = u z) (l : A ≤ B) : Bohr v B := let ⟨D, n, w, c, k⟩ := h; ⟨D, n, w, c.mono l, fun x => (e _).trans (k x)⟩
theorem add (h : Bohr u A) (k : Bohr v B) : Bohr (fun z => u z + v z) (A + B) := by
  obtain ⟨⟨D, m, _, a, e⟩, E, n, _, b, f⟩ := And.intro h k
  refine ⟨D * E, mul_ne_zero m n, _, (a.smul n).add (b.smul m), fun x => ?_⟩
  simp only [← ofArch_mul, ← e, ← f, map_mul]; ring_nf
theorem sum {ι : Type} (s : Finset ι) {u : ι → _} {B : ι → ℝ} (h : ∀ i, Bohr (u i) (B i)) : Bohr (fun z => ∑ i ∈ s, u i z) (∑ i ∈ s, B i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k
theorem mul (h : Bohr u B) (c) : Bohr (fun z => c * u z) (‖c‖ * B) := let ⟨D, n, _, a, k⟩ := h; ⟨D, n, _, a.mul c, by simp [k]⟩
theorem re (h : Bohr u B) : Bohr (fun z => (u z).re) B := let ⟨D, n, _, a, k⟩ := h; ⟨D, n, _, a.re, by simp [k]⟩
theorem scale (h : Bohr u B) {q : Fld} (z : q ≠ 0) : Bohr (fun x => u (toArch q * x)) B := by
  obtain ⟨D, n, _, c, k⟩ := h
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := FldInt) q
  obtain ⟨x, y⟩ : a ≠ 0 ∧ b ≠ 0 := by simpa using z
  refine ⟨b * D, mul_ne_zero y n, _, c.smul x, fun w => ?_⟩
  simp only [← ofArch_mul, ← k, ← mul_assoc, ← map_mul toArch]; simp [← mul_assoc, y, mul_comm (toArch D)]
theorem coeffLe (h : Bohr u B) (z : a ≠ 0) {w : Angle → ℂ} (c : Continuous w) (e : ∀ x, u (toArch a * x) = w (ofArch x)) : CoeffLe w B :=
  let ⟨_, n, _, b, k⟩ := h
  .of_smul ((b.smul z).congr (ofArch_surjective.forall.2 fun x => by simp only [← ofArch_mul, ← e, ← k, mul_left_comm]) le_rfl) n c
end Bohr

end RankTwoForms.Lattices.Spectral
