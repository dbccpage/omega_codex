import Gln.Results.Clauses.AutomorphicForms.MaassForms.IntermediateStatements

set_option autoImplicit false

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open Quarter (maassHecke)

namespace Expansion

def HasWeightZeroExpansion (W : ℝ → ℝ) (f : ℍ → ℂ) (c : ℤ → ℂ) : Prop := c 0 = 0 ∧ (∃ C, ∀ n, ‖c n‖ ≤ C) ∧
  ∀ z : ℍ, HasSum (fun n : ℤ => c n * W (|(n : ℝ)| * z.im) * exp (2 * π * I * n * z.re)) (f z)

theorem expands_iff (t : ℝ) (f : ℍ → ℂ) (c : ℤ → ℂ) : Expands (.maass t) f c ↔ HasWeightZeroExpansion (Kind.maass t).W f c := by
  simp only [Expands, HasWeightZeroExpansion, Kind.k, zpow_zero, one_mul]

theorem coeff_zero (a : ℤ → ℂ) (h : ∀ x : ℝ, HasSum (fun n : ℤ => a n * exp (2 * π * I * n * x)) 0) (m : ℤ) : a m = 0 := by
  have hs : Summable fun n => ‖a n‖ := by
    have h0 := (h 0).summable
    simp only [ofReal_zero, mul_zero, exp_zero, mul_one] at h0
    exact h0.norm
  have h1 : ∀ x : ℝ, HasSum (fun n : ℤ => a n * exp (2 * π * I * ((n - m : ℤ) : ℂ) * x)) 0 := fun x => by
    have h2 := (h x).mul_right (exp (-(2 * π * I * m * x)))
    rw [zero_mul] at h2
    have e : (fun n : ℤ => a n * exp (2 * π * I * ((n - m : ℤ) : ℂ) * x)) =
        fun n : ℤ => a n * exp (2 * π * I * n * x) * exp (-(2 * π * I * m * x)) := by
      funext n
      rw [mul_assoc (a n), ← exp_add]
      congr 2
      push_cast
      ring
    rw [e]
    exact h2
  have h3 := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (F := fun (n : ℤ) (x : ℝ) => a n * exp (2 * π * I * ((n - m : ℤ) : ℂ) * x)) (f := fun _ => 0) (fun n _ => ‖a n‖)
    (fun n => Continuous.aestronglyMeasurable (by fun_prop))
    (fun n => Filter.Eventually.of_forall fun x _ => by
      have e : 2 * π * I * ((n - m : ℤ) : ℂ) * x = ((2 * π * ((n - m : ℤ) : ℝ) * x : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [norm_mul, e, norm_exp_ofReal_mul_I, mul_one])
    (Filter.Eventually.of_forall fun _ _ => hs) intervalIntegrable_const (Filter.Eventually.of_forall fun x _ => h1 x)
  have h4 := hasSum_single (f := fun n : ℤ => ∫ x in (0 : ℝ)..1, a n * exp (2 * π * I * ((n - m : ℤ) : ℂ) * x)) m fun n hn => by
    have hc : 2 * π * I * ((n - m : ℤ) : ℂ) ≠ 0 := mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.2 (sub_ne_zero.2 hn))
    have e : exp (2 * π * I * ((n - m : ℤ) : ℂ)) = 1 := by rw [mul_comm, exp_int_mul_two_pi_mul_I]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, ofReal_one, ofReal_zero, mul_one, mul_zero, exp_zero, e, sub_self,
      zero_div, mul_zero]
  have h5 := h4.unique h3
  simpa using h5

theorem sum_roots (d : ℕ) (hd : 0 < d) (m : ℤ) :
    ∑ b ∈ Finset.range d, exp (2 * π * I * m * (b / d)) = if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have e : ∀ b : ℕ, exp (2 * π * I * m * (b / d)) = exp (2 * π * I * m / d) ^ b := fun b => by
    rw [← exp_nat_mul]
    congr 1
    ring
  simp only [e]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have e1 : exp (2 * π * I * ((d * j : ℤ) : ℂ) / d) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I j]
      congr 1
      push_cast
      field_simp
    rw [e1]
    simp
  · have e1 : exp (2 * π * I * m / d) ≠ 1 := fun h1 => by
      obtain ⟨j, hj⟩ := exp_eq_one_iff.1 h1
      refine h ⟨j, ?_⟩
      rw [div_eq_iff hd'] at hj
      have h2 : (m : ℂ) = d * j := mul_left_cancel₀ two_pi_I_ne_zero (by rw [hj]; ring)
      exact_mod_cast h2
    have e2 : exp (2 * π * I * m / d) ^ d = 1 := by
      rw [← exp_nat_mul, ← exp_int_mul_two_pi_mul_I m]
      congr 1
      field_simp
    rw [geom_sum_eq e1, e2, sub_self, zero_div]

variable {W : ℝ → ℝ} {f g : ℍ → ℂ} {c c' : ℤ → ℂ}

theorem HasWeightZeroExpansion.zero : HasWeightZeroExpansion W 0 0 := ⟨rfl, ⟨0, fun _ => by simp⟩, fun _ => by simp⟩

theorem HasWeightZeroExpansion.add (h : HasWeightZeroExpansion W f c) (h' : HasWeightZeroExpansion W g c') : HasWeightZeroExpansion W (f + g) (c + c') := by
  obtain ⟨h0, ⟨C, hC⟩, hs⟩ := h
  obtain ⟨h0', ⟨C', hC'⟩, hs'⟩ := h'
  refine ⟨by simp [h0, h0'], ⟨C + C', fun n => (norm_add_le _ _).trans (add_le_add (hC n) (hC' n))⟩, fun z => ?_⟩
  simpa only [Pi.add_apply, add_mul] using (hs z).add (hs' z)

theorem HasWeightZeroExpansion.smul (x : ℂ) (h : HasWeightZeroExpansion W f c) : HasWeightZeroExpansion W (x • f) (x • c) := by
  obtain ⟨h0, ⟨C, hC⟩, hs⟩ := h
  refine ⟨by simp [h0], ⟨‖x‖ * C, fun n => ?_⟩, fun z => ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hs z).mul_left x

theorem HasWeightZeroExpansion.sum {ι : Type} (s : Finset ι) (F : ι → ℍ → ℂ) (a : ι → ℤ → ℂ) (h : ∀ i ∈ s, HasWeightZeroExpansion W (F i) (a i)) :
    HasWeightZeroExpansion W (∑ i ∈ s, F i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasWeightZeroExpansion.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem HasWeightZeroExpansion.unique (h : HasWeightZeroExpansion W f c) (hf : f ≠ 0) {c₁ c₂ : ℤ → ℂ} (h₁ : HasWeightZeroExpansion W g c₁) (h₂ : HasWeightZeroExpansion W g c₂) : c₁ = c₂ := by
  have hy : ∃ y > 0, W y ≠ 0 := by
    by_contra hn
    have hW : ∀ y > 0, W y = 0 := fun y hy => by
      by_contra h'
      exact hn ⟨y, hy, h'⟩
    refine hf (funext fun z => (h.2.2 z).unique ?_)
    have e : (fun n : ℤ => c n * W (|(n : ℝ)| * z.im) * exp (2 * π * I * n * z.re)) = fun _ => 0 := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [h.1, zero_mul, zero_mul]
      · rw [hW _ (mul_pos (abs_pos.2 (Int.cast_ne_zero.2 hn0)) z.im_pos), ofReal_zero, mul_zero, zero_mul]
    rw [e]
    exact hasSum_zero
  obtain ⟨y, hy, hW⟩ := hy
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · rw [h₁.1, h₂.1]
  have hm' : 0 < |(m : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have h3 := coeff_zero (fun n => (c₁ n - c₂ n) * W (|(n : ℝ)| * (y / |(m : ℝ)|))) (fun x => by
    have h4 := (h₁.2.2 ⟨⟨x, y / |(m : ℝ)|⟩, div_pos hy hm'⟩).sub (h₂.2.2 ⟨⟨x, y / |(m : ℝ)|⟩, div_pos hy hm'⟩)
    rw [sub_self] at h4
    simp only [sub_mul]
    exact h4) m
  rw [mul_div_cancel₀ _ hm'.ne'] at h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (ofReal_ne_zero.2 hW))

theorem HasWeightZeroExpansion.refl (h : HasWeightZeroExpansion W f c) : HasWeightZeroExpansion W (fun z => f (J • z)) fun n => c (-n) := by
  obtain ⟨h0, ⟨C, hC⟩, hs⟩ := h
  refine ⟨by simpa using h0, ⟨C, fun n => hC _⟩, fun z => ?_⟩
  have hi : (J • z).im = z.im := by rw [← coe_im, coe_J_smul]; simp
  have hr : (J • z).re = -z.re := by rw [← coe_re, coe_J_smul]; simp
  have h1 := (Equiv.neg ℤ).hasSum_iff.2 (hs (J • z))
  rw [hi, hr] at h1
  refine (congrArg (fun F => HasSum F (f (J • z))) (funext fun n => ?_)).mp h1
  simp

theorem HasWeightZeroExpansion.step (h : HasWeightZeroExpansion W f c) (a d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    HasWeightZeroExpansion W (fun z => ∑ b ∈ Finset.range d, f (ofComplex ((a * z + b) / d))) fun k => if (a : ℤ) ∣ k then d * c (d * (k / a)) else 0 := by
  obtain ⟨h0, ⟨C, hC⟩, hs⟩ := h
  have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have haz : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hdz : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  refine ⟨by simp [h0], ⟨d * C, fun k => ?_⟩, fun z => ?_⟩
  · beta_reduce
    split_ifs
    · rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hC _) hd'.le
    · rw [norm_zero]
      exact mul_nonneg hd'.le ((norm_nonneg _).trans (hC 0))
  have h1 : ∀ b : ℕ, HasSum (fun m : ℤ => c m * W (|(m : ℝ)| * (a * z.im / d)) * exp (2 * π * I * m * (a * z.re / d)) * exp (2 * π * I * m * (b / d)))
      (f (ofComplex ((a * z + b) / d))) := fun b => by
    have hi : (((a : ℂ) * z + b) / d).im = a * z.im / d := by simp [div_natCast_im]
    have hr : (((a : ℂ) * z + b) / d).re = (a * z.re + b) / d := by simp [div_natCast_re]
    have hp : 0 < (((a : ℂ) * z + b) / d).im := by
      rw [hi]
      exact div_pos (mul_pos ha' z.im_pos) hd'
    have hi' : (ofComplex (((a : ℂ) * z + b) / d)).im = a * z.im / d := by rw [ofComplex_apply_of_im_pos hp]; exact hi
    have hr' : (ofComplex (((a : ℂ) * z + b) / d)).re = (a * z.re + b) / d := by rw [ofComplex_apply_of_im_pos hp]; exact hr
    have h2 := hs (ofComplex ((a * z + b) / d))
    rw [hi', hr'] at h2
    refine (congrArg (fun F => HasSum F _) (funext fun m => ?_)).mp h2
    rw [mul_assoc _ (exp _), ← exp_add]
    congr 2
    push_cast
    ring
  have h2 := hasSum_sum (s := Finset.range d) fun b _ => h1 b
  simp only [← Finset.mul_sum, sum_roots d hd] at h2
  have h3 := ((mul_right_injective₀ hdz).hasSum_iff fun m hm => by
    rw [ite_eq_right (fun ⟨j, hj⟩ => hm ⟨j, hj.symm⟩), mul_zero]).2 h2
  refine ((mul_right_injective₀ haz).hasSum_iff fun k hk => ?_).1 ?_
  · simp only [ite_eq_right (fun ⟨j, hj⟩ => hk ⟨j, hj.symm⟩ : ¬(a : ℤ) ∣ k), zero_mul]
  refine (congrArg (fun F => HasSum F _) (funext fun j => ?_)).mp h3
  have e1 : |(((d : ℤ) * j : ℤ) : ℝ)| * (a * z.im / d) = |(((a : ℤ) * j : ℤ) : ℝ)| * z.im := by
    push_cast
    rw [abs_mul, abs_mul, abs_of_pos ha', abs_of_pos hd']
    field_simp
  have e2 : 2 * π * I * (((d : ℤ) * j : ℤ) : ℂ) * (a * z.re / d) = 2 * π * I * (((a : ℤ) * j : ℤ) : ℂ) * z.re := by
    push_cast
    field_simp
  simp only [Function.comp_apply, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ haz]
  rw [e1, e2]
  ring

theorem HasWeightZeroExpansion.hecke (h : HasWeightZeroExpansion W f c) {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : HasWeightZeroExpansion W (maassHecke χ n f) (act χ n c) := by
  have h1 := (HasWeightZeroExpansion.sum n.divisorsAntidiagonal _ _ fun x hx => (h.step x.1 x.2
    (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hx).1) (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hx).2)).smul
      (χ x.1)).smul (rt n)⁻¹
  convert h1 using 1
  · funext z
    simp only [maassHecke, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  · funext k
    simp only [act, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_ite, mul_zero, mul_assoc]

theorem HasWeightZeroExpansion.dil (h : HasWeightZeroExpansion W f c) (d : ℕ) (hd : 0 < d) : ∃ c', HasWeightZeroExpansion W (dil f d) c' := by
  have h1 := h.step d 1 hd one_pos
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, Nat.cast_one, div_one] at h1
  exact ⟨_, h1⟩

end Expansion
open Expansion

theorem s_expansion : St_expansion := by
  intro t
  simp only [expands_iff]
  refine ⟨fun f c h => ⟨fun hf g c₁ c₂ h₁ h₂ => h.unique hf h₁ h₂, fun N χ n => h.hecke χ n, h.refl⟩, fun AL N hN χ f hf => ?_⟩
  refine Submodule.span_induction (p := fun f _ => ∃ c, HasWeightZeroExpansion (Kind.maass t).W f c) ?_ ⟨_, HasWeightZeroExpansion.zero⟩
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩) (fun x _ _ ⟨_, h⟩ => ⟨_, h.smul x⟩) (AL.span (κ := .maass t) (χ := χ) hN hf)
  rintro _ ⟨M, d, -, ψ, g, a, hd, -, hg, rfl⟩
  obtain ⟨x, b, e, η, hn⟩ := AL.normal hg
  obtain ⟨c, hc, -⟩ := hn.coeff.2
  have hx : x ≠ 0 := fun h => hn.ne (by rw [h, zero_smul])
  have h1 := ((expands_iff _ _ _).1 hc).smul x⁻¹
  rw [inv_smul_smul₀ hx] at h1
  exact h1.dil d (Nat.pos_of_ne_zero fun h => hN.ne' (by simpa [h] using hd))

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
