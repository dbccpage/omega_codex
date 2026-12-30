import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.ComplementsStatement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Spaces
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Laplacian

set_option autoImplicit false

open Complex
open UpperHalfPlane hiding I
open scoped ContDiff

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.ClassicalForms (glLaplacian CuspFn)
open Laplace

namespace Capelli

theorem two (u : ℂ) (φ : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) : RamanujanSelberg.capelli (MonoidHom.id _) u φ g =
    RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) 0 0 (fun x => RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) 1 1 φ x + (u - 1 / 2) * φ x) g + (u + 1 / 2) * (RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) 1 1 φ g + (u - 1 / 2) * φ g) -
      RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) 1 0 (RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) 0 1 φ) g := by
  have all : ∀ σ : Equiv.Perm (Fin 2), ¬(σ ≠ 1 ∧ σ ≠ Equiv.swap 0 1) := by decide
  have r : List.finRange 2 = [0, 1] := by decide
  have a : u + (((2 : ℕ) : ℂ) - 1) / 2 - ((0 : Fin 2).val : ℂ) = u + 1 / 2 := by norm_num
  have b : u + (((2 : ℕ) : ℂ) - 1) / 2 - ((1 : Fin 2).val : ℂ) = u - 1 / 2 := by norm_num; ring
  rw [RamanujanSelberg.capelli, Fintype.sum_eq_add 1 (Equiv.swap 0 1) (by decide) fun σ h => (all σ h).elim, r]
  simp only [List.foldr_cons, List.foldr_nil, a, b]
  simp [sub_eq_add_neg]

theorem left (u : ℂ) (φ : GL (Fin 2) ℝ → ℂ) (g h : GL (Fin 2) ℝ) :
    RamanujanSelberg.capelli (MonoidHom.id _) u (fun h => φ (g * h)) h = RamanujanSelberg.capelli (MonoidHom.id _) u φ (g * h) := by
  simp only [two, elementaryDerivative_eq_deriv, mul_assoc]

theorem base (f : ℍ → ℂ) (h : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}) (u : ℂ) :
    RamanujanSelberg.capelli (MonoidHom.id _) u (lift f) 1 = -Laplacian.laplacian (f ∘ ofComplex) I + (u ^ 2 - 1 / 4) * lift f 1 := by
  have q : HasDerivAt (fun s : ℂ => I / (s * I + 1)) 1 0 := by
    refine ((hasDerivAt_const (0 : ℂ) I).div (((hasDerivAt_id (0 : ℂ)).mul_const I).add_const 1) (by simp)).congr_deriv ?_
    simp
  have h10 := mixed h (fun t s => (I + s) / (t * (I + s) + 1)) (fun t => 1 / (t * I + 1) ^ 2) 1 ((-2 : ℝ) • I) 1 (by simp) (by simp)
    (fun t => by
      have := (ex 1 0 t • UpperHalfPlane.I).im_pos
      rw [← coe_im, exp_single_one_zero_smul] at this
      simpa only [add_zero, coe_I] using this)
    (fun t => by
      refine (((hasDerivAt_id (0 : ℂ)).const_add I).div ((((hasDerivAt_id (0 : ℂ)).const_add I).const_mul (t : ℂ)).add_const 1) (by simpa using den t)).congr_deriv ?_
      simp only [id, add_zero]
      congr 1
      ring)
    (by simpa only [add_zero] using q)
    (by
      refine ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).div ((((hasDerivAt_id (0 : ℂ)).mul_const I).add_const 1).pow 2) (by simp)).congr_deriv ?_
      simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [two, elementaryDerivative_eq_deriv, lift_eq, one_mul, one_smul, mul_smul, exp_single_zero_zero_smul, exp_single_zero_one_smul, exp_single_one_zero_smul, exp_single_one_one_smul, coe_I, iteratedFDeriv_two_apply]
  generalize f ∘ ofComplex = F at *
  have n : HasDerivAt (fun s : ℝ => cexp (-s) * I) (-I) 0 :=
    HasDerivAt.comp_ofReal (e := fun s => cexp (-s) * I) (z := 0) (by simpa using (hasDerivAt_neg (0 : ℂ)).cexp.mul_const I)
  have p : HasDerivAt (fun s : ℝ => cexp s) 1 0 := HasDerivAt.comp_ofReal (z := 0) (by simpa using Complex.hasDerivAt_exp 0)
  have d {z : ℂ} (m : 0 < z.im) : HasFDerivAt F (fderiv ℝ F z) z := ((h.contDiffAt (isOpen_half.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) I) I :=
    (((h.contDiffAt (isOpen_half.mem_nhds (by simp))).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e (t : ℝ) : deriv (fun s : ℝ => F (cexp t * (cexp (-s) * I))) 0 = fderiv ℝ F (cexp t * I) (cexp t * -I) :=
    ((d (z := cexp t * I) (by simpa [Complex.exp_re] using Real.exp_pos t)).comp_hasDerivAt_of_eq (0 : ℝ) (n.const_mul (cexp t)) (by simp)).deriv
  have e₁ : deriv (fun s : ℝ => F (cexp (-s) * I)) 0 = fderiv ℝ F I (-I) :=
    ((d (z := I) (by simp)).comp_hasDerivAt_of_eq (0 : ℝ) n (by simp)).deriv
  have e₂ : deriv (fun t : ℝ => fderiv ℝ F (cexp t * I) (cexp t * -I) + (u - 1 / 2) * F (cexp t * I)) 0 = _ :=
    (((d₂.comp_hasDerivAt_of_eq (0 : ℝ) (p.mul_const I) (by simp)).clm_apply (p.mul_const (-I))).add
      (((d (z := I) (by simp)).comp_hasDerivAt_of_eq (0 : ℝ) (p.mul_const I) (by simp)).const_mul (u - 1 / 2))).deriv
  simp only [e]
  rw [e₁, e₂, h10, map_smul]
  simp
  ring

theorem eq_glLaplacian {N : ℕ} {φ : GL (Fin 2) ℝ → ℂ} (c : CuspFn N φ) (s : RamanujanSelberg.SmoothAt (MonoidHom.id _) φ) (u : ℂ) (g : GL (Fin 2) ℝ) :
    RamanujanSelberg.capelli (MonoidHom.id _) u φ g = glLaplacian (MonoidHom.id _) φ g + (u ^ 2 - 1 / 4) * φ g := by
  obtain ⟨f, rfl⟩ : ∃ f, lift f = φ := ⟨fun z => φ (Spaces.aff z.im z.re z.im_pos), funext fun g => by
    obtain ⟨t, ht⟩ := (Spaces.stabiliser (g⁻¹ * Spaces.aff _ _ (g • UpperHalfPlane.I).im_pos)).mp (by rw [mul_smul, Spaces.aff_I, inv_smul_smul])
    have := c.hn g _ t ht
    rwa [mul_inv_cancel_left] at this⟩
  have := base (fun z => f (g • z)) ((smooth_iff _).1 (by rw [Spaces.lift_left]; exact Spaces.smooth_left s g)) u
  rw [Spaces.lift_left, left, ← (Spaces.at_translate s_laplacian s g).2] at this
  simpa only [mul_one] using this

end Capelli

theorem s_characters (_ : Result) (R : GeneralLinearForms.MainStatements₂.Result) (_ : GeneralLinearForms.MainStatements₂.AllFieldsComplements) : Characters := fun N χ l (φ : GL (Fin 2) ℝ → ℂ) => by
  constructor
  · rintro ⟨-, m, law⟩
    obtain ⟨-, N0, c, card, s, cap⟩ := id m
    obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 card
    have key (u g) : glLaplacian (MonoidHom.id _) φ g + (u ^ 2 - 1 / 4) * φ g = (u + x) * (u + y) * φ g := by
      rw [← Capelli.eq_glLaplacian c s, cap]
      simp
    obtain ⟨g, hg⟩ := Function.ne_iff.1 c.ne
    obtain rfl : y = -x := mul_right_cancel₀ hg (by linear_combination key 0 g - key 1 g)
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = t * I := ⟨x.im, by simp [Complex.ext_iff, (R.maass.2 2 N φ).1 _ m x (by simp)]⟩
    exact ⟨c.ne, t, rfl, .inr ⟨⟨two_pos, N0, c, s, fun g => by linear_combination key 0 g - t ^ 2 * φ g * I_sq⟩, law⟩⟩
  · rintro ⟨ne, t, rfl, h⟩
    obtain ⟨⟨-, N0, c, s, lap⟩, law⟩ := h.resolve_left ne
    refine ⟨one_pos, ⟨two_pos, N0, c, rfl, s, fun u g => ?_⟩, law⟩
    rw [Capelli.eq_glLaplacian c s, lap]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
    linear_combination t ^ 2 * φ g * I_sq

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
