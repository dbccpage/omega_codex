import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.ProjectiveIsomorphismIsometry
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FactorGrowth

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix Complex Polynomial
open ShtukaTheory.Abelian (Same HomologyBasisIndex intMat Family DeligneModule)
open AppellHumbert₂ (E Period lat fac)
open ComplexMultiplication (Mx)
open SiegelFamily (Frame Frames Pts)
open MovesAux
open scoped Real

namespace PreAux
variable {g n d : ℕ}

lemma intMat_mul (s f : Mx g ℤ) : intMat ℝ (s * f) = intMat ℝ s * intMat ℝ f :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

lemma cast_form (ψ : Mx g ℤ) (a b : HomologyBasisIndex g → ℤ) :
    ((fun i => (a i : ℝ)) ⬝ᵥ intMat ℝ ψ *ᵥ fun i => (b i : ℝ)) = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℝ) := by
  simp only [dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rfl

lemma form_ext {A B : Mx g ℤ} (h : ∀ a b : HomologyBasisIndex g → ℤ, a ⬝ᵥ A *ᵥ b = a ⬝ᵥ B *ᵥ b) : A = B := by
  ext s t
  simpa only [single_dotProduct, mulVec_single_one, one_mul, Matrix.col_apply] using h (Pi.single s 1) (Pi.single t 1)

lemma χ_add (F : Frame g n d) (a b : HomologyBasisIndex g → ℤ) :
    F.χ (a + b) = F.χ a * F.χ b * exp (d * π * I * (inner ℂ (lat F.Ω a) (lat F.Ω b)).im) := by
  have e := shift F (a + b) 0
  rw [AppellHumbert₂.Growth.lat_add, add_comm (lat F.Ω a), ← add_assoc, shift, shift, smul_smul] at e
  have e := smul_left_injective ℂ (F.ne _) e
  generalize lat F.Ω a = x at *
  generalize lat F.Ω b = y at *
  have i1 : (inner ℂ x y : ℂ) - inner ℂ y x = 2 * I * (inner ℂ x y).im := by
    rw [← inner_conj_symm y, sub_conj]
    push_cast
    ring
  have k : fac ((d : ℂ) • 1) x (0 + y) * fac ((d : ℂ) • 1) y 0 =
      exp (d * π * I * (inner ℂ x y).im) * fac ((d : ℂ) • 1) (y + x) 0 := by
    simp only [AppellHumbert₂.CountAux.fac_eq, ← exp_add, zero_add, inner_zero_right, inner_add_left, inner_add_right]
    congr 1
    linear_combination (π * d / 2 : ℂ) * i1
  have f0 : fac ((d : ℂ) • 1) (y + x) 0 ≠ 0 := exp_ne_zero _
  refine mul_right_cancel₀ f0 ?_
  linear_combination -e + F.χ a * F.χ b * k

lemma character {ρ : (HomologyBasisIndex g → ℤ) → ℂ} (h : ∀ a b, ρ (a + b) = ρ a * ρ b) (h1 : ∀ a, ‖ρ a‖ = 1) :
    ∃ t : HomologyBasisIndex g → ℝ, ∀ a, ρ a = exp (((fun i => (a i : ℝ)) ⬝ᵥ t : ℝ) * I) := by
  have h0 : ∀ a, ρ a ≠ 0 := fun a e => by simpa [e] using h1 a
  let t : HomologyBasisIndex g → ℝ := fun i => arg (ρ (Pi.single i 1))
  let A : (HomologyBasisIndex g → ℤ) →+ Additive ℂˣ := AddMonoidHom.mk' (fun a => Additive.ofMul (Units.mk0 _ (h0 a))) fun a b =>
    Units.ext (h a b)
  let B : (HomologyBasisIndex g → ℤ) →+ Additive ℂˣ := AddMonoidHom.mk'
    (fun a => Additive.ofMul (Units.mk0 _ (exp_ne_zero (((fun i => (a i : ℝ)) ⬝ᵥ t : ℝ) * I)))) fun a b => Units.ext (by
      change exp _ = exp _ * exp _
      rw [← exp_add, ← add_mul, ← ofReal_add, ← add_dotProduct]
      congr 4
      funext i
      simp)
  have : A.toIntLinearMap = B.toIntLinearMap := (Pi.basisFun ℤ (HomologyBasisIndex g)).ext fun i => Units.ext (by
    rw [Pi.basisFun_apply]
    change ρ _ = exp _
    have e : (fun k => ((Pi.single i 1 : HomologyBasisIndex g → ℤ) k : ℝ)) = Pi.single i 1 := by
      funext k
      simp [Pi.single_apply]
    have := norm_mul_exp_arg_mul_I (ρ (Pi.single i 1))
    rw [h1, ofReal_one, one_mul] at this
    rw [e, single_dotProduct, one_mul]
    exact this.symm)
  exact ⟨t, fun a => congrArg (fun u : Additive ℂˣ => ((Additive.toMul u : ℂˣ) : ℂ)) (LinearMap.congr_fun this a)⟩

def sg (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma sign_add_eq_mul : ∀ x y, sg (x + y) = sg x * sg y := by decide

lemma sign_sq_eq_one₂ : ∀ x, sg x ^ 2 = 1 := by decide

lemma sign_cast_eq_exp (m : ℤ) : (sg m : ℂ) = exp (3 * π * I * m) := by
  have two : ((2 : ℤ) : ZMod 2) = 0 := by decide
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · rw [Int.cast_mul, two, zero_mul, show (3 * π * I * (2 * k : ℤ) : ℂ) = (3 * k : ℤ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]
    simp [sg]
  · rw [Int.cast_add, Int.cast_mul, two, zero_mul, zero_add,
      show (3 * π * I * (2 * k + 1 : ℤ) : ℂ) = (3 * k + 1 : ℤ) * (2 * π * I) + π * I by push_cast; ring, exp_add,
      exp_int_mul_two_pi_mul_I, exp_pi_mul_I]
    simp [sg]

lemma im_inner (x y : E g) : (inner ℂ x y).im = (‖x - I • y‖ ^ 2 - ‖x + I • y‖ ^ 2) / 4 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), inner_smul_right]
  simp
  ring

variable {p : ℕ} {P : ℤ[X]} {j : ℝ[X]}

lemma similitude (D : DeligneModule g p P j) {Ω : Period g} (hc : ∀ a, Ω (aeval (intMat ℝ D.F) j *ᵥ a) = I • Ω a)
    (hl : ∀ a, ‖Ω a‖ ^ 2 = (aeval (intMat ℝ D.F) j *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ a) (a b : HomologyBasisIndex g → ℝ) :
    (inner ℂ (Ω (intMat ℝ D.F *ᵥ a)) (Ω (intMat ℝ D.F *ᵥ b))).im = p * (inner ℂ (Ω a) (Ω b)).im := by
  have c : aeval (intMat ℝ D.F) j * intMat ℝ D.F = intMat ℝ D.F * aeval (intMat ℝ D.F) j := by
    have := congrArg (aeval (intMat ℝ D.F)) (mul_comm j X)
    rwa [map_mul, map_mul, aeval_X] at this
  have c' : ∀ a, aeval (intMat ℝ D.F) j *ᵥ intMat ℝ D.F *ᵥ a = intMat ℝ D.F *ᵥ aeval (intMat ℝ D.F) j *ᵥ a := fun a => by
    rw [mulVec_mulVec, mulVec_mulVec, c]
  have s : (intMat ℝ D.F)ᵀ * intMat ℝ D.ψ * intMat ℝ D.F = (p : ℝ) • intMat ℝ D.ψ := by
    rw [← transpose_map, ← intMat_mul, ← intMat_mul, D.similitude]
    ext i k
    change ((p • D.ψ i k : ℤ) : ℝ) = (p : ℝ) * (D.ψ i k : ℝ)
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have nn : ∀ a, ‖Ω (intMat ℝ D.F *ᵥ a)‖ ^ 2 = p * ‖Ω a‖ ^ 2 := fun a => by
    rw [hl, hl, c', ← vecMul_transpose (intMat ℝ D.F), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, s, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [im_inner, im_inner, ← hc, ← hc, c', ← map_sub, ← map_add, ← map_sub, ← map_add, ← mulVec_sub, ← mulVec_add, nn, nn]
  ring

end PreAux
open PreAux

theorem fPre (hT : ATorus) (hD : DyeFixedQuadraticForm) : DeligneModuleMemberExistence := by
  intro ℓ _ g X Φ p P j D v e hv h3 _ ho hj
  have mv : ∀ (z z' : Pts X) γ b s (f : Mx g ℤ), Moves X z z' γ b s →
      (∀ a, X.period z (intMat ℝ f *ᵥ aeval (intMat ℝ D.F) j *ᵥ a) = I • X.period z (intMat ℝ f *ᵥ a)) →
      ∀ a, X.period z' (intMat ℝ (s * f) *ᵥ aeval (intMat ℝ D.F) j *ᵥ a) = I • X.period z' (intMat ℝ (s * f) *ᵥ a) := by
    intro z z' γ b s f m h a
    obtain ⟨L, hL⟩ := m.linear
    rw [intMat_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← hL, ← hL, h, map_smul]
  have sur : ∀ {s : Mx g ℤ}, IsUnit s → ∀ a, ∃ a', s *ᵥ a' = a := fun hs a => by
    obtain ⟨t, ht⟩ := hs.exists_right_inv
    exact ⟨t *ᵥ a, by rw [mulVec_mulVec, ht, one_mulVec]⟩
  refine ⟨fun mem sh => ?_, fun z z' γ s f m h => ?_, ?_⟩
  · obtain ⟨Ω, pr, hc, hl⟩ := hT g p P j v e D ho hv hj
    obtain ⟨z, T, L, uT, hz⟩ := mem Ω pr
    replace hz : ∀ a, X.period z (intMat ℝ T *ᵥ a) = L (Ω a) := hz
    obtain ⟨ψ, hdet, hψ⟩ := pr
    have uψ : IsUnit ψ := (isUnit_iff_isUnit_det ψ).2 (by rw [hdet]; exact isUnit_one)
    have hlat : ∀ a b : HomologyBasisIndex g → ℤ, (inner ℂ (lat Ω a) (lat Ω b)).im = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℝ) := fun a b => by
      rw [lat, lat, hψ, cast_form]
    have skew : ψᵀ = -ψ := form_ext fun a b => by
      have h2 := hlat a b
      rw [← inner_conj_symm, conj_im, hlat] at h2
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, neg_mulVec, dotProduct_neg]
      exact_mod_cast neg_eq_iff_eq_neg.1 h2
    have sim : D.Fᵀ * ψ * D.F = p • ψ := form_ext fun a b => by
      have h2 := similitude D hc hl (fun i => a i) fun i => b i
      rw [cast_mulVec, cast_mulVec, hψ, hψ, cast_form, cast_form] at h2
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, smul_mulVec, dotProduct_smul,
        nsmul_eq_mul]
      exact_mod_cast h2
    obtain ⟨q, qa, qF⟩ := hD g p D.F ψ (hv.prime.odd_of_ne_two (by omega)) skew uψ sim
    have hzl : ∀ a, lat (X.period z) (T *ᵥ a) = L (lat Ω a) := fun a => by rw [lat, ← cast_mulVec, hz, lat]
    have sq : ∀ x, (sg x : ℂ) ^ 2 = 1 := fun x => by exact_mod_cast sign_sq_eq_one₂ x
    obtain ⟨t, ht⟩ := character (ρ := fun a => sg (q a) * ((Φ.fr z).χ (T *ᵥ a))⁻¹) (fun a b => by
      rw [mulVec_add, χ_add, Φ.period, hzl, hzl, L.inner_map_map, hlat, qa, sign_add_eq_mul, sign_add_eq_mul, Int.cast_mul, Int.cast_mul,
        sign_cast_eq_exp, ofReal_intCast, Nat.cast_ofNat, mul_inv, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (exp_ne_zero _)]
      ring) fun a => by
      rw [norm_mul, norm_inv, (Φ.fr z).norm, norm_eq_one_of_pow_eq_one (sq _) two_ne_zero]
      simp
    obtain ⟨ψ', hψ'⟩ := uψ.exists_right_inv
    obtain ⟨z', s, on, m⟩ := sh z 1 (intMat ℝ T *ᵥ intMat ℝ ψ' *ᵥ ((6 * π)⁻¹ • t)) z.2 isUnit_one
    obtain ⟨h1, h2, -⟩ := fMoves ℓ g X Φ z ⟨z', on⟩ _ _ s m
    have key : ∀ a, (Φ.fr ⟨z', on⟩).χ ((s * T) *ᵥ a) = sg (q a) := fun a => by
      have pi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← mulVec_mulVec, h2, hzl, hz, L.inner_map_map, lat, hψ, mulVec_mulVec, ← intMat_mul, hψ',
        show intMat ℝ (1 : Mx g ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, dotProduct_smul,
        (mul_inv_eq_iff_eq_mul₀ (χ_ne _ _)).1 (ht a), mul_comm]
      congr 2
      rw [smul_eq_mul]
      push_cast
      field_simp
    refine ⟨⟨z', on⟩, s * T, m.unit.mul uT, mv z ⟨z', on⟩ _ _ s T m fun a => by rw [hz, hz, hc, map_smul],
      fun a => by rw [intMat_mul, ← mulVec_mulVec, h1, hz, L.norm_map, hl], fun a => ?_, fun a => by rw [key, key, qF]⟩
    obtain ⟨a, rfl⟩ := sur (m.unit.mul uT) a
    rw [key, sq]
  · obtain ⟨h1, h2, -⟩ := fMoves ℓ g X Φ z z' γ 0 s m
    have h2 : ∀ a, (Φ.fr z').χ (s *ᵥ a) = (Φ.fr z).χ a := fun a => by simp [h2]
    refine ⟨m.unit.mul h.unit, mv z z' γ 0 s f m h.complex,
      fun a => by rw [intMat_mul, ← mulVec_mulVec, h1, h.length], fun a => ?_,
      fun a => by rw [← mulVec_mulVec, ← mulVec_mulVec, h2, h2, h.fixed]⟩
    obtain ⟨a, rfl⟩ := sur m.unit a
    rw [h2, h.symm]
  · rintro x f ⟨on, z, hz, h⟩
    exact ⟨on, h.unit, fun a => hz ▸ h.complex a, fun a => by rw [one_mul, ← hz, h.length]⟩

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
