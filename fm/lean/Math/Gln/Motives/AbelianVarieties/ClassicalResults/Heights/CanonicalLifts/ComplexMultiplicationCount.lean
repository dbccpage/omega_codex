import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaSeriesConvergence

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Polynomial
open ComplexMultiplication (Mx)
open SiegelFamily (sym siegel pos)

namespace ClassCount
variable {g : ℕ}

def realCoordinatesLinearMap (τ : sym g) : (HomologyBasisIndex g → ℝ) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := pos τ
  map_add' a b := by
    ext i
    simp only [pos, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    ext i
    simp only [pos, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_linear {τ τ' : sym g} (hτ : τ ∈ siegel g) {A A' s : Mx g ℝ} (h : ∀ a, pos τ (A *ᵥ a) = Complex.I • pos τ a)
    (h' : ∀ a, pos τ' (A' *ᵥ a) = Complex.I • pos τ' a) (hs : s * A = A' * s) :
    ∃ L : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ a, L (pos τ a) = pos τ' (s *ᵥ a) := by
  have bij := SiegelFamily.ThetaSeriesConvergence.bijective_pos hτ
  let E := LinearEquiv.ofBijective (realCoordinatesLinearMap τ) bij
  let f : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) := realCoordinatesLinearMap τ' ∘ₗ s.mulVecLin ∘ₗ E.symm.toLinearMap
  have hf (a) : f (pos τ a) = pos τ' (s *ᵥ a) := congrArg (fun b => pos τ' (s *ᵥ b)) (E.symm_apply_apply a)
  have hI (z) : f (Complex.I • z) = Complex.I • f z := by
    obtain ⟨a, rfl⟩ := bij.2 z
    rw [← h, hf, hf, ← h', mulVec_mulVec, mulVec_mulVec, hs]
  have parts (c : ℂ) (z : Fin g → ℂ) : c • z = c.re • z + c.im • (Complex.I • z) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  refine ⟨⟨⟨f, f.map_add⟩, fun c z => ?_⟩, hf⟩
  change f (c • z) = c • f z
  rw [parts c z, parts c (f z), f.map_add, f.map_smul, f.map_smul, hI]

theorem mul_aeval {s F F' : Mx g ℝ} (h : s * F = F' * s) (j : ℝ[X]) : s * aeval F j = aeval F' j * s := by
  induction j using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial n a =>
    have := (SemiconjBy.pow_right (a := s) (x := F) (y := F') h n).eq
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, this]

theorem exists_symplectic {N : ℕ} {F F' U U' : Mx g ℤ} (hU : IsUnit U)
    (h₁ : Uᵀ * J (Fin g) ℤ * U = U'ᵀ * J (Fin g) ℤ * U') (h₂ : Uᵀ * J (Fin g) ℤ * F * U = U'ᵀ * J (Fin g) ℤ * F' * U')
    (h₃ : Cong N U' U) : ∃ γ : Mx g ℤ, γᵀ * J (Fin g) ℤ * γ = J (Fin g) ℤ ∧ γ * F = F' * γ ∧ Cong N γ 1 := by
  obtain ⟨V, hV⟩ := hU.exists_right_inv
  have hV' : Vᵀ * Uᵀ = 1 := by rw [← transpose_mul, hV, transpose_one]
  have key (B B' : Mx g ℤ) (h : Uᵀ * B * U = U'ᵀ * B' * U') : (U' * V)ᵀ * B' * (U' * V) = B :=
    calc (U' * V)ᵀ * B' * (U' * V) = Vᵀ * (U'ᵀ * B' * U') * V := by simp only [transpose_mul, mul_assoc]
      _ = (Vᵀ * Uᵀ) * B * (U * V) := by simp only [← h, mul_assoc]
      _ = B := by rw [hV, hV', one_mul, mul_one]
  have k₁ := key _ _ h₁
  have k₂ := key (J (Fin g) ℤ * F) (J (Fin g) ℤ * F') (by simpa only [mul_assoc] using h₂)
  refine ⟨U' * V, k₁, ?_, ?_⟩
  · generalize U' * V = γ at k₁ k₂
    have inv : (γᵀ * J (Fin g) ℤ) * (γ * -J (Fin g) ℤ) = 1 := by
      rw [← mul_assoc, k₁, mul_neg, J_squared, neg_neg]
    have unit : IsUnit (γᵀ * J (Fin g) ℤ) := (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse inv)
    refine unit.mul_left_cancel ?_
    rw [← mul_assoc, k₁, ← k₂]
    simp only [mul_assoc]
  · obtain ⟨w, hw⟩ := h₃
    exact ⟨w * V, by rw [← hV, ← sub_mul, hw, smul_mul_assoc]⟩

theorem cong_of_map {N : ℕ} {U U' : Mx g ℤ} (h : intMat (ZMod N) U = intMat (ZMod N) U') : Cong N U' U := by
  have dvd (i k) : (N : ℤ) ∣ U' i k - U i k := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun h i) k)
  choose w hw using dvd
  refine ⟨of w, ?_⟩
  ext i k
  simp [hw]

def box (g B : ℕ) : Finset (Mx g ℤ) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B

theorem mem_box {B : ℕ} {A : Mx g ℤ} (h : ∀ i k, (A i k).natAbs ≤ B) : A ∈ box g B :=
  Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (by have := h i k; omega)

theorem card_box (B : ℕ) : (box g B).card = ((2 * B + 1) ^ Fintype.card (HomologyBasisIndex g)) ^ Fintype.card (HomologyBasisIndex g) := by
  have : (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  refine (Fintype.card_piFinset _).trans ?_
  simp only [Fintype.card_piFinset, this, Finset.prod_const, Finset.card_univ]

theorem le_pow {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n := (Nat.lt_pow_self hp).le

end ClassCount
open ClassCount

theorem aCount : ASmall → ACount := by
  classical
  intro small g N hN
  obtain ⟨C, hC⟩ := small g
  have : NeZero N := ⟨hN.ne'⟩
  let d := Fintype.card (HomologyBasisIndex g)
  refine ⟨(C + 2) * d * d + ((C + 2) * d * d + Fintype.card (Mx g (ZMod N))), fun p j hp => ?_⟩
  let R (k : Mx g ℤ × Mx g ℤ × Mx g (ZMod N)) (τ : sym g) : Prop := τ ∈ siegel g ∧ ∃ F U : Mx g ℤ,
    (∀ a, pos τ (aeval (intMat ℝ F) j *ᵥ a) = Complex.I • pos τ a) ∧
      (Uᵀ * J (Fin g) ℤ * U, Uᵀ * J (Fin g) ℤ * F * U, intMat (ZMod N) U) = k
  refine ⟨(box g (p ^ C) ×ˢ box g (p ^ C) ×ˢ Finset.univ).image fun k => Classical.epsilon (R k), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    have h1 : 2 * p ^ C + 1 ≤ p ^ (C + 2) := by
      have : 0 < p ^ C := by positivity
      have h4 : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
      rw [pow_add]
      nlinarith
    have h2 : (box g (p ^ C)).card ≤ p ^ ((C + 2) * d * d) := by
      rw [card_box, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) _
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, pow_add, pow_add]
    exact Nat.mul_le_mul h2 (Nat.mul_le_mul h2 (le_pow hp _))
  · rintro τ ⟨hτ, F, hF, hj⟩
    obtain ⟨U, hU, le⟩ := hC p j τ F hp hτ hF hj
    obtain ⟨hτ', F', U', hj', e⟩ := Classical.epsilon_spec (p := R (_, _, _)) ⟨τ, hτ, F, U, hj, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨mem_box fun i k => (le i k).1,
      Finset.mem_product.2 ⟨mem_box fun i k => (le i k).2, Finset.mem_univ _⟩⟩), hτ', ?_⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨γ, h₁, h₂, h₃⟩ := exists_symplectic hU e.1.symm e.2.1.symm (cong_of_map e.2.2.symm)
    refine ⟨γ, ⟨h₁, exists_linear hτ hj hj' (mul_aeval ?_ j)⟩, h₃⟩
    have := congrArg (Int.castRingHom ℝ).mapMatrix h₂
    rwa [map_mul, map_mul] at this

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
