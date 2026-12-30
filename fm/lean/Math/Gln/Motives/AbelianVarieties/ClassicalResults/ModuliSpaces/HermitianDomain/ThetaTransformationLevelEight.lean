import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.ClassicalThetaSeries
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaTransformation

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex
open SiegelFamily (sym siegel classicalThetaSeries pos IsClassicalThetaFunction)
open SiegelFamily.TransportA (mat lo hi law Symp IsIntegerVector pos_eq mat_single)
open scoped Real

namespace Move
variable {g : ℕ} {τ τ' : sym g} {A B C D : Matrix (Fin g) (Fin g) ℂ}

theorem exp_even {p q : Fin g → ℂ} (hp : IsIntegerVector p) (hq : ∀ i, ∃ k : ℤ, q i = 2 * k) : exp (π * I * (p ⬝ᵥ q)) = 1 := by
  choose k hk using hp
  choose l hl using hq
  refine Complex.exp_eq_one_iff.2 ⟨∑ i, k i * l i, ?_⟩
  simp only [dotProduct, hk, hl, Finset.mul_sum, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cl (h : Symp A B C D) (hX : (mat τ' * B + D) * mat τ = mat τ' * A + C)
    (hB : ∀ j i, ∃ k : ℤ, (B *ᵥ Pi.single j 1) i = 2 * k) (hC : ∀ j i, ∃ k : ℤ, (C *ᵥ Pi.single j 1) i = 2 * k)
    {f : (Fin g → ℂ) → ℂ} (hf : IsClassicalThetaFunction 1 τ' 0 f) :
    IsClassicalThetaFunction 1 τ 0 fun z => exp (π * I * (B *ᵥ z ⬝ᵥ (mat τ' * B + D) *ᵥ z)) * f ((mat τ' * B + D) *ᵥ z) where
  diff := by
    have e : Differentiable ℂ fun z => π * I * (B *ᵥ z ⬝ᵥ (mat τ' * B + D) *ᵥ z) := by
      simp only [mulVec, dotProduct]
      fun_prop
    exact e.cexp.mul (hf.diff.comp (SiegelFamily.TransportA.differentiable_mulVec _))
  one j z := by
    have e : (mat τ' * B + D) *ᵥ Pi.single j 1 = mat τ' *ᵥ B *ᵥ Pi.single j 1 + D *ᵥ Pi.single j 1 := by
      rw [add_mulVec, ← mulVec_mulVec]
    have e1 : B *ᵥ Pi.single j 1 ⬝ᵥ (mat τ' * B + D) *ᵥ Pi.single j 1 =
        B *ᵥ Pi.single j 1 ⬝ᵥ mat τ' *ᵥ B *ᵥ Pi.single j 1 + D *ᵥ Pi.single j 1 ⬝ᵥ B *ᵥ Pi.single j 1 := by
      rw [e, dotProduct_add, dotProduct_comm (D *ᵥ _)]
    have e2 := law hf (h.iB j) (h.iD j) ((mat τ' * B + D) *ᵥ z)
    rw [← e, ← mulVec_add] at e2
    rw [e2, ← mul_assoc, ← exp_add]
    refine congrArg (· * _) (Eq.trans ?_ ((congrArg (_ * ·) (exp_even (h.iD j) (hB j))).trans (mul_one _)))
    rw [← exp_add]
    congr 1
    simp only [mulVec_add, dotProduct_add, add_dotProduct, dotProduct_zero, Nat.cast_one]
    linear_combination π * I * e1 + π * I * h.bm τ' z (Pi.single j 1)
  tau j z := by
    have e0 : (mat τ' * B + D) *ᵥ τ.1 j = (mat τ' * A + C) *ᵥ Pi.single j 1 := by
      rw [← mat_single, mulVec_mulVec, hX]
    have e : (mat τ' * B + D) *ᵥ τ.1 j = mat τ' *ᵥ A *ᵥ Pi.single j 1 + C *ᵥ Pi.single j 1 := by
      rw [e0, add_mulVec, ← mulVec_mulVec]
    have e1 := h.am τ' (Pi.single j 1) z
    rw [← e0, single_one_dotProduct] at e1
    have e3 := h.am τ' (Pi.single j 1) (τ.1 j)
    rw [← e0, single_one_dotProduct] at e3
    have e4 := congrArg (A *ᵥ Pi.single j 1 ⬝ᵥ ·) e
    have e2 := law hf (h.iA j) (h.iC j) ((mat τ' * B + D) *ᵥ z)
    rw [← e, ← mulVec_add] at e2
    rw [e2, ← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
    refine congrArg (· * _) (Eq.trans ?_ ((congrArg (_ * ·) (exp_even (h.iA j) (hC j))).trans (mul_one _)))
    rw [← exp_add]
    congr 1
    simp only [mulVec_add, dotProduct_add, add_dotProduct, dotProduct_zero, Nat.cast_one, Pi.zero_apply] at e4 ⊢
    linear_combination (-2) * π * I * e1 - π * I * h.bm τ' z (τ.1 j) - π * I * e3 + π * I * e4

theorem lo_inl (j : Fin g) : lo (Pi.single (.inl j) 1) = Pi.single j 1 := by
  ext i
  simp [lo, Pi.single_apply, apply_ite]

theorem lo_inr (j : Fin g) : lo (Pi.single (.inr j) 1) = 0 := by
  ext i
  simp [lo]

theorem hi_inl (j : Fin g) : hi (Pi.single (.inl j) 1) = 0 := by
  ext i
  simp [hi]

theorem hi_inr (j : Fin g) : hi (Pi.single (.inr j) 1) = Pi.single j 1 := by
  ext i
  simp [hi, Pi.single_apply, apply_ite]

theorem linear (hτ : Function.Injective (pos τ)) {s : Mx g ℝ} {N M : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ a, pos τ (cx τ *ᵥ a) = I • pos τ a) (h' : ∀ a, pos τ' (cx τ' *ᵥ a) = I • pos τ' a) (hs : Rel s τ τ')
    (hp : ∀ a, pos τ' (s *ᵥ a) = N *ᵥ lo a + M *ᵥ hi a) (a : HomologyBasisIndex g → ℝ) : pos τ' (s *ᵥ a) = M *ᵥ pos τ a := by
  have l (x : Fin g → ℝ) : lo (Sum.elim 0 x) = 0 := by
    ext i
    simp [lo]
  have e (x : Fin g → ℝ) : pos τ (Sum.elim 0 x) = hi (Sum.elim 0 x) := by rw [pos_eq, l, mulVec_zero, zero_add]
  have e' (x : Fin g → ℝ) : pos τ' (s *ᵥ Sum.elim 0 x) = M *ᵥ pos τ (Sum.elim 0 x) := by rw [hp, l, mulVec_zero, zero_add, e]
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin g → ℝ, a = (Sum.elim 0 x : HomologyBasisIndex g → ℝ) + cx τ *ᵥ Sum.elim 0 y := by
    refine ⟨fun i => (pos τ a i).re, fun i => (pos τ a i).im, hτ ?_⟩
    rw [SiegelFamily.TangentVectorRigidity.pos_add, h, e, e]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, hi, Sum.elim_inr, smul_eq_mul, mul_comm I, re_add_im]
  rw [mulVec_add, SiegelFamily.TangentVectorRigidity.pos_add, SiegelFamily.TangentVectorRigidity.pos_add, mulVec_mulVec, ← hs, ← mulVec_mulVec, h, h', e', e', mulVec_add,
    mulVec_smul]

end Move
open Move

theorem stMove (hCx : SiegelSpaceComplexStructures) : StMove := by
  rintro g s hs ⟨w, hw⟩ τ hτ τ' hτ' hrel
  have hJ : (intMat ℝ s)ᵀ * J (Fin g) ℝ * intMat ℝ s = J (Fin g) ℝ := by
    have e := congrArg (fun M => M.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff'.1 hs)
    simp only [Matrix.map_mul, transpose_map, map_J] at e
    exact e
  obtain ⟨A, B, C, D, hsp, hpos⟩ := SiegelFamily.Transport.blocks s fun a b => by
    conv_rhs => rw [← hJ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hhi (a) : hi (intMat ℝ s *ᵥ a) = C *ᵥ lo a + D *ᵥ hi a := by
    have e := hpos 0 a
    rwa [pos_eq, show mat (0 : sym g) = 0 from rfl, zero_mulVec, zero_mul, zero_mul, zero_add, zero_add, zero_add] at e
  have hlo (a) : lo (intMat ℝ s *ᵥ a) = A *ᵥ lo a + B *ᵥ hi a := by
    obtain ⟨σ, hσ⟩ : ∃ σ : sym g, mat σ = 1 :=
      ⟨⟨(1 : Matrix (Fin g) (Fin g) ℂ), fun i j => congrFun (congrFun transpose_one.symm i) j⟩, rfl⟩
    have e := hpos σ a
    rw [pos_eq, hσ, one_mulVec, one_mul, one_mul, hhi, add_mulVec, add_mulVec, add_add_add_comm] at e
    exact add_right_cancel e
  have hB (j i) : ∃ k : ℤ, (B *ᵥ Pi.single j 1) i = 2 * k := by
    have e := hlo (Pi.single (.inr j) 1)
    rw [lo_inr, hi_inr, mulVec_zero, zero_add] at e
    refine ⟨4 * w (.inl i) (.inr j), ?_⟩
    rw [← e, lo, mulVec_single_one, hw]
    simp [-nsmul_eq_mul]
    ring
  have hC (j i) : ∃ k : ℤ, (C *ᵥ Pi.single j 1) i = 2 * k := by
    have e := hhi (Pi.single (.inl j) 1)
    rw [lo_inl, hi_inl, mulVec_zero, add_zero] at e
    refine ⟨4 * w (.inr i) (.inl j), ?_⟩
    rw [← e, hi, mulVec_single_one, hw]
    simp [-nsmul_eq_mul]
    ring
  have hM := linear (Move1.bij hτ).1 ((hCx g).1 τ hτ).1 ((hCx g).1 τ' hτ').1 hrel (hpos τ')
  have hX : (mat τ' * B + D) * mat τ = mat τ' * A + C := by
    ext i j
    have e := hM (Pi.single (.inl j) 1)
    rw [hpos, pos_eq, lo_inl, hi_inl, mulVec_zero, add_zero, add_zero, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at e
    exact (congrFun e i).symm
  obtain ⟨k, hk⟩ := Move1.span one_pos hτ (cl hsp hX hB hC (Move1.cl one_pos hτ' fun _ => 0))
  have key (a) : th τ' (intMat ℝ s *ᵥ a) = k (fun _ => 0) * th τ a := by
    have e := hk (pos τ a)
    rw [Fintype.sum_subsingleton _ fun _ => 0] at e
    rw [th, th, mul_left_comm, ← e, ← mul_assoc, ← exp_add, show quad τ a = lo a ⬝ᵥ pos τ a from rfl,
      show quad τ' _ = lo _ ⬝ᵥ pos τ' _ from rfl, hM, hlo]
    congr 2
    have e1 := hsp.am τ' (lo a) (pos τ a)
    rw [← hX, ← mulVec_mulVec, hsp.bm] at e1
    have e2 : B *ᵥ pos τ a = B *ᵥ mat τ *ᵥ lo a + B *ᵥ hi a := by rw [pos_eq, mulVec_add]
    rw [e2, add_dotProduct, add_dotProduct]
    linear_combination π * I * e1
  refine ⟨_, fun h0 => ?_, key⟩
  refine (Move1.basis g 1 τ' 0 one_pos hτ').1.ne_zero (fun _ => 0) (funext fun z => ?_)
  obtain ⟨a, rfl⟩ := (Move1.bij hτ').2 z
  have e : intMat ℝ s * intMat ℝ ((⟨s, hs⟩ : Sp g ℤ)⁻¹).1 = 1 := by
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans ?_
    rw [show s * ((⟨s, hs⟩ : Sp g ℤ)⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel (⟨s, hs⟩ : Sp g ℤ))]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have e1 := key (intMat ℝ ((⟨s, hs⟩ : Sp g ℤ)⁻¹).1 *ᵥ a)
  rw [mulVec_mulVec, e, one_mulVec, h0, zero_mul, th] at e1
  rw [add_zero]
  exact (mul_eq_zero.1 e1).resolve_left (exp_ne_zero _)

end AbelianMotives.ClassicalResults₂.HalfTwist₂
