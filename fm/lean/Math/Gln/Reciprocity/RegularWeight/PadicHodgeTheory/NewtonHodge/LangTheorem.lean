import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Mathlib.RingTheory.WittVector.FrobeniusFractionField
open scoped TensorProduct Classical
open Polynomial PadicHodge PadicHodge.Z PadicHodge.W
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.LangTheoremAinf
variable {p : ℕ} [Fact p.Prime]

abbrev TiltFractionField₄ (p : ℕ) [Fact p.Prime] : Type := FractionRing (Fl p)

theorem algClosed : IsAlgClosed (TiltFractionField₄ p) := by
  refine IsAlgClosed.of_exists_root _ fun P hP hirr => ?_
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Fl p))
    ((Finset.range (P.natDegree + 1)).image P.coeff)
  set s : TiltFractionField₄ p := algebraMap (Fl p) (TiltFractionField₄ p) c with hs_def
  have hs : s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.2
  have hl : scaleRoots P s ∈ lifts (algebraMap (Fl p) (TiltFractionField₄ p)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i P.natDegree with h | h | h
    · obtain ⟨a, ha⟩ := hc (P.coeff i) (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)
      have hm : P.natDegree - i = (P.natDegree - i - 1) + 1 := by omega
      refine ⟨a * (c : Fl p) ^ (P.natDegree - i - 1), ?_⟩
      rw [map_mul, map_pow, ha, Algebra.smul_def, ← hs_def]
      conv_rhs => rw [hm, pow_succ]
      ring
    · exact ⟨1, by rw [h, hP.coeff_natDegree, Nat.sub_self, pow_zero, mul_one, map_one]⟩
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt h, zero_mul, map_zero]⟩
  obtain ⟨Q, hQ, hQd, hQm⟩ := lifts_and_natDegree_eq_and_monic hl ((monic_scaleRoots_iff s).2 hP)
  have hd : 0 < Q.natDegree := by
    rw [hQd, natDegree_scaleRoots]
    exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  obtain ⟨a, ha⟩ := tilt_exists_isRoot_of_monic Q hQm hd
  refine ⟨algebraMap _ _ a / s, ?_⟩
  have e := scaleRoots_eval₂_mul (p := P) (RingHom.id (TiltFractionField₄ p)) (algebraMap _ _ a / s) s
  rw [RingHom.id_apply, mul_div_cancel₀ _ hs, eval₂_id, eval₂_id, ← hQ, eval_map, eval₂_at_apply,
    ha.eq_zero, map_zero] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ hs)

instance : IsAlgClosed (TiltFractionField₄ p) := algClosed
instance : CharP (TiltFractionField₄ p) p := charP_of_injective_algebraMap (IsFractionRing.injective (Fl p) (TiltFractionField₄ p)) p
local instance algZF : Algebra (ZMod p) (Fl p) := ZMod.algebra _ _
local instance algebraZModResidueField : Algebra (ZMod p) (TiltFractionField₄ p) := ZMod.algebra _ _

theorem roots_in (n : ℕ) : ∀ g : (Fl p)[X], g.natDegree = n → g.Monic → ∀ y : TiltFractionField₄ p,
    (g.map (algebraMap (Fl p) (TiltFractionField₄ p))).eval y = 0 → y ∈ (algebraMap (Fl p) (TiltFractionField₄ p)).range := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hg y hy
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hg (hn.trans h0)] at hy
    simp at hy
  · obtain ⟨a, ha⟩ := tilt_exists_isRoot_of_monic g hg (hn ▸ h0)
    have e := mul_divByMonic_eq_iff_isRoot.2 ha
    have hm : (g /ₘ (X - C a)).Monic := (monic_X_sub_C a).of_mul_monic_left (by rw [e]; exact hg)
    have hd : (g /ₘ (X - C a)).natDegree < n := by
      have := (monic_X_sub_C a).natDegree_mul hm
      rw [e, hn, natDegree_X_sub_C] at this
      omega
    rw [← e, Polynomial.map_mul, eval_mul] at hy
    rcases mul_eq_zero.1 hy with h | h
    · simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at h
      exact ⟨a, h.symm⟩
    · exact ih _ hd _ rfl hm y h

abbrev kk (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)
def i0 : kk p →ₐ[ZMod p] TiltFractionField₄ p := IsAlgClosed.lift

theorem i0_mem (x : kk p) : i0 x ∈ (algebraMap (Fl p) (TiltFractionField₄ p)).range := by
  have hi : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  refine roots_in _ ((minpoly (ZMod p) x).map (algebraMap (ZMod p) (Fl p))) rfl ((minpoly.monic hi).map _) _ ?_
  rw [Polynomial.map_map, RingHom.ext_zmod ((algebraMap (Fl p) (TiltFractionField₄ p)).comp (algebraMap (ZMod p) (Fl p)))
    (algebraMap (ZMod p) (TiltFractionField₄ p)), ← eval₂_eq_eval_map, ← aeval_def, Polynomial.aeval_algHom_apply, minpoly.aeval,
    map_zero]

def iK : kk p →+* Fl p :=
  (RingEquiv.ofBijective (algebraMap (Fl p) (TiltFractionField₄ p)).rangeRestrict
    ⟨fun a b h => IsFractionRing.injective (Fl p) (TiltFractionField₄ p) (congrArg Subtype.val h),
      (algebraMap (Fl p) (TiltFractionField₄ p)).rangeRestrict_surjective⟩).symm.toRingHom.comp
    (((i0 : kk p →ₐ[ZMod p] TiltFractionField₄ p) : kk p →+* TiltFractionField₄ p).codRestrict _ i0_mem)

theorem algebraMap_iK (x : kk p) : algebraMap (Fl p) (TiltFractionField₄ p) (iK x) = i0 x := by
  set e := RingEquiv.ofBijective (algebraMap (Fl p) (TiltFractionField₄ p)).rangeRestrict
    ⟨fun a b h => IsFractionRing.injective (Fl p) (TiltFractionField₄ p) (congrArg Subtype.val h),
      (algebraMap (Fl p) (TiltFractionField₄ p)).rangeRestrict_surjective⟩
  have := congrArg Subtype.val (e.apply_symm_apply (((i0 : kk p →ₐ[ZMod p] TiltFractionField₄ p) : kk p →+* TiltFractionField₄ p).codRestrict _ i0_mem x))
  exact this

theorem iK_frobenius (x : kk p) : iK (frobenius (kk p) p x) = frobenius (Fl p) p (iK x) := by
  rw [frobenius_def, frobenius_def, map_pow]

def WittToAinf : WittVector p (kk p) →+* Ainf p := WittVector.map iK
theorem phiA_WK_eq_WK_frobenius (b : WittVector p (kk p)) : φA (WittToAinf b) = WittToAinf (WittVector.frobenius b) := by
  rw [WittVector.frobenius_eq_map_frobenius]
  change WittVector.map (frobenius (Fl p) p) (WittVector.map iK b) = WittVector.map iK (WittVector.map _ b)
  ext n
  simp only [WittVector.map_coeff, iK_frobenius]
theorem WK_zpW_eq_algebraMap (z : ℤ_[p]) : WittToAinf (zpW p (kk p) z) = algebraMap ℤ_[p] (Ainf p) z := wittVector_map_padicInt iK z

def Λ : Ainf p →+* TT p := (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p)).toRingHom.comp
  ((bT p ℤ_[p]).comp ((rB p ℤ_[p]).comp (iR p ℤ_[p])))
theorem Λ_φ (a : Ainf p) : algClosureTensorMap φT (Λ a) = Λ (φA a) := by
  simp only [Λ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, algClosureTensorMap, Algebra.TensorProduct.map_tmul, map_one]
  congr 1
  rw [φT_b]
  simp only [Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
  rfl
theorem Λ_F0 (a : Ainf p) : Λ a ∈ F0 p := mem_F0.2 fun δ =>
  ⟨ιp (rB p ℤ_[p] (iR p ℤ_[p] a)), by simp [Λ, evT, coeffTensorMap, nz_tmul, κT_b]⟩
theorem Λ_alg (z : ℤ_[p]) : Λ (algebraMap ℤ_[p] (Ainf p) z) = algebraMap (Qp p) (TT p) (algebraMap ℤ_[p] (Qp p) z) := by
  change (1 : Qp p) ⊗ₜ[ℤ_[p]] algebraMap ℤ_[p] (B1 p) z = _
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one z, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
  rfl

theorem lang (u : ℤ_[p]ˣ) : ∃ w : (TT p)ˣ, w.val ∈ F0 p ∧ w⁻¹.val ∈ F0 p ∧
    algClosureTensorMap φT w.val * algebraMap (Qp p) (TT p) (algebraMap ℤ_[p] (Qp p) u) = w.val := by
  set a₁ : WittVector p (kk p) := zpW p (kk p) u with ha
  have ha₁ : a₁.coeff 0 ≠ 0 := by
    have hu : IsUnit a₁ := u.isUnit.map (zpW p (kk p))
    exact (hu.map (WittVector.constantCoeff (p := p) (R := kk p))).ne_zero
  have ha₂ : (1 : WittVector p (kk p)).coeff 0 ≠ 0 := by simp
  set b := WittVector.frobeniusRotation p ha₁ ha₂ with hbd
  have hb : WittVector.frobenius b * a₁ = b * 1 := WittVector.frobenius_frobeniusRotation p ha₁ ha₂
  have hb0 : b.coeff 0 ≠ 0 := by
    simpa [hbd, WittVector.frobeniusRotation, WittVector.frobeniusRotationCoeff] using
      WittVector.RecursionBase.solution_nonzero p ha₁ ha₂
  obtain ⟨bu, hbu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero b hb0
  refine ⟨Units.map (Λ.comp WittToAinf).toMonoidHom bu, ?_, ?_, ?_⟩
  · exact Λ_F0 _
  · rw [Units.coe_map_inv]; exact Λ_F0 _
  · rw [Units.coe_map, hbu]
    change algClosureTensorMap φT (Λ (WittToAinf b)) * _ = Λ (WittToAinf b)
    rw [Λ_φ, phiA_WK_eq_WK_frobenius, ← Λ_alg, ← WK_zpW_eq_algebraMap, ← map_mul, ← map_mul, ← ha, hb, mul_one]

end NonPolarizableAndCovers.LangTheoremAinf
