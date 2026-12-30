import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.BochnerSchwartz
import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.Projector
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

noncomputable section

open MeasureTheory Complex Set Filter Topology Asymptotics
open scoped ContDiff ComplexConjugate

namespace FontaineMazurTheory.Zeros.Spectrum

open Cover (IsTest Form FrobeniusLaw)

variable {D D' : ℝ → ℂ} {T T' : (ℝ → ℂ) → ℂ}

theorem IsComplexTest.re (hD : IsComplexTest D) : Weil.IsTest fun u => (D u).re :=
  ⟨reCLM.contDiff.comp hD.1, hD.2.comp_left zero_re⟩

theorem IsComplexTest.of_real {E : ℝ → ℝ} (hE : Weil.IsTest E) : IsComplexTest fun u => E u :=
  ⟨contDiff_ofReal'.comp hE.1, hE.2.comp_left ofReal_zero⟩

theorem IsComplexTest.exists_majorant (hD : IsComplexTest D) : ∃ χ, Weil.IsTest χ ∧ 0 ≤ χ ∧ ∀ u, ‖D u‖ ≤ χ u :=
  let ⟨_, hC⟩ := hD.continuous.bounded_above_of_compact_support hD.2
  Weil.exists_test_ge hD.2.norm hC

theorem eq_of_re_mul {a b : ℂ} (h : ∀ z : ℂ, (z * a).re = (z * b).re) : a = b :=
  Complex.ext (by simpa using h 1) (by simpa using h I)

theorem norm_le_of_re_mul {a : ℂ} {C : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → (z * a).re ≤ C) : ‖a‖ ≤ C := by
  obtain ⟨z, hz, eq⟩ := Complex.exists_norm_eq_mul_self a
  simpa [← eq] using h z hz

theorem HasOrderOne.plus (h : HasOrderOne T) (h' : HasOrderOne T') : HasOrderOne fun g => T g + T' g where
  add hg hk := by rw [h.add hg hk, h'.add hg hk]; ring
  smul hg c := by rw [h.smul hg, h'.smul hg]; ring
  bound hq :=
    let ⟨C, hC⟩ := h.bound hq
    let ⟨C', hC'⟩ := h'.bound hq
    ⟨C + C', fun k M hk le => (norm_add_le_of_le (hC k M hk le) (hC' k M hk le)).trans (add_mul ..).ge⟩

theorem HasOrderOne.comp_mul (h : HasOrderOne T) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) : HasOrderOne fun g => T (w * g) where
  add hg hk := by rw [mul_add, h.add (hg.mul_left hw) (hk.mul_left hw)]
  smul hg c := by rw [mul_smul_comm, h.smul (hg.mul_left hw)]
  bound hq := by simpa only [mul_left_comm w] using h.bound (hq.mul_left hw)

theorem HasOrderOne.congr (h : HasOrderOne T) (eq : ∀ {g}, IsComplexTest g → T' g = T g) : HasOrderOne T' where
  add hg hk := by rw [eq hg, eq hk, eq (hg.add hk), h.add hg hk]
  smul hg c := by rw [eq hg, eq (hg.smul c), h.smul hg]
  bound hq := (h.bound hq).imp fun _ hC k M hk le => by rw [eq (hq.mul_left hk)]; exact hC k M hk le

theorem HasOrderOne.const_mul (h : HasOrderOne T) (c : ℂ) : HasOrderOne fun g => c * T g :=
  (h.comp_mul (contDiff_const (c := c))).congr fun hg => (h.smul hg c).symm

theorem hasOrderOne_integral : HasOrderOne fun g => ∫ u, g u where
  add hg hk := integral_add hg.integrable hk.integrable
  smul _ _ := integral_const_mul ..
  bound {q} hq := ⟨∫ u : ℝ, ‖u * q u‖, fun k M _ le => by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hq.mul_left contDiff_ofReal').integrable.norm.mul_const M) (.of_forall fun u => ?_)
    grw [Pi.mul_apply, norm_mul, le, norm_mul, norm_real, Real.norm_eq_abs, mul_rotate]⟩

theorem exists_pairing_le {χ : ℝ → ℝ} (hχ : Weil.IsTest χ) :
    ∃ C, ∀ E M, Weil.IsTest E → (∀ u, |E u| ≤ M * |u * χ u|) → Weil.pairing E 0 ≤ C * M := by
  refine ⟨Weil.pairing |id * χ| 0, fun E M hE le => ?_⟩
  have test := hχ.mul_left contDiff_id
  have regular := (test.regular.abs.smul M).sub hE.regular
  have zero : E 0 = 0 := by simpa using le 0
  have rest := Weil.pairing_nonneg (D := M • |id * χ| - E) (u := 0) (fun u => by simpa using le_of_abs_le (le u))
    (by simp [zero])
  have finite := Weil.finiteTerm_add regular hE.regular 0
  have arch := Weil.archTerm_add_of_integrableOn (regular.integrableOn_archKernel (u := 0)
    ((((test.differentiable 0).isBigO_sub.abs_left.const_mul_left M).sub (hE.differentiable 0).isBigO_sub).congr_left
      (by simp [zero]))) (hE.regular.integrableOn_archKernel (hE.differentiable 0).isBigO_sub)
  simp only [sub_add_cancel, Weil.finiteTerm_smul, Weil.archTerm_smul, Weil.pairing] at finite arch rest ⊢
  linarith

variable {K : Type} {e e' : K → ℂ}

def reOuter (D : ℝ → ℂ) (e : K → ℂ) (x : Pt K) : ℝ := (D x.u * e x.sheet).re

variable [Group K] [SheetGroup K] (Q : Form K) {law : FrobeniusLaw K} {F F' : Pt K → ℝ}

theorem isTest_add_smul (hF : IsTest F) (hF' : IsTest F') (a b : ℝ) : IsTest (a • F + b • F') := by
  obtain ⟨f, hf, eq⟩ := hF.smooth
  obtain ⟨f', hf', eq'⟩ := hF'.smooth
  exact ⟨⟨fun m => a * f m + b * f' m, by fun_prop, by simp [eq, eq']⟩, (hF.2.mul_left (f := fun _ => a)).add (hF'.2.mul_left (f := fun _ => b))⟩

theorem map_add_smul (hF : IsTest F) (hF' : IsTest F') (a b : ℝ) : Q (a • F + b • F') 1 = a * Q F 1 + b * Q F' 1 := by
  rw [Q.map_add (by simpa using isTest_add_smul hF hF' a 0) (by simpa using isTest_add_smul hF hF' 0 b), Q.map_smul hF, Q.map_smul hF']

theorem isTest_reOuter (hD : IsComplexTest D) (he : IsSmoothInEntries e) : IsTest (reOuter D e) := by
  convert isTest_add_smul (isTest_outer hD.re (he.comp reCLM.contDiff)) (isTest_outer (hD.smul I).re (he.comp imCLM.contDiff)) 1 1
  ext x
  simp [reOuter, outer, sub_eq_add_neg]

def complexPairing (e : K → ℂ) (D : ℝ → ℂ) : ℂ := ⟨Q (reOuter D e) 1, Q (reOuter (-I • D) e) 1⟩

theorem re_mul_complexPairing (hD : IsComplexTest D) (he : IsSmoothInEntries e) (z : ℂ) :
    (z * complexPairing Q e D).re = Q (reOuter (z • D) e) 1 := by
  rw [mul_re, complexPairing, sub_eq_add_neg, ← neg_mul, ← map_add_smul Q (isTest_reOuter hD he) (isTest_reOuter (hD.smul _) he)]
  congr 1 with x
  simp [reOuter]
  ring

theorem complexPairing_smul (hD : IsComplexTest D) (he : IsSmoothInEntries e) (c : ℂ) :
    complexPairing Q e (c • D) = c * complexPairing Q e D :=
  eq_of_re_mul fun z => by rw [← mul_assoc, re_mul_complexPairing Q hD he, re_mul_complexPairing Q (hD.smul c) he, mul_smul]

theorem complexPairing_add (hD : IsComplexTest D) (hD' : IsComplexTest D') (he : IsSmoothInEntries e) :
    complexPairing Q e (D + D') = complexPairing Q e D + complexPairing Q e D' := eq_of_re_mul fun z => by
  simp only [mul_add, add_re, re_mul_complexPairing, hD, hD', hD.add hD', he,
    ← Q.map_add (isTest_reOuter (hD.smul z) he) (isTest_reOuter (hD'.smul z) he)]
  congr with x
  simp only [reOuter, smul_add, Pi.add_apply, add_mul, add_re]

theorem isCentral_complexPairing (hD : IsComplexTest D) : IsCentral fun e => complexPairing Q e D where
  add he he' := eq_of_re_mul fun z => by
    simp only [mul_add, add_re, re_mul_complexPairing, hD, he, he', he.add he',
      ← Q.map_add (isTest_reOuter (hD.smul z) he) (isTest_reOuter (hD.smul z) he')]
    congr with x
    simp only [reOuter, Pi.add_apply, mul_add, add_re]
  smul {e} he c := by
    have move (D : ℝ → ℂ) : reOuter D (c • e) = reOuter (c • D) e := funext fun x => congrArg re (by simp; ring)
    rw [← complexPairing_smul Q hD he, complexPairing, move, move, smul_comm, complexPairing]
  conjugate {e} he a := by
    suffices ∀ {D}, IsComplexTest D → Q (reOuter D fun k => e (a⁻¹ * k * a)) 1 = Q (reOuter D e) 1 by
      simp only [complexPairing, this hD, this (hD.smul _)]
    intro D hD
    have smooth : IsSmoothInEntries fun k => e (k * a) := by
      obtain ⟨f, hf, eq⟩ := he
      refine ⟨fun m => f fun i j => ∑ l, m i l * entries a l j, by fun_prop, fun k => (eq _).trans (congrArg f ?_)⟩
      exact map_mul SheetGroup.rep k a
    have left := Q.map_left (isTest_reOuter hD smooth) ⟨0, a⟩ (⟨0, a⟩ : Pt K)⁻¹
    have right := Q.map_right (isTest_reOuter hD he) ⟨0, a⟩ (⟨0, a⟩ : Pt K)⁻¹
    rw [mul_inv_cancel, Pt.frequency_mk, Real.exp_zero, one_mul] at left
    rw [inv_mul_cancel] at right
    refine Eq.trans ?_ (left.trans (Eq.trans ?_ right)) <;> congr with x <;> simp [reOuter, Cover.left, Cover.right]

variable {Q}

theorem norm_complexPairing_le (h : SeesPrimes Q law) (hD : IsComplexTest D) (he : IsSmoothInEntries e) (hF : IsTest F) (zero : F 1 = 0)
    (le : ∀ x, ‖D x.u‖ * ‖e x.sheet‖ ≤ F x) : ‖complexPairing Q e D‖ ≤ Q F 1 := norm_le_of_re_mul fun z hz => by
  have test := isTest_reOuter (hD.smul z) he
  have small (x) : |reOuter (z • D) e x| ≤ F x := (abs_re_le_norm _).trans (by simpa [hz] using le x)
  have := h.nonneg (isTest_add_smul hF test 1 (-1)) (fun x => by simpa using le_of_abs_le (small x)) (by simpa [zero] using small 1)
  rw [map_add_smul Q hF test, ← re_mul_complexPairing Q hD he] at this
  linarith

theorem hasOrderOne_complexPairing (h : SeesPrimes Q law) (he : IsSmoothInEntries e) : HasOrderOne (complexPairing Q e) := by
  have constant : HasOrderOne (complexPairing Q 1) := by
    have one : IsSmoothInEntries (1 : K → ℂ) := .const 1
    refine ⟨fun a b => complexPairing_add Q a b one, fun a => complexPairing_smul Q a one, fun {q} hq => ?_⟩
    obtain ⟨χ, hχ, χ0, above⟩ := hq.exists_majorant
    obtain ⟨C, hC⟩ := exists_pairing_le hχ
    refine ⟨C, fun k M hk le => norm_le_of_re_mul fun z hz => ?_⟩
    have test := ((hq.mul_left hk).smul z).re
    rw [re_mul_complexPairing Q (hq.mul_left hk) one]
    refine le_of_eq_of_le (Eq.trans ?_ (Q.map_base test 1)) (hC _ M test fun u => (abs_re_le_norm _).trans ?_)
    · exact congrArg (Q · 1) (funext fun x => congrArg re (mul_one _))
    · simpa [hz, abs_of_nonneg (χ0 u), mul_assoc] using norm_mul_le_of_le (le u) (above u)
  have vanishing {e : K → ℂ} (he : IsSmoothInEntries e) (zero : e 1 = 0) : HasOrderOne (complexPairing Q e) := by
    refine ⟨fun a b => complexPairing_add Q a b he, fun a => complexPairing_smul Q a he, fun {q} hq => ?_⟩
    obtain ⟨χ, hχ, χ0, above⟩ := hq.exists_majorant
    have t₁ := isTest_outer (K := K) (hχ.mul_left (contDiff_id.pow 2)) .one
    have t₂ := isTest_outer hχ (he.comp (contDiff_norm_sq ℝ))
    refine ⟨_, fun k M hk le => (norm_complexPairing_le h (hq.mul_left hk) he (isTest_add_smul t₁ t₂ M M)
      (by simp [outer, zero, Cover.base]) fun x => ?_).trans ((map_add_smul Q t₁ t₂ M M).trans ((mul_add ..).symm.trans (mul_comm ..))).le⟩
    have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (le 1)
    have mean : |x.u| * ‖e x.sheet‖ ≤ x.u ^ 2 + ‖e x.sheet‖ ^ 2 := by
      nlinarith [sq_abs x.u, sq_nonneg (|x.u| - ‖e x.sheet‖)]
    simp only [outer, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul, id]
    grw [norm_mul_le_of_le (le _) (above _)]
    linarith [mul_le_mul_of_nonneg_left mean (mul_nonneg M0 (χ0 x.u))]
  have smooth := he.sub (.const (e 1))
  refine ((vanishing smooth (sub_self _)).plus (constant.const_mul (e 1))).congr fun hg => ?_
  have central := isCentral_complexPairing Q hg
  rw [← central.smul (e := 1) (.const 1), ← central.add (e' := e 1 • 1) smooth (.const (e 1 * 1))]
  congr with k
  simp

end FontaineMazurTheory.Zeros.Spectrum
