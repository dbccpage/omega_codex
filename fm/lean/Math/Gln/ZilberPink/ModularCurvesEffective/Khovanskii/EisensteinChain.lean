import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J2

section basic
variable {X : Type} {C : KhovanskiiChain X}

theorem cst (d : ℕ) (c : ℝ) : Pol C d (fun _ => c) := (Pol.const c).mono (Nat.zero_le d)

theorem eqv {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : Pol C d f) : Pol C d g :=
  hf.congr (fun x _ => h x)

theorem chainPolynomial_const_mul₂ {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : Pol C d f) : Pol C d (fun x => c * f x) :=
  ((Pol.const c).mul hf).mono (by omega)

theorem sub {d : ℕ} {f g : X → ℝ} (hf : Pol C d f) (hg : Pol C d g) : Pol C d (fun x => f x - g x) :=
  eqv (fun x => by ring) (hf.add (chainPolynomial_const_mul₂ (-1) hg))

theorem isChainPolynomialMap_complex_iff_re_im {d : ℕ} {f : X → ℂ} :
    IsChainPolynomialMap C d f ↔ Pol C d (fun x => (f x).re) ∧ Pol C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine eqv (fun x => ?_) ((chainPolynomial_const_mul₂ (l 1) h.1).add (chainPolynomial_const_mul₂ (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem mulC {d e : ℕ} {f g : X → ℂ} (hf : IsChainPolynomialMap C d f) (hg : IsChainPolynomialMap C e g) :
    IsChainPolynomialMap C (d + e) (fun x => f x * g x) := by
  rw [isChainPolynomialMap_complex_iff_re_im] at *
  exact ⟨eqv (fun x => Complex.mul_re _ _) (sub (hf.1.mul hg.1) (hf.2.mul hg.2)),
    eqv (fun x => Complex.mul_im _ _) ((hf.1.mul hg.2).add (hf.2.mul hg.1))⟩

theorem isChainPolynomialMap_complex_const (d : ℕ) (c : ℂ) : IsChainPolynomialMap C d (fun _ => c) := fun l => cst d (l c)

theorem isChainPolynomialMap_complex_sub {d : ℕ} {f g : X → ℂ} (hf : IsChainPolynomialMap C d f) (hg : IsChainPolynomialMap C d g) :
    IsChainPolynomialMap C d (fun x => f x - g x) := fun l => eqv (fun x => by simp) (sub (hf l) (hg l))

theorem isChainPolynomialMap_complex_mono {d e : ℕ} {f : X → ℂ} (h : d ≤ e) (hf : IsChainPolynomialMap C d f) : IsChainPolynomialMap C e f :=
  fun l => (hf l).mono h

theorem isChainPolynomialMap_complex_congr {d : ℕ} {f g : X → ℂ} (h : ∀ x, g x = f x) (hf : IsChainPolynomialMap C d f) : IsChainPolynomialMap C d g :=
  fun l => eqv (fun x => by rw [h x]) (hf l)

theorem up {D : KhovanskiiChain X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : Pol C d f) :
    Pol D d f := by
  induction hf with
  | const c => exact Pol.const c
  | gen hg => exact Pol.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

theorem ext_fst {f : X → ℂ} (h1 : (fun x => (f x).re) ∈ C.G) (h2 : (fun x => (f x).im) ∈ C.G) :
    IsChainPolynomialMap (C.ext ℂ) 1 (fun p => f p.1) :=
  isChainPolynomialMap_complex_iff_re_im.2 ⟨Pol.gen (Or.inl ⟨_, h1, rfl⟩), Pol.gen (Or.inl ⟨_, h2, rfl⟩)⟩

theorem ext_snd : IsChainPolynomialMap (C.ext ℂ) 1 (fun p => p.2) := fun l => Pol.gen (Or.inr ⟨l, rfl⟩)

end basic

theorem hre {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem him {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem fre {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).re) z e = (f' * e).re := by
  rw [(hre h).fderiv]; rfl

theorem fderiv_im_apply {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).im) z e = (f' * e).im := by
  rw [(him h).fderiv]; rfl

theorem norm_twoPiI₂ : ‖twoPiI₂‖ = 2 * Real.pi := by
  simp [twoPiI₂, abs_of_pos Real.pi_pos]

theorem six_le_norm_tpi : 6 ≤ ‖twoPiI₂‖ := by rw [norm_twoPiI₂]; linarith [Real.pi_gt_three]

theorem norm_tpi_le_seven : ‖twoPiI₂‖ ≤ 7 := by rw [norm_twoPiI₂]; linarith [Real.pi_lt_d2]

theorem tpi_ne_zero : twoPiI₂ ≠ 0 := norm_pos_iff.1 (by linarith [six_le_norm_tpi])

theorem cdC {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ

theorem contDiffOn_re_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn (cdC hU hf)

theorem contDiffOn_im_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn (cdC hU hf)

theorem fr_hol {D : KhovanskiiChain ℂ} {α : ℕ} {f F : ℂ → ℂ}
    (hs : ∀ z ∈ D.U, sS z ≠ 0 ∧ HasDerivAt f (twoPiI₂ * sS z * F z) z) (hF : IsChainPolynomialMap D α F) (e : ℂ) :
    Pol D α (fun z => fderiv ℝ (fun w => (f w).re) z (xi0 z e)) ∧
      Pol D α (fun z => fderiv ℝ (fun w => (f w).im) z (xi0 z e)) := by
  have h := isChainPolynomialMap_complex_iff_re_im.1 (mulC hF (isChainPolynomialMap_complex_const 0 e))
  have k : ∀ z ∈ D.U, twoPiI₂ * sS z * F z * xi0 z e = F z * e := by
    intro z hz
    have := (hs z hz).1
    have := tpi_ne_zero
    simp only [xi0, ContinuousLinearMap.mul_apply']
    field_simp
  exact ⟨h.1.congr fun z hz => by rw [fre (hs z hz).2, k z hz],
    h.2.congr fun z hz => by rw [fderiv_im_apply (hs z hz).2, k z hz]⟩

def EisensteinInvariantsChain (U : Set ℂ) : KhovanskiiChain ℂ :=
  ⟨U, {fun z => (g3 z).re, fun z => (g3 z).im, fun z => (g2 z).re, fun z => (g2 z).im}⟩

structure Pre (D : KhovanskiiChain ℂ) (n : ℕ) : Prop where
  sub : D.U ⊆ ZilberPinkModularCurves.UpperHalfPlaneSet₅
  smooth : Smooth D
  base : Base D n
  fr : ∀ g ∈ D.G, ∀ e, Pol D 3 (fun z => fderiv ℝ g z (xi0 z e))
  gen : (EisensteinInvariantsChain D.U).G ⊆ D.G

theorem p2 (U : Set ℂ) : IsChainPolynomialMap (EisensteinInvariantsChain U) 1 g2 :=
  isChainPolynomialMap_complex_iff_re_im.2 ⟨Pol.gen (by simp [EisensteinInvariantsChain]), Pol.gen (by simp [EisensteinInvariantsChain])⟩

theorem p3 (U : Set ℂ) : IsChainPolynomialMap (EisensteinInvariantsChain U) 1 g3 :=
  isChainPolynomialMap_complex_iff_re_im.2 ⟨Pol.gen (by simp [EisensteinInvariantsChain]), Pol.gen (by simp [EisensteinInvariantsChain])⟩

theorem pre_eisensteinInvariantsChain_five (h0 : J0) (hd : K2d) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ ZilberPinkModularCurves.UpperHalfPlaneSet₅)
    (h : (InjOn g2 U ∧ ∀ z ∈ U, g3 z ≠ 0) ∨ (InjOn g3 U ∧ ∀ z ∈ U, g2 z ≠ 0)) : Pre (EisensteinInvariantsChain U) 5 := by
  have s0 : ∀ z ∈ U, sS z ≠ 0 := fun z hz => (h0.1 z (hs hz)).1
  have id0 : ∀ z ∈ U, g2 z ^ 3 - g3 z ^ 2 = 1728 := fun z hz => (h0.1 z (hs hz)).2.2.1
  have e2 : ∀ z ∈ U, HasDerivAt g2 (twoPiI₂ * sS z * (-g3 z / 3)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.1
  have e3 : ∀ z ∈ U, HasDerivAt g3 (twoPiI₂ * sS z * (-g2 z ^ 2 / 2)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.2.1
  have d2 : DifferentiableOn ℂ g2 U := fun z hz => (e2 z hz).differentiableAt.differentiableWithinAt
  have d3 : DifferentiableOn ℂ g3 U := fun z hz => (e3 z hz).differentiableAt.differentiableWithinAt
  have tn := tpi_ne_zero
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, subset_rfl⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [contDiffOn_re_of_differentiableOn hU d3, contDiffOn_im_of_differentiableOn hU d3, contDiffOn_re_of_differentiableOn hU d2, contDiffOn_im_of_differentiableOn hU d2]
  · rcases h with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · have b0 := hd.2.1 U g2 hU d2 hi fun z hz => by
        rw [(e2 z hz).deriv]; simp [tn, s0 z hz, hn z hz]
      have sm : Smooth (⟨U, {fun z => (g2 z).re, fun z => (g2 z).im}⟩ : KhovanskiiChain ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [contDiffOn_re_of_differentiableOn hU d2, contDiffOn_im_of_differentiableOn hU d2]⟩
      have x1 := ext_fst (C := ⟨U, {fun z => (g2 z).re, fun z => (g2 z).im}⟩) (f := g2) (by simp) (by simp)
      exact (hd.2.2 _ 0 3 sm b0).2.1 g3 (fun p => g2 p.1 * g2 p.1 * g2 p.1 - p.2 * p.2 - 1728) (cdC hU d3)
        (isChainPolynomialMap_complex_sub (isChainPolynomialMap_complex_sub (mulC (mulC x1 x1) x1) (isChainPolynomialMap_complex_mono (by norm_num) (mulC ext_snd ext_snd))) (isChainPolynomialMap_complex_const 3 _))
        fun z hz => ⟨by linear_combination id0 z hz, -(1 * g3 z + g3 z * 1),
          by simpa [← two_mul] using hn z hz,
          (((hasDerivAt_id' (g3 z)).fun_mul (hasDerivAt_id' (g3 z))).const_sub
            (g2 z * g2 z * g2 z)).sub_const 1728⟩
    · have b0 := hd.2.1 U g3 hU d3 hi fun z hz => by
        rw [(e3 z hz).deriv]; simp [tn, s0 z hz, hn z hz]
      have sm : Smooth (⟨U, {fun z => (g3 z).re, fun z => (g3 z).im}⟩ : KhovanskiiChain ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [contDiffOn_re_of_differentiableOn hU d3, contDiffOn_im_of_differentiableOn hU d3]⟩
      have x1 := ext_fst (C := ⟨U, {fun z => (g3 z).re, fun z => (g3 z).im}⟩) (f := g3) (by simp) (by simp)
      have b1 := (hd.2.2 _ 0 3 sm b0).2.1 g2 (fun p => p.2 ^ 3 - g3 p.1 * g3 p.1 - 1728) (cdC hU d2)
        (isChainPolynomialMap_complex_sub (isChainPolynomialMap_complex_sub (isChainPolynomialMap_complex_congr (fun p => by ring) (mulC (mulC ext_snd ext_snd) ext_snd))
          (isChainPolynomialMap_complex_mono (by norm_num) (mulC x1 x1))) (isChainPolynomialMap_complex_const 3 _))
        fun z hz => ⟨by linear_combination id0 z hz, ((3 : ℕ) : ℂ) * g2 z ^ (3 - 1),
          by simpa using hn z hz, ((hasDerivAt_pow 3 (g2 z)).sub_const (g3 z * g3 z)).sub_const 1728⟩
      have : EisensteinInvariantsChain U = (⟨U, {fun z => (g3 z).re, fun z => (g3 z).im}⟩ : KhovanskiiChain ℂ).adj g2 := by
        simp only [EisensteinInvariantsChain, KhovanskiiChain.adj]
        congr 1
        ext g
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [this]
      exact b1
  · have a2 := fr_hol (D := EisensteinInvariantsChain U) (α := 3) (fun z hz => ⟨s0 z hz, e2 z hz⟩)
      (isChainPolynomialMap_complex_congr (fun z => by ring) (isChainPolynomialMap_complex_mono (by norm_num) (mulC (p3 U) (isChainPolynomialMap_complex_const 0 (-1 / 3)))))
    have a3 := fr_hol (D := EisensteinInvariantsChain U) (α := 3) (fun z hz => ⟨s0 z hz, e3 z hz⟩)
      (isChainPolynomialMap_complex_congr (fun z => by ring) (isChainPolynomialMap_complex_mono (by norm_num) (mulC (mulC (p2 U) (p2 U)) (isChainPolynomialMap_complex_const 0 (-1 / 2)))))
    rintro g (rfl | rfl | rfl | rfl) e
    exacts [(a3 e).1, (a3 e).2, (a2 e).1, (a2 e).2]

end J2

end

end ModularCurvesEffective.K
