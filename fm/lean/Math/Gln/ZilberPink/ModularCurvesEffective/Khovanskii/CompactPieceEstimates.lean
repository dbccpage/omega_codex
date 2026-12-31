import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.EisensteinChain

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J2

section calc1
variable {C : KhovanskiiChain ℂ}

theorem smooth (hC : Smooth C) {d : ℕ} {f : ℂ → ℝ} (hf : Pol C d f) : ContDiffOn ℝ 1 f C.U := by
  induction hf with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono _ _ ih => exact ih
  | congr h _ ih => exact ih.congr h

theorem diffAt (hC : Smooth C) {d : ℕ} {f : ℂ → ℝ} (hf : Pol C d f) {x : ℂ} (hx : x ∈ C.U) :
    DifferentiableAt ℝ f x :=
  ((smooth hC hf).contDiffAt (hC.1.mem_nhds hx)).differentiableAt one_ne_zero

theorem frame {α : ℕ} (hC : Smooth C)
    (hfr : ∀ g ∈ C.G, ∀ e : ℂ, Pol C α (fun x => fderiv ℝ g x (xi0 x e))) {d : ℕ} {f : ℂ → ℝ}
    (hf : Pol C d f) (e : ℂ) : Pol C (d + α) (fun x => fderiv ℝ f x (xi0 x e)) := by
  induction hf with
  | const c => exact eqv (fun x => by simp) (cst _ 0)
  | gen hg => exact (hfr _ hg e).mono (by omega)
  | add h1 h2 ih1 ih2 =>
    refine (ih1.add ih2).congr fun x hx => ?_
    rw [fderiv_fun_add (diffAt hC h1 hx) (diffAt hC h2 hx)]
    rfl
  | @mul d' e' f g h1 h2 ih1 ih2 =>
    have a1 := (h1.mul ih2).mono (show d' + (e' + α) ≤ d' + e' + α by omega)
    have a2 := (h2.mul ih1).mono (show e' + (d' + α) ≤ d' + e' + α by omega)
    refine (a1.add a2).congr fun x hx => ?_
    rw [fderiv_fun_mul (diffAt hC h1 hx) (diffAt hC h2 hx)]
    simp
  | mono h _ ih => exact ih.mono (by omega)
  | @congr d' f g h _ ih =>
    refine ih.congr fun x hx => ?_
    have : g =ᶠ[nhds x] f := Filter.eventually_of_mem (hC.1.mem_nhds hx) h
    rw [this.fderiv_eq]

end calc1

def HasPieceFunctions (D : KhovanskiiChain ℂ) : Prop :=
  ∃ (y0 lam lam' : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), IsChainPolynomialMap D 2 y0 ∧ IsChainPolynomialMap D 2 lam ∧ IsChainPolynomialMap D 2 lam' ∧
    DifferentiableOn ℂ y0 D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, Pol D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * lam' z = 1 ∧ ‖(rr z - y0 z) * lam' z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * sS z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(twoPiI₂ * eP z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * sS w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * sS w * (rr w - y0 w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|

theorem sep_hol {f : ℂ → ℂ} {f' z ζ : ℂ} (h : HasDerivAt f f' z) (h1 : f' ≠ 0) (h2 : ζ ≠ 0) :
    fderiv ℝ (fun w => (f w).re) z ζ ≠ 0 ∨ fderiv ℝ (fun w => (f w).im) z ζ ≠ 0 := by
  rw [fre h, fderiv_im_apply h]
  by_contra k
  push Not at k
  exact mul_ne_zero h1 h2 (Complex.ext k.1 k.2)

theorem close (h0 : J0) (hd : K2d) {D : KhovanskiiChain ℂ} {n : ℕ} (hD : Pre D n) (hn : n ≤ 90) {h nn : ℂ → ℝ}
    (ph : Pol D 2 h) (pn : Pol D 2 nn) (pos : ∀ z ∈ D.U, 0 < h z) (nn0 : ∀ z, 0 ≤ nn z)
    (cpt : ∀ R : ℝ, IsCompact {z | z ∈ D.U ∧ nn z + (h z)⁻¹ ≤ R}) (ex : HasPieceFunctions D) :
    ∃ D', IsAlgebraicChainPiece D' ∧ D'.U = D.U := by
  let D' : KhovanskiiChain ℂ := ⟨D.U, insert (fun z => (h z)⁻¹) D.G⟩
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, Pol D d f → Pol D' d f :=
    fun hf => up (C := D) (D := D') subset_rfl (subset_insert _ _) hf
  have u0 : ∀ {d : ℕ} {f : ℂ → ℝ}, Pol (EisensteinInvariantsChain D.U) d f → Pol D' d f :=
    fun hf => u (up (C := EisensteinInvariantsChain D.U) (D := D) subset_rfl hD.gen hf)
  have gi : Pol D' 1 (fun z => (h z)⁻¹) := Pol.gen (mem_insert _ _)
  have sm : Smooth D' := by
    refine ⟨hD.smooth.1, ?_⟩
    rintro g (rfl | hg)
    · exact (smooth hD.smooth ph).inv fun z hz => (pos z hz).ne'
    · exact hD.smooth.2 g hg
  have tn := tpi_ne_zero
  refine ⟨D', ⟨hD.sub, ?_, ⟨sm, ?_, ?_, ?_, ?_⟩, fun l => u0 (p2 _ l), fun l => u0 (p3 _ l), ?_⟩, rfl⟩
  · have b := (hd.2.2 D n 2 hD.smooth hD.base).2.2 h ph fun z hz => (pos z hz).ne'
    exact (hd.2.2 D' _ 0 sm b).1 100 (by omega)
  · intro z hz
    have : (twoPiI₂ * sS z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero tn (h0.1 z (hD.sub hz)).1)
    exact (Equiv.mulLeft₀ _ this).bijective
  · rintro g (rfl | hg) e
    · have a := u (frame hD.smooth hD.fr ph e)
      refine (((chainPolynomial_const_mul₂ (-1) (gi.mul gi)).mul a).mono (by norm_num)).congr fun z hz => ?_
      have k := (hasDerivAt_inv (pos z hz).ne').comp_hasFDerivAt z (diffAt hD.smooth ph hz).hasFDerivAt
      have k' : fderiv ℝ (fun z => (h z)⁻¹) z = _ := k.fderiv
      rw [k']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · exact (u (hD.fr g hg e)).mono (by norm_num)
  · refine ⟨fun z => nn z + (h z)⁻¹, ((u pn).add (gi.mono (by norm_num))).mono (by norm_num), ?_, cpt⟩
    exact fun z hz => add_nonneg (nn0 z) (inv_pos.2 (pos z hz)).le
  · intro z hz ζ hζ
    obtain ⟨s0, -, id0, -, -, e2, e3, -⟩ := h0.1 z (hD.sub hz)
    have mem : ∀ g ∈ (EisensteinInvariantsChain D.U).G, g ∈ D'.G := fun g hg => mem_insert_of_mem _ (hD.gen hg)
    by_cases k : g3 z = 0
    · have k2 : g2 z ≠ 0 := by
        intro k2
        rw [k, k2] at id0
        norm_num at id0
      rcases sep_hol e3 (by simp [tn, s0, k2]) hζ with a | a
      exacts [⟨_, mem _ (by simp [EisensteinInvariantsChain]), a⟩, ⟨_, mem _ (by simp [EisensteinInvariantsChain]), a⟩]
    · rcases sep_hol e2 (by simp [tn, s0, k]) hζ with a | a
      exacts [⟨_, mem _ (by simp [EisensteinInvariantsChain]), a⟩, ⟨_, mem _ (by simp [EisensteinInvariantsChain]), a⟩]
  · obtain ⟨y0, lam, lam', a, g, a1, a2, a3, a4, a5, a6, a7⟩ := ex
    exact ⟨y0, lam, lam', a, g, fun l => u (a1 l), fun l => u (a2 l), fun l => u (a3 l), a4, a5,
      fun i => u (a6 i), a7⟩

theorem cpt {O K : Set ℂ} {h nn : ℂ → ℝ} (hK : IsClosed K) (hOK : O ⊆ K) (hh : ContinuousOn h K)
    (hn : ContinuousOn nn K) (hb : ∀ z ∈ K, 0 < h z → z ∈ O)
    (bd : ∀ R : ℝ, Bornology.IsBounded {z | z ∈ K ∧ nn z ≤ R}) (R : ℝ) :
    IsCompact {z | z ∈ {z | z ∈ O ∧ 0 < h z} ∧ nn z + (h z)⁻¹ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((bd R).subset ?_)
  · have c1 := hh.preimage_isClosed_of_isClosed hK (isClosed_Ici (a := (0 : ℝ)))
    have c2 := (((continuousOn_const (c := R)).sub hn).mul hh).preimage_isClosed_of_isClosed hK
      (isClosed_Ici (a := (1 : ℝ)))
    convert c1.inter c2 using 1
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, Pi.mul_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨⟨hOK a, b.le⟩, hOK a, ?_⟩
      have := mul_le_mul_of_nonneg_right (show (h z)⁻¹ ≤ R - nn z by linarith) b.le
      rwa [inv_mul_cancel₀ b.ne'] at this
    · rintro ⟨⟨a, b⟩, -, c⟩
      have b' : 0 < h z := by
        rcases b.eq_or_lt with k | k
        · rw [← k] at c; norm_num at c
        · exact k
      refine ⟨⟨hb z a b', b'⟩, ?_⟩
      have : (h z)⁻¹ ≤ R - nn z := by
        rw [inv_eq_one_div, div_le_iff₀ b']; exact c
      linarith
  · rintro z ⟨⟨a, b⟩, c⟩
    exact ⟨hOK a, by linarith [inv_pos.2 b]⟩

theorem opn {O : Set ℂ} {h : ℂ → ℝ} (hO : IsOpen O) (hh : ContinuousOn h O) :
    IsOpen {z | z ∈ O ∧ 0 < h z} := hh.isOpen_inter_preimage hO isOpen_Ioi

theorem norm_exp_twoPiI (z : ℂ) : ‖ZilberPinkModularCurves.ee z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [ZilberPinkModularCurves.ee, Complex.norm_exp]
  simp

theorem nmul {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem norm_add_le_of_bounds {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

theorem near_hi {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : ‖a‖ ≤ 1 + A := by
  have := norm_add_le (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  linarith

theorem near_lo {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : 1 - A ≤ ‖a‖ := by
  have := norm_sub_norm_le (1 : ℂ) a
  rw [norm_sub_rev, norm_one] at this
  linarith

end J2

end

end ModularCurvesEffective.K
