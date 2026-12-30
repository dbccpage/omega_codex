import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.CuspProperFunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J3

open J2

theorem piece (h0 : J0) (hd : K2d) (a : ℝ) :
    ∃ D, IsAlgebraicChainPiece D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U := by
  set c0 := Complex.exp (twoPiI₂ * a / 3) with hc0
  let O : Set ℂ := {z | |z.re - a| < 1 ∧ 12 < z.im}
  let K : Set ℂ := {z | |z.re - a| ≤ 1 ∧ 12 ≤ z.im}
  let h : ℂ → ℝ := fun z => (g2 z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (g2 z).re * (g2 z).re + (g2 z).im * (g2 z).im
  have cre : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt cre continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le cre continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have OK : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have KH : ∀ z ∈ K, z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn g2 K :=
    fun z hz => ((h0.1 z (KH z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have b1 := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (b1.mul b1)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := opn hO (ch.mono OK)
  have UH : U ⊆ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := fun z hz => KH z (OK hz.1)
  have hinj : InjOn g2 U := fun z hz w hw e => J3.inj h0 hz.1.2 hw.1.2 (by
    have k1 := abs_lt.1 hz.1.1
    have k2 := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have n2 : ∀ z ∈ U, g2 z ≠ 0 := fun z hz => (sz h0 hz.1.2.le).2.2.1
  have n3 : ∀ z ∈ U, g3 z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := est h0 hz.1.2.le
    have s0 := (sz h0 hz.1.2.le).1
    have q := q30 hz.1.2.le
    have k := near_lo a3
    have r0 : eR z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero r0 (pow_ne_zero 3 s0)
  have pre := pre_adj_zt_nine_of_injOn_g2 h0 hd hU UH hinj n2 n3
  have sub1 : (EisensteinInvariantsChain U).G ⊆ ((EisensteinInvariantsChain U).adj zt).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, Pol (EisensteinInvariantsChain U) d f → Pol ((EisensteinInvariantsChain U).adj zt) d f :=
    fun hf => J2.up (C := EisensteinInvariantsChain U) (D := (EisensteinInvariantsChain U).adj zt) subset_rfl sub1 hf
  have p2' : IsChainPolynomialMap ((EisensteinInvariantsChain U).adj zt) 1 g2 := fun l => u (p2 U l)
  have p3' : IsChainPolynomialMap ((EisensteinInvariantsChain U).adj zt) 1 g3 := fun l => u (p3 U l)
  have pz : IsChainPolynomialMap ((EisensteinInvariantsChain U).adj zt) 1 zt :=
    isChainPolynomialMap_complex_iff_re_im.2 ⟨Pol.gen (mem_insert _ _), Pol.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨gr, gi⟩ := isChainPolynomialMap_complex_iff_re_im.1 p2'
  obtain ⟨zr, zi⟩ := isChainPolynomialMap_complex_iff_re_im.1 pz
  obtain ⟨hr, -⟩ := isChainPolynomialMap_complex_iff_re_im.1 (mulC p2' (isChainPolynomialMap_complex_const 0 c0))
  have ph' : Pol ((EisensteinInvariantsChain U).adj zt) 2 h := sub (hr.mono (by norm_num)) (cst 2 _)
  have pn : Pol ((EisensteinInvariantsChain U).adj zt) 2 nn := (gr.mul gr).add (gi.mul gi)
  have c := cpt (O := O) (K := K) (h := h) (nn := nn) hK OK ch cn
    (fun z hz k => out h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have k1 : (g2 z).re * (g2 z).re + (g2 z).im * (g2 z).im ≤ R := hz.2
      have k2 := nnb h0 hz.1.2
      have k3 := za a hz.1.2 hz.1.1
      linarith)
  have dU : ∀ z ∈ U, HasDerivAt zt (twoPiI₂ * sS z * (g3 z * zt z * zt z / 3)) z :=
    fun z hz => hasDerivAt_inv_g2 h0 (UH hz) (n2 z hz)
  have ex : HasPieceFunctions ((EisensteinInvariantsChain U).adj zt) := by
    refine ⟨fun z => g3 z * zt z, fun z => zt z * zt z, fun z => g2 z * g2 z, (a : ℂ),
      ![fun z => (g2 z * (starRingEnd ℂ) (zt z)).re, fun z => (g2 z * (starRingEnd ℂ) (zt z)).im,
        fun z => (zt z * (starRingEnd ℂ) (zt z)).re],
      mulC p3' pz, mulC pz pz, mulC p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (UH hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (dU z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((dU z hz).differentiableAt.mul (dU z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show Pol _ 2 (fun z => (g2 z * (starRingEnd ℂ) (zt z)).re)
        exact eqv (fun z => by simp [Complex.mul_re]) ((gr.mul zr).add (gi.mul zi))
      · show Pol _ 2 (fun z => (g2 z * (starRingEnd ℂ) (zt z)).im)
        exact eqv (fun z => by simp [Complex.mul_im]; try ring) (sub (gi.mul zr) (gr.mul zi))
      · show Pol _ 2 (fun z => (zt z * (starRingEnd ℂ) (zt z)).re)
        exact eqv (fun z => by simp [Complex.mul_re]) ((zr.mul zr).add (zi.mul zi))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, c3⟩ := cond h0 a h1 h2
    obtain ⟨-, -, g0, hc, -⟩ := sz h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := rf h0 h1
    have nW : ‖g2 z * (starRingEnd ℂ) (zt z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (g2 z * zt z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans nW.le
      · exact (Complex.abs_im_le_norm _).trans nW.le
      · show |(zt z * (starRingEnd ℂ) (zt z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (c3 e).trans ?_
    have hg := (h0.1 z (UH hz)).2.2.2.2.2.1
    have hzt : HasDerivAt zt (-((twoPiI₂ * sS z * (-g3 z / 3)) * zt z ^ 2)) z :=
      (dU z hz).congr_deriv (by ring)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [fderiv_mul_conj_re hg hzt, fderiv_mul_conj_im hg hzt, fderiv_mul_conj_re hzt hzt, keyV]
    have kW := keyW (d := twoPiI₂ * sS z * (-g3 z / 3)) (e := e) hc
    have k : |-2 * ‖zt z‖ ^ 2 * (twoPiI₂ * sS z * (-g3 z / 3) * e * zt z).re| =
        2 * ‖zt z‖ ^ 2 * |(twoPiI₂ * sS z * (-g3 z / 3) * e * zt z).re| := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖zt z‖ ^ 2)]
    rw [k]
    linarith
  obtain ⟨D', hD', eD⟩ := close h0 hd pre (by norm_num) ph' pn (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [eD]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, pos_in h0 a hz.1 hz.2⟩

end J3

open J3 in
theorem J3_of : J0 → K1 → K2d → J3 := fun h0 _ hd a => piece h0 hd a

end

end ModularCurvesEffective.K
