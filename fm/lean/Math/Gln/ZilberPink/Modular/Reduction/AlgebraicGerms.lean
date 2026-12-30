import Mathlib
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.Modular.Reduction.FieldEmbeddings
import Gln.ZilberPink.ModularCurves.JInvariant.Surjectivity
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.ModularCurves.GeneralField.LargeOrbitsTransfer
import Gln.ZilberPink.ModularCurves.GaloisOrbits.LargeOrbits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.K2Algebraic

theorem t4_core (a b c d x y u v : ℝ) (hre : a * x + b = c * (u * x - v * y) + d * u)
    (him : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * him + (c * y) * hre

theorem int_one_le_abs {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem t4_bound (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (hv : 4 / 5 ≤ v)
    (hre : a * x + b = c * (u * x - v * y) + d * u)
    (him : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨ma, rfl⟩ := ha
    obtain ⟨mb, rfl⟩ := hb
    obtain ⟨mc, rfl⟩ := hc
    obtain ⟨md, rfl⟩ := hd
    have e : (ma : ℝ) * md - mb * mc = ((ma * md - mb * mc : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < ma * md - mb * mc := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ ma * md - mb * mc := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have hv0 : 0 < v := by linarith
  have K1 := t4_core a b c d x y u v hre him
  have K2 := t4_core d (-b) (-c) a u v x y (by linear_combination -hre) (by linear_combination -him)
  generalize hNdef : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have K2' : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← hNdef]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← hNdef]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have hd0 : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have ha1 := int_one_le_abs ha ha0
    have hd1 := int_one_le_abs hd hd0
    have hadN : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) hd1; linarith only [this, hadN]
    have hdN : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) ha1; linarith only [this, hadN]
    have hb' : b = d * u - a * x := by linarith
    have hbN : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, hdN]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [hbN, hNN, hN1], ?_,
      by linarith only [hdN, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := int_one_le_abs hc hc0
    have hc2 : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg hv0.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left hc2 (mul_pos hy0 hv0).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have hyv' : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy hv (by norm_num) hy0.le
      linarith only [h]
    have hc2N : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left hyv' (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have hNn : 0 ≤ N := by linarith
    have hyN : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hv hy0.le
      linarith
    have hvN : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy hv0.le
      linarith
    have e4 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have P1 : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg hv0.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hv (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left hyN hNn
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [e4]; have := sq_nonneg N; linarith
    have P2 : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← K2']; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left hvN hNn
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [e4]; have := sq_nonneg N; linarith
    have hN0 : 0 ≤ 2 * N := by linarith
    have Q1 : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp P1; rwa [abs_of_nonneg hN0] at this
    have Q2 : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp P2; rwa [abs_of_nonneg hN0] at this
    have hdN : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, hc2N]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, hc2N]
    have hbN : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← hNdef]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN hdN (abs_nonneg _); linarith only [hN1]
      have e9 : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, e9, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], hbN, by linarith only [hcc, hc2N, hNN, hN1],
      by linarith only [hdN, hNN, hN1]⟩

theorem t4_10 (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (hdet : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have h85 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have hv : 4 / 5 ≤ w.im := by linarith
  have hre : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have him : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at hdet ⊢
  obtain ⟨h1, h2, h3, h4⟩ := t4_bound (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) hdet hzr hwr hy hv hre him
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem T4_holds : ZilberPinkModular.Z.T4 :=
  ⟨10, fun g z w hint hdet hzr hzi hwr hwi heq r s => t4_10 g z w hint hdet hzr hzi hwr hwi heq r s⟩

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

open Filter

theorem ultra_fix {β : Type} [Finite β] (P : ℕ → β → Prop) (h : ∀ᶠ m in hyp, ∃ b, P m b) :
    ∃ b, ∀ᶠ m in hyp, P m b := by
  have h' : ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∃ b ∈ (Set.univ : Set β), P m b := by
    filter_upwards [h] with m hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Set.mem_univ _, hb⟩
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ)
    (P := fun b m => P m b) Set.finite_univ).1 h'
  exact ⟨b, hb⟩

theorem modRel_one (y : ℂ) : ZilberPinkModularCurves.ModRel 1 y y := by
  obtain ⟨τ, rfl⟩ := ZilberPinkModularCurves.J.J2_holds y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem jC_coe_eq_modularCurves_jF (τ : UpperHalfPlane) : ZilberPinkModular.modularJComplex (τ : ℂ) = ZilberPinkModularCurves.modularJ τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold ZilberPinkModular.modularJComplex
  rw [dif_pos h]

theorem modularJComplex_eq_curves_of_im_pos {z : ℂ} (hz : 0 < z.im) : ZilberPinkModular.modularJComplex z = ZilberPinkModularCurves.modularJComplex₂ z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, jC_coe_eq_modularCurves_jF, ZilberPinkModularCurves.jC_coe_eq_jF]

theorem exists_fd_lift (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ ZilberPinkModular.modularJComplex z = y := by
  obtain ⟨τ, rfl⟩ := ZilberPinkModularCurves.J.J2_holds y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [jC_coe_eq_modularCurves_jF]
    exact (ZilberPinkModularCurves.J.J1_holds.2.1 γ τ).1

theorem fd_im {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    have h := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 : Real.sqrt 3 ≤ 2 * z.im := by
    calc Real.sqrt 3 ≤ Real.sqrt ((2 * z.im) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * z.im := Real.sqrt_sq (by linarith)
  linarith

theorem lower_left_ne_zero_of_fixed_of_two_le_det (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : ZilberPinkModularCurves.J.Prim g)
    (hm : ZilberPinkModularCurves.MobiusRel g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have him := congrArg Complex.im heq
  have hre := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at him hre
  have had : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have had' : g 0 0 = g 1 1 := by exact_mod_cast had
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [had] at hre; linarith
    exact_mod_cast h
  have hdet : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← had']; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, had'])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [hdet, h] at h2 <;> norm_num at h2

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

noncomputable section

def LargeOrbitBoundOverFunctionField (c κ : ℝ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
    (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x → IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y →
        (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x).natDegree ≤ m → (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y).natDegree ≤ m →
          ¬ ZilberPinkModularCurves.IsCMValue x → ZilberPinkModularCurves.ModRel N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
      ∀ x : ℂ, IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x → (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x).natDegree ≤ m →
        ZilberPinkModularCurves.IsCMValue x → ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ ZilberPinkModularCurves.ModRel N x x

theorem finite_Bset_of_largeOrbitBound (c κ : ℝ) (hb : LargeOrbitBoundWith c κ) (m : ℕ) : (ZilberPinkModularCurves.C.BoundedDegreeCMValues m).Finite := by
  obtain ⟨hκ, hc, hF⟩ := hb
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => ZilberPinkModularCurves.C.modularRelSelfFinite_holds N hN.1).subset ?_
  rintro x ⟨hcm, hq, hdeg⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, hNle, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) hcm
  rw [IntermediateField.adjoin.finrank hint] at hNle
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := hNle.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdeg)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

open Polynomial IntermediateField in
theorem of_body (c κ : ℝ) (hb : LargeOrbitBoundWith c κ) : LargeOrbitBoundOverFunctionField c κ := by
  have hG0 := ZilberPinkModularCurves.C.G0_holds
  have hG1b := ZilberPinkModularCurves.G.modularRelTransport_holds
  have hIsCMIffModularRelSelf := ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds
  have hC3 := ZilberPinkModularCurves.C.C3_holds
  have hC4 := ZilberPinkModularCurves.C.C4_holds
  have hC2alg := ZilberPinkModularCurves.C.modularRelSelfAlgebraic_holds
  obtain ⟨hκ, hc, hF⟩ := hb
  intro r t ht m
  refine ⟨?_, ?_⟩
  · intro x y N hxa hya hdx hdy hncm hmod
    classical
    have hfin := finite_Bset_of_largeOrbitBound c κ ⟨hκ, hc, hF⟩ m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact hncm (ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.conj_cm hG0 hG1b hIsCMIffModularRelSelf c' x hc'.1
        (ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd hmod (ZilberPinkModularCurves.not_modRel_zero _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := hC3 N hN
    have hxy := (hΨ x y).1 hmod
    obtain ⟨a, x', y', hbx', hdx', hdy', hP⟩ := hC4 r t ht m x y hxa hya hdx hdy b hbx
    have hmod' : ZilberPinkModularCurves.ModRel N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.toMv (Ψ j)) (by
        rw [ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.aeval_toMv]
        simpa using hxy j)
      rw [ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.aeval_toMv] at h1
      simpa using h1
    have hncm' : ¬ ZilberPinkModularCurves.IsCMValue (x' : ℂ) := by
      intro hcm
      apply hbx'
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨hcm, x'.2, hdx'⟩
    have hix := ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure (x' : ℂ) x'.2
    have hiy := ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hiy
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hncm' hmod'
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank hiy]
      exact Nat.mul_le_mul hdx' hdy'
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.rpow_two_mul]
    refine ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.rpow_bound hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx hcm
    obtain ⟨N0, hN0, hm0⟩ := (hIsCMIffModularRelSelf x).1 hcm
    have hxQb : x ∈ algebraicClosure ℚ ℂ := hC2alg N0 hN0 x hm0
    have hdq := ZilberPinkModularCurves.C.algebraicDegreeSpecialisation_of_specialisation hC4 r t ht m x hxQb hdx
    have hix := ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure x hxQb
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, hNb, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) hcm
    refine ⟨N, hN2, hNb.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have hd1 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hd1.trans hdq
    refine (ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.rpow_bound (M := (m : ℝ)) hc hκ (by exact_mod_cast hd1)
      (by exact_mod_cast hdq)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
      (by linarith)

end

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

noncomputable section

theorem exists_basis_sub (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    (∀ i, t i ∈ S) ∧ ∀ s ∈ S, IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have huS : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset huS
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun i => huS (e.symm i).2, fun s hs => ?_⟩
  have hQt : ZilberPinkModularCurves.C.RationalAdjoinTuple t = IntermediateField.adjoin ℚ u := by
    unfold ZilberPinkModularCurves.C.RationalAdjoinTuple
    rw [hr]
  by_cases hsu : s ∈ u
  · have hmem : s ∈ ZilberPinkModularCurves.C.RationalAdjoinTuple t := by
      rw [hQt]
      exact IntermediateField.subset_adjoin ℚ u hsu
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : ZilberPinkModularCurves.C.RationalAdjoinTuple t)
  · by_contra hna
    have htr : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [hQt]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have hins := hui.insert htr
    have hle := hu.2 ⟨hins, Set.insert_subset (Finset.mem_coe.2 hs) huS⟩ (Set.subset_insert s u)
    exact hsu (hle (Set.mem_insert s u))

theorem deg_bound (K0 : IntermediateField ℚ ℂ) (hK0 : K0.FG) :
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ ∃ e : ℕ, 1 ≤ e ∧
      ∀ (L : IntermediateField K0 ℂ), FiniteDimensional K0 L → ∀ y ∈ L,
        IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y ∧
          (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y).natDegree ≤ e * Module.finrank K0 L := by
  obtain ⟨S, hS⟩ := hK0
  obtain ⟨r, t, ht, htS, halg⟩ := exists_basis_sub S
  subst hS
  refine ⟨r, t, ht, ?_⟩
  have hFK : ZilberPinkModularCurves.C.RationalAdjoinTuple t ≤ IntermediateField.adjoin ℚ (S : Set ℂ) := by
    unfold ZilberPinkModularCurves.C.RationalAdjoinTuple
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (htS i)
  have hfdK : FiniteDimensional (ZilberPinkModularCurves.C.RationalAdjoinTuple t) (IntermediateField.extendScalars hFK) := by
    rw [IntermediateField.extendScalars_adjoin hFK]
    exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  set K0 := IntermediateField.adjoin ℚ (S : Set ℂ) with hK0def
  refine ⟨IntermediateField.relfinrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K0, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le hFK]
    exact Module.finrank_pos
  intro L hL y hy
  let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have hKL : K0 ≤ L' := fun k hk => L.algebraMap_mem (⟨k, hk⟩ : K0)
  have hext : IntermediateField.extendScalars hKL = L := by
    ext z; exact Iff.rfl
  have hrel2 : IntermediateField.relfinrank K0 L' = Module.finrank K0 L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hKL, hext]
  have hmul := IntermediateField.relfinrank_mul_relfinrank hFK hKL
  rw [hrel2] at hmul
  have hFL : ZilberPinkModularCurves.C.RationalAdjoinTuple t ≤ L' := hFK.trans hKL
  set B := IntermediateField.extendScalars hFL with hBdef
  have hB : Module.finrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) B =
      IntermediateField.relfinrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K0 * Module.finrank K0 L := by
    rw [hmul, IntermediateField.relfinrank_eq_finrank_of_le hFL]
  have hpos1 : 0 < IntermediateField.relfinrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hFK]
    exact Module.finrank_pos
  have hpos : 0 < Module.finrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) B := by
    rw [hB]; exact Nat.mul_pos hpos1 Module.finrank_pos
  have hfdB : FiniteDimensional (ZilberPinkModularCurves.C.RationalAdjoinTuple t) B := Module.finite_of_finrank_pos hpos
  have hyB : y ∈ B := hy
  let yB : B := ⟨y, hyB⟩
  have hint : IsIntegral (ZilberPinkModularCurves.C.RationalAdjoinTuple t) yB := IsIntegral.of_finite _ _
  have hmin : minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y = minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) yB :=
    minpoly.algebraMap_eq (algebraMap B ℂ).injective yB
  refine ⟨?_, ?_⟩
  · have h2 : IsIntegral (ZilberPinkModularCurves.C.RationalAdjoinTuple t) (algebraMap B ℂ yB) := hint.algebraMap
    exact h2.isAlgebraic
  · haveI : Module.Free (ZilberPinkModularCurves.C.RationalAdjoinTuple t) B := Module.Free.of_divisionRing _ _
    rw [hmin, ← hB]
    exact minpoly.natDegree_le yB

end

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

noncomputable section

theorem rk_image_eq {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (f : E →ₐ[K] E') (s : Set E) : ZilberPinkModular.rk K (f '' s) = ZilberPinkModular.rk K s := by
  have hinj : Function.Injective f := f.toRingHom.injective
  apply le_antisymm
  · unfold ZilberPinkModular.rk
    obtain ⟨I', hI's, hI', hI'c⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E').eRk (f '' s)))
    have heq : f '' (f ⁻¹' I' ∩ s) = I' := by
      apply le_antisymm
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hI's hy
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    refine Matroid.le_eRk_iff.2 ⟨f ⁻¹' I' ∩ s, Set.inter_subset_right, ?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff] at hI' ⊢
      rw [← heq] at hI'
      have h1 := (algebraicIndependent_image hinj.injOn).2 hI'
      exact AlgebraicIndependent.of_comp f h1
    · rw [← hI'c]
      calc (f ⁻¹' I' ∩ s).encard = (f '' (f ⁻¹' I' ∩ s)).encard := (hinj.encard_image _).symm
        _ = I'.encard := by rw [heq]
  · unfold ZilberPinkModular.rk
    obtain ⟨I, hIs, hI, hIc⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E).eRk s))
    refine Matroid.le_eRk_iff.2 ⟨f '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
    rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
    have h1 : AlgebraicIndependent K (fun x : I => f (x : E)) := hI.map' hinj
    exact (algebraicIndependent_image hinj.injOn).1 h1

def germMap (σ : ℕ → ℂ →+* ℂ) : Star ℂ →+* Star ℂ where
  toFun := Filter.Germ.map' (fun f m => σ m (f m)) (by
    intro f g h
    filter_upwards [h] with m hm
    simp [hm])
  map_one' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_add (u m) (v m))

theorem germMap_ofFun (σ : ℕ → ℂ →+* ℂ) (f : ℕ → ℂ) :
    germMap σ (Filter.Germ.ofFun f : Star ℂ) = Filter.Germ.ofFun (fun m => σ m (f m)) := rfl

theorem rkStar_germMap (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ) (s : Set (Star ℂ)) :
    rkStar K0 (germMap (fun m => (σ m).toRingHom) '' s) = rkStar K0 s := by
  letI : Algebra K0 (Star ℂ) := (constC.comp (algebraMap K0 ℂ)).toAlgebra
  have hcomm : ∀ k : K0, germMap (fun m => (σ m).toRingHom) (algebraMap K0 (Star ℂ) k) =
      algebraMap K0 (Star ℂ) k := by
    intro k
    show germMap (fun m => (σ m).toRingHom) (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)) =
      Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)
    rw [germMap_ofFun]
    exact congrArg Filter.Germ.ofFun (funext fun m => (σ m).commutes k)
  let Ψ : Star ℂ →ₐ[K0] Star ℂ := { germMap (fun m => (σ m).toRingHom) with commutes' := hcomm }
  exact rk_image_eq Ψ s

theorem range_xStar_conj {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    Set.range (xStar (fun m i => σ m (x m i))) =
      germMap (fun m => (σ m).toRingHom) '' Set.range (xStar x) := by
  rw [← Set.range_comp]
  rfl

theorem rkStar_conj {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    rkStar K0 (Set.range (xStar (fun m i => σ m (x m i)))) = rkStar K0 (Set.range (xStar x)) := by
  rw [range_xStar_conj, rkStar_germMap]

end

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

noncomputable section

theorem shape_exists {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : PointSpecialDimLe y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ Shape p.1 p.2.1 p.2.2 y := by
  classical
  unfold PointSpecialDimLe ZilberPinkModular.LiesInSpecialDimLe at h
  obtain ⟨T, hT, hi⟩ := h
  let Cm : Finset (Fin n) := Finset.univ.filter (fun i => ZilberPinkModularCurves.IsCMValue (y i))
  have hCm : ∀ i, i ∈ Cm ↔ ZilberPinkModularCurves.IsCMValue (y i) := fun i => by simp [Cm]
  have hex : ∀ i, ∃ j, ((i ∈ Cm ∨ i ∈ T) → j = i) ∧
      (i ∉ Cm → j ∈ T ∧ j ∉ Cm ∧ ∃ N : ℕ, ZilberPinkModularCurves.ModRel N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ Cm
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases hiT : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨hiT, hc, 1, modRel_one _⟩⟩
    rcases hi i with ⟨c, hcm, hcv⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((hCm i).2 (by rw [hcv y (Set.mem_singleton y)]; exact hcm)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((hCm i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h hiT
      · exact (ZilberPinkModularCurves.J.modularRelPreservesCM_holds N _ _ (hN y (Set.mem_singleton y))).1 ((hCm j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, Cm, a⟩, hT, hCm, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem shape_props {n : ℕ} {T Cm : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (h : Shape T Cm a y) : (∀ i, a (a i) = a i) ∧ (∀ i, a i ∈ Cm → i ∈ Cm) := by
  obtain ⟨-, hCm, hT, hoff⟩ := h
  refine ⟨fun i => ?_, fun i hai => ?_⟩
  · by_cases hi : i ∈ Cm
    · rw [hCm i hi, hCm i hi]
    · exact hT _ (hoff i hi).1
  · by_contra hi
    exact (hoff i hi).2.1 hai

theorem shape_map {n : ℕ} {T Cm : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (σ : ℂ →+* ℂ) (h : Shape T Cm a y) : Shape T Cm a (fun i => σ (y i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).trans ((ZilberPinkModular.Z.FieldEmbeddingLifts.T3d_holds σ).2 (y i)).symm, h2, h3, fun i hi => ?_⟩
  obtain ⟨ha, hac, N, hN⟩ := h4 i hi
  exact ⟨ha, hac, N, ((ZilberPinkModular.Z.FieldEmbeddingLifts.T3d_holds σ).1 N _ _).2 hN⟩

def idealStarI {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K0) where
  carrier := idealStar K0 x
  add_mem' := fun {F G} hF hG => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    have hG' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := hG
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (F + G) = 0
    filter_upwards [hF', hG'] with m h1 h2
    rw [map_add, h1, h2, add_zero]
  zero_mem' := Filter.Eventually.of_forall fun m => map_zero _
  smul_mem' := fun c {F} hF => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (c * F) = 0
    filter_upwards [hF'] with m h
    rw [map_mul, h, mul_zero]

theorem exists_gens {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    ∃ Gs : Finset (MvPolynomial (Fin n) K0),
      ∀ F, F ∈ idealStar K0 x ↔ F ∈ Ideal.span (Gs : Set (MvPolynomial (Fin n) K0)) := by
  obtain ⟨Gs, hGs⟩ := IsNoetherian.noetherian (idealStarI K0 x)
  refine ⟨Gs, fun F => ?_⟩
  rw [show Ideal.span (Gs : Set (MvPolynomial (Fin n) K0)) = idealStarI K0 x from hGs]
  exact Iff.rfl

theorem mem_zeroSet_mapPolysToComplex {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (Gs : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ Gs, MvPolynomial.aeval y F = 0) : y ∈ ZilberPinkModular.ZeroSet (mapPolysToComplex Gs) := by
  intro F hF
  unfold mapPolysToComplex at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem aeval_conj {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

theorem sqrt_beats (A : ℝ) : ∃ D : ℝ, ∀ d : ℝ, D < d → A * Real.sqrt d < d := by
  refine ⟨A ^ 2 + 1, fun d hd => ?_⟩
  have hd0 : 0 < d := by nlinarith [sq_nonneg A]
  have hs : |A| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  calc A * Real.sqrt d ≤ |A| * Real.sqrt d := mul_le_mul_of_nonneg_right (le_abs_self A) hs0.le
    _ < Real.sqrt d * Real.sqrt d := mul_lt_mul_of_pos_right hs hs0
    _ = d := Real.mul_self_sqrt hd0.le

theorem T_rpow (c κ e d : ℝ) (_hc : 0 ≤ c) (hκ : 0 < κ) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (10 * (c * (e * d) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) =
      ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e) * Real.sqrt d := by
  have hM : 0 ≤ e * d := mul_nonneg he hd
  have h1 : (c * (e * d) ^ (2 * κ)) ^ 2 = c ^ 2 * (e * d) ^ (4 * κ) := by
    rw [mul_pow, ← Real.rpow_natCast ((e * d) ^ (2 * κ)) 2, ← Real.rpow_mul hM,
      show (2 * κ * ((2 : ℕ) : ℝ)) = 4 * κ by push_cast; ring]
  rw [h1, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show 4 * κ * (1 / (8 * κ)) = 1 / 2 by field_simp; ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul he]
  ring

theorem d_large {c κ e : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (he : 1 ≤ e) (D : ℝ) :
    ∃ B : ℕ, ∀ d : ℝ, 0 ≤ d → (B : ℝ) < c * (e * d) ^ (2 * κ) → D < d := by
  refine ⟨⌈c * (e * max D 0) ^ (2 * κ)⌉₊, fun d hd h => ?_⟩
  have h1 : c * (e * max D 0) ^ (2 * κ) < c * (e * d) ^ (2 * κ) := lt_of_le_of_lt (Nat.le_ceil _) h
  have h2 : (e * max D 0) ^ (2 * κ) < (e * d) ^ (2 * κ) := lt_of_mul_lt_mul_left h1 (by linarith)
  have h3 : e * max D 0 < e * d :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by linarith)).1 h2
  have h4 : max D 0 < d := lt_of_mul_lt_mul_left h3 (by linarith)
  exact lt_of_le_of_lt (le_max_left _ _) h4

end

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

noncomputable section

theorem conj_arc {n : ℕ} (K0 : IntermediateField ℚ ℂ) (Gs : Finset (MvPolynomial (Fin n) K0))
    (T Cm : Finset (Fin n)) (a : Fin n → Fin n) (ε cPW : ℝ)
    (hPWc : ∀ T' : ℝ, 1 ≤ T' → ∀ (N : Fin n → ℕ) (Sg : Finset (Fin n → ℂ)),
      (∀ z ∈ Sg, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          (∀ i, (g i).det = N i) ∧ ZilberPinkModular.MemModularRelationSet (mapPolysToComplex Gs) a Cm g z) →
      cPW * T' ^ ε < (Sg.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsArc (mapPolysToComplex Gs) a Cm g z ∧ z 0 ∈ Sg)
    (y0 : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range y0)))
    (hsh : Shape T Cm a y0) (hGs : ∀ F ∈ Gs, MvPolynomial.aeval y0 F = 0)
    (Nv : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, ZilberPinkModularCurves.ModRel (Nv i) (y0 (a i)) (y0 i)) (hCm2 : ∀ i ∈ Cm, 2 ≤ Nv i)
    (hNX : ∀ i, (Nv i : ℝ) ≤ X)
    (hineq : cPW * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range y0)) : ℝ)) :
    ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (y0 i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        IsArc (mapPolysToComplex Gs) a Cm g z ∧ ZilberPinkModular.modularJTuple (z 0) = y := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range y0) with hLdef
  have hmemL : ∀ i, y0 i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let yOf : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨y0 i, hmemL i⟩
  have hext : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, yOf ι = fun i => σ (y0 i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := ZilberPinkModularCurves.C.G0_holds.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨y0 i, hmemL i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => exists_fd_lift w
  choose zl hzl_im hzl_re hzl_n hzl_j using hlift
  let zOf : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => zl (y i)
  have hjz : ∀ y, ZilberPinkModular.modularJTuple (zOf y) = y := fun y => funext fun i => hzl_j (y i)
  let Sg : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => zOf (yOf ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => zOf (yOf ι)) := by
    intro ι ι' h
    have h1 : yOf ι = yOf ι' := by
      have h2 := congrArg ZilberPinkModular.modularJTuple h
      simp only [hjz] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) hLdef ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (Sg.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have hprem : ∀ z ∈ Sg, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        (∀ i, (g i).det = Nv i) ∧ ZilberPinkModular.MemModularRelationSet (mapPolysToComplex Gs) a Cm g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := hext ι
    have hyrel : ∀ i, ZilberPinkModularCurves.ModRel (Nv i) (yOf ι (a i)) (yOf ι i) := by
      intro i
      rw [hσ]
      exact ((ZilberPinkModular.Z.FieldEmbeddingLifts.T3d_holds σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ZilberPinkModularCurves.J.Prim g ∧ g.det = (Nv i : ℤ) ∧
        ZilberPinkModularCurves.MobiusRel g (zOf (yOf ι) (a i)) (zOf (yOf ι) i) := by
      intro i
      have h1 : ZilberPinkModularCurves.ModRel (Nv i) (ZilberPinkModularCurves.modularJComplex₂ (zOf (yOf ι) (a i))) (ZilberPinkModularCurves.modularJComplex₂ (zOf (yOf ι) i)) := by
        rw [← modularJComplex_eq_curves_of_im_pos (hzl_im _), ← modularJComplex_eq_curves_of_im_pos (hzl_im _)]
        show ZilberPinkModularCurves.ModRel (Nv i) (ZilberPinkModular.modularJComplex (zl (yOf ι (a i)))) (ZilberPinkModular.modularJComplex (zl (yOf ι i)))
        rw [hzl_j, hzl_j]
        exact hyrel i
      exact ZilberPinkModularCurves.J.matrixOfModularRel_holds (Nv i) _ _ (hzl_im _) (hzl_im _) h1
    choose gI hgP hgD hgM using hg
    have hdetR : ∀ i, ((gI i).map (Int.cast : ℤ → ℝ)).det = (Nv i : ℝ) := by
      intro i
      have h := hgD i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((gI i 0 0 * gI i 1 1 - gI i 0 1 * gI i 1 0 : ℤ)) : ℝ) = ((Nv i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((gI i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * zOf (yOf ι) (a i) +
        ((((gI i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        zOf (yOf ι) i * (((((gI i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * zOf (yOf ι) (a i) +
          ((((gI i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (hgM i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (gI i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨gI i r s, rfl⟩, ?_⟩,
      hdetR, ?_, fun i => ⟨hzl_re _, hzl_n _, hzl_im _, ?_, heqR i, fun hi => ⟨hsh.2.1 i hi, ?_⟩⟩⟩
    · have hb := t4_10 ((gI i).map (Int.cast : ℤ → ℝ)) (zOf (yOf ι) (a i)) (zOf (yOf ι) i)
        (fun r s => ⟨gI i r s, rfl⟩) (by rw [hdetR]; exact_mod_cast (by
          have := (hgM i).1; rw [hgD i] at this; exact_mod_cast this))
        (hzl_re _) (fd_im (hzl_im _) (hzl_re _) (hzl_n _)) (hzl_re _)
        (fd_im (hzl_im _) (hzl_re _) (hzl_n _)) (heqR i) r s
      rw [hdetR] at hb
      have hN0 : (0 : ℝ) ≤ Nv i := Nat.cast_nonneg _
      have hsq : (Nv i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hN0 (hNX i) 2
      linarith
    · exact mem_zeroSet_mapPolysToComplex Gs _ (by
        rw [hjz, hσ]
        intro F hF
        rw [aeval_conj, hGs F hF, map_zero])
    · rw [hdetR]
      have := (hgM i).1
      rw [hgD i] at this
      exact_mod_cast this
    · have hai := hsh.2.1 i hi
      have hM := hgM i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (gI i).det := by rw [hgD i]; exact_mod_cast hCm2 i hi
      have := lower_left_ne_zero_of_fixed_of_two_le_det (gI i) (zOf (yOf ι) i) (hzl_im _) (hgP i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have hT1 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : cPW * (10 * X ^ 2) ^ ε < (Sg.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨g, z, harc, hz0⟩ := hPWc _ hT1 Nv Sg hprem hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hz0
  obtain ⟨σ, hσ⟩ := hext ι
  refine ⟨yOf ι, ⟨σ, hσ⟩, g, z, harc, ?_⟩
  rw [← hι, hjz]

end

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

noncomputable section

theorem K2'_holds : ZilberPinkModular.Z.K2' := by
  intro c κ hb hPW n K0 hK0 x r hrn hcore halg
  classical
  have hκ : 1 ≤ κ := hb.1
  have hc : 1 ≤ c := hb.2.1
  have hL := of_body c κ hb
  obtain ⟨rt, t, ht, e, he1, hdeg⟩ := deg_bound K0 hK0
  obtain ⟨Gs, hGs⟩ := exists_gens K0 x
  have hGsev : ∀ᶠ m in hyp, ∀ F ∈ Gs, MvPolynomial.aeval (x m) F = 0 :=
    (Filter.eventually_all_finset Gs).2 fun F hF => (hGs F).2 (Ideal.subset_span hF)
  have hsh0 : ∀ᶠ m in hyp, ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ Shape p.1 p.2.1 p.2.2 (x m) := by
    filter_upwards [hcore.1] with m hm
    exact shape_exists (x m) r hm.1
  obtain ⟨⟨T, Cm, a⟩, hTCa⟩ := ultra_fix _ hsh0
  obtain ⟨m0, hm0⟩ := hTCa.exists
  have hTr : T.card ≤ r := hm0.1
  obtain ⟨haa, haCm⟩ := shape_props hm0.2
  let dm : ℕ → ℕ := fun m => Module.finrank K0 (IntermediateField.adjoin K0 (Set.range (x m)))
  let Mm : ℕ → ℕ := fun m => e * dm m
  have hfdev : ∀ᶠ m in hyp,
      FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range (x m))) := by
    filter_upwards [halg] with m hm
    refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
    obtain ⟨i, rfl⟩ := hy
    exact (hm i).isIntegral
  have hNev : ∀ᶠ m in hyp, ∀ i, ∃ N : ℕ, ZilberPinkModularCurves.ModRel N (x m (a i)) (x m i) ∧
      (i ∈ Cm → 2 ≤ N) ∧ (N : ℝ) ≤ c * (Mm m : ℝ) ^ (2 * κ) := by
    filter_upwards [hfdev, hTCa] with m hfd hsh
    obtain ⟨-, hCmiff, hCmfix, -, hoff⟩ := hsh
    intro i
    have hd := fun j => hdeg _ hfd (x m j) (IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩)
    by_cases hi : i ∈ Cm
    · have hai : a i = i := hCmfix i hi
      obtain ⟨N, hN2, hNb, hNm⟩ :=
        (hL rt t ht (Mm m)).2 (x m i) (hd i).1 (hd i).2 ((hCmiff i).1 hi)
      exact ⟨N, by rw [hai]; exact hNm, fun _ => hN2, hNb⟩
    · obtain ⟨-, hac, N, hN⟩ := hoff i hi
      have hncm : ¬ ZilberPinkModularCurves.IsCMValue (x m (a i)) := fun h => hac ((hCmiff (a i)).2 h)
      exact ⟨N, hN, fun h => absurd h hi,
        (hL rt t ht (Mm m)).1 _ _ N (hd (a i)).1 (hd i).1 (hd (a i)).2 (hd i).2 hncm hN⟩
  obtain ⟨i0, -, hi0⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hunb : ∀ B : ℕ, ∀ᶠ m in hyp, (B : ℝ) < c * (Mm m : ℝ) ^ (2 * κ) := by
    intro B
    by_contra hB
    have hB' : ∀ᶠ m in hyp, c * (Mm m : ℝ) ^ (2 * κ) ≤ B := by
      have h1 := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hB
      filter_upwards [h1] with m hm
      exact not_lt.1 hm
    have hfix : ∀ᶠ m in hyp, ∃ N : Fin (B + 1),
        ZilberPinkModularCurves.ModRel (N : ℕ) (x m (a i0)) (x m i0) ∧ (i0 ∈ Cm → 2 ≤ (N : ℕ)) := by
      filter_upwards [hNev, hB'] with m hN hb'
      obtain ⟨N, h1, h2, h3⟩ := hN i0
      have h4 : (N : ℝ) ≤ B := h3.trans hb'
      have h5 : N ≤ B := by exact_mod_cast h4
      exact ⟨⟨N, by omega⟩, h1, h2⟩
    obtain ⟨N, hN⟩ := ultra_fix _ hfix
    have hcase : a i0 ≠ i0 ∨ 2 ≤ (N : ℕ) := by
      by_cases hi : i0 ∈ Cm
      · obtain ⟨m1, hm1⟩ := hN.exists
        exact Or.inr (hm1.2 hi)
      · left
        intro h
        have h1 : a i0 ∈ T := (hm0.2.2.2.2 i0 hi).1
        rw [h] at h1
        exact hi0 h1
    have hno := hcore.2 (N : ℕ) (a i0) i0 hcase
    obtain ⟨m1, hm1, hm2⟩ := (hN.and hno).exists
    exact hm2 hm1.1
  have hκ0 : 0 < κ := by linarith
  obtain ⟨cPW, hcPW⟩ := hPW n (mapPolysToComplex Gs) a Cm haa haCm (1 / (8 * κ)) (by positivity)
  obtain ⟨D, hD⟩ := sqrt_beats (cPW * ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e))
  obtain ⟨B, hB⟩ := d_large hc hκ0 (show (1 : ℝ) ≤ e by exact_mod_cast he1) D
  have hineqev : ∀ᶠ m in hyp,
      cPW * (10 * (c * (Mm m : ℝ) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) < (dm m : ℝ) := by
    filter_upwards [hunb B] with m hm
    have hMm : (Mm m : ℝ) = (e : ℝ) * (dm m : ℝ) := by
      show ((e * dm m : ℕ) : ℝ) = _
      push_cast
      ring
    rw [hMm] at hm ⊢
    have hDd := hB (dm m) (Nat.cast_nonneg _) hm
    rw [T_rpow c κ e (dm m) (by linarith) hκ0 (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    exact hD _ hDd
  have hP : ∀ᶠ m in hyp, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        IsArc (mapPolysToComplex Gs) a Cm g z ∧ ZilberPinkModular.modularJTuple (z 0) = y := by
    filter_upwards [hfdev, hTCa, hGsev, hNev, hineqev] with m hfd hsh hgs hN hin
    choose Nv hNv1 hNv2 hNv3 using hN
    have hX : (1 : ℝ) ≤ c * (Mm m : ℝ) ^ (2 * κ) := by
      have hd1 : 0 < dm m := Module.finrank_pos
      have hM1' : 0 < Mm m := Nat.mul_pos (by omega) hd1
      have hM1 : (1 : ℝ) ≤ (Mm m : ℝ) := by exact_mod_cast hM1'
      have h1 := Real.one_le_rpow hM1 (by linarith : (0 : ℝ) ≤ 2 * κ)
      nlinarith
    exact conj_arc K0 Gs T Cm a (1 / (8 * κ)) cPW hcPW (x m) hfd hsh.2 hgs Nv _ hX hNv1
      (fun i hi => hNv2 i hi) hNv3 hin
  have hex : ∀ m, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ((∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsArc (mapPolysToComplex Gs) a Cm g z ∧ ZilberPinkModular.modularJTuple (z 0) = y') →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsArc (mapPolysToComplex Gs) a Cm g z ∧ ZilberPinkModular.modularJTuple (z 0) = y) := by
    intro m
    by_cases h : ∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsArc (mapPolysToComplex Gs) a Cm g z ∧ ZilberPinkModular.modularJTuple (z 0) = y'
    · obtain ⟨y', hy'σ, hy'⟩ := h
      exact ⟨y', hy'σ, fun _ => hy'⟩
    · exact ⟨x m, ⟨AlgHom.id K0 ℂ, rfl⟩, fun h' => absurd h' h⟩
  choose x' hx'σ hx'arc using hex
  choose σ hσ using hx'σ
  have hx'eq : x' = fun m i => σ m (x m i) := funext fun m => hσ m
  refine ⟨x', T, Cm, a, Gs, fun m => ⟨σ m, hσ m⟩, ?_, ?_, hTr, ?_, ?_⟩
  · rw [hx'eq]
    exact (ZilberPinkModular.Z.FieldEmbeddingLifts.T3e_holds n K0 x r 0 σ).1 hcore
  · rw [hx'eq]
    exact rkStar_conj K0 σ x
  · intro F
    rw [hx'eq, (ZilberPinkModular.Z.FieldEmbeddingLifts.T3e_holds n K0 x r 0 σ).2]
    exact hGs F
  · filter_upwards [hP, hTCa] with m hg hsh
    obtain ⟨g, z, harc, hz⟩ := hx'arc m hg
    refine ⟨?_, g, z, harc, hz⟩
    rw [hσ m]
    exact shape_map (σ m).toRingHom hsh.2

theorem K2_holds : ZilberPinkModular.Z.K2 := ZilberPinkModular.Z.k2_of_k2'_holds ZilberPinkModularCurves.G.largeGaloisOrbits_holds K2'_holds

end

end ZilberPinkModular.Z.K2Algebraic
