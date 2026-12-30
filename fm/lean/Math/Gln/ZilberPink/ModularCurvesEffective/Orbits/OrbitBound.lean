import Mathlib
import Gln.ZilberPink.ModularCurves.GeneralField.LargeOrbits
import Gln.ZilberPink.ModularCurvesEffective.Statement
import Gln.ZilberPink.ModularCurvesEffective.TowerArithmetic
import Gln.ZilberPink.ModularCurvesEffective.Defs
import Gln.ZilberPink.ModularCurvesEffective.CountingOrbitStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.LargeGaloisOrbitBound

noncomputable section

theorem two_pow_le {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem one_le_V {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem mul_pow_add_one_le_pow_of_le_two_pow {V A c : ℝ} (hV : 2 ≤ V) (hAV : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := one_le_V hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (two_pow_le hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with hPd
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have h11 : (2048 : ℝ) ≤ V ^ 11 := by
    have := two_pow_le hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [hPd, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul hAV hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have s3 : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have s4 : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right h11 (by positivity)
  nlinarith

theorem kk_six_le_pow {V A : ℝ} (hV : 2 ≤ V) (hAV : A ≤ V) (B : ℕ) :
    ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk
  exact mul_pow_add_one_le_pow_of_le_two_pow hV hAV (by norm_num) 6 B (by norm_num)

theorem kk_seventyTwo_le_pow {V A : ℝ} (hV : 2 ≤ V) (hAV : A ≤ V) (B : ℕ) :
    ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk
  exact mul_pow_add_one_le_pow_of_le_two_pow hV hAV (by norm_num) 9 B (by norm_num)

theorem one_le_orbitConstant {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B m := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem c1_le {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (hAV : A ≤ V) (B : ℕ) :
    ZilberPinkModularCurves.G.StabiliserLargeOrbit.c1 A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))) := by
  have hV1 := one_le_V hV
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.c1
  have hk := kk_six_le_pow hV hAV B
  have hk0 : 0 ≤ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 := by linarith [one_le_orbitConstant hA1 B 6]
  have h6 : (6 : ℝ) ≤ V ^ 3 := by
    have := two_pow_le hV 3
    norm_num at this
    linarith
  have hc : IsogenyEstimate.isogenyEstimateConstant ^ 2 ≤ V ^ 14400 := by
    unfold IsogenyEstimate.isogenyEstimateConstant
    have h10 : (10 : ℝ) ≤ V ^ 4 := by
      have := two_pow_le hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) h10 _
      _ = V ^ 14400 := by rw [← pow_mul]
  have h360 : (360 : ℝ) ≤ V ^ 9 := by
    have := two_pow_le hV 9
    norm_num at this
    linarith
  have hkp : ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2)) := by
    calc ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (IsogenyEstimate.k1 + 2) :=
          pow_le_pow_left₀ hk0 hk _
      _ = _ := by rw [← pow_mul]
  have hin : 360 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))]
    exact mul_le_mul h360 hkp (pow_nonneg hk0 _) (pow_nonneg (by linarith) _)
  have hin' : (360 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))) := by
    calc (360 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hk0 _)) hin _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))), pow_add V 3 14400]
  have hcIE0 : 0 ≤ IsogenyEstimate.isogenyEstimateConstant ^ 2 := sq_nonneg _
  have t1 : 6 * IsogenyEstimate.isogenyEstimateConstant ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul h6 hc hcIE0 (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 hin' (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hk0 _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem c2_le {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (hAV : A ≤ V) (B : ℕ) :
    ZilberPinkModularCurves.G.StabiliserLargeOrbit.c2 A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * IsogenyEstimate.k1)) := by
  have hV1 := one_le_V hV
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.c2
  have hk := kk_seventyTwo_le_pow hV hAV B
  have hk1 := one_le_orbitConstant hA1 B 72
  have hkp : ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 ≤ V ^ ((12 + 9 * (B + 4)) * IsogenyEstimate.k1) := by
    calc ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 ≤ (V ^ (12 + 9 * (B + 4))) ^ IsogenyEstimate.k1 :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have hkp1 : 1 ≤ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 := one_le_pow₀ hk1
  have h10 : (1024 : ℝ) ≤ V ^ 10 := by
    have := two_pow_le hV 10
    norm_num at this
    linarith
  have hin : 576 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * IsogenyEstimate.k1) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * IsogenyEstimate.k1)]
    have : 576 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 + 15 ≤
        1024 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 := by linarith
    refine this.trans ?_
    exact mul_le_mul h10 hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * IsogenyEstimate.k1)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hin _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem exp1_le (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2)) +
      2 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ ModularCurvesEffective.kap B := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap ModularCurvesEffective.kap IsogenyEstimate.k1
  norm_num
  nlinarith

theorem exp2_le (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * IsogenyEstimate.k1) + ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ ModularCurvesEffective.kap B := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap ModularCurvesEffective.kap IsogenyEstimate.k1
  norm_num
  nlinarith

theorem x1_final {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    ZilberPinkModularCurves.G.X1 A B d ≤ (2 * A * m) ^ ModularCurvesEffective.kap B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with hVd
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_V hV
  have hAV : A ≤ V := by nlinarith
  have hmV : (m : ℝ) ≤ V := by nlinarith
  have h1 := ZilberPinkModularCurves.G.StabiliserLargeOrbit.x1_le A (by linarith) B d hd
  have h2 := c1_le hV hA1 hAV B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ V ^ (2 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B) := by
    calc (d : ℝ) ^ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ (V ^ 2) ^ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (exp1_le B)

theorem x2_final {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ZilberPinkModularCurves.G.X2 A B d 15 ≤ (2 * A * m) ^ ModularCurvesEffective.kap B := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  set V : ℝ := 2 * A * m with hVd
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_V hV
  have hAV : A ≤ V := by nlinarith
  have hmV : (m : ℝ) ≤ V := by nlinarith
  have h1 := ZilberPinkModularCurves.G.StabiliserLargeOrbit.x2_le A (by linarith) B d hd 15 (by norm_num)
  have h2 := c2_le hV hA1 hAV B
  have hdr : (d : ℝ) ≤ V := le_trans (by exact_mod_cast hdm) hmV
  have h3 : (d : ℝ) ^ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ V ^ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (exp2_le B)

end

end ModularCurvesEffective.LargeGaloisOrbitBound

namespace ModularCurvesEffective.LargeGaloisOrbitBound

open ZilberPinkModularCurves

noncomputable section

theorem quadraticPointHeightBound_exp (hW : ModularCurvesEffective.W0) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimate.AbcPoly A B)
    (F0 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ F0) (τ0 : ℂ) (b c : ℤ) (hτ0 : τ0 ∈ UpperHalfPlaneSet₅)
    (hq : τ0 ^ 2 + (b : ℂ) * τ0 + (c : ℂ) = 0) (hj0 : modularJComplex₂ τ0 ∈ F0)
    (hsq : ∃ r ∈ F0, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
      (8 * (6 * (Module.finrank ℚ F0 : ℝ)) *
        (IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) : ℝ) ^ IsogenyEstimate.k1 + 15) ^ 4 := by
  obtain ⟨r, hrF0, hr2⟩ := hsq
  have hd0 : 1 ≤ Module.finrank ℚ F0 := Module.finrank_pos
  have hK'1 : (1 : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) : ℝ) ^ IsogenyEstimate.k1 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) by
      have := IsogenyEstimate.le_isogenyBoundConstant hA B (show 1 ≤ 6 * Module.finrank ℚ F0 by omega); omega))
  set K' : ℝ := (IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) : ℝ) ^ IsogenyEstimate.k1 with hK'
  set d0 : ℝ := (Module.finrank ℚ F0 : ℝ) with hd0r
  have hd0' : (1 : ℝ) ≤ d0 := by rw [hd0r]; exact_mod_cast hd0
  set Z : ℝ := 8 * (6 * d0) * K' + 15 with hZ
  have hZC : (15 : ℝ) ≤ Z := by nlinarith
  have hy : 0 < τ0.im := hτ0
  have hXy : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * τ0.im ^ 2 := by
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
    have hb : (b : ℝ) = -2 * τ0.re := by
      have e : ((b : ℝ) + 2 * τ0.re) * τ0.im = 0 := by linear_combination him
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * τ0.im ^ 2 := by
      push_cast
      rw [hb] at hre ⊢
      linear_combination (-4) * hre
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : (2 : ℝ) ≤ τ0.im
  · have hlog := hW.1 τ0 hY
    obtain ⟨d1, N, hd1, hN1, hNX, hXN, hcase⟩ :=
      ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators.curve_part A B hA hU F0 hF0 τ0 b c hτ0 hq hj0 r hrF0 hr2
    have hNXr : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans hN1r hNXr
    have hKK : (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators.Kc_mono_degree (by linarith) B hd1) _
    have hK0 : (0 : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 := pow_nonneg (Nat.cast_nonneg _) _
    rcases hcase with hc1 | hc2
    · have h1 : (N : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 := by exact_mod_cast hc1
      have hXN' : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast hXN
      have hZ1 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ hZ1 (by norm_num)
    · have hlogN : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := ZilberPinkModularCurves.G.LogQuarterP_holds X hX1
      have hd1K : 0 ≤ (d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 := mul_nonneg (Nat.cast_nonneg _) hK0
      have hdd : (d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [hd0r]; exact_mod_cast hd1) hKK hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans hlogN hq4) hd1K
      have hlog' : 2 * Real.pi * τ0.im - 10 ≤
          8 * ((d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans hlog hc2) h2
        linarith
      have hPZ : 8 * ((d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1) + 15 ≤ Z := by
        rw [hZ]
        linarith
      exact ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators.log_branch X τ0.im 10 _ Z 15 hy hXy hX1 hd1K hPZ (by norm_num)
        (by norm_num) hlog'
  · push Not at hY
    have h1 : X ≤ (15 : ℝ) ^ 4 := by
      rw [hXy]
      nlinarith
    calc X ≤ (15 : ℝ) ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZC 4

theorem modRel_self_explicit_bound (hW : ModularCurvesEffective.W0) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimate.AbcPoly A B)
    (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (x : ℂ) (hx : x ∈ F) (hcm : IsCMValue x) :
    ModularCurvesEffective.IsCMValueDiscriminantLe (ZilberPinkModularCurves.G.X2 A B (Module.finrank ℚ F) 15) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ ZilberPinkModularCurves.G.X2 A B (Module.finrank ℚ F) 15 ∧ ModRel N x x := by
  obtain ⟨τ, a0, b0, c0, ha0, hq0, rfl⟩ := hcm
  obtain ⟨a, b, c, ha, hp, hq⟩ := ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators.norm_quad (τ : ℂ) a0 b0 c0 ha0 hq0
  have hτ : (τ : ℂ) ∈ UpperHalfPlaneSet₅ := τ.im_pos
  have hjF : modularJComplex₂ (τ : ℂ) ∈ F := by rw [jC_coe_eq_jF]; exact hx
  obtain ⟨F', hFF', hF'fd, hdeg, hj, r, hrF, hr2⟩ :=
    ZilberPinkModularCurves.G.quadraticPointRationality_holds F hF τ a b c hτ ha hp hq hjF
  have haτ : (a : ℂ) * τ ∈ UpperHalfPlaneSet₅ := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, hrF, by rw [hr2, hD]⟩
  have hbd := quadraticPointHeightBound_exp hW A B hA hU F' hF'fd ((a : ℂ) * τ) b (a * c) haτ hq' hj hsq
  rw [hD] at hbd
  have hbd' : ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ ZilberPinkModularCurves.G.X2 A B (Module.finrank ℚ F) 15 :=
    le_trans hbd (ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators.bound_mono (by linarith) B hdeg (by norm_num))
  refine ⟨⟨τ, a, b, c, ha.ne', hq, rfl, hbd'⟩, ?_⟩
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := ZilberPinkModularCurves.J.J5_holds.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := ZilberPinkModularCurves.J.J5_holds.2.1.1 (ZilberPinkModularCurves.J.cmMat a b c κ) τ τ hτ hM
  rw [ZilberPinkModularCurves.J.MatrixRelationBasics.cont_prim hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [jC_coe_eq_jF] at hrel
  set g := (ZilberPinkModularCurves.J.cmMat a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have hgN : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [hgN]
  have hhi' : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans hhi' hbd'

end

end ModularCurvesEffective.LargeGaloisOrbitBound

namespace ModularCurvesEffective.LargeGaloisOrbitBound

noncomputable section

theorem isCMValueDiscriminantLe_mono {X Y : ℝ} {x : ℂ} (h : ModularCurvesEffective.IsCMValueDiscriminantLe X x) (hXY : X ≤ Y) : ModularCurvesEffective.IsCMValueDiscriminantLe Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

open Polynomial IntermediateField ZilberPinkModularCurves ZilberPinkModularCurves.C in
theorem level_le_pow_of_not_isCM (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimate.AbcPoly A B) (r : ℕ) (t : Fin r → ℂ)
    (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x y : ℂ) (N : ℕ) (hxa : IsAlgebraic (RationalAdjoinTuple t) x)
    (hya : IsAlgebraic (RationalAdjoinTuple t) y) (hdx : (minpoly (RationalAdjoinTuple t) x).natDegree ≤ m)
    (hdy : (minpoly (RationalAdjoinTuple t) y).natDegree ≤ m) (hncm : ¬ IsCMValue x) (hmod : ModRel N x y) :
    (N : ℝ) ≤ (2 * A * m) ^ ModularCurvesEffective.kap B := by
  classical
  have hBm : BoundedDegreeCMValuesFinite := Bm_of_largeOrbit ZilberPinkModularCurves.G.largeGaloisOrbits_holds
  have hC3 : C3 := C3_holds
  have hC4 : C4 := C4_holds
  have hG0 : G0 := G0_holds
  have hG1b : ZilberPinkModularCurves.G.G1b := ZilberPinkModularCurves.G.modularRelTransport_holds
  have hIsCMIffModularRelSelf : ZilberPinkModularCurves.J.IsCMIffModularRelSelf := ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds
  have hfin := hBm A B hA hU m
  let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
  have hbx : aeval x b ≠ 0 := by
    simp only [b, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro c' hc' h0
    rw [Set.Finite.mem_toFinset] at hc'
    exact hncm (FieldTowerAndLegendreCurveLemmas.conj_cm hG0 hG1b hIsCMIffModularRelSelf c' x hc'.1 (FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure c' hc'.2.1) h0)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd hmod (not_modRel_zero _ _)
    · exact h0
  obtain ⟨q, Ψ, hΨ⟩ := hC3 N hN
  have hxy := (hΨ x y).1 hmod
  obtain ⟨a, x', y', hbx', hdx', hdy', hP⟩ := hC4 r t ht m x y hxa hya hdx hdy b hbx
  have hmod' : ModRel N (x' : ℂ) (y' : ℂ) := by
    refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
    have h1 := hP (FieldTowerAndLegendreCurveLemmas.toMv (Ψ j)) (by
      rw [FieldTowerAndLegendreCurveLemmas.aeval_toMv]
      simpa using hxy j)
    rw [FieldTowerAndLegendreCurveLemmas.aeval_toMv] at h1
    simpa using h1
  have hncm' : ¬ IsCMValue (x' : ℂ) := by
    intro hcm
    apply hbx'
    simp only [b, map_prod]
    refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
    rw [Set.Finite.mem_toFinset]
    exact ⟨hcm, x'.2, hdx'⟩
  have hix := FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure (x' : ℂ) x'.2
  have hiy := FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure (y' : ℂ) y'.2
  have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
  have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hiy
  have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
  have hbound := ZilberPinkModularCurves.G.levelBound_holds A B hA hU (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hncm' hmod'
  have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
    refine (finrank_sup_le _ _).trans ?_
    rw [adjoin.finrank hix, adjoin.finrank hiy]
    exact Nat.mul_le_mul hdx' hdy'
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
  exact hbound.trans (x1_final hA B _ m hpos hfr)

open Polynomial IntermediateField ZilberPinkModularCurves ZilberPinkModularCurves.C in
theorem cm (hW : ModularCurvesEffective.W0) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimate.AbcPoly A B) (r : ℕ)
    (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x : ℂ)
    (hdx : (minpoly (RationalAdjoinTuple t) x).natDegree ≤ m) (hcm : IsCMValue x) :
    ModularCurvesEffective.IsCMValueDiscriminantLe ((2 * A * m) ^ ModularCurvesEffective.kap B) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ ModularCurvesEffective.kap B ∧ ModRel N x x := by
  obtain ⟨N0, hN0, hm0⟩ := (ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds x).1 hcm
  have hxQb : x ∈ algebraicClosure ℚ ℂ := modularRelSelfAlgebraic_holds N0 hN0 x hm0
  have hdq := algebraicDegreeSpecialisation_of_specialisation C4_holds r t ht m x hxQb hdx
  have hix := FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure x hxQb
  have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
  obtain ⟨hC, N, hN2, hNb, hmN⟩ := modRel_self_explicit_bound hW A B hA hU ℚ⟮x⟯ hfd x (mem_adjoin_simple_self ℚ x) hcm
  have hd1 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
  have hX := x2_final hA B (Module.finrank ℚ ℚ⟮x⟯) m (by rw [adjoin.finrank hix]; exact hd1)
    (by rw [adjoin.finrank hix]; exact hdq)
  exact ⟨isCMValueDiscriminantLe_mono hC hX, N, hN2, hNb.trans hX, hmN⟩

end

end ModularCurvesEffective.LargeGaloisOrbitBound

namespace ModularCurvesEffective

theorem largeGaloisOrbitBound_of (hW : W0) : LargeGaloisOrbitBound := by
  intro A B hA hU r t ht m
  refine ⟨fun x y N hxa hya hdx hdy hncm hmod =>
    ModularCurvesEffective.LargeGaloisOrbitBound.level_le_pow_of_not_isCM A B hA hU r t ht m x y N hxa hya hdx hdy hncm hmod, ?_⟩
  intro x _ hdx hcm
  exact ModularCurvesEffective.LargeGaloisOrbitBound.cm hW A B hA hU r t ht m x hdx hcm

end ModularCurvesEffective
