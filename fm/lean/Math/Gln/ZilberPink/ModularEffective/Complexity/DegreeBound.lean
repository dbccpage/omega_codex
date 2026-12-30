import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.Modular.Reduction.AlgebraicGerms
import Gln.ZilberPink.ModularCurves.GeneralField.CoreImplication

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective ZilberPinkModular.Z.K2Algebraic
open ZilberPinkModular.Z (PointSpecialDimLe Shape mapPolysToComplex)

namespace ModularEffective.ConjugateDegreeBound

noncomputable section

theorem deg_of_poly {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have hP'0 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', hP'0, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := ZilberPinkModularCurves.C.PairConditionAndIsogenyProducts.deg_le K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') hP'0

theorem conj_acc {n : ℕ} (K0 : IntermediateField ℚ ℂ) (Gs : Finset (MvPolynomial (Fin n) K0))
    (T Cm : Finset (Fin n)) (a : Fin n → Fin n) (ε cPW : ℝ)
    (hPW : ∀ T' : ℝ, 1 ≤ T' → ∀ Sg : Finset (Fin n → ℂ),
      (∀ z ∈ Sg, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          ZilberPinkModular.MemModularRelationSet (mapPolysToComplex Gs) a Cm g z) →
      cPW * T' ^ ε < (Sg.card : ℝ) → ∃ p ∈ Sg, Acc (mapPolysToComplex Gs) a Cm p)
    (y0 : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range y0)))
    (hsh : Shape T Cm a y0) (hGs : ∀ F ∈ Gs, MvPolynomial.aeval y0 F = 0)
    (Nv : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, ZilberPinkModularCurves.ModRel (Nv i) (y0 (a i)) (y0 i)) (hCm2 : ∀ i ∈ Cm, 2 ≤ Nv i)
    (hNX : ∀ i, (Nv i : ℝ) ≤ X)
    (hineq : cPW * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range y0)) : ℝ)) :
    ∃ (σ : ℂ →ₐ[K0] ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) ∧ Acc (mapPolysToComplex Gs) a Cm p ∧
      ZilberPinkModular.modularJTuple p = fun i => σ (y0 i) := by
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
        ZilberPinkModular.MemModularRelationSet (mapPolysToComplex Gs) a Cm g z := by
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
      ?_, fun i => ⟨hzl_re _, hzl_n _, hzl_im _, ?_, heqR i, fun hi => ⟨hsh.2.1 i hi, ?_⟩⟩⟩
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
  obtain ⟨p, hp, hacc⟩ := hPW _ hT1 Sg hprem hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hp
  obtain ⟨σ, hσ⟩ := hext ι
  refine ⟨σ, p, fun i => ?_, hacc, ?_⟩
  · rw [← hι]; exact hzl_im _
  · rw [← hι, hjz, hσ]

theorem rpow_key (M : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hM : 0 ≤ M) :
    (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 2 * Real.sqrt M := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hκ0 : (κ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e1 : (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) =
      (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) * Real.sqrt M := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast M (κ * 2),
      ← Real.rpow_mul hM, Real.sqrt_eq_rpow,
      show ((κ * 2 : ℕ) : ℝ) * (1 / ((4 * κ : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp; ring]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 10 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))
    _ ≤ 16 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem ineq_final (A D c d : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (hd : 8 * A * D * c ^ 2 < d) :
    c * (10 * ((2 * A * (D * d)) ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) < d := by
  have h8 : 0 ≤ 8 * A * D * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg c)
  have hd0 : 0 < d := lt_of_le_of_lt h8 hd
  have hM : 0 ≤ 2 * A * (D * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by linarith) hd0.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (rpow_key _ κ hκ hM) hc) ?_
  have hs := Real.sq_sqrt hM
  have h2 : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 < d ^ 2 := by
    have e : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 = 4 * c ^ 2 * (2 * A * (D * d)) := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]; nlinarith [mul_lt_mul_of_pos_right hd hd0]
  exact lt_of_pow_lt_pow_left₀ 2 hd0.le h2

theorem k2_main (hLOK : ModularCurvesEffective.LargeGaloisOrbitBound) : K2 := by
  intro A B ν n δ D r K x Gs hH hFG hδ halg hsp hrn hGs
  classical
  obtain ⟨rt, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have memK : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  obtain ⟨⟨T, Cm, a⟩, hTr0, hsh⟩ := shape_exists x r hsp
  have hTr : T.card ≤ r := hTr0
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      obtain ⟨i, rfl⟩ := hy; exact (halg i).isIntegral
  have hd1 : 0 < Module.finrank K (IntermediateField.adjoin K (Set.range x)) := Module.finrank_pos
  have hD1 : 0 < D := lt_of_lt_of_le Module.finrank_pos hrank
  set d := Module.finrank K (IntermediateField.adjoin K (Set.range x)) with hd
  have hdeg : ∀ i, IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) (x i) ∧ (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) (x i)).natDegree ≤ D * d := by
    intro i
    have hxi : x i ∈ IntermediateField.adjoin K (Set.range x) :=
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    have hint : IsIntegral K (x i) := (halg i).isIntegral
    obtain ⟨h1, h2⟩ := deg_of_poly K₀ (x i) ((minpoly K (x i)).map (algebraMap K ℂ))
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
      (fun j => by rw [Polynomial.coeff_map]; exact memK _ ((minpoly K (x i)).coeff j).2)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K (x i))
    refine ⟨h1, h2.trans (Nat.mul_le_mul hrank ?_)⟩
    have e : minpoly K (x i) =
        minpoly K (⟨x i, hxi⟩ : IntermediateField.adjoin K (Set.range x)) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K (Set.range x)) ℂ).injective ⟨x i, hxi⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective, e]
    haveI : Module.Free K (IntermediateField.adjoin K (Set.range x)) := Module.Free.of_divisionRing _ _
    exact minpoly.natDegree_le _
  have hL := hLOK (A : ℝ) B (by exact_mod_cast hH.one) hH.abc rt t ht (D * d)
  have hsh' := hsh
  obtain ⟨hCmiff, hCmfix, -, hoff⟩ := hsh'
  have hN : ∀ i, ∃ N : ℕ, ZilberPinkModularCurves.ModRel N (x (a i)) (x i) ∧ (i ∈ Cm → 2 ≤ N) ∧
      (N : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ kap B := by
    intro i
    by_cases hi : i ∈ Cm
    · have hai : a i = i := hCmfix i hi
      obtain ⟨N, hN2, hNb, hNm⟩ := (hL.2 (x i) (hdeg i).1 (hdeg i).2 ((hCmiff i).1 hi)).2
      exact ⟨N, by rw [hai]; exact hNm, fun _ => hN2, hNb⟩
    · obtain ⟨-, hac, N, hNr⟩ := hoff i hi
      have hncm : ¬ ZilberPinkModularCurves.IsCMValue (x (a i)) := fun h => hac ((hCmiff (a i)).2 h)
      exact ⟨N, hNr, fun h => absurd h hi,
        hL.1 _ _ N (hdeg (a i)).1 (hdeg i).1 (hdeg (a i)).2 (hdeg i).2 hncm hNr⟩
  choose Nv hNv1 hNv2 hNv3 using hN
  obtain ⟨i0, -, hi0⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hH.one
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hk1 : 1 ≤ kap B := Nat.one_le_iff_ne_zero.2 (by unfold ModularCurvesEffective.kap; positivity)
  have hDd : (1 : ℝ) ≤ ((D * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1 : (1 : ℝ) ≤ 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) := by nlinarith
  by_cases hsmall : (d : ℝ) ≤ 8 * (A : ℝ) * (D : ℝ) * ((ν δ : ℕ) : ℝ) ^ 2
  · left
    refine ⟨a i0, i0, Nv i0, ?_, hNv1 i0, fun h => ?_⟩
    · have h1 : 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) ≤ (((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsmall
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith) : (0 : ℝ) ≤ 2 * A * D)
        push_cast; nlinarith [this]
      have h2 : (Nv i0 : ℝ) ≤ (((4 * A * D * ν δ) ^ (2 * kap B) : ℕ) : ℝ) := by
        calc (Nv i0 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ kap B := hNv3 i0
          _ ≤ ((((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2) ^ kap B := pow_le_pow_left₀ (by linarith) h1 _
          _ = (((4 * A * D * ν δ) ^ (2 * kap B) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; ring
      exact_mod_cast h2
    · by_cases hi : i0 ∈ Cm
      · exact hNv2 i0 hi
      · exact absurd (by rw [← h]; exact (hoff i0 hi).1) hi0
  · right
    push_neg at hsmall
    have hdegGs : ∀ G ∈ mapPolysToComplex Gs, G.totalDegree ≤ δ := by
      intro G hG
      simp only [ZilberPinkModular.Z.mapPolysToComplex, Finset.mem_image] at hG
      obtain ⟨G0, hG0, rfl⟩ := hG
      have h1 : (MvPolynomial.map (algebraMap K ℂ) G0).totalDegree ≤ G0.totalDegree := by
        simp only [MvPolynomial.totalDegree]
        exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      exact h1.trans (hGs G0 hG0).1
    have hPW : ∀ T' : ℝ, 1 ≤ T' → ∀ Sg : Finset (Fin n → ℂ),
        (∀ z ∈ Sg, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
            ZilberPinkModular.MemModularRelationSet (mapPolysToComplex Gs) a Cm g z) →
        (ν δ : ℝ) * T' ^ ((1 : ℝ) / ((4 * kap B : ℕ) : ℝ)) < (Sg.card : ℝ) →
          ∃ p ∈ Sg, Acc (mapPolysToComplex Gs) a Cm p :=
      fun T' hT' Sg hSg hlt => hH.pw n le_rfl δ (mapPolysToComplex Gs) a Cm T' Sg hdegGs hT' hSg hlt
    have hX : (1 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ kap B := one_le_pow₀ hM1
    have hineq : (ν δ : ℝ) * (10 * ((2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ kap B) ^ 2) ^
        ((1 : ℝ) / ((4 * kap B : ℕ) : ℝ)) < (d : ℝ) := by
      have := ineq_final (A : ℝ) (D : ℝ) (ν δ : ℝ) (d : ℝ) (kap B) hk1 hA1 hD1' (Nat.cast_nonneg _) hsmall
      rw [Nat.cast_mul]; exact this
    obtain ⟨σ, p, hpim, hacc, hjp⟩ := conj_acc K Gs T Cm a _ _ hPW x hfd hsh
      (fun F hF => (hGs F hF).2) Nv _ hX hNv1 hNv2 hNv3 hineq
    exact ⟨σ, T, Cm, a, p, hTr, hsh, hpim, hacc, hjp⟩

end

end ModularEffective.ConjugateDegreeBound

namespace ModularEffective

theorem k2_holds : ModularCurvesEffective.MatrixEntryBound → ModularCurvesEffective.LargeGaloisOrbitBound → K2 := fun _ h => ModularEffective.ConjugateDegreeBound.k2_main h

end ModularEffective
