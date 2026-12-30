import Mathlib
import Gln.AbelianVarieties.IsogenyEstimate.Velu.VeluHeight
import Gln.AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import Gln.AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part02
import Gln.AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence
import Gln.AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfPoint
import Gln.AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import Gln.AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence
import Gln.ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import Gln.ZilberPink.ModularCurves.GaloisOrbits.InvariantsAlgebraic
import Gln.ZilberPink.ModularCurves.GaloisOrbits.LegendreParameter
import Gln.ZilberPink.Modular.ModularTorusHeights.Statement
import Gln.ZilberPink.Modular.ModularTorusHeights.HeightLemmas
import Gln.ZilberPink.Modular.ModularTorusHeights.HeightMul

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights.H2Isogeny

open Polynomial WeierstrassCurve.Affine IntermediateField

noncomputable section

theorem logHeight_oneVelu_entry_le {F : Type} [Field F] [NumberField F] [DecidableEq F] (l : F)
    (C : AddSubgroup (IsogenyEstimate.Leg l).toAffine.Point) (i : Fin 6) :
    Height.logHeight₁ (IsogenyEstimate.V.oneVelu l C i) ≤ Height.logHeight (IsogenyEstimate.V.oneVelu l C) := by
  rw [Height.logHeight₁_eq_logHeight]
  have e : ![IsogenyEstimate.V.oneVelu l C i, 1] = IsogenyEstimate.V.oneVelu l C ∘ ![i, 0] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact Height.logHeight_comp_le _ _

theorem logHeight_cube_div_cube_sub_sq_le {F : Type} [Field F] [NumberField F] (q r : F) :
    Height.logHeight₁ (q ^ 3 / (q ^ 3 - r ^ 2)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 + 6 * Height.logHeight₁ q +
        2 * Height.logHeight₁ r := by
  rw [div_eq_mul_inv]
  have h1 := Height.logHeight₁_mul_le (q ^ 3) (q ^ 3 - r ^ 2)⁻¹
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow] at h1
  have h2 := Height.logHeight₁_sub_le (q ^ 3) (r ^ 2)
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at h2
  have hw : (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  rw [hw] at h2
  push_cast at h1 h2
  linarith

theorem g_coeff {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om] (l : Om)
    (C : AddSubgroup (IsogenyEstimate.Leg l).toAffine.Point) :
    (IsogenyEstimate.g l C).coeff 1 = l - 5 * IsogenyEstimate.t1 l C ∧
      (IsogenyEstimate.g l C).coeff 0 = -4 * IsogenyEstimate.a2 l * IsogenyEstimate.t1 l C - 7 * IsogenyEstimate.t2 l C := by
  constructor <;> simp [IsogenyEstimate.g, coeff_X, coeff_C, coeff_X_pow]

theorem leg_map' {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (IsogenyEstimate.Leg l).map φ = IsogenyEstimate.Leg (φ l) := by
  ext <;> simp [IsogenyEstimate.Leg, IsogenyEstimate.a2]

theorem core (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (l0 : F)
    (hl0 : algebraMap F ℂ l0 ≠ 0) (hl1 : algebraMap F ℂ l0 ≠ 1) (L : PeriodPair)
    (hc : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 (algebraMap F ℂ l0)) = IsogenyEstimate.f (algebraMap F ℂ l0))
    (w : ℂ) (N : ℕ) (hN : 0 < N) (hNw : (N : ℂ) * w ∈ L.lattice)
    (hmin : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : ZilberPinkModularCurves.G.IsLatticeAdjoin L L' w)
    (T0 : (IsogenyEstimate.Leg l0).toAffine.Point)
    (hT0 : ∀ m : (IsogenyEstimate.Leg l0).toAffine.Point →+ (IsogenyEstimate.Leg (algebraMap F ℂ l0)).toAffine.Point,
      (∀ (x y : F) (h : (IsogenyEstimate.Leg l0).toAffine.Nonsingular x y),
        ∃ h' : (IsogenyEstimate.Leg (algebraMap F ℂ l0)).toAffine.Nonsingular (algebraMap F ℂ x)
          (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
      m T0 = ZilberPinkModularCurves.G.psiL L (algebraMap F ℂ l0) w) :
    IsogenyEstimate.hgt (ZilberPinkModularCurves.P.latticeJInvariant L') ≤ IsogenyEstimate.hgt (1728 : ℂ) + Real.log 2 +
      8 * (5 * IsogenyEstimate.hgt (algebraMap F ℂ l0) + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have : NumberField F := {}
  set ι := algebraMap F ℂ with hιdef
  obtain ⟨m, hminj, hmsome⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom F ℂ ι l0
  have hmT := hT0 m hmsome
  have hao : addOrderOf (ZilberPinkModularCurves.G.psiL L (ι l0) w) = N := by
    refine (addOrderOf_eq_iff hN).2
      ⟨(ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.psi_nsmul (ι l0) L hc w N).1 hNw, fun k hk hk0 h => ?_⟩
    exact absurd (hmin k hk0 ((ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.psi_nsmul (ι l0) L hc w k).2 h)) (not_le.2 hk)
  have hao0 : addOrderOf T0 = N := by
    rw [← addOrderOf_injective m hminj, hmT, hao]
  have hfin0 : IsOfFinAddOrder T0 := addOrderOf_pos_iff.1 (hao0 ▸ hN)
  have : Finite (AddSubgroup.zmultiples T0) := hfin0.finite_zmultiples
  have hord : IsogenyEstimate.ord l0 (AddSubgroup.zmultiples T0) = N := by
    unfold IsogenyEstimate.ord
    rw [Nat.card_zmultiples, hao0]
  have hv := (IsogenyEstimate.F.veluDataCommutesFieldMap_holds F ℂ ι l0 m hmsome (AddSubgroup.zmultiples T0)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, hmT] at hv
  have hLL' : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := IsogenyEstimate.TranscendenceArgument.U3c_holds (ι l0) L L' hc hLL'
  rw [ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.image_adjoin_eq_zmultiples (ι l0) L L' hc w hL'] at h1
  have hcub : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L' (IsogenyEstimate.a2 (ι l0)) = (IsogenyEstimate.g l0 (AddSubgroup.zmultiples T0)).map ι := by
    rw [h1]
    convert hv using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) hcub
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) hcub
  simp only [coeff_map, (ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.cub_coeff_one_and_coeff_zero L' _).1, (ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.cub_coeff_one_and_coeff_zero L' _).2] at c1 c0
  have ha : IsogenyEstimate.a2 (ι l0) = ι (IsogenyEstimate.a2 l0) := by simp [IsogenyEstimate.a2]
  rw [ha] at c1 c0
  set C0 := AddSubgroup.zmultiples T0 with hC0
  obtain ⟨e1, e0⟩ := g_coeff l0 C0
  rw [e1] at c1
  rw [e0] at c0
  set A := IsogenyEstimate.a2 l0
  set t1 := IsogenyEstimate.t1 l0 C0
  set t2 := IsogenyEstimate.t2 l0 C0
  set G2 : F := 4 * (A ^ 2 / 3 - (l0 - 5 * t1)) with hG2
  set G3 : F := 4 * (A ^ 3 / 27 - 4 * (A ^ 2 / 3 - (l0 - 5 * t1)) * A / 12 -
    (-4 * A * t1 - 7 * t2)) with hG3
  simp only [map_mul, map_sub, map_neg, map_ofNat] at c1 c0
  have hg2 : L'.g₂ = ι G2 := by
    simp only [hG2, map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι G3 := by
    simp only [hG3, map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_neg]
    linear_combination (-4) * c0 + (4 * ι A / 3) * c1
  have hnF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  set q := IsogenyEstimate.Q l0 C0 with hq
  set r := IsogenyEstimate.R l0 C0 with hr
  have hq' : G2 = 12 * (N : F) ^ 2 * q := by
    rw [hq, IsogenyEstimate.Q, hord, hG2]
    field_simp
    ring
  have hr' : G3 = -8 * (N : F) ^ 3 * r := by
    rw [hr, IsogenyEstimate.R, hord, hG3]
    field_simp
    ring
  have hjF : ZilberPinkModularCurves.P.latticeJInvariant L' = 1728 * ι (q ^ 3 / (q ^ 3 - r ^ 2)) := by
    have e : 1728 * G2 ^ 3 / (G2 ^ 3 - 27 * G3 ^ 2) = 1728 * (q ^ 3 / (q ^ 3 - r ^ 2)) := by
      rw [hq', hr']
      have hk : (1728 * (N : F) ^ 6 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hnF)
      rw [show 1728 * (12 * (N : F) ^ 2 * q) ^ 3 = 1728 * ((1728 * (N : F) ^ 6) * q ^ 3) by ring,
        show (12 * (N : F) ^ 2 * q) ^ 3 - 27 * (-8 * (N : F) ^ 3 * r) ^ 2 =
          (1728 * (N : F) ^ 6) * (q ^ 3 - r ^ 2) by ring, mul_div_assoc,
        mul_div_mul_left _ _ hk]
    unfold ZilberPinkModularCurves.P.latticeJInvariant
    rw [hg2, hg3]
    have e' : ι (1728 * G2 ^ 3 / (G2 ^ 3 - 27 * G3 ^ 2)) =
        1728 * ι G2 ^ 3 / (ι G2 ^ 3 - 27 * ι G3 ^ 2) := by
      simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    rw [← e', e, map_mul, map_ofNat]
  have hl0F : l0 ≠ 0 := fun h => hl0 (by rw [h, map_zero])
  have hl1F : l0 ≠ 1 := fun h => hl1 (by rw [h, map_one])
  have hV := IsogenyEstimate.V.velu_height_bound F l0 hl0F hl1F C0
  rw [hord] at hV
  have hq4 := logHeight_oneVelu_entry_le l0 C0 4
  have hr5 := logHeight_oneVelu_entry_le l0 C0 5
  have hq4' : Height.logHeight₁ q ≤ Height.logHeight (IsogenyEstimate.V.oneVelu l0 C0) := hq4
  have hr5' : Height.logHeight₁ r ≤ Height.logHeight (IsogenyEstimate.V.oneVelu l0 C0) := hr5
  have hz := logHeight_cube_div_cube_sub_sq_le q r
  have hd := ZilberPinkModular.MixedModularTorusHeights.H0Rest.finrank_pos_real F
  have hhz : IsogenyEstimate.hgt (ι (q ^ 3 / (q ^ 3 - r ^ 2))) ≤
      Real.log 2 + 8 * (5 * IsogenyEstimate.hgt (ι l0) + 25 * Real.log (6 * (N : ℝ))) := by
    rw [ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_algebraMap_eq_logHeight_div_finrank F, IsogenyEstimate.G.htBridge_hb2 F ℂ ι l0]
    rw [div_le_iff₀ hd] at hV ⊢
    nlinarith
  have halg : IsAlgebraic ℚ (ι (q ^ 3 / (q ^ 3 - r ^ 2))) := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (q ^ 3 / (q ^ 3 - r ^ 2))
    exact IntermediateField.isAlgebraic_iff.mp h
  have h1728 : IsAlgebraic ℚ (1728 : ℂ) := isAlgebraic_natCast 1728
  rw [hjF]
  have hm := ZilberPinkModular.MixedModularTorusHeights.heightMulLe_holds _ _ h1728 halg
  linarith

theorem bound_alg (l : ℂ) (hl : IsAlgebraic ℚ l) (hl0 : l ≠ 0) (hl1 : l ≠ 1) (L : PeriodPair)
    (hc : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l)
    (w : ℂ) (N : ℕ) (hN : 0 < N) (hNw : (N : ℂ) * w ∈ L.lattice)
    (hmin : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : ZilberPinkModularCurves.G.IsLatticeAdjoin L L' w) :
    IsogenyEstimate.hgt (ZilberPinkModularCurves.P.latticeJInvariant L') ≤ IsogenyEstimate.hgt (1728 : ℂ) + Real.log 2 +
      8 * (5 * IsogenyEstimate.hgt l + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have hfin := ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.fin_psi l L hc w N hN hNw
  obtain ⟨S, hS, hSl, hSpt⟩ : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ l ∈ S ∧
      ∀ (x y : ℂ) (h : (IsogenyEstimate.Leg l).toAffine.Nonsingular x y),
        ZilberPinkModularCurves.G.psiL L l w = .some x y h → x ∈ S ∧ y ∈ S := by
    cases hT : ZilberPinkModularCurves.G.psiL L l w with
    | zero =>
      refine ⟨{l}, by simpa using hl, by simp, fun x y h e => ?_⟩
      cases e
    | some x y h =>
      have hord : addOrderOf (Point.some x y h : (IsogenyEstimate.Leg l).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := IsogenyEstimate.TranscendenceArgument.U4c_holds l hl x y h hord
      refine ⟨{l, x, y}, ?_, by simp, fun x' y' h' e => ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hl
        · exact hx
        · exact hy
      · cases e
        simp
  obtain ⟨F, hF, hm⟩ := ZilberPinkModular.MixedModularTorusHeights.H0Rest.exists_nf S hS
  obtain ⟨l0, rfl⟩ : ∃ l0 : F, algebraMap F ℂ l0 = l := ⟨⟨l, hm l hSl⟩, rfl⟩
  have hT0 : ∃ T0 : (IsogenyEstimate.Leg l0).toAffine.Point,
      ∀ m : (IsogenyEstimate.Leg l0).toAffine.Point →+ (IsogenyEstimate.Leg (algebraMap F ℂ l0)).toAffine.Point,
        (∀ (x y : F) (h : (IsogenyEstimate.Leg l0).toAffine.Nonsingular x y),
          ∃ h' : (IsogenyEstimate.Leg (algebraMap F ℂ l0)).toAffine.Nonsingular (algebraMap F ℂ x)
            (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
        m T0 = ZilberPinkModularCurves.G.psiL L (algebraMap F ℂ l0) w := by
    cases hT : ZilberPinkModularCurves.G.psiL L (algebraMap F ℂ l0) w with
    | zero => exact ⟨0, fun m _ => map_zero m⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := hSpt x y h hT
      obtain ⟨x0, rfl⟩ : ∃ x0 : F, algebraMap F ℂ x0 = x := ⟨⟨x, hm x hx⟩, rfl⟩
      obtain ⟨y0, rfl⟩ : ∃ y0 : F, algebraMap F ℂ y0 = y := ⟨⟨y, hm y hy⟩, rfl⟩
      have h0 : (IsogenyEstimate.Leg l0).toAffine.Nonsingular x0 y0 := by
        refine (WeierstrassCurve.Affine.map_nonsingular (IsogenyEstimate.Leg l0).toAffine
          (algebraMap F ℂ).injective x0 y0).1 ?_
        convert h using 2
        exact leg_map' (algebraMap F ℂ) l0
      refine ⟨.some x0 y0 h0, fun m hms => ?_⟩
      obtain ⟨h', e⟩ := hms x0 y0 h0
      rw [e]
  obtain ⟨T0, hT0⟩ := hT0
  exact core F l0 hl0 hl1 L hc w N hN hNw hmin L' hL' T0 hT0

def legendreJNumerator : ℤ[X] := 256 * (X ^ 2 - X + 1) ^ 3

def legendreJDenominator : ℤ[X] := X ^ 2 * (X - 1) ^ 2

theorem leg_height : ∃ c : ℝ, ∀ x l : ℂ, IsAlgebraic ℚ x →
    256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) → IsogenyEstimate.hgt l ≤ 7 * IsogenyEstimate.hgt x + c := by
  refine ⟨(∑ i ∈ Finset.range 7, (Real.log 2 + IsogenyEstimate.hgt ((legendreJNumerator.coeff i : ℤ) : ℂ) +
    IsogenyEstimate.hgt (-((legendreJDenominator.coeff i : ℤ) : ℂ)))) + Real.log 6, ?_⟩
  intro x l hx he
  set f : ℂ[X] := legendreJNumerator.map (Int.castRingHom ℂ) - C x * legendreJDenominator.map (Int.castRingHom ℂ) with hf
  have hcoeff : ∀ i, f.coeff i = ((legendreJNumerator.coeff i : ℤ) : ℂ) + x * (-((legendreJDenominator.coeff i : ℤ) : ℂ)) := by
    intro i
    simp only [hf, coeff_sub, coeff_C_mul, coeff_map, eq_intCast]
    ring
  have hAi : ∀ i, IsAlgebraic ℚ ((legendreJNumerator.coeff i : ℤ) : ℂ) := fun i => isAlgebraic_intCast _
  have hBi : ∀ i, IsAlgebraic ℚ (-((legendreJDenominator.coeff i : ℤ) : ℂ)) := fun i => (isAlgebraic_intCast _).neg
  have halgc : ∀ i, IsAlgebraic ℚ (f.coeff i) := by
    intro i
    rw [hcoeff]
    exact (hAi i).add (hx.mul (hBi i))
  have hev0 : f.eval 0 = 256 := by
    simp [hf, legendreJNumerator, legendreJDenominator]
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, eval_zero] at hev0
    norm_num at hev0
  have hevl : f.eval l = 0 := by
    simp only [hf, legendreJNumerator, legendreJDenominator, eval_sub, eval_mul, eval_C, eval_map, eval₂_mul, eval₂_pow,
      eval₂_add, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    linear_combination he
  have hA : legendreJNumerator.natDegree ≤ 6 := by
    unfold legendreJNumerator
    compute_degree
  have hB : legendreJDenominator.natDegree ≤ 6 := by
    unfold legendreJDenominator
    compute_degree
    norm_num
  have hdeg : f.natDegree ≤ 6 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hA)
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hB)))
  have hroot := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_root_le_sum_coeff f hf0 halgc l hevl
  have hterm : ∀ i, IsogenyEstimate.hgt (f.coeff i) ≤ IsogenyEstimate.hgt x + (Real.log 2 +
      IsogenyEstimate.hgt ((legendreJNumerator.coeff i : ℤ) : ℂ) + IsogenyEstimate.hgt (-((legendreJDenominator.coeff i : ℤ) : ℂ))) := by
    intro i
    rw [hcoeff]
    have h1 := ZilberPinkModular.MixedModularTorusHeights.heightAddLe_holds _ _ (hAi i) (hx.mul (hBi i))
    have h2 := ZilberPinkModular.MixedModularTorusHeights.heightMulLe_holds _ _ hx (hBi i)
    linarith
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), IsogenyEstimate.hgt (f.coeff i) ≤
      ∑ i ∈ Finset.range 7, IsogenyEstimate.hgt (f.coeff i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic _ (halgc i))
  have hsum2 := Finset.sum_le_sum (s := Finset.range 7) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum2
  have hlog : Real.log (f.natDegree : ℝ) ≤ Real.log 6 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hdeg)
  push_cast at hsum2
  linarith

end

end ZilberPinkModular.MixedModularTorusHeights.H2Isogeny

namespace ZilberPinkModular.MixedModularTorusHeights

theorem H2_holds : ZilberPinkModular.MixedModularTorusHeights.H2 := by
  obtain ⟨c1, hc1⟩ := ZilberPinkModular.MixedModularTorusHeights.H2Isogeny.leg_height
  set c0 := IsogenyEstimate.hgt (1728 : ℂ) + Real.log 2 + 40 * c1 + 200 * Real.log 6 with hc0
  refine ⟨280 + |c0|, by positivity, ?_⟩
  rintro N x y ⟨τ, τ', hτ', rfl, rfl⟩ hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨F0, hF0, hm0⟩ := ZilberPinkModular.MixedModularTorusHeights.H0Rest.exists_nf {ZilberPinkModularCurves.modularJ τ} (by simpa using hx)
  obtain ⟨l, hl0, hl1, hlj, F', -, hlF', hF', -⟩ :=
    ZilberPinkModularCurves.G.legendreParameterDegree_holds F0 hF0 (ZilberPinkModularCurves.modularJ τ) (hm0 _ (by simp))
  have hlalg : IsAlgebraic ℚ l := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨l, hlF'⟩ : F')
    exact IntermediateField.isAlgebraic_iff.mp h
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = ZilberPinkModularCurves.modularJ τ * (l ^ 2 * (l - 1) ^ 2) := by
    rw [ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.leg_j] at hlj
    have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hl0) (pow_ne_zero _ (sub_ne_zero.mpr hl1))
    rw [← hlj, div_mul_cancel₀ _ hd]
  obtain ⟨L, -, hc⟩ := IsogenyEstimate.TranscendenceArgument.legendreUniformisation_holds l hl0 hl1
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : ZilberPinkModularCurves.P.latticeJInvariant (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ) = ZilberPinkModularCurves.modularJ τ := by
    rw [ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.latticeJ_mkPair, div_one, ZilberPinkModularCurves.jC_coe_eq_jF]
  have hjL : ZilberPinkModularCurves.P.latticeJInvariant L = ZilberPinkModularCurves.modularJ τ := (ZilberPinkModularCurves.J.latticeJInvariant_holds.2.1 L l hc).trans hlj
  obtain ⟨s, hs, hLs⟩ := ZilberPinkModularCurves.J.latticeJInvariant_holds.2.2 _ L (hj0.trans hjL.symm)
  have memL : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ).lattice : Set ℂ) := by
      rw [hLs]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s hNc
  have hNw : (N : ℂ) * (s / N) ∈ L.lattice := (memL _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have hmin : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk hkw
    obtain ⟨m, n, e⟩ := (memL _).1 hkw
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have e3 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := ZilberPinkModularCurves.J.InvariantsDetermineLattice.int_indep τ e3
    have hk' : (k : ℤ) = N * m := by linarith
    have hNz : (0 : ℤ) < N := by exact_mod_cast hN
    have hkz : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver L (s / N) N hN hNw
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have hQL : (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (memL _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (memL _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have hjL' : ZilberPinkModularCurves.P.latticeJInvariant L' = ZilberPinkModularCurves.modularJ τ' := by
    rw [← ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.latticeJInvariant_eq_of_lattice_eq _ _ hQL, ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.latticeJ_mkPair, hq, ZilberPinkModularCurves.jC_coe_eq_jF]
  have hb := ZilberPinkModular.MixedModularTorusHeights.H2Isogeny.bound_alg l hlalg hl0 hl1 L hc (s / N) N hN hNw hmin L' hL'
  rw [hjL'] at hb
  have hlh := hc1 _ l hx he
  have hxnn := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic _ hx
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlog6 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log N :=
    Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')
  rw [hlog6] at hb
  have habs := le_abs_self c0
  have k1 : 0 ≤ |c0| * IsogenyEstimate.hgt (ZilberPinkModularCurves.modularJ τ) := mul_nonneg (abs_nonneg _) hxnn
  have k2 : 0 ≤ |c0| * Real.log (N : ℝ) := mul_nonneg (abs_nonneg _) hlogN
  have hexp : (280 + |c0|) * (IsogenyEstimate.hgt (ZilberPinkModularCurves.modularJ τ) + Real.log (N : ℝ) + 1) =
      280 * IsogenyEstimate.hgt (ZilberPinkModularCurves.modularJ τ) + 280 * Real.log (N : ℝ) + 280 + |c0| * IsogenyEstimate.hgt (ZilberPinkModularCurves.modularJ τ) +
        |c0| * Real.log (N : ℝ) + |c0| := by ring
  rw [hexp]
  linarith

end ZilberPinkModular.MixedModularTorusHeights
