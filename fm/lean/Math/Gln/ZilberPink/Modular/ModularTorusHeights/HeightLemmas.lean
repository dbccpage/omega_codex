import Mathlib
import Gln.AbelianVarieties.IsogenyEstimate.Statement
import Gln.AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence
import Gln.ZilberPink.Modular.ModularTorusHeights.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights.H0Rest

open IntermediateField Polynomial

noncomputable section

theorem height_algebraMap_eq_logHeight_div_finrank (F : IntermediateField ℚ ℂ) [NumberField F] (z : F) :
    IsogenyEstimate.hgt (algebraMap F ℂ z) = Height.logHeight₁ z / (Module.finrank ℚ F : ℝ) :=
  IsogenyEstimate.G.HeightsAndIsogenyEstimateStep.logHeight_map_eq_div_finrank (algebraMap F ℂ) z

theorem finrank_pos_real (F : IntermediateField ℚ ℂ) [NumberField F] :
    (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
  exact_mod_cast Module.finrank_pos

theorem totalWeight_eq_real (F : IntermediateField ℚ ℂ) [NumberField F] :
    (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
  exact_mod_cast NumberField.totalWeight_eq_finrank F

theorem exists_nf (T : Finset ℂ) (hT : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ ∀ z ∈ T, z ∈ F :=
  ⟨adjoin ℚ (T : Set ℂ), finiteDimensional_adjoin (fun z hz => (hT z hz).isIntegral),
    fun _ hz => subset_adjoin ℚ _ hz⟩

theorem height_nonneg_of_isAlgebraic (u : ℂ) (hu : IsAlgebraic ℚ u) : 0 ≤ IsogenyEstimate.hgt u := by
  obtain ⟨F, hF, hm⟩ := exists_nf {u} (by simpa using hu)
  have : NumberField F := {}
  have h : IsogenyEstimate.hgt u = Height.logHeight₁ (⟨u, hm u (by simp)⟩ : F) / (Module.finrank ℚ F : ℝ) :=
    height_algebraMap_eq_logHeight_div_finrank F ⟨u, hm u (by simp)⟩
  rw [h]
  exact div_nonneg (Height.zero_le_logHeight₁ _) (finrank_pos_real F).le

theorem height_sum_le_log_card_add {ι : Type*} (s : Finset ι) (x : ι → ℂ) (hx : ∀ i ∈ s, IsAlgebraic ℚ (x i)) :
    IsogenyEstimate.hgt (∑ i ∈ s, x i) ≤ Real.log (s.card : ℝ) + ∑ i ∈ s, IsogenyEstimate.hgt (x i) := by
  classical
  obtain ⟨F, hF, hm⟩ := exists_nf (s.image x) (by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hx i hi)
  have : NumberField F := {}
  have hmem : ∀ i ∈ s, x i ∈ F := fun i hi => hm _ (Finset.mem_image_of_mem x hi)
  let y : ι → F := fun i => if h : i ∈ s then ⟨x i, hmem i h⟩ else 0
  have hy : ∀ i ∈ s, algebraMap F ℂ (y i) = x i := fun i hi => by simp [y, hi]
  have hsum : algebraMap F ℂ (∑ i ∈ s, y i) = ∑ i ∈ s, x i := by
    rw [map_sum]
    exact Finset.sum_congr rfl hy
  have h0 : IsogenyEstimate.hgt (∑ i ∈ s, x i) =
      Height.logHeight₁ (∑ i ∈ s, y i) / (Module.finrank ℚ F : ℝ) := by
    rw [← hsum]
    exact height_algebraMap_eq_logHeight_div_finrank F _
  have h1 : ∀ i ∈ s, IsogenyEstimate.hgt (x i) = Height.logHeight₁ (y i) / (Module.finrank ℚ F : ℝ) := by
    intro i hi
    rw [← hy i hi]
    exact height_algebraMap_eq_logHeight_div_finrank F _
  have hd := finrank_pos_real F
  have key : Height.logHeight₁ (∑ i ∈ s, y i) ≤
      (Module.finrank ℚ F : ℝ) * Real.log (s.card : ℝ) + ∑ i ∈ s, Height.logHeight₁ (y i) := by
    have := Height.logHeight₁_sum_le s y
    rwa [totalWeight_eq_real] at this
  rw [h0, Finset.sum_congr rfl h1, ← Finset.sum_div, div_le_iff₀ hd, add_mul,
    div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log (s.card : ℝ)) (Module.finrank ℚ F : ℝ)]

theorem height_mul_le_add (u v : ℂ) (hu : IsAlgebraic ℚ u) (hv : IsAlgebraic ℚ v) :
    IsogenyEstimate.hgt (u * v) ≤ IsogenyEstimate.hgt u + IsogenyEstimate.hgt v := by
  classical
  obtain ⟨F, hF, hm⟩ := exists_nf {u, v} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hu
    · rw [Finset.mem_singleton.mp hz]; exact hv)
  have : NumberField F := {}
  let u' : F := ⟨u, hm u (by simp)⟩
  let v' : F := ⟨v, hm v (by simp)⟩
  have h1 : IsogenyEstimate.hgt u = Height.logHeight₁ u' / (Module.finrank ℚ F : ℝ) := height_algebraMap_eq_logHeight_div_finrank F u'
  have h2 : IsogenyEstimate.hgt v = Height.logHeight₁ v' / (Module.finrank ℚ F : ℝ) := height_algebraMap_eq_logHeight_div_finrank F v'
  have h3 : IsogenyEstimate.hgt (u * v) = Height.logHeight₁ (u' * v') / (Module.finrank ℚ F : ℝ) :=
    height_algebraMap_eq_logHeight_div_finrank F (u' * v')
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') (finrank_pos_real F).le

theorem height_inv_eq (u : ℂ) (hu : IsAlgebraic ℚ u) : IsogenyEstimate.hgt u⁻¹ = IsogenyEstimate.hgt u := by
  obtain ⟨F, hF, hm⟩ := exists_nf {u} (by simpa using hu)
  have : NumberField F := {}
  let u' : F := ⟨u, hm u (by simp)⟩
  have h1 : IsogenyEstimate.hgt u = Height.logHeight₁ u' / (Module.finrank ℚ F : ℝ) := height_algebraMap_eq_logHeight_div_finrank F u'
  have h2 : IsogenyEstimate.hgt u⁻¹ = Height.logHeight₁ u'⁻¹ / (Module.finrank ℚ F : ℝ) := by
    have e : algebraMap F ℂ u'⁻¹ = u⁻¹ := by rw [map_inv₀]; rfl
    rw [← e]
    exact height_algebraMap_eq_logHeight_div_finrank F u'⁻¹
  rw [h1, h2, Height.logHeight₁_inv]

theorem height_zpow_eq_abs_mul (u : ℂ) (m : ℤ) (hu : IsAlgebraic ℚ u) :
    IsogenyEstimate.hgt (u ^ m) = |(m : ℝ)| * IsogenyEstimate.hgt u := by
  obtain ⟨F, hF, hm⟩ := exists_nf {u} (by simpa using hu)
  have : NumberField F := {}
  let u' : F := ⟨u, hm u (by simp)⟩
  have h1 : IsogenyEstimate.hgt u = Height.logHeight₁ u' / (Module.finrank ℚ F : ℝ) := height_algebraMap_eq_logHeight_div_finrank F u'
  have h2 : IsogenyEstimate.hgt (u ^ m) = Height.logHeight₁ (u' ^ m) / (Module.finrank ℚ F : ℝ) := by
    have e : algebraMap F ℂ (u' ^ m) = u ^ m := by rw [map_zpow₀]; rfl
    rw [← e]
    exact height_algebraMap_eq_logHeight_div_finrank F (u' ^ m)
  have habs : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by simp
  rw [h2, h1, Height.logHeight₁_zpow, habs]
  ring

end

end ZilberPinkModular.MixedModularTorusHeights.H0Rest

namespace ZilberPinkModular.MixedModularTorusHeights

open IntermediateField Polynomial

theorem heightAddLe_holds : ZilberPinkModular.MixedModularTorusHeights.HeightAddLe := by
  intro u v hu hv
  have h := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_sum_le_log_card_add (Finset.univ : Finset (Fin 2)) ![u, v]
    (by intro i _; fin_cases i <;> simpa)
  simp [Fin.sum_univ_two] at h
  linarith

theorem heightZpowEq_holds : ZilberPinkModular.MixedModularTorusHeights.HeightZpowEq :=
  fun u m hu => ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_zpow_eq_abs_mul u m hu

theorem H0conj_holds : ZilberPinkModular.MixedModularTorusHeights.H0conj := by
  intro u hu u' hu'
  have hi : IsIntegral ℚ u := hu.isIntegral
  have : FiniteDimensional ℚ ℚ⟮u⟯ := adjoin.finiteDimensional hi
  have : NumberField ℚ⟮u⟯ := {}
  have hmem : u' ∈ (minpoly ℚ u).aroots ℂ := mem_aroots.mpr ⟨minpoly.ne_zero hi, hu'⟩
  let φ : ℚ⟮u⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hi).symm ⟨u', hmem⟩
  have hφ : φ (AdjoinSimple.gen ℚ u) = u' := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi _
  have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮u⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
  have h1 : IsogenyEstimate.hgt u = Height.logHeight₁ (AdjoinSimple.gen ℚ u) /
      (Module.finrank ℚ ℚ⟮u⟯ : ℝ) := by
    have := IsogenyEstimate.G.HeightsAndIsogenyEstimateStep.logHeight_map_eq_div_finrank (algebraMap ℚ⟮u⟯ ℂ) (AdjoinSimple.gen ℚ u)
    rwa [AdjoinSimple.algebraMap_gen] at this
  have hdeg : ((minpoly ℚ u).natDegree : ℝ) = (Module.finrank ℚ ℚ⟮u⟯ : ℝ) := by
    rw [adjoin.finrank hi]
  have hloc : Real.log ‖u'‖ ≤ Height.logHeight₁ (AdjoinSimple.gen ℚ u) := by
    rw [NumberField.logHeight₁_eq]
    let w := NumberField.InfinitePlace.mk (φ : ℚ⟮u⟯ →+* ℂ)
    have hw : w (AdjoinSimple.gen ℚ u) = ‖u'‖ := by
      rw [NumberField.InfinitePlace.apply]
      exact congrArg (fun z => ‖z‖) hφ
    have t1 : Real.log ‖u'‖ ≤ Real.posLog (w (AdjoinSimple.gen ℚ u)) := by
      rw [hw, Real.posLog_apply]
      exact le_max_right _ _
    have t2 : Real.posLog (w (AdjoinSimple.gen ℚ u)) ≤
        (w.mult : ℝ) * Real.posLog (w (AdjoinSimple.gen ℚ u)) :=
      le_mul_of_one_le_left Real.posLog_nonneg NumberField.InfinitePlace.one_le_mult
    have t3 : (w.mult : ℝ) * Real.posLog (w (AdjoinSimple.gen ℚ u)) ≤
        ∑ v : NumberField.InfinitePlace ℚ⟮u⟯, (v.mult : ℝ) * Real.posLog (v (AdjoinSimple.gen ℚ u)) :=
      Finset.single_le_sum
        (f := fun v : NumberField.InfinitePlace ℚ⟮u⟯ =>
          (v.mult : ℝ) * Real.posLog (v (AdjoinSimple.gen ℚ u)))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
    have t4 : 0 ≤ ∑ᶠ v : NumberField.FinitePlace ℚ⟮u⟯, Real.posLog (v (AdjoinSimple.gen ℚ u)) :=
      finsum_nonneg fun v => Real.posLog_nonneg
    linarith
  rw [hdeg, h1, mul_div_cancel₀ _ hd.ne']
  exact hloc

end ZilberPinkModular.MixedModularTorusHeights

namespace ZilberPinkModular.MixedModularTorusHeights.H0Rest

open IntermediateField Polynomial Height Height.AdmissibleAbsValues Function

noncomputable section

theorem hasFiniteMulSupport_iSup_nonarch {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

theorem local_root_bound {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (c : ℝ) (hc : 1 ≤ c)
    (d : ℕ) (r : Fin (d + 1) → K) (α : K)
    (h : ∑ i : Fin (d + 1), r i * α ^ (i : ℕ) = 0)
    (hs : 1 < v α → v (∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ)) ≤
      c * (⨆ i, v (r i)) * v α ^ (d - 1)) (hd : 1 ≤ d) :
    v (r (Fin.last d) * α) ≤ c * ⨆ i, v (r i) ∧ v (r (Fin.last d)) ≤ c * ⨆ i, v (r i) := by
  have hM0 : 0 ≤ ⨆ i, v (r i) := Real.iSup_nonneg_of_nonnegHomClass v _
  have hlast : v (r (Fin.last d)) ≤ ⨆ i, v (r i) := Finite.le_ciSup_of_le (Fin.last d) le_rfl
  have hcM : (⨆ i, v (r i)) ≤ c * ⨆ i, v (r i) := le_mul_of_one_le_left hM0 hc
  rcases le_or_gt (v α) 1 with hα | hα
  · have h1 : v (r (Fin.last d) * α) ≤ v (r (Fin.last d)) := by
      rw [map_mul]
      exact mul_le_of_le_one_right (v.nonneg _) hα
    exact ⟨h1.trans (hlast.trans hcM), hlast.trans hcM⟩
  · have hsplit := h
    rw [Fin.sum_univ_castSucc] at hsplit
    simp only [Fin.coe_castSucc, Fin.val_last] at hsplit
    have heq : r (Fin.last d) * α ^ d = -(∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ)) := by
      linear_combination hsplit
    have hb := hs hα
    rw [← v.map_neg, ← heq, map_mul, map_pow] at hb
    have hpos : 0 < v α ^ (d - 1) := pow_pos (by linarith) _
    have hpow : v α ^ d = v α ^ (d - 1) * v α := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow] at hb
    have hb' : (v (r (Fin.last d)) * v α) * v α ^ (d - 1) ≤ (c * ⨆ i, v (r i)) * v α ^ (d - 1) := by
      linarith
    have h2 : v (r (Fin.last d)) * v α ≤ c * ⨆ i, v (r i) := le_of_mul_le_mul_right hb' hpos
    refine ⟨by rw [map_mul]; exact h2, le_trans ?_ h2⟩
    exact le_mul_of_one_le_right (v.nonneg _) hα.le

theorem arch_sum_bound {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (d : ℕ)
    (r : Fin (d + 1) → K) (α : K) (hα : 1 < v α) :
    v (∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ)) ≤ (d : ℝ) * (⨆ i, v (r i)) * v α ^ (d - 1) := by
  calc v (∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ))
      ≤ ∑ i : Fin d, v (r (Fin.castSucc i) * α ^ (i : ℕ)) := v.sum_le _ _
    _ ≤ ∑ _i : Fin d, (⨆ i, v (r i)) * v α ^ (d - 1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_mul, map_pow]
        have hi := i.2
        exact mul_le_mul (Finite.le_ciSup_of_le (Fin.castSucc i) le_rfl)
          (pow_le_pow_right₀ hα.le (by omega)) (pow_nonneg (v.nonneg _) _)
          (Real.iSup_nonneg_of_nonnegHomClass v _)
    _ = (d : ℝ) * (⨆ i, v (r i)) * v α ^ (d - 1) := by
        simp [Finset.sum_const, mul_assoc]

theorem nonarch_sum_bound {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (d : ℕ) (hd : 1 ≤ d) (r : Fin (d + 1) → K) (α : K) (hα : 1 < v α) :
    v (∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ)) ≤ 1 * (⨆ i, v (r i)) * v α ^ (d - 1) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  refine (hv.apply_sum_le_sup hne).trans ?_
  apply Finset.sup'_le
  intro i _
  rw [one_mul, map_mul, map_pow]
  have hi := i.2
  exact mul_le_mul (Finite.le_ciSup_of_le (Fin.castSucc i) le_rfl)
    (pow_le_pow_right₀ hα.le (by omega)) (pow_nonneg (v.nonneg _) _)
    (Real.iSup_nonneg_of_nonnegHomClass v _)

theorem mulHeight₁_root_le {K : Type*} [Field K] [AdmissibleAbsValues K] (d : ℕ) (hd : 1 ≤ d)
    (r : Fin (d + 1) → K) (hr : r (Fin.last d) ≠ 0) (α : K)
    (h : ∑ i : Fin (d + 1), r i * α ^ (i : ℕ) = 0) :
    mulHeight₁ α ≤ (d : ℝ) ^ totalWeight K * mulHeight r := by
  let y : Fin 2 → K := ![r (Fin.last d) * α, r (Fin.last d)]
  have hy0 : y ≠ 0 := fun h0 => hr (by simpa [y] using congrFun h0 1)
  have hr0 : r ≠ 0 := fun h0 => hr (by simp [h0])
  have hyα : mulHeight₁ α = mulHeight y := by
    rw [mulHeight₁_eq_mulHeight, ← mulHeight_smul_eq_mulHeight ![α, 1] hr]
    congr 1
    ext i
    fin_cases i <;> simp [y, mul_comm]
  have harch : ∀ v : AbsoluteValue K ℝ, ⨆ i, v (y i) ≤ (d : ℝ) * ⨆ i, v (r i) := by
    intro v
    have hb := local_root_bound v d (by exact_mod_cast hd) d r α h (arch_sum_bound v d r α) hd
    refine ciSup_le fun i => ?_
    fin_cases i
    · simpa [y] using hb.1
    · simpa [y] using hb.2
  have hnon : ∀ v : nonarchAbsVal (K := K), ⨆ i, v.val (y i) ≤ ⨆ i, v.val (r i) := by
    intro v
    have hb := local_root_bound v.val 1 le_rfl d r α h
      (nonarch_sum_bound v.val (isNonarchimedean _ v.prop) d hd r α) hd
    rw [one_mul] at hb
    refine ciSup_le fun i => ?_
    fin_cases i
    · simpa [y] using hb.1
    · simpa [y] using hb.2
  rw [hyα, mulHeight_eq hy0, mulHeight_eq hr0]
  have hA : (archAbsVal.map fun v ↦ ⨆ i, v (y i)).prod ≤
      (archAbsVal.map fun v ↦ (d : ℝ) * ⨆ i, v (r i)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ harch v
  have hB : (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (y i)) ≤
      ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (r i) :=
    finprod_le_finprod₀ (hasFiniteMulSupport_iSup_nonarch hy0)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (hasFiniteMulSupport_iSup_nonarch hr0) fun v ↦ hnon v
  have hC : (archAbsVal.map fun v ↦ (d : ℝ) * ⨆ i, v (r i)).prod =
      (d : ℝ) ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i, v (r i)).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    rfl
  calc (archAbsVal.map fun v ↦ ⨆ i, v (y i)).prod * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (y i)
      ≤ (archAbsVal.map fun v ↦ (d : ℝ) * ⨆ i, v (r i)).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (r i) :=
        mul_le_mul hA hB (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
          (Multiset.prod_map_nonneg fun v _ ↦
            mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg_of_nonnegHomClass v _))
    _ = _ := by rw [hC, mul_assoc]

theorem logHeight_le_sum {K : Type*} [Field K] [AdmissibleAbsValues K] {n : ℕ} (r : Fin n → K) :
    logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let x : Fin n → Fin 2 → K := fun i => ![r i, 1]
  have hx : ∀ i, x i ≠ 0 := fun i h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin n → (Fin n → Fin 2) := fun j i => if i = j then 0 else 1
  have hT : (fun I : Fin n → Fin 2 ↦ ∏ a, x a (I a)) ∘ f = r := by
    ext j
    simp [f, x, apply_ite, Finset.prod_ite_eq']
  have h1 := logHeight_comp_le f (fun I : Fin n → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem height_root_le_sum_coeff (f : Polynomial ℂ) (hf : f ≠ 0) (hc : ∀ i : ℕ, IsAlgebraic ℚ (f.coeff i))
    (α : ℂ) (hα : f.eval α = 0) :
    IsogenyEstimate.hgt α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), IsogenyEstimate.hgt (f.coeff i)) +
      Real.log (f.natDegree : ℝ) := by
  classical
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have h00 : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h00
    rw [hC, Polynomial.eval_C] at hα
    apply hf
    rw [hC, hα, map_zero]
  have hαalg : IsAlgebraic ℚ α := by
    obtain ⟨L, hL, hmL⟩ := exists_nf ((Finset.range (f.natDegree + 1)).image f.coeff) (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hc i)
    have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
    have hlift : f ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      by_cases hn : n ≤ f.natDegree
      · exact ⟨⟨f.coeff n, hmL _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))⟩, rfl⟩
      · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply hf
      rw [← hg, Polynomial.map_zero]
    have halg : IsAlgebraic L α :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hα]⟩
    exact IsAlgebraic.restrictScalars ℚ halg
  obtain ⟨F, hF, hm⟩ := exists_nf (insert α ((Finset.range (f.natDegree + 1)).image f.coeff)) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hαalg
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hc i)
  have : NumberField F := {}
  have hmc : ∀ i : Fin (f.natDegree + 1), f.coeff i ∈ F := fun i =>
    hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.2)))
  let r : Fin (f.natDegree + 1) → F := fun i => ⟨f.coeff i, hmc i⟩
  let α' : F := ⟨α, hm α (Finset.mem_insert_self _ _)⟩
  have hr : r (Fin.last f.natDegree) ≠ 0 := by
    intro h0
    have h1 : f.coeff f.natDegree = 0 := congrArg Subtype.val h0
    exact hf (Polynomial.leadingCoeff_eq_zero.mp h1)
  have hsum : ∑ i : Fin (f.natDegree + 1), r i * α' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hα
    exact hα
  have hmh := mulHeight₁_root_le f.natDegree hd r hr α' hsum
  have hdpos : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : f.natDegree ≠ 0)
  have hlog : logHeight₁ α' ≤
      (Module.finrank ℚ F : ℝ) * Real.log (f.natDegree : ℝ) + ∑ i, logHeight₁ (r i) := by
    have h1 : logHeight₁ α' ≤ Real.log ((f.natDegree : ℝ) ^ totalWeight F * mulHeight r) :=
      Real.log_le_log (mulHeight₁_pos _) hmh
    rw [Real.log_mul (pow_ne_zero _ hdpos) (mulHeight_ne_zero r), Real.log_pow,
      totalWeight_eq_real] at h1
    have h2 := logHeight_le_sum r
    rw [logHeight_eq_log_mulHeight] at h2
    linarith
  have hd0 := finrank_pos_real F
  have hα' : IsogenyEstimate.hgt α = logHeight₁ α' / (Module.finrank ℚ F : ℝ) := height_algebraMap_eq_logHeight_div_finrank F α'
  have hri : ∀ i : Fin (f.natDegree + 1),
      IsogenyEstimate.hgt (f.coeff i) = logHeight₁ (r i) / (Module.finrank ℚ F : ℝ) := fun i => height_algebraMap_eq_logHeight_div_finrank F (r i)
  have hsumeq : ∑ i ∈ Finset.range (f.natDegree + 1), IsogenyEstimate.hgt (f.coeff i) =
      ∑ i : Fin (f.natDegree + 1), IsogenyEstimate.hgt (f.coeff i) :=
    (Fin.sum_univ_eq_sum_range (fun i => IsogenyEstimate.hgt (f.coeff i)) (f.natDegree + 1)).symm
  rw [hsumeq, hα', Finset.sum_congr rfl (fun i _ => hri i), ← Finset.sum_div, div_le_iff₀ hd0,
    add_mul, div_mul_cancel₀ _ hd0.ne']
  linarith [mul_comm (Real.log (f.natDegree : ℝ)) (Module.finrank ℚ F : ℝ)]

end

end ZilberPinkModular.MixedModularTorusHeights.H0Rest

namespace ZilberPinkModular.MixedModularTorusHeights.H0Rest

open IntermediateField Polynomial

noncomputable section

theorem height_ratCast_eq_logHeight (x : ℚ) : IsogenyEstimate.hgt ((x : ℚ) : ℂ) = Height.logHeight₁ x := by
  have h1 := IsogenyEstimate.G.htBridge_hb2 ℚ ℂ (algebraMap ℚ ℂ) x
  have h2 := IsogenyEstimate.G.HeightsAndIsogenyEstimateStep.logHeight_map_eq_div_finrank (RingHom.id ℚ) x
  rw [eq_ratCast] at h1
  rw [RingHom.id_apply, Module.finrank_self, Nat.cast_one, div_one] at h2
  rw [h1, h2]

theorem logHeight₁_intCast_le (n : ℤ) (N : ℕ) (hn : n.natAbs ≤ N) (hN : 1 ≤ N) :
    Height.logHeight₁ (n : ℚ) ≤ Real.log (N : ℝ) := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  apply Real.log_le_log
  · exact_mod_cast (lt_max_of_lt_right Nat.one_pos : 0 < max n.natAbs 1)
  · exact_mod_cast max_le hn hN

theorem coeff_prod_X_sub_C_le {β : Type*} (t : Finset β) (g : β → ℤ) :
    ∀ k : ℕ, |(∏ b ∈ t, (X - C (g b))).coeff k| ≤ ∏ b ∈ t, (1 + |g b|) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert b t hb ih =>
    intro k
    have hP : 0 ≤ ∏ b ∈ t, (1 + |g b|) := Finset.prod_nonneg fun b _ => by positivity
    rw [Finset.prod_insert hb, Finset.prod_insert hb, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    rcases k with _ | k
    · rw [Polynomial.coeff_X_mul_zero, zero_sub, abs_neg, abs_mul]
      have := ih 0
      nlinarith [abs_nonneg (g b), abs_nonneg ((∏ b ∈ t, (X - C (g b))).coeff 0)]
    · rw [Polynomial.coeff_X_mul]
      calc |(∏ b ∈ t, (X - C (g b))).coeff k - g b * (∏ b ∈ t, (X - C (g b))).coeff (k + 1)|
          ≤ |(∏ b ∈ t, (X - C (g b))).coeff k| +
              |g b * (∏ b ∈ t, (X - C (g b))).coeff (k + 1)| := abs_sub _ _
        _ ≤ (∏ b ∈ t, (1 + |g b|)) + |g b| * ∏ b ∈ t, (1 + |g b|) := by
            rw [abs_mul]
            exact add_le_add (ih k) (mul_le_mul_of_nonneg_left (ih (k + 1)) (abs_nonneg _))
        _ = (1 + |g b|) * ∏ b ∈ t, (1 + |g b|) := by ring

theorem prod_erase_range_le (e a : ℕ) (ha : a ∈ Finset.range (e + 1)) (f : ℕ → ℤ)
    (h0 : ∀ j ∈ (Finset.range (e + 1)).erase a, 0 ≤ f j)
    (h1 : ∀ j ∈ (Finset.range (e + 1)).erase a, f j ≤ (e : ℤ) + 1) :
    ∏ j ∈ (Finset.range (e + 1)).erase a, f j ≤ ((e : ℤ) + 1) ^ (e + 1) := by
  calc ∏ j ∈ (Finset.range (e + 1)).erase a, f j
      ≤ ∏ _j ∈ (Finset.range (e + 1)).erase a, ((e : ℤ) + 1) := Finset.prod_le_prod₀ h0 h1
    _ = ((e : ℤ) + 1) ^ ((Finset.range (e + 1)).erase a).card := Finset.prod_const _
    _ ≤ ((e : ℤ) + 1) ^ (e + 1) := by
        apply pow_le_pow_right₀ (by omega)
        rw [Finset.card_erase_of_mem ha, Finset.card_range]
        omega

theorem lagrange_coeff_logHeight_le (e a : ℕ) (ha : a ∈ Finset.range (e + 1)) (i : ℕ) :
    ∃ q : ℚ, (Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a).coeff i = (q : ℂ) ∧
      Height.logHeight₁ q ≤ 2 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by
  classical
  have hae : a ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  let D : ℤ := ∏ j ∈ (Finset.range (e + 1)).erase a, ((a : ℤ) - (j : ℤ))
  let P : Polynomial ℤ := ∏ j ∈ (Finset.range (e + 1)).erase a, (X - C ((j : ℕ) : ℤ))
  refine ⟨(D : ℚ)⁻¹ * ((P.coeff i : ℤ) : ℚ), ?_, ?_⟩
  · have e1 : (∏ j ∈ (Finset.range (e + 1)).erase a, ((a : ℂ) - (j : ℂ))) = ((D : ℤ) : ℂ) := by
      push_cast [D]
      rfl
    have e2 : (∏ j ∈ (Finset.range (e + 1)).erase a, (X - C ((j : ℕ) : ℂ))) =
        P.map (Int.castRingHom ℂ) := by
      simp [P, Polynomial.map_prod]
    have hb0 : Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a =
        ∏ j ∈ (Finset.range (e + 1)).erase a, (C (((a : ℂ) - (j : ℂ))⁻¹) * (X - C ((j : ℕ) : ℂ))) :=
      rfl
    rw [hb0, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, e1, e2,
      Polynomial.coeff_C_mul, Polynomial.coeff_map]
    push_cast
    rfl
  · have hM : (1 : ℕ) ≤ (e + 1) ^ (e + 1) := Nat.one_le_pow _ _ (Nat.succ_pos e)
    have hlogM : Real.log (((e + 1) ^ (e + 1) : ℕ) : ℝ) = ((e : ℝ) + 1) * Real.log ((e : ℝ) + 1) := by
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    have hD : D.natAbs ≤ (e + 1) ^ (e + 1) := by
      have h : |D| ≤ ((e : ℤ) + 1) ^ (e + 1) := by
        rw [Finset.abs_prod]
        apply prod_erase_range_le e a ha
        · intro j _; exact abs_nonneg _
        · intro j hj
          have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
          rw [abs_le]
          constructor <;> omega
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs]
      push_cast
      exact h
    have hP : (P.coeff i).natAbs ≤ (e + 1) ^ (e + 1) := by
      have h : |P.coeff i| ≤ ((e : ℤ) + 1) ^ (e + 1) := by
        refine (coeff_prod_X_sub_C_le _ (fun j : ℕ => (j : ℤ)) i).trans ?_
        apply prod_erase_range_le e a ha
        · intro j _; positivity
        · intro j hj
          have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
          rw [abs_of_nonneg (by positivity)]
          omega
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs]
      push_cast
      exact h
    calc Height.logHeight₁ ((D : ℚ)⁻¹ * ((P.coeff i : ℤ) : ℚ))
        ≤ Height.logHeight₁ ((D : ℚ)⁻¹) + Height.logHeight₁ ((P.coeff i : ℤ) : ℚ) :=
          Height.logHeight₁_mul_le _ _
      _ = Height.logHeight₁ (D : ℚ) + Height.logHeight₁ ((P.coeff i : ℤ) : ℚ) := by
          rw [Height.logHeight₁_inv]
      _ ≤ Real.log (((e + 1) ^ (e + 1) : ℕ) : ℝ) + Real.log (((e + 1) ^ (e + 1) : ℕ) : ℝ) :=
          add_le_add (logHeight₁_intCast_le D _ hD hM) (logHeight₁_intCast_le _ _ hP hM)
      _ = 2 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by rw [hlogM]; ring

end

end ZilberPinkModular.MixedModularTorusHeights.H0Rest

namespace ZilberPinkModular.MixedModularTorusHeights

open IntermediateField Polynomial

theorem H0root_holds : ZilberPinkModular.MixedModularTorusHeights.H0root :=
  fun f hf hc α hα => ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_root_le_sum_coeff f hf hc α hα

theorem lagrangeInterpolationHeightBound_holds : ZilberPinkModular.MixedModularTorusHeights.LagrangeInterpolationHeightBound := by
  refine ⟨3, by norm_num, ?_⟩
  intro e R B hR hv i
  classical
  have hvs : Set.InjOn (fun b : ℕ => (b : ℂ)) (Finset.range (e + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hdeg : R.degree < ((Finset.range (e + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine (Polynomial.degree_le_of_natDegree_le hR).trans_lt ?_
    first
    | exact_mod_cast Nat.lt_succ_self e
    | exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self e)
  have hcoef : R.coeff i = ∑ a ∈ Finset.range (e + 1), R.eval ((fun b : ℕ => (b : ℂ)) a) *
      (Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a).coeff i := by
    conv_lhs => rw [Lagrange.eq_interpolate hvs hdeg]
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul]
  have hterm : ∀ a ∈ Finset.range (e + 1),
      IsAlgebraic ℚ (R.eval ((fun b : ℕ => (b : ℂ)) a) *
        (Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a).coeff i) ∧
      IsogenyEstimate.hgt (R.eval ((fun b : ℕ => (b : ℂ)) a) *
        (Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a).coeff i) ≤
        B + 2 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by
    intro a ha
    have hae : a ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    obtain ⟨q, hq, hqh⟩ := ZilberPinkModular.MixedModularTorusHeights.H0Rest.lagrange_coeff_logHeight_le e a ha i
    obtain ⟨hA, hB⟩ := hv a hae
    have hqa : IsAlgebraic ℚ ((q : ℚ) : ℂ) := by
      have h := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q
      rwa [eq_ratCast] at h
    rw [hq]
    refine ⟨(hA.isIntegral.mul hqa.isIntegral).isAlgebraic, ?_⟩
    calc IsogenyEstimate.hgt (R.eval (a : ℂ) * ((q : ℚ) : ℂ))
        ≤ IsogenyEstimate.hgt (R.eval (a : ℂ)) + IsogenyEstimate.hgt ((q : ℚ) : ℂ) :=
          ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_mul_le_add _ _ hA hqa
      _ ≤ B + 2 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by
          rw [ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_ratCast_eq_logHeight]
          linarith
  have hB0 : 0 ≤ B :=
    le_trans (ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic _ (hv 0 (Nat.zero_le e)).1) (hv 0 (Nat.zero_le e)).2
  rw [hcoef]
  refine ⟨(IsIntegral.sum _ fun a ha => (hterm a ha).1.isIntegral).isAlgebraic, ?_⟩
  have h1 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_sum_le_log_card_add (Finset.range (e + 1)) _ fun a ha => (hterm a ha).1
  have h2 := Finset.sum_le_sum fun a ha => (hterm a ha).2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rw [Finset.card_range] at h1
  push_cast at h1 h2
  have hE : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have hL : 0 ≤ Real.log ((e : ℝ) + 1) := Real.log_nonneg hE
  have hLL : Real.log ((e : ℝ) + 1) ≤ Real.log ((e : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have a1 : ((e : ℝ) + 1) * B ≤ 3 * ((e : ℝ) + 1) ^ 2 * B := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (e : ℝ) + 1) hB0)
      (by linarith : (0 : ℝ) ≤ 3 * ((e : ℝ) + 1) - 1)]
  have a2 : Real.log ((e : ℝ) + 1) ≤ ((e : ℝ) + 1) ^ 2 * Real.log ((e : ℝ) + 1) :=
    le_mul_of_one_le_left hL (by nlinarith)
  have a3 : ((e : ℝ) + 1) ^ 2 * Real.log ((e : ℝ) + 1) ≤
      ((e : ℝ) + 1) ^ 2 * Real.log ((e : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hLL (by positivity)
  nlinarith

theorem H0_of (h : ZilberPinkModular.MixedModularTorusHeights.HeightMulLe) : ZilberPinkModular.MixedModularTorusHeights.H0 :=
  ⟨h, heightAddLe_holds, heightZpowEq_holds, H0conj_holds, H0root_holds, lagrangeInterpolationHeightBound_holds⟩

theorem H0_holds : ZilberPinkModular.MixedModularTorusHeights.H0 :=
  H0_of fun u v hu hv => ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_mul_le_add u v hu hv

end ZilberPinkModular.MixedModularTorusHeights
