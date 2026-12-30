import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.WhittakerExtension
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.SchurPolynomials

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology UnitaryLift
open SymplecticTransfer (UniT supA eA rt schur lastZ normalizedHaar qv FSmooth IsCasselmanShalika δnh)
open AdelicSymplecticBasics (Fv)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Outer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r q₁ q : ℕ} {v : V E} {χ : Psi v}
  {β : Ov v → Fin r → ℂ} {s : ℂ} {y k : LocalSiegelLevi r v}

def componentAt (v : V E) : G E r →* LocalSiegelLevi r v := GeneralLinearGroup.map (prA v)

theorem val_scale (hq : q ≠ 0) : (componentAt v (scale E r q)).val = (q : SemilocalCompletion v) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [componentAt, scale, hq, rat, one_apply, h, Matrix.natCast_apply]

theorem commute_scale (hq : q ≠ 0) (y : LocalSiegelLevi r v) : Commute (componentAt v (scale E r q)) y :=
  Units.ext (by simp only [Units.val_mul, val_scale hq, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])

theorem scale_mem (hq : q ≠ 0) (unit : ∀ w : Ov v, ‖(q : Fv E w.1)‖ = 1) : componentAt v (scale E r q) ∈ SemilocalIntegralGL (Fin r) v := by
  have inv := (componentAt v (scale E r q)).mul_inv
  rw [val_scale hq, Matrix.smul_mul, one_mul] at inv
  have eq (x : SemilocalCompletion v) : ‖(q : SemilocalCompletion v) • x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by simp [semilocalCompletion_norm_le_iff, unit]
  refine mem_KA'.2 ⟨fun i j => ?_, fun i j => (eq _).1 ?_⟩
  · rw [val_scale hq]; exact (eq _).2 (one_int i j)
  · rw [← Matrix.smul_apply, inv]; exact one_int i j

theorem inLevelAt_of_unit (dvd : q₁ ∣ q) (unit : ∀ w : Ov v, ‖(q : Fv E w.1)‖ = 1) {k : LocalOddUnitary r v} (hk : k ∈ OddUnitaryIntegralPoints r v) :
    InLevelAt q₁ q k :=
  inLevelAt_of_mem_congruenceSubgroup dvd ((KN_eq_oddIntegralSubgroup_of_norm_eq_one unit).ge hk)

def cellsAt (χ : Psi v) (β : Ov v → Fin r → ℂ) : FnL r v := tensorOverPlaces fun w => Classical.epsilon (IsCasselmanShalika (χ w) (β w))

theorem isCasselmanShalika_epsilon (odd : UnitaryLift.Odd χ) (w : Ov v) (b : Fin r → ℂ) : IsCasselmanShalika (χ w) b (Classical.epsilon (IsCasselmanShalika (χ w) b)) :=
  Classical.epsilon_spec (LocalHarmonicAnalysis.Sph.exists_isCasselmanShalika (odd w).2 b)

theorem cellsAt_of_mem (odd : UnitaryLift.Odd χ) (hk : k ∈ SemilocalIntegralGL (Fin r) v) : cellsAt χ β k = 1 :=
  Finset.prod_eq_one fun w _ => RankinSelbergTheory.cs_k (isCasselmanShalika_epsilon odd w _) (mem_semilocalIntegralGL_iff.1 hk w)

theorem cellsAt_mul (odd : UnitaryLift.Odd χ) (y) (hk : k ∈ SemilocalIntegralGL (Fin r) v) : cellsAt χ β (y * k) = cellsAt χ β y :=
  Finset.prod_congr rfl fun w _ => by rw [map_mul]; exact RankinSelbergTheory.cs_K (isCasselmanShalika_epsilon odd w _) (mem_semilocalIntegralGL_iff.1 hk w) _

theorem isWhittaker_cellsAt (odd : UnitaryLift.Odd χ) : WhL χ (cellsAt χ β) := fun u hu y => by
  simp only [cellsAt, tensorOverPlaces, semilocalAddChar₂, map_mul, RankinSelbergTheory.cs_N (isCasselmanShalika_epsilon odd _ _) (unitriangular_iff_components.1 hu _), UnitaryFunctionalUniqueness.eval_superdiagonalSum₂, Finset.prod_mul_distrib]

theorem cellsAt_torus (odd : UnitaryLift.Odd χ) (zero : ∀ w, ∏ i, β w i = 0) (μ : LocalCocharacter r v) :
    cellsAt χ β (tA μ) = if IsDominantCocharacter μ then ∏ w, δnh w.1 (μ w) * schur (μ w) (β w) else 0 := by
  simp only [cellsAt, tensorOverPlaces, placeComponent_tA, SymplecticTransfer.LC.IsCasselmanShalika.t (isCasselmanShalika_epsilon odd _ _)]
  split_ifs with dom
  · exact Finset.prod_congr rfl fun w _ => if_pos (dom w).1
  by_contra ne
  refine dom fun w => ?_
  obtain ⟨anti, h⟩ := ite_ne_right_iff.1 (Finset.prod_ne_zero_iff.1 ne w (Finset.mem_univ w))
  exact ⟨anti, (lastEntry_eq_zero_of_schur_ne_zero (zero w) (right_ne_zero_of_mul h)).ge⟩

theorem exists_of_cellsAt (odd : UnitaryLift.Odd χ) (zero : ∀ w, ∏ i, β w i = 0) (h : cellsAt χ β y ≠ 0) :
    ∃ u μ, ∃ k ∈ SemilocalIntegralGL (Fin r) v, UniT u ∧ y = u * tA μ * k ∧ IsDominantCocharacter μ ∧ ∀ w, schur (μ w) (β w) ≠ 0 := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_levi y
  rw [cellsAt_mul odd _ hk, isWhittaker_cellsAt odd u hu, cellsAt_torus odd zero] at h
  obtain ⟨dom, ne⟩ := ite_ne_right_iff.1 (right_ne_zero_of_mul h)
  exact ⟨u, μ, k, hk, hu, rfl, dom, fun w => right_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 ne w (Finset.mem_univ w))⟩

theorem exists_of_unitCell (odd : UnitaryLift.Odd χ) (hr : r ≠ 0) (h : cellsAt χ 0 y ≠ 0) :
    ∃ u, ∃ k ∈ SemilocalIntegralGL (Fin r) v, UniT u ∧ y = u * k := by
  obtain ⟨u, μ, k, hk, hu, rfl, dom, ne⟩ := exists_of_cellsAt odd (by simp [hr]) h
  obtain rfl : μ = 0 := funext fun w => eq_zero_of_schur_zero (nonneg_of_dominant₂ dom w) (ne w)
  exact ⟨u, k, hk, hu, by rw [cocharacterTorusElement_zero, mul_one]⟩

theorem lastRow_of_cellsAt (odd : UnitaryLift.Odd χ) (zero : ∀ w, ∏ i, β w i = 0) (h : cellsAt χ β y ≠ 0) (j) :
    ‖(eA r _ ᵥ* y.val) j‖ ≤ 1 := by
  obtain ⟨u, μ, k, hk, hu, rfl, dom, -⟩ := exists_of_cellsAt odd zero h
  have row : eA r _ ᵥ* u.val = eA r _ ᵥ* 1 := funext fun j => by
    simp only [vecMul, dotProduct, eA]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [hu i j (by omega)]
    · simp
  rw [Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, row, vecMul_one]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => Av_norm_mul_le_one ?_ ((mem_KA'.1 hk).1 i j)
  rw [show (tA μ).val = diagonal fun i => (tU μ i).val from rfl, vecMul_diagonal]
  refine Av_norm_mul_le_one (by unfold eA; split_ifs <;> simp) (semilocalCompletion_norm_le_iff.2 fun w => ?_)
  rw [semilocalEval_cocharacterUnit, Units.val_zpow_eq_zpow_val, norm_zpow, SymplecticTransfer.norm_unif, qv_placeOver_eq_qE]
  exact zpow_le_one₀ (inv_pos.2 (residueCardAbove_pos₂ v)) (inv_le_one_of_one_le₀ (one_lt_placeResidueCard v).le) (nonneg_of_dominant₂ dom w i)

def weighted (χ : Psi v) (β : Ov v → Fin r → ℂ) (s : ℂ) (y : LocalSiegelLevi r v) : ℂ :=
  Complex.exp (s * Real.log (abA y)) * cellsAt χ β y

theorem weighted_mul (odd : UnitaryLift.Odd χ) (y) (hk : k ∈ SemilocalIntegralGL (Fin r) v) : weighted χ β s (y * k) = weighted χ β s y := by
  rw [weighted, weighted, cellsAt_mul odd y hk, absDet_mul₂, absDet_eq_one_of_mem_integralGL hk, mul_one]

theorem weighted_of_mem (odd : UnitaryLift.Odd χ) (hk : k ∈ SemilocalIntegralGL (Fin r) v) : weighted χ β s k = 1 := by
  simp [weighted, cellsAt_of_mem odd hk, absDet_eq_one_of_mem_integralGL hk]

theorem weighted_zero (odd : UnitaryLift.Odd χ) (hr : r ≠ 0) : weighted χ (0 : Ov v → Fin r → ℂ) s = cellsAt χ 0 := by
  ext y
  by_cases h : cellsAt χ 0 y = 0
  · simp [weighted, h]
  obtain ⟨u, k, hk, hu, rfl⟩ := exists_of_unitCell odd hr h
  simp [weighted, absDet_mul₂, absDet_eq_one_of_mem_integralGL hk, absDet_eq_one_of_unitriangular hu]

theorem weighted_torus (odd : UnitaryLift.Odd χ) (zero : ∀ w, ∏ i, β w i = 0) (μ : LocalCocharacter r v) :
    weighted χ β (s + (r + 1) / 2) (tA μ) =
      if IsDominantCocharacter μ then δG μ * ∏ w, schur (μ w) fun i => (residueCardAbove v : ℂ) ^ (-s) * β w i else 0 := by
  rw [weighted, cellsAt_torus odd zero, mul_ite, mul_zero]
  refine if_congr .rfl ?_ rfl
  have pos := residueCardAbove_pos₂ v
  rw [Complex.cpow_def_of_ne_zero (mod_cast pos.ne'), ← Complex.ofReal_log pos.le, absDet_torusElement, Real.log_zpow]
  simp only [SymplecticTransfer.LC.schur_mul (Complex.exp_ne_zero _), Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  simp only [δG, δnh, qv_placeOver_eq_qE, ← Real.rpow_intCast, Real.rpow_def_of_pos pos, ← Complex.exp_int_mul]
  push_cast
  simp only [← Complex.exp_sum, ← Complex.exp_add, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring)

def testAt (χ : Psi v) (q₁ q : ℕ) (β : Ov v → Fin r → ℂ) (s : ℂ) : LocalOddUnitary r v → ℂ :=
  extension χ q₁ q fun y => weighted χ β s (componentAt v (scale E r q) * y)

structure IsOuterAt (χ : Psi v) (q₁ q : ℕ) (β : Ov v → Fin r → ℂ) : Prop where
  ok : IsUnramifiedAdditiveDatum χ
  odd : UnitaryLift.Odd χ
  dvd : q₁ ∣ q
  ne_zero : q ≠ 0
  prod_eq : ∀ w, ∏ i, β w i = 0
  norm_le : ∀ w i, ‖β w i‖ ≤ 1

namespace IsOuterAt

variable (h : IsOuterAt χ q₁ q β)
include h

theorem rank_ne : r ≠ 0 := by rintro rfl; simpa using h.prod_eq (chosenPlaceAbove₂ v)

theorem zero : IsOuterAt χ q₁ q (0 : Ov v → Fin r → ℂ) := { h with prod_eq := by simp [h.rank_ne], norm_le := by simp }

theorem levi (s : ℂ) : Extends χ q₁ q fun y => weighted χ β s (componentAt v (scale E r q) * y) :=
  { h with
    whittaker u hu y := by
      dsimp only
      rw [(commute_scale h.ne_zero u).left_comm, weighted, weighted, isWhittaker_cellsAt h.odd u hu, absDet_mul₂, absDet_eq_one_of_unitriangular hu, one_mul]
      ring
    spherical y k hk := by rw [← mul_assoc, weighted_mul h.odd _ hk]
    lastRow y ne j := by
      have := lastRow_of_cellsAt h.odd h.prod_eq (right_ne_zero_of_mul ne) j
      rwa [Units.val_mul, val_scale h.ne_zero, Matrix.smul_mul, one_mul, vecMul_smul] at this }

theorem testAt_zero (s : ℂ) : testAt χ q₁ q (0 : Ov v → Fin r → ℂ) s = testAt χ q₁ q 0 0 := by
  simp only [testAt, weighted_zero h.odd h.rank_ne]

theorem quotientNorm_testAt_zero_lt_top : doubleCosetNormIntegral (OddUnitaryBorelRadical r _) (OddUnitaryIntegralPoints r v) (testAt χ q₁ q 0 0) < ⊤ := by
  refine UnitaryConverseTheorem.LocalSectionFamily.quotientNorm_lt_top_of_compact_support (h.zero.levi 0).smooth (fun _ => (h.zero.levi 0).mul_left)
    ⟨_, isCompact_oddIntegralSubgroup.image (continuous_const_mul (mG (componentAt v (scale E r q))⁻¹)), fun g ne => ?_⟩
  obtain ⟨u, hu, y, k, hk, hy, rfl⟩ := exists_of_extension_ne_zero ne
  obtain ⟨ν, l, hl, hν, e⟩ := exists_of_unitCell h.odd h.rank_ne (right_ne_zero_of_mul hy)
  refine ⟨u * mG ν, mul_mem hu (oddLevi_mem_NG_iff.2 hν), mG l * k, mul_mem (emb_mem_oddUnitaryIntegralPoints_iff₂.2 (mH_mem_KH₂ hl)) hk.1, ?_⟩
  rw [eq_inv_mul_of_mul_eq e, (commute_scale h.ne_zero ν).inv_left.left_comm, oddLevi_mul, oddLevi_mul]
  simp only [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem exists_fixed {𝒲 : Submodule ℂ (LocalOddUnitary r v → ℂ)} (h𝒲 : IsUnitaryWhittakerModel χ 𝒲) {W} (hW : W ∈ 𝒲) (ne : OddUnitaryWhittakerIntegral W (testAt χ q₁ q β s) ≠ 0) :
    ∃ W ∈ 𝒲, W ≠ 0 ∧ ∀ k, InLevelAt q₁ q k → rt k W = W := by
  obtain ⟨W', mem, fix, eq⟩ := exists_fixed_pairing_eq (isOpen_level h.dvd h.ne_zero) (fun _ hk => hk.1) h𝒲 hW
  refine ⟨W', mem, fun zero => ne ((eq _ (h.levi s).smooth fun g _ => (h.levi s).mul_right g).trans ?_), fix⟩
  simp only [OddUnitaryWhittakerIntegral, zero, Pi.zero_apply, zero_mul, quotientIntegral_zero₂]

variable (unit : ∀ w : Ov v, ‖(q : Fv E w.1)‖ = 1)
include unit

theorem testAt_mul (g : LocalOddUnitary r v) {k} (hk : k ∈ OddUnitaryIntegralPoints r v) : testAt χ q₁ q β s (g * k) = testAt χ q₁ q β s g :=
  (h.levi s).mul_right g (inLevelAt_of_unit h.dvd unit hk)

theorem testAt_levi (y : LocalSiegelLevi r v) : testAt χ q₁ q β s (mG y) = weighted χ β s y := by
  rw [← mul_one (mG y), testAt, (h.levi s).apply_levi y (level r v h.dvd).one_mem, commute_scale h.ne_zero y,
    weighted_mul h.odd _ (scale_mem h.ne_zero unit)]

theorem spherical : IsNormalizedSphericalOddUnitary (testAt χ q₁ q β s) :=
  ⟨by rw [← oddLevi_one, h.testAt_levi unit, weighted_of_mem h.odd (one_mem _)], fun _ hk => funext (h.testAt_mul unit · hk)⟩

omit h unit in
theorem exists_cell {g : LocalOddUnitary r v} (ne : testAt χ q₁ q β s g ≠ 0) :
    ∃ μ, ∃ u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v), ∃ k ∈ OddUnitaryIntegralPoints r v, g = u * mG (tA μ) * k := by
  obtain ⟨u, hu, y, k, hk, -, rfl⟩ := exists_of_extension_ne_zero ne
  obtain ⟨ν, μ, l, hl, hν, rfl⟩ := iwasawa_levi y
  exact ⟨μ, u * mG ν, mul_mem hu (oddLevi_mem_NG_iff.2 hν), mG l * k, mul_mem (emb_mem_oddUnitaryIntegralPoints_iff₂.2 (mH_mem_KH₂ hl)) hk.1,
    by simp only [oddLevi_mul, mul_assoc]⟩

theorem quotientNorm_testAt_le (hs : (2 * r * r + r + 2 : ℕ) ≤ s.re) : doubleCosetNormIntegral (OddUnitaryBorelRadical r _) (OddUnitaryIntegralPoints r v) (testAt χ q₁ q β (s + (r + 1) / 2)) ≤
    .ofReal (Real.exp (4 * r * (residueCardAbove v ^ 2)⁻¹)) := by
  have pos := residueCardAbove_pos₂ v; have two := two_le_residueCardAbove v; have one := (one_lt_placeResidueCard v).le
  have hX : ‖(residueCardAbove v : ℂ) ^ (-s)‖ ≤ (residueCardAbove v ^ (2 * r * r + r + 2))⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pos, ← Real.rpow_natCast, ← Real.rpow_neg pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one (neg_le_neg hs)
  have inj : Function.Injective fun (m : Ov v × Fin r → ℕ) w i => (m (w, i) : ℤ) :=
    fun m m' e => funext fun x => Nat.cast_injective (congrFun₂ e x.1 x.2)
  rw [quotientNorm_congr (g := fun g => ‖testAt χ q₁ q β (s + (r + 1) / 2) g‖) (by simp), (quotientIntegral_eq_tsum h.ok
    (fun u hu g => by rw [testAt, (h.levi _).mul_left hu, norm_mul, norm_semilocalAddChar, one_mul])
    (fun g k hk => by rw [h.testAt_mul unit g hk]) fun g ne => exists_cell (by simpa using ne)).1]
  simp only [h.testAt_levi unit, weighted_torus h.odd h.prod_eq]
  rw [← inj.tsum_eq fun μ ne => ⟨fun x => (μ x.1 x.2).toNat, funext₂ fun w i => Int.toNat_of_nonneg
    (nonneg_of_dominant₂ (not_not.1 fun dom => ne (by simp [dom])) w i)⟩]
  refine (ENNReal.tsum_le_tsum fun m => ?_).trans ((tsum_prod_pow_le _ (x := (residueCardAbove v ^ 2)⁻¹) (by positivity)
    (by rw [one_div]; gcongr; nlinarith)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  · split_ifs with dom
    swap; · simp
    have δ := δG_pos' fun w i => (m (w, i) : ℤ)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Complex.norm_real, norm_norm, norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg δ.le, sq, mul_inv,
      mul_assoc, inv_mul_cancel_left₀ δ.ne', norm_prod, Fintype.prod_prod_type]
    simp only [δG, qv_placeOver_eq_qE, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    gcongr ∏ w, ?_ with w
    grw [SymplecticTransfer.LC.schur_mul (by simp [pos.ne']), norm_mul, norm_schur_le (dom w).1 (dom w).2 (h.norm_le w), ← Nat.cast_sum,
      zpow_natCast, norm_pow, hX, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    gcongr ∏ i, ?_ with i
    rw [neg_mul, _root_.zpow_neg, inv_inv, _root_.zpow_mul, zpow_natCast, ← mul_pow, ← mul_pow]
    gcongr ?_ ^ _
    grw [zpow_le_zpow_right₀ one (by omega : (r : ℤ) - i ≤ r), zpow_natCast, two]
    apply le_of_eq; simp only [pow_add]; field_simp
  · have : (Fintype.card (Ov v) : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card (s := .univ) (t := {chosenPlaceAbove₂ v, cO (chosenPlaceAbove₂ v)}) fun w _ => by
        simpa using placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w).trans Finset.card_le_two
    grw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, this]
    linarith

theorem pairing_spherical {t : Ov v → Fin (2 * r + 1) → ℂ} {W : LocalOddUnitary r v → ℂ} (wh : IsUnitaryWhittakerFunction χ W) (sph : IsNormalizedSphericalOddUnitary W) (cs : UnitaryCasselmanShalikaFormula t W)
    (small : ∀ w a, ‖t w a * (residueCardAbove v : ℂ) ^ (-s)‖ < 1) :
    OddUnitaryWhittakerIntegral W (testAt χ q₁ q β (s + (r + 1) / 2)) = localFactor t fun w i => (residueCardAbove v : ℂ) ^ (-s) * β w i := by
  rw [OddUnitaryWhittakerIntegral, (quotientIntegral_eq_tsum h.ok (fun u hu g => by
      rw [testAt, (h.levi _).mul_left hu, wh u hu, mul_mul_mul_comm, inv_mul_cancel₀ (semilocalAddChar_ne_zero _), one_mul])
    (fun g k hk => by rw [h.testAt_mul unit g hk]; exact congrArg (· * _) (congrFun (sph.2 k hk) g))
    fun g ne => exists_cell (right_ne_zero_of_mul ne)).2]
  refine ((hasSum_localFactor cs fun w a i => ?_).congr_fun fun μ => ?_).tsum_eq
  · grw [← mul_assoc, norm_mul, h.norm_le, mul_one]; exact small w a
  have : (δG μ : ℂ) ≠ 0 := mod_cast (δG_pos' μ).ne'
  rw [h.testAt_levi unit, weighted_torus h.odd h.prod_eq]
  split_ifs
  · field_simp
  · simp

theorem pairing_eq {t : Ov v → Fin (2 * r + 1) → ℂ} {𝒲 : Submodule ℂ (LocalOddUnitary r v → ℂ)} (h𝒲 : IsUnitaryWhittakerModel χ 𝒲)
    (ht : ∃ W ∈ 𝒲, IsNormalizedSphericalOddUnitary W ∧ UnitaryCasselmanShalikaFormula t W) (small : ∀ w a, ‖t w a * (residueCardAbove v : ℂ) ^ (-s)‖ < 1) {W} (hW : W ∈ 𝒲) :
    OddUnitaryWhittakerIntegral W (testAt χ q₁ q β (s + (r + 1) / 2)) =
      (localFactor t fun w i => (residueCardAbove v : ℂ) ^ (-s) * β w i) * OddUnitaryWhittakerIntegral W (testAt χ q₁ q 0 0) := by
  obtain ⟨W₀, mem₀, sph, cs⟩ := ht
  obtain ⟨W', mem, fix, eq⟩ := exists_fixed_pairing_eq isOpen_oddIntegralSubgroup le_rfl h𝒲 hW
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, W' = c • W₀ := ⟨W' 1, sub_eq_zero.1 (not_not.1 fun ne =>
    (UnitaryLift.sphOne E r v χ (Nat.pos_of_ne_zero h.rank_ne) h.ok h.odd).1 𝒲 ⟨h𝒲.1, h𝒲.2.1⟩ _ (𝒲.sub_mem mem (𝒲.smul_mem _ mem₀))
      ne (fun k hk => show rt k W' - W' 1 • rt k W₀ = _ by rw [fix k hk, sph.2 k hk]) (by simp [sph.1]))⟩
  have val {β} (h : IsOuterAt χ q₁ q β) :
      OddUnitaryWhittakerIntegral W (testAt χ q₁ q β (s + (r + 1) / 2)) = c * localFactor t fun w i => (residueCardAbove v : ℂ) ^ (-s) * β w i := by
    rw [eq (testAt χ q₁ q β _) (h.levi _).smooth fun g _ => h.testAt_mul unit g,
      ← h.pairing_spherical unit (h𝒲.2.1 _ mem₀) sph cs small]
    simp only [OddUnitaryWhittakerIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc, quotientIntegral_const_mul]
  rw [← h.testAt_zero (s + (r + 1) / 2), val h, val h.zero]
  simp only [Pi.zero_apply, mul_zero]
  rw [show (localFactor t fun _ _ => 0) = 1 from localFactor_zero t]; ring

end IsOuterAt

end FontaineMazurTheory.Automorphy.Twists.Outer
