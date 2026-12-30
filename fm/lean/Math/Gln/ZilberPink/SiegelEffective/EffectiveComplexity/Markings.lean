import Gln.ZilberPink.SiegelEffective.EffectiveStatements.ComplexityDescent
import Gln.ZilberPink.SiegelEffective.EffectiveComplexity.RationalMatrixSpaces
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.SiegelQuadraticForm
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.ReductionModuloLevel

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem g6n (l5 : L5) (lS : SiegelEffective.EffectiveProjectorSizeBound) : G6n := by
  intro g c c0 R₀ hR hκ hcR
  obtain ⟨C, A, b1, hA, lS⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ SiegelEffective.E 12 R₀ ∧ C ≤ A ∧ SiegelEffective.LemSat g c C :=
    ⟨_, _, le_rfl, le_rfl, lS g c R₀ hR hκ c0 hcR⟩
  obtain ⟨a, b2, z1⟩ := MumfordTateComplexity.Z.z1n (SymplecticIndex g) _ (hR.E 1) (SiegelEffective.io1 hR hκ)
  rw [SiegelEffective.E_E] at b2
  refine ⟨A + 2 + a, SiegelEffective.step (k := 12) hR (by have := SiegelEffective.up (k := 12) b2; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num), fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X X0 hs => ?_⟩⟩
  · obtain ⟨v, hv, pv⟩ := lS 𝔩 τ N hr h hd
    have N0 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • MumfordTateComplexity.ap (MumfordTateComplexity.zq v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [MumfordTateComplexity.ap, MumfordTateComplexity.vc, MumfordTateComplexity.zq, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, N0,
        -Fintype.sum_sum_type]
    refine MumfordTateComplexity.small_of (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [MumfordTateComplexity.lin_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← MumfordTateComplexity.intMatrixToRat_single, ← MumfordTateComplexity.intMatrixToRat_ap]
      exact (pv _).1
    · obtain ⟨e, z, e0, hz⟩ := MumfordTateComplexity.clear_den x
      have : (N : ℚ) • MumfordTateComplexity.zq z = MumfordTateComplexity.zq (MumfordTateComplexity.ap v z) := sub_eq_zero.1 (nondeg l5 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (pv z).1) (pv z).2)
      rw [MumfordTateComplexity.intMatrixToRat_ap, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ N0]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (hv _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (MumfordTateComplexity.nat_le_pow p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (z1 𝔩.toSubmodule X X0 hs).2 (nondeg l5 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem g5x (f2 : MumfordTateComplexity.F2) {g M R₀ : ℕ} (G : SiegelEffective.Good g M R₀) : ∃ C : ℝ, C ≤ SiegelEffective.E 3 R₀ ∧ ∀ (τ : Pt g) k η,
    Reduced (1 / N.red g) τ → ThetaPointInField M k τ → House M k τ η → ∀ i j, |cx τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1) := by
  obtain ⟨hR, hκ⟩ := SiegelEffective.good_big G
  obtain ⟨c, C, δ, ec, c0, hcR, B, -, C0, δ0, b1, b2, b3, b4, de⟩ := SiegelEffective.good_data G
  rw [← ec]
  obtain ⟨c', b5, c1, s4⟩ := siegel_quadratic_form_comparable_of_reduced g c c0 R₀ hR hκ hcR
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c, SiegelEffective.le_E_succ_of_realScaleLe (k := 2) hR (by
    have := SiegelEffective.real_le_E_of_le 2 b1; have := SiegelEffective.real_le_E_of_le 2 b2; have := SiegelEffective.real_le_E_of_le 2 b3; have := SiegelEffective.real_le_E_of_le 2 b4
    have := SiegelEffective.real_le_E_of_le 2 hcR; have := SiegelEffective.up0 2 hκ; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
    fun τ k η hr hk ⟨η0, s, s0, hs⟩ i j => ?_⟩
  clear b1 b2 b3 b4 b5 hcR hκ hR ec G
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, T0⟩ := B.chi τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖thetaNull₂ M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 T0 i hi)) η0 (hs i).2.1 (hs i).2.2
    have b : ‖s * thetaNull₂ M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖thetaNull₂ M τ l‖ * (‖s‖ * ‖thetaNull₂ M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖thetaNull₂ M τ i‖ * (‖s‖ * ‖thetaNull₂ M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have y0 := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |nil (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg y0) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum y0 (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((s4 τ hr).2 i j)
  have h5 := abs_sub (cx τ i j + nil (τ.map im) i j) (nil (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

theorem g5n (f2 : MumfordTateComplexity.F2) : SiegelEffective.G5n := fun _ _ _ G τ k η h1 h2 h3 i j =>
  let ⟨_, b, H⟩ := g5x f2 G
  (H τ k η h1 h2 h3 i j).trans (mul_le_mul_of_nonneg_right (SiegelEffective.upR b) (by have := h3.1; positivity))

theorem g9x (a d N : ℕ) (h : (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a) :
    N ≤ (d + 2) ^ ((2 + (2 * (a + 1) + 1) * (a + 1)) * 2) := by
  obtain rfl | N0 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, y1, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have l0 := Real.log_nonneg y1
  have l1 := Real.log_le_self (zero_le_one.trans y1)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := MumfordTateComplexity.nat_le_pow p2 (2 * (a + 1))
  have m2 : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at m2
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans m2)), one_le_mul_of_one_le_of_one_le m2 y1]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans m2) l0)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (pow_le_pow' (by positivity) h2 2))

open MumfordTateComplexity in
theorem g1x (a4 : GaloisMarkingComposition) (d : D1b) (c2 : MumfordTateComplexity.C2a) {g M : ℕ} {c' : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hM : 0 < M) (m4 : 4 ∣ M)
    (B : Base g M c' 𝒯) (a1 : GaloisMarkingExistsAtLevel g M) (τ : Pt g) (k : Fld) (σ : ℂ ≃+* ℂ) (hk : ThetaPointInField M k τ) (hσ : Fix k σ) :
    ∃ u, Mark σ τ τ u ∧ (SiegelZilberPink.Cong 4 (u 4) 1 ∨ SiegelZilberPink.Cong 4 (u 4) (-1)) := by
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast ex_prim (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_mem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelZilberPink.Cong (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, κ0, h⟩ := mk.val
  replace h : ∀ c, σ (thetaNull₂ M τ c) = κ * thetaNull₂ M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [tr_zero] at p
    rw [nul_eq_thR_torsion d hk.1, nul_eq_thR_torsion d mk.tgt, ← th_fr d hk.1, h M _ (by positivity) dvd_rfl, th_fr d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := cong_iff.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, red, red, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, T0⟩ := B.chi τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 T0 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * thetaNull₂ M τ c₀ / σ (thetaNull₂ M τ c₀), div_ne_zero (mul_ne_zero κ0 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [ratio, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have γ4 := (B.cong γ hγ).imp (cong_dvd (m4.mul_left 2)) (cong_dvd (m4.mul_left 2))
  have d4 : 4 ∣ 2 * M ^ 2 := (m4.pow two_ne_zero).mul_left 2
  have u4 := (cong_iff_rd_eq.1 (mk.coh 4 _ (by positivity) d4)).trans (cong_iff_rd_eq.1 (cong_dvd d4 u1))
  refine ⟨_, (a4 g).1 σ _ _ _ _ _ _ mk ((a4 g).2 γ τ' mk.tgt γ4), ?_⟩
  simpa only [cong_iff_rd_eq, map_mul, u4, map_one, mul_one] using γ4

end SiegelZilberPink.MumfordTateComplexityBound
