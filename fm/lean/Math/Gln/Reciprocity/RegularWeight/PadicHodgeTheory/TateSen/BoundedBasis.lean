import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.Eigenbasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.PowerExpansions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness

namespace PhiModuleTheory.T.FixedFieldBoundedBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem fix_bound (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) :
    ∃ (d : ℕ) (b : Fin d → Qp p) (lam : Fin d → Qp p → ℚ_[p]) (C : ℝ), 0 < C ∧
      (∀ l, ∀ g ∈ U, g (b l) = b l) ∧
      ∀ a : Qp p, (∀ g ∈ U, g a = a) → (∀ l, ‖lam l a‖ ≤ C * ‖a‖) ∧ a = ∑ l, lam l a • b l := by
  classical
  let V : Submodule ℚ_[p] (Qp p) := Subalgebra.toSubmodule (IntermediateField.fixedField U).toSubalgebra
  have : FiniteDimensional ℚ_[p] V := fin_fixed U hU
  let b := Module.finBasis ℚ_[p] V
  have mem : ∀ a : Qp p, (∀ g ∈ U, g a = a) → a ∈ V := fun a h =>
    (IntermediateField.mem_fixedField_iff _ _).2 h
  let f : Fin (Module.finrank ℚ_[p] V) → V →L[ℚ_[p]] ℚ_[p] := fun l =>
    LinearMap.toContinuousLinearMap (b.coord l)
  refine ⟨Module.finrank ℚ_[p] V, fun l => (b l : Qp p),
    fun l a => if h : (∀ g ∈ U, g a = a) then b.coord l ⟨a, mem a h⟩ else 0,
    ∑ l, ‖f l‖ + 1, by positivity, fun l g hg => ?_, fun a ha => ⟨fun l => ?_, ?_⟩⟩
  · exact (IntermediateField.mem_fixedField_iff _ _).1 (b l).2 g hg
  · dsimp only
    rw [dif_pos ha]
    have h1 := (f l).le_opNorm ⟨a, mem a ha⟩
    have h2 : ‖f l‖ ≤ ∑ l, ‖f l‖ + 1 :=
      (Finset.single_le_sum (f := fun l => ‖f l‖) (fun l _ => (f l).opNorm_nonneg) (Finset.mem_univ l)).trans
        (le_add_of_nonneg_right zero_le_one)
    calc ‖b.coord l ⟨a, mem a ha⟩‖ = ‖f l ⟨a, mem a ha⟩‖ := rfl
      _ ≤ ‖f l‖ * ‖(⟨a, mem a ha⟩ : V)‖ := h1
      _ ≤ (∑ l, ‖f l‖ + 1) * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · have := congrArg Subtype.val (b.sum_repr ⟨a, mem a ha⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    conv_lhs => rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only
    rw [dif_pos ha, Module.Basis.coord_apply]

end
end PhiModuleTheory.T.FixedFieldBoundedBasis
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.FixedFieldBoundedBasis

namespace PhiModuleTheory.T.SmallLiftsInCoordinates
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem normp : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
  simpa using (PadicComplex.norm_extends' (p := p) (p : ℚ_[p])).symm

theorem algebraMap_padicInt_mem_ideal_pow_of_norm_le (w : ℤ_[p]) (k : ℕ) (h : ‖(w : ℚ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ k) :
    algebraMap ℤ_[p] (Ainf p) w ∈ J0 p ^ k := by
  have h1 : w ∈ span {(p : ℤ_[p]) ^ k} := (PadicInt.norm_le_pow_iff_mem_span_pow w k).1 (by
    rw [PadicInt.norm_def]
    refine h.trans (le_of_eq ?_)
    rw [← normp, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow])
  obtain ⟨c, rfl⟩ := mem_span_singleton'.1 h1
  rw [map_mul, map_pow, map_natCast]
  exact mul_mem_left _ _ (pow_mem_pow p_J k)

theorem quotientCoord_theta_sum {hA : Coef p A} {d : ℕ} (f : Fin d → BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) :
    crL (th hA (∑ l, f l)) i = ∑ l, crL (th hA (f l)) i := by
  rw [map_sum]
  exact (congrFun (map_sum (cL hA) _ _) i).trans (Finset.sum_apply _ _ _)

theorem lift_small (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) :
    ∃ (d : ℕ) (b : Fin d → Qp p) (C' : ℕ), (∀ l, ∀ g ∈ U, g (b l) = b l) ∧
      ∀ x : Lam hA, Fxd (sgL hA) U x → ∀ m : ℕ, ‖x‖ ≤ ‖(p : ℂ_[p])‖ ^ (m + C') →
        ∃ α : Fin d → A, th hA (∑ l, jD p A (G.fD p (b l)) *
          ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A (aR p A (α l)))) = x := by
  classical
  obtain ⟨d, b, lam, C, hC, hb, hlam⟩ := fix_bound U hU
  set ρ := ‖(p : ℂ_[p])‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 padicComplex_prime_ne_zero
  obtain ⟨C', hC'⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) (norm_p_lt (p := p))
  have hCC : C * ρ ^ C' ≤ 1 := by
    have := mul_lt_mul_of_pos_left hC' hC
    rw [mul_inv_cancel₀ hC.ne'] at this; exact this.le
  refine ⟨d, b, C', hb, fun x hxf m hm => ?_⟩
  have hfix : ∀ i, ∀ g ∈ U, σC g (crL x i) = crL x i := fun i g hg => by rw [← quotientCoord_quotientGaloisAction, hxf g hg]
  choose a hafix haeq using fun i => (tate (p := p) U hU (crL x i)).1 (hfix i)
  have hna : ∀ i, ‖a i‖ = ‖crL x i‖ := fun i => by rw [haeq, PadicComplex.norm_extends]
  set μ : Fin d → CoordinateIndexSet hA → ℚ_[p] := fun l i => lam l (a i) with hμdef
  have hμC : ∀ l i, ‖μ l i‖ ≤ C * ‖crL x i‖ := fun l i => by
    rw [← hna]; exact (hlam (a i) (hafix i)).1 l
  have hμ : ∀ l i, ‖μ l i‖ ≤ ρ ^ m := fun l i => by
    calc ‖μ l i‖ ≤ C * ‖crL x i‖ := hμC l i
      _ ≤ C * ρ ^ (m + C') := mul_le_mul_of_nonneg_left ((norm_quotientCoord_le_norm x i).trans hm) hC.le
      _ = ρ ^ m * (C * ρ ^ C') := by ring
      _ ≤ ρ ^ m * 1 := mul_le_mul_of_nonneg_left hCC (by positivity)
      _ = ρ ^ m := mul_one _
  have hw : ∀ l i, ‖((p : ℚ_[p]) ^ m)⁻¹ * μ l i‖ ≤ 1 := fun l i => by
    rw [norm_mul, norm_inv, norm_pow, normp, inv_mul_le_iff₀ (pow_pos hρ0 m), mul_one]
    exact hμ l i
  let w : Fin d → CoordinateIndexSet hA → ℤ_[p] := fun l i => ⟨_, hw l i⟩
  have hnull : ∀ l k, {i | algebraMap ℤ_[p] (Ainf p) (w l i) ∉ J0 p ^ k}.Finite := fun l k => by
    refine (finite_setOf_le_norm_quotientCoord x (ρ ^ (k + m) / C) (by positivity)).subset fun i hi => ?_
    by_contra hc
    apply hi
    apply algebraMap_padicInt_mem_ideal_pow_of_norm_le
    show ‖((p : ℚ_[p]) ^ m)⁻¹ * μ l i‖ ≤ ρ ^ k
    have h1 : ‖crL x i‖ < ρ ^ (k + m) / C := not_le.1 hc
    rw [norm_mul, norm_inv, norm_pow, normp, inv_mul_le_iff₀ (pow_pos hρ0 m)]
    calc ‖μ l i‖ ≤ C * ‖crL x i‖ := hμC l i
      _ ≤ C * (ρ ^ (k + m) / C) := mul_le_mul_of_nonneg_left h1.le hC.le
      _ = ρ ^ m * ρ ^ k := by field_simp; ring
  choose r hr using fun l => (hx hA).surj (fun i => algebraMap ℤ_[p] (Ainf p) (w l i)) (hnull l)
  choose α hα using fun l => ((hx hA).coef (r l)).1 fun i => ⟨w l i, by rw [hr l]⟩
  refine ⟨α, ext_of_quotientCoord fun i => ?_⟩
  have e1 : ∀ l, crL (th hA (jD p A (G.fD p (b l)) * ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A (aR p A (α l))))) i =
      algebraMap ℚ_[p] ℂ_[p] (μ l i) * (b l : ℂ_[p]) := fun l => by
    have ep : (p : BdRPlusWithCoefficients p A) ^ m = jD p A ((p : BdRPlus p) ^ m) := by simp
    rw [quotientCoord_theta, ep, cr_jD_mul, cr_jD_mul, cr_rD_eq_tc_cx, ← hα l, hr l, G.thetaBdR_algClosureToBdRPlus]
    simp only [map_pow, map_natCast, tc_algebraMap_padicInt]
    show _ * (_ * algebraMap ℚ_[p] ℂ_[p] (((p : ℚ_[p]) ^ m)⁻¹ * μ l i)) = _
    rw [map_mul, map_inv₀, map_pow, map_natCast]
    have hp : (p : ℂ_[p]) ≠ 0 := padicComplex_prime_ne_zero
    field_simp
  have e2 : crL x i = ∑ l, algebraMap ℚ_[p] ℂ_[p] (μ l i) * (b l : ℂ_[p]) := by
    rw [haeq, PadicComplex.coe_eq]
    conv_lhs => rw [(hlam (a i) (hafix i)).2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← PadicComplex.coe_eq]
  rw [quotientCoord_theta_sum, e2]
  exact Finset.sum_congr rfl fun l _ => e1 l

end
end PhiModuleTheory.T.SmallLiftsInCoordinates
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness PhiModuleTheory.T.SmallLiftsInCoordinates

namespace PhiModuleTheory.T.AdditiveSectionConstruction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

variable (A) in
def ju (g : Γ p) (n : ℤ) : BdRPlusWithCoefficients p A := jD p A (G.fD p ((epsL g ^ n : (Qp p)ˣ) : Qp p))
theorem ju_add_eq_mul (g : Γ p) (a b : ℤ) : ju A g (a + b) = ju A g a * ju A g b := by
  simp only [ju, zpow_add, Units.val_mul, map_mul]
theorem ju_zero_eq_one (g : Γ p) : ju A g 0 = 1 := by simp [ju]
theorem ju_one_eq_jD (g : Γ p) : ju A g 1 = jD p A (G.fD p (epsL g)) := by simp [ju]

theorem eig_zero (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (n : ℤ) (hn : n ≠ 0)
    (z : BdRPlusWithCoefficients p A) (h : ∀ g ∈ U, gD A g z = ju A g n * z) : th hA z = 0 := by
  refine ext_of_quotientCoord fun i => ?_
  rw [quotientCoord_zero]
  refine (tate (p := p) U hU (crL (th hA z) i)).2 n hn fun g hg => ?_
  rw [← quotientCoord_quotientGaloisAction, quotientGaloisAction_theta, h g hg, map_mul, ju, th_j, alg_def, quotientCoord_algebraMap_mul]

theorem uq (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (y : BdRPlusWithCoefficients p A)
    (hy : ∀ g ∈ U, gD A g y = y) (h0 : th hA y = 0) : y = 0 := by
  have key : ∀ k : ℕ, ∃ z, y = tA p A ^ k * z ∧ ∀ g ∈ U, gD A g z = ju A g (-(k : ℤ)) * z := by
    intro k
    induction k with
    | zero => exact ⟨y, by simp, fun g hg => by simp [ju_zero_eq_one, hy g hg]⟩
    | succ k ih =>
      obtain ⟨z, hz, hzg⟩ := ih
      have hz0 : th hA z = 0 := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          have : z = y := by rw [hz, pow_zero, one_mul]
          rw [this]; exact h0
        · exact eig_zero hA U hU _ (by omega) z hzg
      obtain ⟨z', hz'⟩ := th_t_eq_zero.1 hz0
      refine ⟨z', by rw [hz, hz', pow_succ, mul_assoc], fun g hg => ?_⟩
      have e1 : tA p A * (ju A g 1 * gD A g z') = tA p A * (ju A g (-(k : ℤ)) * z') := by
        have := hzg g hg
        rw [hz', map_mul, gD_tA_eq_mul, ← ju_one_eq_jD] at this
        linear_combination this
      have e3 : ju A g 1 * gD A g z' = ju A g (-(k : ℤ)) * z' :=
        sub_eq_zero.1 (eq_zero_of_t_mul_eq_zero hA _ (by rw [mul_sub, e1, sub_self]))
      calc gD A g z' = ju A g (-1) * (ju A g 1 * gD A g z') := by
            rw [← mul_assoc, ← ju_add_eq_mul, show (-1 : ℤ) + 1 = 0 by norm_num, ju_zero_eq_one, one_mul]
        _ = ju A g (-1) * (ju A g (-(k : ℤ)) * z') := by rw [e3]
        _ = ju A g (-((k + 1 : ℕ) : ℤ)) * z' := by
            rw [← mul_assoc, ← ju_add_eq_mul]; congr 2; push_cast; ring
  apply IsHausdorff.haus (isAdicComplete_span_period hA).toIsHausdorff y
  intro n
  obtain ⟨z, hz, -⟩ := key n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]
  exact ⟨z, hz⟩

theorem sum_fix {U : Subgroup (Γ p)} {d : ℕ} (b : Fin d → Qp p) (hb : ∀ l, ∀ g ∈ U, g (b l) = b l)
    (m : ℕ) (α : Fin d → A) (g : Γ p) (hg : g ∈ U) :
    gD A g (∑ l, jD p A (G.fD p (b l)) * ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A (aR p A (α l)))) =
      ∑ l, jD p A (G.fD p (b l)) * ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A (aR p A (α l))) := by
  simp only [map_sum, map_mul, map_pow, map_natCast, gD_jD_fD, gD_fixes_rD_aR, hb _ g hg]

theorem ex_lift (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (x : Lam hA)
    (hx : Fxd (sgL hA) U x) : ∃ y, th hA y = x ∧ ∀ g ∈ U, gD A g y = y := by
  obtain ⟨d, b, C', hb, hl⟩ := lift_small hA U hU
  set ρ := ‖(p : ℂ_[p])‖
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ρ ^ C' / (‖x‖ + 1) from div_pos (pow_pos (norm_pos_iff.2 padicComplex_prime_ne_zero) _) (by positivity))
    (norm_p_lt (p := p))
  have hn' : ρ ^ n * ‖x‖ ≤ ρ ^ C' := by
    rw [lt_div_iff₀ (by positivity)] at hn
    nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg (p : ℂ_[p])) n]
  have hxn : Fxd (sgL hA) U ((p : Lam hA) ^ n * x) := fun g hg => by
    rw [map_mul, map_pow, map_natCast, hx g hg]
  obtain ⟨α, hα⟩ := hl _ hxn 0 (by rw [th_p, norm_smul, norm_pow, zero_add]; exact hn')
  have e : (↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n * (p : BdRPlusWithCoefficients p A) ^ n = 1 := by
    rw [← coe_primeUnit hA, ← mul_pow, Units.inv_mul, one_pow]
  refine ⟨(↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n * ∑ l, jD p A (G.fD p (b l)) *
      ((p : BdRPlusWithCoefficients p A) ^ 0 * coeffAinfToBdRPlus p A (aR p A (α l))), ?_, fun g hg => ?_⟩
  · rw [map_mul, hα, ← mul_assoc, ← map_natCast (th hA) p, ← map_pow, ← map_mul, e, map_one, one_mul]
  · rw [map_mul, sum_fix b hb 0 α g hg]
    congr 1
    have e' : gD A g ((↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n) * (p : BdRPlusWithCoefficients p A) ^ n = 1 := by
      rw [← map_natCast (gD A g), ← map_pow, ← map_mul, e, map_one]
    calc gD A g ((↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n)
        = gD A g ((↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n) * ((p : BdRPlusWithCoefficients p A) ^ n * (↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n) := by
          rw [mul_comm ((p : BdRPlusWithCoefficients p A) ^ n), e, mul_one]
      _ = (↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n := by rw [← mul_assoc, e', one_mul]

open Classical in
def ell (hA : Coef p A) (x : Lam hA) : BdRPlusWithCoefficients p A :=
  if h : ∃ y, th hA y = x ∧ Smooth (fun g => gD A g) y then h.choose else 0

theorem ell_eq (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (x : Lam hA)
    (y : BdRPlusWithCoefficients p A) (hy : th hA y = x) (hyf : ∀ g ∈ U, gD A g y = y) : ell hA x = y := by
  have hex : ∃ y, th hA y = x ∧ Smooth (fun g => gD A g) y := ⟨y, hy, U, hU, hyf⟩
  obtain ⟨h1, U', hU', h2⟩ := hex.choose_spec
  rw [ell, dif_pos hex]
  refine sub_eq_zero.1 (uq hA (U ⊓ U') (by rw [Subgroup.coe_inf]; exact hU.inter hU') _
    (fun g hg => ?_) (by rw [map_sub, h1, hy, sub_self]))
  rw [map_sub, hyf g hg.1]
  exact congrArg (· - y) (h2 g hg.2)

theorem ell_spec (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (x : Lam hA)
    (hx : Fxd (sgL hA) U x) : th hA (ell hA x) = x ∧ ∀ g ∈ U, gD A g (ell hA x) = ell hA x := by
  obtain ⟨y, hy, hyf⟩ := ex_lift hA U hU x hx
  rw [ell_eq hA U hU x y hy hyf]; exact ⟨hy, hyf⟩

theorem ell_sub (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (x x' : Lam hA)
    (hx : Fxd (sgL hA) U x) (hx' : Fxd (sgL hA) U x') : ell hA (x - x') = ell hA x - ell hA x' := by
  obtain ⟨a1, a2⟩ := ell_spec hA U hU x hx
  obtain ⟨b1, b2⟩ := ell_spec hA U hU x' hx'
  exact ell_eq hA U hU _ _ (by rw [map_sub, a1, b1]) fun g hg => by rw [map_sub, a2 g hg, b2 g hg]

end
end PhiModuleTheory.T.AdditiveSectionConstruction
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTCompleteness PhiModuleTheory.T.SmallLiftsInCoordinates PhiModuleTheory.T.AdditiveSectionConstruction

namespace PhiModuleTheory.T.QuotientGaloisInvariants
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem small (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (κ m : ℕ) :
    ∃ M : ℕ, ∀ z : Lam hA, Fxd (sgL hA) U z → ‖z‖ ≤ ‖(p : ℂ_[p])‖ ^ M → IsSmallInDeRham p A κ m (ell hA z) := by
  obtain ⟨d, b, C', hb, hl⟩ := lift_small hA U hU
  choose c hcb using fun l => (hD hA).bdd κ (jD p A (G.fD p (b l)))
  refine ⟨m + ∑ l, c l + C', fun z hz hzn => ?_⟩
  obtain ⟨α, hα⟩ := hl z hz (m + ∑ l, c l) hzn
  rw [ell_eq hA U hU z _ hα (sum_fix b hb _ α)]
  refine mem_adicNhdSubgroup_iff.1 ((sg κ m).sum_mem fun l _ => mem_adicNhdSubgroup_iff.2 ?_)
  have hcl : c l ≤ ∑ l, c l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  obtain ⟨n, hn⟩ : ∃ n, ∑ l, c l = n + c l := ⟨_, (Nat.sub_add_cancel hcl).symm⟩
  have e : jD p A (G.fD p (b l)) * ((p : BdRPlusWithCoefficients p A) ^ (m + ∑ l, c l) * coeffAinfToBdRPlus p A (aR p A (α l))) =
      (p : BdRPlusWithCoefficients p A) ^ (m + n) * ((p : BdRPlusWithCoefficients p A) ^ c l * jD p A (G.fD p (b l)) * coeffAinfToBdRPlus p A (aR p A (α l))) := by
    rw [hn, ← add_assoc, pow_add]; ring
  rw [e]
  exact adicNhd_of_le le_rfl (by omega) (adicNhd_prime_pow_mul (adicNhd_mul_integral (by simpa using hcb l) _) (m + n))

theorem lc (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (f : Γ p → Lam hA)
    (S : Set (Γ p)) (hf : ∀ g ∈ S, Fxd (sgL hA) U (f g)) (hc : ContinuousOn f S) :
    letI := familyDeRhamRingTopology hA; ContinuousOn (fun g => ell hA (f g)) S := by
  letI := familyDeRhamRingTopology hA
  intro g hg
  refine (nhds_basis hA _).tendsto_right_iff.2 fun i _ => ?_
  obtain ⟨M, hM⟩ := small hA U hU i.1 i.2
  have h1 := Metric.tendsto_nhds.1 (hc g hg) (‖(p : ℂ_[p])‖ ^ M) (pow_pos (norm_pos_iff.2 padicComplex_prime_ne_zero) M)
  filter_upwards [h1, self_mem_nhdsWithin] with h hh hS
  show IsSmallInDeRham p A i.1 i.2 (ell hA (f h) - ell hA (f g))
  rw [← ell_sub hA U hU _ _ (hf h hS) (hf g hg)]
  refine hM _ (fun k hk => by rw [map_sub, hf h hS k hk, hf g hg k hk]) ?_
  rw [← dist_eq_norm]; exact hh.le

theorem exists_algebraMap_eq_of_forall_fixed (a : Qp p) (h : ∀ g : Γ p, g a = a) : ∃ q : ℚ_[p], algebraMap ℚ_[p] (Qp p) q = a := by
  have h1 : a ∈ IntermediateField.fixedField (⊤ : Subgroup (Γ p)) :=
    (IntermediateField.mem_fixedField_iff _ _).2 fun g _ => h g
  rw [← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup] at h1
  exact IntermediateField.mem_bot.1 h1

theorem fix_top (hA : Coef p A) (y : Lam hA) (hy : Fxd (sgL hA) ⊤ y) :
    ∃ (k : ℕ) (a : A), (p : Lam hA) ^ k * y = th hA (coeffAinfToBdRPlus p A (aR p A a)) := by
  classical
  set ρ := ‖(p : ℂ_[p])‖
  have hρ0 : 0 < ρ := norm_pos_iff.2 padicComplex_prime_ne_zero
  have hfix : ∀ i, ∀ g ∈ (⊤ : Subgroup (Γ p)), σC g (crL y i) = crL y i := fun i g hg => by
    rw [← quotientCoord_quotientGaloisAction, hy g hg]
  choose a hafix haeq using fun i =>
    (tate (p := p) ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) (crL y i)).1 (hfix i)
  choose q hq using fun i => exists_algebraMap_eq_of_forall_fixed (a i) fun g => hafix i g (Subgroup.mem_top g)
  have hc : ∀ i, crL y i = algebraMap ℚ_[p] ℂ_[p] (q i) := fun i => by
    rw [haeq, ← hq, PadicComplex.coe_eq, ← IsScalarTower.algebraMap_apply]
  have hnq : ∀ i, ‖q i‖ = ‖crL y i‖ := fun i => by rw [hc, norm_algebraMap']
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖y‖ + 1) by positivity) (norm_p_lt (p := p))
  have hk' : ρ ^ k * ‖y‖ ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hk
    nlinarith [norm_nonneg y, pow_nonneg (norm_nonneg (p : ℂ_[p])) k]
  have hw : ∀ i, ‖(p : ℚ_[p]) ^ k * q i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow, normp, hnq]
    exact (mul_le_mul_of_nonneg_left (norm_quotientCoord_le_norm y i) (by positivity)).trans hk'
  let w : CoordinateIndexSet hA → ℤ_[p] := fun i => ⟨_, hw i⟩
  obtain ⟨r, hr⟩ := (hx hA).surj (fun i => algebraMap ℤ_[p] (Ainf p) (w i)) fun n => by
    refine (finite_setOf_le_norm_quotientCoord y (ρ ^ n / ρ ^ k) (by positivity)).subset fun i hi => ?_
    by_contra hc'
    apply hi
    apply algebraMap_padicInt_mem_ideal_pow_of_norm_le
    show ‖(p : ℚ_[p]) ^ k * q i‖ ≤ ρ ^ n
    have h1 : ‖crL y i‖ < ρ ^ n / ρ ^ k := not_le.1 hc'
    rw [norm_mul, norm_pow, normp, hnq]
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨α, hα⟩ := ((hx hA).coef r).1 fun i => ⟨w i, by rw [hr]⟩
  refine ⟨k, α, ext_of_quotientCoord fun i => ?_⟩
  rw [th_p, quotientCoord_smul, quotientCoord_theta, cr_rD_eq_tc_cx, ← hα, hr, tc_algebraMap_padicInt, hc]
  show _ = algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p]) ^ k * q i)
  rw [map_mul, map_pow, map_natCast]

end
end PhiModuleTheory.T.QuotientGaloisInvariants
end
section

open PadicHodge PadicHodge.G Ideal PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
open scoped TensorProduct

namespace PhiModuleTheory.T.SpecializationEvaluation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def sg (δ : Γ p) : Sg E := ((δ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val

omit [FiniteDimensional ℚ_[p] E] in
theorem twistedEmbedding_apply₃ (δ : Γ p) (a : E) : sg δ a = δ⁻¹ (a : Qp p) := rfl

omit [FiniteDimensional ℚ_[p] E] in
theorem tmul_eq (a : OE E) (b : Ainf p) :
    algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (a ⊗ₜ b) = aR p _ a * iR p _ b := by
  rw [aR, iR, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
  congr 1
  simp

theorem norm_R (δ : Γ p) (r : AinfWithCoefficients p (OE E)) : ‖thD p (piD (sg δ) (coeffAinfToBdRPlus p _ r))‖ ≤ 1 := by
  obtain ⟨t, rfl⟩ := (integersTensorAinf_to_completedAinf_bijective E).2 r
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [tmul_eq, map_mul, map_mul, deRhamProj_coeff, ← jD_aD_eq_rD_iR, deRhamProj_inclusion, map_mul, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p b).2)
    rw [twistedEmbedding_apply₃, PadicComplex.norm_extends]
    show ‖δ⁻¹ (a : Qp p)‖ ≤ 1
    rw [norm_gal]; exact a.2.2
  | add u v hu hv =>
    rw [map_add, map_add, map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)

variable (x : A →ₐ[ℤ_[p]] OE E) (δ : Γ p)

def ev : BdRPlusWithCoefficients p A →+* BdRPlus p := (piD (sg δ)).comp (xD x)

theorem ev_apply (y : BdRPlusWithCoefficients p A) : ev x δ y = piD (sg δ) (xD x y) := rfl
theorem pointEval_inclusion (b : BdRPlus p) : ev x δ (jD p A b) = b := by rw [ev_apply, xD_jD_eq_jD, deRhamProj_inclusion]
theorem pointEval_coefficient (a : A) : ev x δ (coeffAinfToBdRPlus p A (aR p A a)) = fD p (δ⁻¹ (x a : Qp p)) := by
  rw [ev_apply, xD_rD_eq_rD_mx, Mor.morphism_map_coeff, deRhamProj_coeff]; rfl
theorem ev_xi : ev x δ (xiD p A) = xiBdRPlus p := by rw [ev_apply, xD_xiD, deRhamProj_xi]
theorem pointEval_galoisAction (g : Γ p) (hg : ∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) (y : BdRPlusWithCoefficients p A) :
    ev x δ (gD A g y) = σDp g (ev x δ y) := by
  have hc : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp (sg δ) = sg (E := E) δ :=
    AlgHom.ext fun a => by rw [AlgHom.comp_apply, twistedEmbedding_apply₃]; exact hg _ a.2
  have e := deRhamProj_galois g (sg (E := E) δ) (xD x y)
  rw [hc] at e
  rw [ev_apply, xD_gD_comm, e, ev_apply]
theorem norm_ev (r : AinfWithCoefficients p A) : ‖thD p (ev x δ (coeffAinfToBdRPlus p A r))‖ ≤ 1 := by
  rw [ev_apply, xD_rD_eq_rD_mx]; exact norm_R δ _

theorem ker_le : span {xiD p A} ≤ RingHom.ker ((thD p).comp (ev x δ)) := by
  rw [span_le, Set.singleton_subset_iff]
  show thD p (ev x δ (xiD p A)) = 0
  rw [ev_xi, thetaBdR_xi]

def eL (hA : Coef p A) : Lam hA →+* ℂ_[p] :=
  Ideal.Quotient.lift (span {xiD p A}) ((thD p).comp (ev x δ)) (ker_le x δ)

variable {hA : Coef p A}
theorem quotientPointEval_theta (y : BdRPlusWithCoefficients p A) : eL x δ hA (th hA y) = thD p (ev x δ y) := Ideal.Quotient.lift_mk _ _ _

theorem quotientPointEval_algebraMap (z : ℂ_[p]) : eL x δ hA (algebraMap ℂ_[p] (Lam hA) z) = z := by
  obtain ⟨b, rfl⟩ := G.thetaBdR_surjective (p := p) z
  rw [alg_def, algebraMap_theta_eq_theta_inclusion, quotientPointEval_theta, pointEval_inclusion]

theorem norm_quotientPointEval_le (y : Lam hA) : ‖eL x δ hA y‖ ≤ ‖y‖ := by
  obtain ⟨z, hz⟩ := exists_norm_eq_coordSupNorm y
  rw [norm_def]
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero] at hz
    rw [eq_zero_of_nm_eq_zero hz.symm, map_zero, norm_zero]; exact coordSupNorm_nonneg _
  have hw : ‖z⁻¹ • y‖ ≤ 1 := by
    rw [norm_def, nm_smul, norm_inv, hz]
    by_cases hy : nm y = 0
    · rw [hy, mul_zero]; exact zero_le_one
    · rw [inv_mul_cancel₀ hy]
  obtain ⟨r, hr⟩ := ball hw
  have ey : y = algebraMap ℂ_[p] (Lam hA) z * th hA (coeffAinfToBdRPlus p A r) := by
    rw [← hr, ← Algebra.smul_def, smul_inv_smul₀ hz0]
  have e : eL x δ hA y = z * thD p (ev x δ (coeffAinfToBdRPlus p A r)) := by rw [ey, map_mul, quotientPointEval_algebraMap, quotientPointEval_theta]
  rw [e, norm_mul, hz]
  exact mul_le_of_le_one_right (coordSupNorm_nonneg y) (norm_ev x δ r)

end
end PhiModuleTheory.T.SpecializationEvaluation
end
section

open PadicHodge PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.SpecializationEvaluation

namespace PhiModuleTheory.T
noncomputable section

theorem SpecializationPoints.points (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A)
    (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E) (δ : Γ p) (hE : FiniteDimensional ℚ_[p] E) :
    ∃ (ev : BdRPlusWithCoefficients p A →+* BdRPlus p) (eL : Lam hA →+* ℂ_[p]), (∀ y, thD p (ev y) = eL (th hA y)) ∧
      (∀ b, ev (jD p A b) = b) ∧ (∀ a, ev (coeffAinfToBdRPlus p A (aR p A a)) = G.fD p (δ⁻¹ (x a))) ∧
      (∀ y, ‖eL y‖ ≤ ‖y‖) ∧ (∀ z : ℂ_[p], eL (algebraMap _ _ z) = z) ∧
      ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ y, ev (gD A g y) = σDp g (ev y) := by
  have := hE
  exact ⟨SpecializationEvaluation.ev x δ, SpecializationEvaluation.eL x δ hA, fun y => (quotientPointEval_theta x δ y).symm, pointEval_inclusion x δ, pointEval_coefficient x δ,
    norm_quotientPointEval_le x δ, quotientPointEval_algebraMap x δ, fun g hg y => pointEval_galoisAction x δ g hg y⟩

end
end PhiModuleTheory.T
end
section

open PadicHodge PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness
  PhiModuleTheory.T.AdditiveSectionConstruction PhiModuleTheory.T.QuotientGaloisInvariants

namespace PhiModuleTheory.T
noncomputable section

namespace AdicThickeningExists
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem difd_of_coef (hA : Coef p A) : letI := familyDeRhamRingTopology hA; IsAdicThickening (BdRPlusWithCoefficients p A) (sgL hA) (gD A) (th hA)
    (jD p A (W.tD p)) ((jD p A).comp (G.fD p)) (ell hA) := by
  letI := familyDeRhamRingTopology hA
  exact
  { ring := isTopRing hA
    mul := gD_mul_apply
    one := gD_one_apply
    cont := gD_continuity hA
    surj := th_surj
    ker := fun _ => th_t_eq_zero
    nzd := eq_zero_of_t_mul_eq_zero hA
    cpl := isAdicComplete_span_period hA
    θτ := fun g y => (quotientGaloisAction_theta g y).symm
    τj := gD_jD_fD
    θj := th_j hA
    τt := gD_tA_eq_mul
    div := div hA
    sec := ell_spec hA
    uq := uq hA
    lc := lc hA }
end AdicThickeningExists

theorem familyRingsAndPointsExist_holds (p : ℕ) [Fact p.Prime] : FamilyRingsAndPointsExist p := by
  intro A _ _ hA
  exact ⟨Lam hA, inferInstance, inferInstance, inferInstance, inferInstance, familyDeRhamRingTopology hA, sgL hA, CoordinateIndexSet hA,
    cL hA, th hA, ell hA, isIsometricSemilinearAction_coefficients, isFixedOrthonormalBasis_coefficients, AdicThickeningExists.difd_of_coef hA, gD_fixes_rD_aR, fun _ => norm_theta_integral_le_one _, fix_top hA,
    rDa_cont hA, fun E x δ hE => SpecializationPoints.points p hA E x δ hE⟩

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace AxSenMatrixApproximation
open SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist

def fixedSubspaceInPadicComplex (U : Subgroup (Γ p)) : Submodule ℚ_[p] ℂ_[p] :=
  LinearMap.range ((IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p]).toLinearMap ∘ₗ
    (IntermediateField.val (IntermediateField.fixedField U)).toLinearMap)

theorem finiteDimensional_fixedSubspaceInPadicComplex (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) : FiniteDimensional ℚ_[p] (fixedSubspaceInPadicComplex U) := by
  have := fin_fixed U hU
  unfold fixedSubspaceInPadicComplex
  infer_instance

theorem mem_fixedSubspaceInPadicComplex {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {x : ℂ_[p]}
    (h : ∀ g ∈ U, σC g x = x) : x ∈ fixedSubspaceInPadicComplex U := by
  obtain ⟨a, h1, rfl⟩ := (tate U hU x).1 h
  exact ⟨⟨a, fun g => h1 g g.2⟩, rfl⟩

theorem fin_net (S : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] S] (n : ℕ) (r ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (Fin n → ℂ_[p]), ∀ v : Fin n → ℂ_[p], (∀ i, v i ∈ S ∧ ‖v i‖ ≤ r) →
      ∃ f ∈ F, ∀ i, ‖v i - f i‖ ≤ ε := by
  classical
  have : ProperSpace S := FiniteDimensional.proper ℚ_[p] S
  obtain ⟨t, -, tf, ht⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : S) r) hε
  refine ⟨(Fintype.piFinset fun _ : Fin n => tf.toFinset).image (fun u i => ((u i : S) : ℂ_[p])),
    fun v hv => ?_⟩
  have e : ∀ i, ∃ u ∈ tf.toFinset, ‖v i - ((u : S) : ℂ_[p])‖ ≤ ε := fun i => by
    have hm : (⟨v i, (hv i).1⟩ : S) ∈ Metric.closedBall (0 : S) r := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hv i).2
    obtain ⟨u, hu, hd⟩ := Set.mem_iUnion₂.1 (ht hm)
    refine ⟨u, tf.mem_toFinset.2 hu, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hd
    exact hd.le
  choose u hu hd using e
  exact ⟨fun i => (u i : ℂ_[p]), Finset.mem_image.2 ⟨u, Fintype.mem_piFinset.2 hu, rfl⟩, hd⟩

section
variable {n : ℕ} {H1 : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C c : ℝ} {Rr : ℂ_[p] → ℂ_[p]}
  {V : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]}

theorem ax_mat {K : Subgroup (Γ p)} {Y : Matrix (Fin n) (Fin 1) ℂ_[p]} {s : ℝ} (hs : 0 < s)
    (h : ∀ g ∈ K, EntriesNormLe₃ s (Y.map (σC g) - Y)) :
    ∃ Y' : Matrix (Fin n) (Fin 1) ℂ_[p], Mfx σC K Y' ∧ EntriesNormLe₃ ((p : ℝ) ^ p * s) (Y - Y') := by
  have e : ∀ i j, ∃ b : Qp p, (∀ g ∈ K, g b = b) ∧ ‖Y i j - b‖ ≤ (p : ℝ) ^ p * s := fun i j =>
    axC K (Y i j) s hs fun g hg => by simpa using h g hg i j
  choose b hb1 hb2 using e
  refine ⟨Matrix.of fun i j => (b i j : ℂ_[p]), fun i j g hg => ?_, fun i j => ?_⟩
  · simp only [Matrix.of_apply]; rw [σC_coe, hb1 i j g hg]
  · simpa using hb2 i j

theorem approx (hT : IsTateSenNormalisedTrace σC H1 m γ C Rr) (hC : 1 ≤ C) (c0 : 0 ≤ c) (cC : c * C < 1)
    (hV1 : ∀ h ∈ CyclotomicKernelSubgroup₃ H1, V h = 1) (hVf : Mfx σC (Hmm H1 m) (V γ)) (hVs : EntriesNormLe₃ c (V γ - 1))
    {Y : Matrix (Fin n) (Fin 1) ℂ_[p]} {b s : ℝ} (hs : 0 < s) (hsb : s ≤ b) (hY : EntriesNormLe₃ b Y)
    (h : ∀ g ∈ H1, EntriesNormLe₃ s (V g * Y.map (σC g) - Y)) :
    ∃ Wm : Matrix (Fin n) (Fin 1) ℂ_[p], Mfx σC (Hmm H1 m) Wm ∧ EntriesNormLe₃ (C * ((p : ℝ) ^ p * b)) Wm ∧
      EntriesNormLe₃ (C * (C * ((p : ℝ) ^ p * s))) (Y - Wm) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hC0 : 0 ≤ C := by linarith
  have c1 : c ≤ 1 := by nlinarith
  set q := (p : ℝ) ^ p with hq
  have hq0 : 0 ≤ q := by linarith
  have hγ : γ ∈ H1 := Hmm_le H1 m hT.mem
  obtain ⟨Y', f', s'⟩ := ax_mat (K := CyclotomicKernelSubgroup₃ H1) hs fun g hg => by
    simpa [hV1 g hg] using h g (cyclotomicKernelSubgroup_le H1 hg)
  have hD : EntriesNormLe₃ (q * s) (V γ * Y'.map (σC γ) - Y') := by
    have e : V γ * Y'.map (σC γ) - Y' =
        (V γ * Y.map (σC γ) - Y) - V γ * (Y - Y').map (σC γ) + (Y - Y') := by
      rw [NormalizedTraceTwist.map_sub', Matrix.mul_sub]; abel
    rw [e]
    refine entriesNormLe_add₂ (entriesNormLe_sub₂ (entriesNormLe_mono₂ (h γ hγ) (le_mul_of_one_le_left hs.le hp1)) ?_) s'
    simpa using entriesNormLe_mul₂ zero_le_one (mul_nonneg hq0 hs.le) (entriesNormLe_one_of_sub_one (by simp) c1 hVs)
      (entriesNormLe_map_of_norm_eq (σC γ) (norm_σC γ) s')
  have fY : Mfx σC (CyclotomicKernelSubgroup₃ H1) (Y'.map (σC γ)) := matrixFixed_cyclotomicKernel_map (isSemilinearAction_padicComplex p) hγ f'
  have fV : Mfx σC (CyclotomicKernelSubgroup₃ H1) (V γ) := matrixFixed_of_le (Hinf_le_Hmm_level H1 m) hVf
  have fD : Mfx σC (CyclotomicKernelSubgroup₃ H1) (V γ * Y'.map (σC γ) - Y') := matrixFixed_sub (matrixFixed_mul fV fY) f'
  have fR : Mfx σC (Hmm H1 m) (Y'.map Rr) := matrixFixed_map_normalizedTrace hT f'
  set Z := Y' - Y'.map Rr with hZ
  have fZ : Mfx σC (CyclotomicKernelSubgroup₃ H1) Z := matrixFixed_sub f' (matrixFixed_of_le (Hinf_le_Hmm_level H1 m) fR)
  have RZ : Z.map Rr = 0 := by
    rw [hZ, map_normalisedTrace_sub hT f' (matrixFixed_of_le (Hinf_le_Hmm_level H1 m) fR), map_normalisedTrace_eq_self hT fR, sub_self]
  have key : Z.map (σC γ) - Z = ((V γ * Y'.map (σC γ) - Y') - (V γ * Y'.map (σC γ) - Y').map Rr) -
      (V γ - 1) * Z.map (σC γ) := by
    rw [map_normalisedTrace_sub hT (matrixFixed_mul fV fY) f', map_normalisedTrace_mul_left hT hVf fY, map_normalisedTrace_map_gamma hT f', hZ, NormalizedTraceTwist.map_sub', gam_fix hT fR]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]; abel
  have hDR : EntriesNormLe₃ (C * (q * s)) ((V γ * Y'.map (σC γ) - Y') - (V γ * Y'.map (σC γ) - Y').map Rr) :=
    entriesNormLe_sub₂ (entriesNormLe_mono₂ hD (le_mul_of_one_le_left (mul_nonneg hq0 hs.le) hC)) (small_map_of_fixed hT hC0 fD hD)
  have hZs : EntriesNormLe₃ (C * (C * (q * s))) Z := by
    rcases isEmpty_or_nonempty (Fin n × Fin 1) with e | e
    · intro i j; exact (e.false (i, j)).elim
    obtain ⟨⟨i0, j0⟩, hmax⟩ := Finite.exists_max fun ij : Fin n × Fin 1 => ‖Z ij.1 ij.2‖
    have ht : EntriesNormLe₃ ‖Z i0 j0‖ Z := fun i j => hmax (i, j)
    have S : EntriesNormLe₃ (max (C * (q * s)) (c * ‖Z i0 j0‖)) (Z.map (σC γ) - Z) := by
      rw [key]
      exact entriesNormLe_sub₂ (entriesNormLe_mono₂ hDR (le_max_left _ _)) (entriesNormLe_mono₂ (entriesNormLe_mul₂ c0 (norm_nonneg _) hVs
        (entriesNormLe_map_of_norm_eq (σC γ) (norm_σC γ) ht)) (le_max_right _ _))
    have h0 : ‖Z i0 j0‖ ≤ C * max (C * (q * s)) (c * ‖Z i0 j0‖) := by
      have a1 := hT.inj _ (fZ i0 j0)
      rw [show Rr (Z i0 j0) = 0 from congrFun (congrFun RZ i0) j0, sub_zero] at a1
      exact a1.trans (mul_le_mul_of_nonneg_left (by simpa using S i0 j0) hC0)
    have A0 : 0 ≤ C * (C * (q * s)) := mul_nonneg hC0 (mul_nonneg hC0 (mul_nonneg hq0 hs.le))
    have : ‖Z i0 j0‖ ≤ C * (C * (q * s)) := by
      rcases le_total (C * (q * s)) (c * ‖Z i0 j0‖) with hh | hh
      · rw [max_eq_right hh] at h0
        have : ‖Z i0 j0‖ ≤ 0 := by nlinarith [norm_nonneg (Z i0 j0)]
        linarith
      · rwa [max_eq_left hh] at h0
    exact entriesNormLe_mono₂ ht this
  refine ⟨Y'.map Rr, fR, small_map_of_fixed hT hC0 f' ?_, ?_⟩
  · rw [← sub_sub_cancel Y Y']
    exact entriesNormLe_sub₂ (entriesNormLe_mono₂ hY (le_mul_of_one_le_left (hs.le.trans hsb) hp1))
      (entriesNormLe_mono₂ s' (mul_le_mul_of_nonneg_left hsb hq0))
  · have e : Y - Y'.map Rr = (Y - Y') + Z := by rw [hZ]; abel
    rw [e]
    refine entriesNormLe_add₂ (entriesNormLe_mono₂ s' ?_) hZs
    have : q * s ≤ C * (q * s) := le_mul_of_one_le_left (mul_nonneg hq0 hs.le) hC
    nlinarith [mul_nonneg hq0 hs.le]

end

end AxSenMatrixApproximation
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false

namespace ColumnVectorConstant
open SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist AxSenMatrixApproximation SenMatrixLift
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def columnMatrixOfVector (v : Fin n → ℂ_[p]) : Matrix (Fin n) (Fin 1) ℂ_[p] := Matrix.of fun l _ => v l

theorem mulVec_col (A : Matrix (Fin n) (Fin n) ℂ_[p]) (v : Fin n → ℂ_[p]) (i : Fin n) (j : Fin 1) :
    (A * columnMatrixOfVector v) i j = (A *ᵥ v) i := by
  simp [columnMatrixOfVector, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem exists_c {u K : ℝ} (u1 : u < 1) (K0 : 0 < K) : ∃ c : ℕ, K * u ^ c ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (inv_pos.2 K0) u1
  refine ⟨c, ?_⟩
  have := mul_lt_mul_of_pos_left hc K0
  rw [mul_inv_cancel₀ K0.ne'] at this
  exact this.le

end ColumnVectorConstant

open SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist AxSenMatrixApproximation SenMatrixLift ColumnVectorConstant in
theorem approximate_invariants_finite_mod_prime_pow (p : ℕ) [Fact p.Prime] : NormalisedTracesExist p → DecompletionOverLambda p → ApproxInvariantsFiniteModPow p := by
  classical
  intro hC hD n H ρ δ hρ
  obtain ⟨C, hC1, hTS⟩ := hC
  obtain ⟨c, c0, cC, hDec⟩ := hD C hC1
  obtain ⟨F, Fo, Ff⟩ := W.fix_fld hρ
  obtain ⟨N, No, Ns⟩ := small_rep hρ δ (mul_pos c0 c0)
  set R : Γ p → Matrix (Fin n) (Fin n) ℂ_[p] := fun g => (ρ g).val.map (W.cI δ) with hR
  set F' : Subgroup (Γ p) := F.comap (MulAut.conj δ).toMonoidHom with hF'
  have F'o : IsOpen (F' : Set (Γ p)) :=
    Fo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  set H1 : Subgroup (Γ p) := H ⊓ F' ⊓ N with hH1
  have H1o : IsOpen (H1 : Set (Γ p)) := (hρ.1.inter F'o).inter No
  have fixR : ∀ g ∈ H1, ∀ u ∈ H, (R u).map (σC g) = R u := fun g hg u hu => by
    ext i j
    have h1 : (δ * g * δ⁻¹) ((ρ u).val i j) = (ρ u).val i j :=
      congrFun (congrFun (Ff _ hg.1.2 u hu) i) j
    have h2 : g (δ⁻¹ ((ρ u).val i j)) = δ⁻¹ ((ρ u).val i j) := by
      have := congrArg (δ⁻¹ : Γ p) h1
      simpa [AlgEquiv.mul_apply] using this
    have h3 : σC g ((δ⁻¹ ((ρ u).val i j) : Qp p) : ℂ_[p]) = ((δ⁻¹ ((ρ u).val i j) : Qp p) : ℂ_[p]) := by
      rw [σC_coe, h2]
    exact h3
  have Rmul : ∀ g ∈ H1, ∀ h ∈ H1, R (g * h) = R g * (R h).map (σC g) := fun g hg h hh => by
    rw [fixR g hg h hh.1.1]
    simp only [hR, hρ.2.1 g hg.1.1 h hh.1.1, Units.val_mul, Matrix.map_mul]
  have Rcont : ContinuousOn R H1 :=
    ((continuous_id.matrix_map (continuous_twistedComplexEmbedding δ)).comp_continuousOn hρ.2.2).mono fun g hg => hg.1.1
  have coc : IsContinuousMatrixOneCocycle σC H1 R := ⟨by simp [hR, rep_one hρ], Rmul, Rcont⟩
  obtain ⟨m, hm⟩ := hTS H1 H1o
  obtain ⟨γ, Rr, hT⟩ := hm m le_rfl
  obtain ⟨M, V, e1, e2, e3, e4⟩ := hDec ℂ_[p] σC H1 m γ Rr n R c (isSemilinearAction_padicComplex p) hT coc c0 le_rfl
    fun g hg => Ns g hg.2
  have U₂o : IsOpen ((Hmm H1 m : Subgroup (Γ p)) : Set (Γ p)) := CyclotomicGenerator.Hmm_open H1o m
  have := finiteDimensional_fixedSubspaceInPadicComplex (Hmm H1 m) U₂o
  obtain ⟨B1, -, sM⟩ := exists_entriesNormLe M.val
  obtain ⟨B2, -, sMi⟩ := exists_entriesNormLe M⁻¹.val
  set Bm := max 1 B1 with hBm
  set Bi := max 1 B2 with hBi
  have Bm1 : 1 ≤ Bm := le_max_left _ _
  have Bi1 : 1 ≤ Bi := le_max_left _ _
  have sM' : EntriesNormLe₃ Bm M.val := entriesNormLe_mono₂ sM (le_max_right _ _)
  have sMi' : EntriesNormLe₃ Bi M⁻¹.val := entriesNormLe_mono₂ sMi (le_max_right _ _)
  have hC0 : 0 ≤ C := by linarith
  set q := (p : ℝ) ^ p with hq
  have hp1 : (1 : ℝ) ≤ q := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  set u := ‖(p : ℂ_[p])‖ with hu
  have u0 : 0 < u := norm_pos_iff.2 p_ne_zero
  have u1 : u < 1 := norm_p_lt
  set K := Bm * (C * (C * (q * Bi))) with hK
  have K0 : 0 < K := by
    have : 0 < C * (C * (q * Bi)) := by
      have : 0 < C := by linarith
      have : 0 < q := by linarith
      have : 0 < Bi := by linarith
      positivity
    exact mul_pos (by linarith) this
  obtain ⟨c', hc'⟩ := exists_c u1 K0
  refine ⟨c', fun k => ?_⟩
  have ε0 : 0 < u ^ k / Bm := div_pos (pow_pos u0 k) (by linarith)
  obtain ⟨F0, hF0⟩ := fin_net (fixedSubspaceInPadicComplex (Hmm H1 m)) n (C * (q * Bi)) (u ^ k / Bm) ε0
  refine ⟨F0.image fun f => M.val *ᵥ f, fun x hx hinv => ?_⟩
  set X := columnMatrixOfVector x with hXd
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = M⁻¹.val * X := ⟨_, rfl⟩
  have hX : X = M.val * Y := by rw [hYd, ← Matrix.mul_assoc]; simp
  have sX : EntriesNormLe₃ 1 X := fun i j => by simpa [hXd, columnMatrixOfVector] using hx i
  have hY : EntriesNormLe₃ Bi Y := by rw [hYd]; simpa using entriesNormLe_mul₂ (by linarith) zero_le_one sMi' sX
  set s := Bi * u ^ (k + c') with hs
  have s0 : 0 < s := mul_pos (by linarith) (pow_pos u0 _)
  have sb : s ≤ Bi := by
    have : u ^ (k + c') ≤ 1 := pow_le_one₀ u0.le u1.le
    nlinarith
  have hinv' : ∀ g ∈ H1, EntriesNormLe₃ (u ^ (k + c')) (R g * X.map (σC g) - X) := fun g hg i j => by
    have := hinv g hg.1.1 i
    have e : (R g * X.map (σC g) - X) i j =
        (((ρ g).val.map (W.cI δ) *ᵥ fun l => σC g (x l)) - x) i := by
      simp [hXd, columnMatrixOfVector, hR, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e]; exact this
  have eqY : ∀ g ∈ H1, V g * Y.map (σC g) - Y = M⁻¹.val * (R g * X.map (σC g) - X) := fun g hg => by
    rw [hX, Matrix.map_mul, ← Matrix.mul_assoc, e1 g hg]
    simp [Matrix.mul_sub, ← Matrix.mul_assoc]
  have hYs : ∀ g ∈ H1, EntriesNormLe₃ s (V g * Y.map (σC g) - Y) := fun g hg => by
    rw [eqY g hg]; exact entriesNormLe_mul₂ (by linarith) (pow_pos u0 _).le sMi' (hinv' g hg)
  obtain ⟨Wm, fW, sW, sYW⟩ := approx hT hC1 c0.le cC (fun h hh => e2 h hh) (fun i j => e3 γ hT.mem i j)
    (e4 γ (Hmm_le H1 m hT.mem)) s0 sb hY hYs
  have hv : ∀ i, Wm i 0 ∈ fixedSubspaceInPadicComplex (Hmm H1 m) ∧ ‖Wm i 0‖ ≤ C * (q * Bi) := fun i =>
    ⟨mem_fixedSubspaceInPadicComplex U₂o fun g hg => fW i 0 g hg, sW i 0⟩
  obtain ⟨f0, hf0, hd⟩ := hF0 (fun i => Wm i 0) hv
  refine ⟨M.val *ᵥ f0, Finset.mem_image_of_mem _ hf0, fun i => ?_⟩
  have hT' : C * (C * (q * s)) ≤ u ^ k / Bm := by
    have e : C * (C * (q * s)) = (K * u ^ c') * (u ^ k / Bm) := by
      rw [hs, hK, pow_add]; field_simp
    rw [e]; exact mul_le_of_le_one_left ε0.le hc'
  have sD : EntriesNormLe₃ (u ^ k / Bm) ((Y - Wm) + (Wm - columnMatrixOfVector f0)) :=
    entriesNormLe_add₂ (entriesNormLe_mono₂ sYW hT') fun i j => by
      have := hd i; simpa [columnMatrixOfVector, Fin.fin_one_eq_zero j] using this
  have e : X - M.val * columnMatrixOfVector f0 = M.val * ((Y - Wm) + (Wm - columnMatrixOfVector f0)) := by
    rw [hX, show (Y - Wm) + (Wm - columnMatrixOfVector f0) = Y - columnMatrixOfVector f0 by abel, Matrix.mul_sub]
  have := entriesNormLe_mul₂ (by linarith) ε0.le sM' sD i 0
  rw [← e, Matrix.sub_apply, mulVec_col] at this
  have e' : X i 0 = x i := by simp [hXd, columnMatrixOfVector]
  rw [e', mul_div_cancel₀ _ (by linarith : Bm ≠ 0)] at this
  exact this

end
end PhiModuleTheory.T
end
section

open PadicHodge PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness
  PhiModuleTheory.T.AdditiveSectionConstruction PhiModuleTheory.T.QuotientGaloisInvariants

namespace PhiModuleTheory.T
theorem specB (p : ℕ) [Fact p.Prime] : FamilySpecializationWithUnitBall p := by
  intro A _ _ hA
  exact ⟨Lam hA, inferInstance, inferInstance, inferInstance, inferInstance, familyDeRhamRingTopology hA, sgL hA, CoordinateIndexSet hA,
    cL hA, th hA, ell hA, isIsometricSemilinearAction_coefficients, isFixedOrthonormalBasis_coefficients, AdicThickeningExists.difd_of_coef hA, gD_fixes_rD_aR,
    fun _ => ⟨ball, fun ⟨_, h⟩ => h ▸ norm_theta_integral_le_one _⟩, nhds_basis hA, fix_top hA,
    rDa_cont hA, fun E x δ hE => SpecializationPoints.points p hA E x δ hE⟩
end PhiModuleTheory.T
end
