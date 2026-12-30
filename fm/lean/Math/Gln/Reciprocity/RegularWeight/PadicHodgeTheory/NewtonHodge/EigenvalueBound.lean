import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.LangTheorem
open scoped TensorProduct Classical
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.FrobeniusEigenvectorOrder
variable {p : ℕ} [Fact p.Prime]

def OrdGe (x : TT p) (C : ℤ) : Prop := ∀ δ : Γ p, ∃ y : BdRPlus p, evT δ x = ((tU p ^ C : (BdR p)ˣ) : BdR p) * dD p y

theorem decomp {l : ℚ_[p]} (h : l ≠ 0) : ∃ u : ℤ_[p]ˣ, l = (u : ℚ_[p]) * (p : ℚ_[p]) ^ l.valuation := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have n1 : ‖l * (p : ℚ_[p]) ^ (-l.valuation)‖ = 1 := by
    rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation h, inv_zpow', ← zpow_add₀]
    · simp
    · exact_mod_cast (Fact.out : p.Prime).ne_zero
  set z : ℤ_[p] := ⟨_, n1.le⟩
  have hz : IsUnit z := PadicInt.isUnit_iff.2 n1
  refine ⟨hz.unit, ?_⟩
  rw [IsUnit.unit_spec]
  change l = (l * (p : ℚ_[p]) ^ (-l.valuation)) * _
  rw [mul_assoc, ← zpow_add₀ hp, neg_add_cancel, zpow_zero, mul_one]

theorem eq_zero_of_map_eq_t_mul {a : Qp p} {y : BdRPlus p} (h : fD p a = W.tD p * y) : a = 0 := by
  have e := congrArg (thD p) h
  rw [thetaBdR_algClosureToBdRPlus, map_mul, (thetaBdR_eq_zero_iff_xi_dvd _).2 (W.tBdRPlus_associated_xi.symm.dvd), zero_mul] at e
  have := PadicComplex.norm_extends p a
  rw [e, norm_zero] at this
  exact norm_eq_zero.1 this.symm

theorem ev_alg (δ : Γ p) (a : Qp p) : evT δ (algebraMap (Qp p) (TT p) a) = fZ p (δ a) :=
  (congrArg (nz (fZ p) δ) (AlgHom.commutes (coeffTensorMap _ κT) a)).trans (nz_alg _ _ _)

theorem eval_t_zpow (δ : Γ p) (n : ℤ) : evT δ ((tT p ^ n : (TT p)ˣ) : TT p) = ((tU p ^ n : (BdR p)ˣ) : BdR p) := by
  have : Units.map (evT δ : TT p →* BdR p) (tT p) = tU p := Units.ext (evalTensor_t_eq_tUnit δ)
  rw [← this, ← map_zpow]
  rfl

def primeUnitOfPeriodRing : (TT p)ˣ := Units.map (algebraMap (Qp p) (TT p) : Qp p →* TT p)
  (Units.mk0 (p : Qp p) (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem frobenius_t_zpow (n : ℤ) : algClosureTensorMap φT ((tT p ^ n : (TT p)ˣ) : TT p) = ((primeUnitOfPeriodRing ^ n : (TT p)ˣ) : TT p) * ((tT p ^ n : (TT p)ˣ) : TT p) := by
  have : Units.map ((algClosureTensorMap (φT (p := p)) : TT p →ₐ[Qp p] TT p) : TT p →* TT p) (tT p) = primeUnitOfPeriodRing * tT p := Units.ext (by
    rw [Units.coe_map, Units.val_mul, primeUnitOfPeriodRing, Units.coe_map, Units.val_mk0]
    exact (tT_φ).trans (congrArg (· * (tT p).val) (map_natCast (algebraMap (Qp p) (TT p)) p).symm))
  rw [← Units.val_mul, ← mul_zpow, ← this, ← map_zpow]
  rfl

theorem coe_pU_zpow (n : ℤ) : ((primeUnitOfPeriodRing ^ n : (TT p)ˣ) : TT p) = algebraMap (Qp p) (TT p) ((p : Qp p) ^ n) := by
  rw [primeUnitOfPeriodRing, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rfl

theorem alg_u {l : ℚ_[p]} {u : ℤ_[p]ˣ} (hu : l = (u : ℚ_[p]) * (p : ℚ_[p]) ^ l.valuation) :
    (p : Qp p) ^ (-l.valuation) * algebraMap ℚ_[p] (Qp p) l = algebraMap ℤ_[p] (Qp p) u := by
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨v, hv⟩ : ∃ v, v = l.valuation := ⟨_, rfl⟩
  rw [← hv] at hu ⊢
  rw [hu, map_mul, map_zpow₀, map_natCast]
  rw [mul_left_comm, ← zpow_add₀ hp, neg_add_cancel, zpow_zero, mul_one, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  rfl

theorem fin {z : TT p} (hz : z ≠ 0) {l : ℚ_[p]} (hl : l ≠ 0)
    (hφ : algClosureTensorMap φT z = algebraMap (Qp p) (TT p) (algebraMap ℚ_[p] (Qp p) l) * z) {C : ℤ} (hC : OrdGe z C) :
    C ≤ l.valuation := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  set m := l.valuation with hm
  obtain ⟨u, hu⟩ := decomp hl
  obtain ⟨w, hw1, hw2, hw3⟩ := NonPolarizableAndCovers.LangTheoremAinf.lang u
  set x := w.val * ((tT p ^ (-m) : (TT p)ˣ) : TT p) * z with hxd
  have hx : algClosureTensorMap φT x = x := by
    have e2 : algebraMap (Qp p) (TT p) ((p : Qp p) ^ (-m)) * algebraMap (Qp p) (TT p) (algebraMap ℚ_[p] (Qp p) l) =
        algebraMap (Qp p) (TT p) (algebraMap ℤ_[p] (Qp p) u) := by rw [← map_mul, alg_u hu]
    rw [hxd, map_mul, map_mul, frobenius_t_zpow, hφ, coe_pU_zpow]
    conv_rhs => rw [← hw3, ← e2]
    ring
  have hxt : ∀ δ, ∃ y', evT δ x = dD p (W.tD p * y') := fun δ => by
    obtain ⟨yw, hyw⟩ := mem_F0.1 hw1 δ
    obtain ⟨y, hy⟩ := hC δ
    obtain ⟨n, hn⟩ : ∃ n : ℕ, C - m = (n : ℤ) + 1 := ⟨(C - m).toNat - 1, by omega⟩
    refine ⟨yw * W.tD p ^ n * y, ?_⟩
    have ht : ((tU p ^ (-m) : (BdR p)ˣ) : BdR p) * ((tU p ^ C : (BdR p)ˣ) : BdR p) =
        dD p (W.tD p) * dD p (W.tD p) ^ n := by
      rw [← Units.val_mul, ← zpow_add, neg_add_eq_sub, hn, zpow_add_one, zpow_natCast, Units.val_mul,
        Units.val_pow_eq_pow_val, tUnit_bdR_val, mul_comm]
    rw [hxd, map_mul, map_mul, ← hyw, eval_t_zpow, hy, map_mul, map_mul, map_mul, map_pow]
    rw [show dD p yw * ((tU p ^ (-m) : (BdR p)ˣ) : BdR p) * (((tU p ^ C : (BdR p)ˣ) : BdR p) * dD p y) =
      dD p yw * (((tU p ^ (-m) : (BdR p)ˣ) : BdR p) * ((tU p ^ C : (BdR p)ˣ) : BdR p)) * dD p y by ring, ht]
    ring
  have hxF : x ∈ F0 p := mem_F0.2 fun δ => by
    obtain ⟨y', hy'⟩ := hxt δ
    exact ⟨_, hy'.symm⟩
  obtain ⟨a, ha⟩ := F0_fs x hxF hx
  have ha0 : a = 0 := by
    obtain ⟨y', hy'⟩ := hxt 1
    have e := congrArg (evT 1) ha
    rw [ev_alg, hy', AlgEquiv.one_apply] at e
    exact eq_zero_of_map_eq_t_mul (dD_injective e.symm)
  have hx0 : ((w * tT p ^ (-m) : (TT p)ˣ) : TT p) * z = 0 := by
    rw [Units.val_mul, ← hxd, ha, ha0, map_zero]
  exact hz ((Units.mul_right_eq_zero _).1 hx0)

theorem fin_norm {z : TT p} (hz : z ≠ 0) {l : ℚ_[p]} (hl : l ≠ 0)
    (hφ : algClosureTensorMap φT z = algebraMap (Qp p) (TT p) (algebraMap ℚ_[p] (Qp p) l) * z) {C : ℤ} (hC : OrdGe z C) :
    ‖algebraMap ℚ_[p] (Qp p) l‖ ≤ ‖((p : ℕ) : Qp p)‖ ^ C := by
  have h := fin hz hl hφ hC
  have e : ‖((p : ℕ) : Qp p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), PadicAlgCl.norm_extends, Padic.norm_p]
  rw [PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation hl, e, inv_zpow']
  exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

end NonPolarizableAndCovers.FrobeniusEigenvectorOrder
