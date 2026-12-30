import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
section

open scoped Matrix Topology
open PadicHodge Polynomial Filter

namespace PeriodModule
namespace SenCoefficientConvergence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_qpBar_lt_one : ‖(p : Qp p)‖ < 1 := by
  have h : ‖(p : Qp p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [show (p : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) by simp]
    exact PadicAlgCl.norm_extends p _
  rw [h]
  exact Padic.norm_p_lt_one

theorem isQpBarRep_of_isContinuousRep {E : PadicCoeffField p} {H : Subgroup (Γ p)} {N : ℕ} {V : Γ p → Matrix (Fin N) (Fin N) (OE E)}
    (hV : Rp H V) {σ : LRep p N} (he : ∀ g ∈ H, (σ g).val = (V g).map (OE E).val) : IsRepL H σ := by
  refine ⟨hV.op, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, he _ (H.mul_mem ha hb), he a ha, he b hb, hV.mul a ha b hb, Matrix.map_mul]
  · refine ContinuousOn.congr (f := fun g => (V g).map (OE E).val) ?_ (fun g hg => he g hg)
    intro g0 hg0
    refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_qpBar_lt_one (p := p))
    obtain ⟨U, hU, hd⟩ := hV.cts k
    have hn : {y : Γ p | g0⁻¹ * y ∈ U} ∈ 𝓝 g0 := by
      have hc : Continuous (fun y : Γ p => g0⁻¹ * y) := continuous_const.mul continuous_id
      refine hc.continuousAt.preimage_mem_nhds ?_
      simp only [inv_mul_cancel]
      exact hU.mem_nhds U.one_mem
    filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with y hy hyH
    have hyH' : g0⁻¹ * y ∈ H := H.mul_mem (H.inv_mem hg0) hyH
    have e : V y = V g0 * V (g0⁻¹ * y) := by rw [← hV.mul _ hg0 _ hyH', mul_inv_cancel_left]
    have hdv : (p : OE E) ^ k ∣ (V y - V g0) i j := by
      rw [e, show V g0 * V (g0⁻¹ * y) - V g0 = V g0 * (V (g0⁻¹ * y) - 1) by rw [mul_sub, mul_one], Matrix.mul_apply]
      exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (hd _ hy hyH' l j) _
    obtain ⟨c, hc⟩ := hdv
    have e2 : ((V y).map (OE E).val) i j - ((V g0).map (OE E).val) i j = (((V y - V g0) i j : OE E) : Qp p) := by
      simp [Matrix.sub_apply]
    rw [dist_eq_norm, e2, hc]
    have e3 : (((p : OE E) ^ k * c : OE E) : Qp p) = (p : Qp p) ^ k * (c : Qp p) := by simp
    rw [e3, norm_mul, norm_pow]
    calc ‖(p : Qp p)‖ ^ k * ‖(c : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k * 1 :=
          mul_le_mul_of_nonneg_left c.2.2 (pow_nonneg (norm_nonneg _) k)
      _ < ε := by rw [mul_one]; exact hk

theorem coeff_tend {N : ℕ} (a b : Fin N → Qp p) (t : ℕ → Qp p) (ht : Tendsto t atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun j => (∏ l, (X - C (a l + t j * b l))).coeff i) atTop (𝓝 ((∏ l, (X - C (a l))).coeff i)) := by
  set F : (Qp p)[X][X] := ∏ l, (X - C (C (a l) + X * C (b l))) with hF
  have hm : ∀ c : Qp p, (∏ l, (X - C (a l + c * b l))).coeff i = (F.coeff i).eval c := by
    intro c
    have : F.map (evalRingHom c) = ∏ l, (X - C (a l + c * b l)) := by
      simp only [hF, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, coe_evalRingHom, eval_add, eval_C, eval_mul,
        eval_X]
    rw [← this, Polynomial.coeff_map, coe_evalRingHom]
  have h0 : (∏ l, (X - C (a l))).coeff i = (F.coeff i).eval 0 := by
    rw [← hm 0]; simp
  simp only [hm, h0]
  exact ((F.coeff i).continuous.tendsto 0).comp ht

end
end SenCoefficientConvergence
end PeriodModule
end
section

open scoped Matrix Topology Classical
open PadicHodge Polynomial Filter

namespace PeriodModule
namespace SenPolynomialLimit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem wPol_mv {N : ℕ} (w s : Fin N → ℤ) (M q : ℕ) :
    PhiModuleTheory.T.wPol (p := p) (fun l => w l + M * p ^ q * s l) =
      ∏ l, (X - C ((w l : Qp p) + ((M : Qp p) * (p : Qp p) ^ q) * (s l : Qp p))) := by
  simp only [PhiModuleTheory.T.wPol]
  push_cast
  rfl

theorem t_tend {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (M : ℕ) :
    Tendsto (fun j => (M : Qp p) * (p : Qp p) ^ k j) atTop (𝓝 0) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (SenCoefficientConvergence.norm_p_qpBar_lt_one (p := p))).comp hk).const_mul (M : Qp p)
  simpa using this

theorem core (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) (hC : PhiModuleTheory.T.LimitsOfPointsProperty p) {E : PadicCoeffField p} {H : Subgroup (Γ p)}
    {N f m M : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} {V : Γ p → Matrix (Fin N) (Fin N) (OE E)} (hV : Rp H V)
    {σ : LRep p N} (he : ∀ g ∈ H, (σ g).val = (V g).map (OE E).val) {w s : Γ p → Fin N → ℤ} {A : ℕ → Qp p}
    {δ : Γ p} {W : Fin N → ℤ} (hdb : PhiModuleTheory.T.DBs σ δ W)
    (hL : Classicality.LimPts H f T π m M (fun h => (V h).map (OE E).val) w s A) :
    Finset.univ.val.map (w δ) = Finset.univ.val.map W := by
  obtain ⟨r, k, α, hk, hR, hcl, -⟩ := hL
  have hσ := SenCoefficientConvergence.isQpBarRep_of_isContinuousRep hV he
  set P : ℕ → ℕ → Prop := fun t j => ∀ g ∈ H, ∀ a b, ‖((r j g).val - (σ g).val) a b‖ ≤ 2 * ‖(p : Qp p)‖ ^ t
    with hP
  have P0 : ∀ j, P 0 j := by
    intro j g hg a b
    rw [pow_zero, mul_one, Matrix.sub_apply, he g hg, Matrix.map_apply]
    calc ‖(r j g).val a b - ((V g a b : OE E) : Qp p)‖ ≤ ‖(r j g).val a b‖ + ‖((V g a b : OE E) : Qp p)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ((hR j).1.2.1 g hg a b).1 (V g a b).2.2
      _ = 2 := by norm_num
  set ε : ℕ → ℝ := fun j => 2 * ‖(p : Qp p)‖ ^ Nat.findGreatest (fun t => P t j) j with hε
  have hbd : ∀ j, ∀ g ∈ H, ∀ a b, ‖((r j g).val - (σ g).val) a b‖ ≤ ε j :=
    fun j => Nat.findGreatest_spec (P := fun t => P t j) (Nat.zero_le j) (P0 j)
  have hfg : Tendsto (fun j => Nat.findGreatest (fun t => P t j) j) atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    have hpos : (0 : ℝ) < 2 * ‖(p : Qp p)‖ ^ K := by
      have : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      positivity
    filter_upwards [hcl _ hpos, eventually_ge_atTop K] with j hj hjK
    refine Nat.le_findGreatest hjK fun g hg a b => ?_
    rw [Matrix.sub_apply, he g hg]
    exact hj g hg a b
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (SenCoefficientConvergence.norm_p_qpBar_lt_one (p := p))).comp hfg).const_mul 2
    simpa [hε] using this
  have hPS := hS.isSen_of_hodgeBasis N σ δ W (hD.hb N σ δ W hdb)
  have hQS : ∀ j, PhiModuleTheory.T.IsSen (r j) δ (PhiModuleTheory.T.wPol (fun l => w δ l + M * p ^ k j * s δ l)) :=
    fun j => hS.isSen_of_hodgeBasis _ _ _ _ (hD.hb _ _ _ _ ((hR j).2.2.1 δ).2)
  have h1 := (hC N H σ r ε δ hσ (fun j => (hR j).1.1) hεt hbd).2 _ _ hPS hQS
  have h2 : ∀ i, Tendsto (fun j => (PhiModuleTheory.T.wPol (p := p) (fun l => w δ l + M * p ^ k j * s δ l)).coeff i) atTop
      (𝓝 ((PhiModuleTheory.T.wPol (p := p) (w δ)).coeff i)) := by
    intro i
    simp only [wPol_mv]
    exact SenCoefficientConvergence.coeff_tend (fun l => (w δ l : Qp p)) (fun l => (s δ l : Qp p)) _ (t_tend hk M) i
  have e : PhiModuleTheory.T.wPol (p := p) (w δ) = PhiModuleTheory.T.wPol (p := p) W :=
    Polynomial.ext fun i => tendsto_nhds_unique (h2 i) (h1 i)
  exact SameEmbeddingWeights.of_wPol e

end
end SenPolynomialLimit
end PeriodModule
end
section

open scoped Matrix Topology Classical
open PadicHodge Polynomial Filter

namespace PeriodModule
namespace SenLimitAppendedWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rp_twc_of_rp {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} (c : ℤ) (hV : Rp H V) : Rp H (cyclotomicTwist₂ c V) := by
  refine ⟨hV.op, FirstBlockPeriod.cyclotomicTwist_one c V hV.one, fun a ha b hb => FirstBlockPeriod.cyclotomicTwist_mul c V a b (hV.mul a ha b hb),
    fun k => ?_⟩
  obtain ⟨U1, o1, h1⟩ := hV.cts k
  obtain ⟨U3, o3, h3⟩ := FirstBlockPeriod.exists_open_p_pow_dvd_cyclotomicCharacter_zpow_sub_one (p := p) c k
  refine ⟨U1 ⊓ U3, by simp only [Subgroup.coe_inf]; exact o1.inter o3, fun g hg hgH a b => ?_⟩
  set u : A := algebraMap ℤ_[p] A ((chU g ^ c : ℤ_[p]ˣ) : ℤ_[p]) with hu
  have hd : (p : A) ^ k ∣ u - 1 := by
    have := map_dvd (algebraMap ℤ_[p] A) (h3 g hg.2)
    simpa [hu] using this
  have e : (cyclotomicTwist₂ c V g - 1) a b = u * (V g - 1) a b + (u - 1) * (1 : Matrix ι ι A) a b := by
    simp only [cyclotomicTwist₂, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hu]
    ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left (h1 g hg.1 hgH a b) _) (Dvd.dvd.mul_right hd _)

theorem multiset_map_fin_append {m m' : ℕ} (a : Fin m → ℤ) (b : Fin m' → ℤ) :
    Finset.univ.val.map (Fin.append a b) = Finset.univ.val.map a + Finset.univ.val.map b := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append]
  rfl

variable (p)
theorem senLimG_of (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) (hC : PhiModuleTheory.T.LimitsOfPointsProperty p) : SenLimG p := by
  intro E _ H f N m M T π V w s A δ W hV hdb hL
  exact SenPolynomialLimit.core hD hS hC hV (σ := toL V) (fun g _ => rfl) hdb hL

end
end SenLimitAppendedWeights
end PeriodModule
end
section

open scoped Matrix Topology Classical
open PadicHodge

namespace PeriodModule
namespace BlockSenLimit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem twistedBlockSum_val {E : PadicCoeffField p} {m m' : ℕ} (n j : ℤ) (ρ : Γ p → GL (Fin m) (OE E)) (ρ' : Γ p → GL (Fin m') (OE E))
    (g : Γ p) : (SemistableCompatibility.LowWeightSumCharacters.twistL (-n) (SemistableCompatibility.LowWeightSumCharacters.twistedDirectSumRep j (toL ρ) (toL ρ')) g).val =
      (cyclotomicTwist₂ (-n) (FirstBlockPeriod.blk (fun h => (ρ h).val) (fun h => (ρ' h).val) j) g).map (OE E).val := by
  rw [SemistableCompatibility.LowWeightSumCharacters.twistL_val₂, SemistableCompatibility.LowWeightSumCharacters.twistedDirectSumRep_val j (toL ρ) (toL ρ') (fun h => (ρ h).val) (fun h => (ρ' h).val) g rfl rfl,
    SemistableCompatibility.LowWeightSumCharacters.eps_eq]
  ext a b
  simp only [cyclotomicTwist₂, FirstBlockPeriod.blk, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [map_mul, AlgHom.commutes]

theorem fn_eq {m m' : ℕ} (n j : ℤ) (wt : Fin m → ℤ) (wt' : Fin m' → ℤ) :
    (fun l => Fin.append wt (fun l => wt' l - j) l - -n) = Fin.append (fun l => wt l + n) (fun l => wt' l - j + n) := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [Fin.append_left]; ring
  · simp only [Fin.append_right]; ring

variable (p)
theorem senLim_of (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) (hC : PhiModuleTheory.T.LimitsOfPointsProperty p) : SenLim p := by
  intro E _ H f m m' m₀ M T π ρ ρ' n j w s A δ wt wt' hρ hρ' d1 d2 hL
  set x := toL ρ
  set x' := toL ρ'
  have d2' : PhiModuleTheory.T.DBs (SemistableCompatibility.LowWeightSumCharacters.twistL j x') δ (fun l => wt' l - j) :=
    hD.twist m' ⊤ x' _ j δ wt' isOpen_univ (fun g _ => SemistableCompatibility.LowWeightSumCharacters.twistL_val₂ j x' g) d2
  have d3 : PhiModuleTheory.T.DBs (SemistableCompatibility.LowWeightSumCharacters.twistedDirectSumRep j x x') δ (Fin.append wt (fun l => wt' l - j)) :=
    hD.sum m m' ⊤ _ x (SemistableCompatibility.LowWeightSumCharacters.twistL j x') δ wt _ isOpen_univ (fun g _ => rfl) d1 d2'
  have d4 := hD.twist _ ⊤ _ (SemistableCompatibility.LowWeightSumCharacters.twistL (-n) (SemistableCompatibility.LowWeightSumCharacters.twistedDirectSumRep j x x')) (-n) δ _ isOpen_univ
    (fun g _ => SemistableCompatibility.LowWeightSumCharacters.twistL_val₂ (-n) _ g) d3
  rw [fn_eq] at d4
  have hV := SenLimitAppendedWeights.rp_twc_of_rp (-n) (FirstBlockPeriod.isContinuousRep_blockSum_twist j hρ hρ')
  have key := SenPolynomialLimit.core hD hS hC hV (fun g _ => twistedBlockSum_val n j ρ ρ' g) d4 hL
  rw [SenLimitAppendedWeights.multiset_map_fin_append] at key
  refine ⟨key, fun hg => ?_⟩
  refine WeightPartialSums.multiset_eq_of_add_eq_add (fun l => w δ (Fin.castAdd m' l)) (fun l => wt l + n) (fun l => w δ (Fin.natAdd m l))
    (fun l => wt' l - j + n) (fun l l' => (hg l l').1) (fun l l' => by linarith [(hg l l').2]) ?_
  rw [← SenLimitAppendedWeights.multiset_map_fin_append, Fin.append_castAdd_natAdd, key]

end
end BlockSenLimit
end PeriodModule
end
section

namespace PeriodModule

theorem senLimG (p : ℕ) [Fact p.Prime] : SenLimG p :=
  SenLimitAppendedWeights.senLimG_of p (PhiModuleTheory.T.deRhamBasis_laws p) (PhiModuleTheory.T.lawSMain p) (PhiModuleTheory.T.clPMain p)

theorem senLim (p : ℕ) [Fact p.Prime] : SenLim p :=
  BlockSenLimit.senLim_of p (PhiModuleTheory.T.deRhamBasis_laws p) (PhiModuleTheory.T.lawSMain p) (PhiModuleTheory.T.clPMain p)

end PeriodModule
end
