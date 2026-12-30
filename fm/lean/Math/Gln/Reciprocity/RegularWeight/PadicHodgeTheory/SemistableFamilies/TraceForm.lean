import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.AdmissibleSublattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.TraceFormMatrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d : ℕ}
  (e : Module.Basis (Fin d) ℤ_[p] A)

theorem bb_repr_finProdFinEquiv {n : ℕ} (v : Fin n → A) (i l) :
    (bb n e).repr v (finProdFinEquiv (i, l)) = e.repr (v i) l := by
  rw [bb, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.repr_reindex_apply,
    Pi.basis_repr]
  rfl

theorem restrictScalarsMatrix_apply₃ {n : ℕ} (a : Matrix (Fin n) (Fin n) A) (i j k l) :
    rM e a (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = e.repr (a i j * e l) k := by
  rw [rM, LinearMap.toMatrix_apply, bb_finProdFinEquiv_eq_single, LinearMap.restrictScalars_apply, Matrix.toLin'_apply, bb_repr_finProdFinEquiv]
  congr 2
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

def trM (n : ℕ) : Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p] := fun a b =>
  if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
    Algebra.trace ℤ_[p] A (e (finProdFinEquiv.symm a).2 * e (finProdFinEquiv.symm b).2) else 0

theorem traceFormMatrix_apply {n : ℕ} (i : Fin n) (k : Fin d) (j : Fin n) (l : Fin d) :
    trM e n (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      if i = j then Algebra.trace ℤ_[p] A (e k * e l) else 0 := by
  simp [trM]

theorem sum_fp {n : ℕ} {M : Type} [AddCommMonoid M] (f : Fin (n * d) → M) :
    ∑ b, f b = ∑ i : Fin n, ∑ k : Fin d, f (finProdFinEquiv (i, k)) :=
  (Equiv.sum_comp finProdFinEquiv f).symm.trans (Fintype.sum_prod_type _)

theorem tr_repr (x z : A) :
    ∑ k, Algebra.trace ℤ_[p] A (x * e k) * e.repr z k = Algebra.trace ℤ_[p] A (x * z) := by
  conv_rhs => rw [← e.sum_repr z]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]

theorem traceFormMatrix_mul_restrictScalarsMatrix {n : ℕ} (a : Matrix (Fin n) (Fin n) A) : trM e n * rM e aᵀ = (rM e a)ᵀ * trM e n := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fp, sum_fp]
  simp only [traceFormMatrix_apply, restrictScalarsMatrix_apply₃, Matrix.transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [tr_repr]
  rw [show ∑ l', e.repr (a j i * e k) l' * Algebra.trace ℤ_[p] A (e l' * e l) =
      ∑ l', Algebra.trace ℤ_[p] A (e l * e l') * e.repr (a j i * e k) l' from
    Finset.sum_congr rfl fun _ _ => by rw [mul_comm, mul_comm (e _)], tr_repr]
  congr 1; ring

include e in
theorem exists_mul [IsDomain A] {y : A} (hy : y ≠ 0) :
    ∃ (w : A) (c : ℤ_[p]), c ≠ 0 ∧ w * y = algebraMap ℤ_[p] A c := by
  classical
  set M := LinearMap.toMatrix e e (LinearMap.mulLeft ℤ_[p] y)
  have hL : Matrix.toLin e e M = LinearMap.mulLeft ℤ_[p] y := Matrix.toLin_toMatrix e e _
  have hM : M.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : Matrix.toLin e e M (e.equivFun.symm v) = 0 := by
      rw [Matrix.toLin_apply]
      have e1 : ⇑(e.repr (e.equivFun.symm v)) = v := e.equivFun.apply_symm_apply v
      rw [e1, h]; simp
    rw [hL, LinearMap.mulLeft_apply] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hy h2
    · exact hv (by have e2 := congrArg e.equivFun h2; rwa [e.equivFun.apply_symm_apply, map_zero] at e2)
  refine ⟨Matrix.toLin e e M.adjugate 1, M.det, hM, ?_⟩
  have h3 := congrArg (fun X => Matrix.toLin e e X 1) (Matrix.mul_adjugate M)
  simp only [Matrix.toLin_mul e e e, LinearMap.comp_apply, hL, LinearMap.mulLeft_apply] at h3
  rw [mul_comm, h3, map_smul, Matrix.toLin_one, LinearMap.smul_apply, LinearMap.id_apply,
    Algebra.algebraMap_eq_smul_one]

theorem traceFormMatrix_det_ne_zero [IsDomain A] (n : ℕ) : (trM e n).det ≠ 0 := by
  have := Module.Free.of_basis e
  intro h0
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
    by_contra hc; exact hv (funext fun x => not_not.1 fun h' => hc ⟨x, h'⟩)
  obtain ⟨⟨i, k0⟩, rfl⟩ := finProdFinEquiv.surjective x
  set y : A := ∑ l, v (finProdFinEquiv (i, l)) • e l with hy_def
  have hy : y ≠ 0 := fun hy => hx (by
    have := congrArg (fun z => e.repr z k0) hy
    simpa [y, map_sum, Finsupp.single_apply] using this)
  have ht : ∀ k, Algebra.trace ℤ_[p] A (e k * y) = 0 := fun k => by
    have := congrFun h (finProdFinEquiv (i, k))
    rw [Matrix.mulVec, dotProduct, sum_fp] at this
    simp only [traceFormMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] at this
    rw [← this, hy_def, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
  have hall : ∀ x : A, Algebra.trace ℤ_[p] A (x * y) = 0 := fun x => by
    rw [← e.sum_repr x, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [smul_mul_assoc, LinearMap.map_smul, ht, smul_zero]
  obtain ⟨w, c, hc, hw⟩ := exists_mul e hy
  have h5 := hall w
  rw [hw, Algebra.trace_algebraMap, Module.finrank_eq_card_basis e, Fintype.card_fin] at h5
  have hd : d ≠ 0 := by
    rintro rfl; exact hy (by simp [y])
  exact hc ((smul_eq_zero.1 h5).resolve_left hd)

end SemistableCompatibility.CrystallineLimits.TraceFormMatrix
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData SemistableCompatibility
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.RestrictionScalarsAdmissible
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d n h : ℕ}
  (e : Module.Basis (Fin d) ℤ_[p] A)

theorem restrictScalarsMatrix_one₂ : rM e (1 : Matrix (Fin n) (Fin n) A) = 1 := by
  rw [rM, Matrix.toLin'_one]; exact LinearMap.toMatrix_id _

theorem restrictScalarsMatrix_inv (M : GL (Fin n) A) : rM e (M⁻¹).val = (rM e M.val)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← restrictScalarsMatrix_mul₂, Units.inv_mul, restrictScalarsMatrix_one₂])).symm

theorem restrictScalarsMatrix_smul (c : ℤ_[p]) (M : Matrix (Fin n) (Fin n) A) :
    rM e (algebraMap ℤ_[p] A c • M) = c • rM e M := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [Matrix.smul_apply, TraceFormMatrix.restrictScalarsMatrix_apply₃, TraceFormMatrix.restrictScalarsMatrix_apply₃, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem dualTwist_val {m : ℕ} {R : Type} [CommRing R] [Algebra ℤ_[p] R] (r : Γ p → GL (Fin m) R) (g : Γ p) :
    (dualCyclotomicTwist h r g).val = algebraMap ℤ_[p] R (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-(h : ℤ))).val •
      ((r g)⁻¹.val)ᵀ := by
  rw [dualCyclotomicTwist, BreuilKisin.GaloisInvariantsOfPeriods.tw_val]; rfl

theorem trM_key (ρ' : Γ p → GL (Fin n) A) (ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (g : Γ p) :
    TraceFormMatrix.trM e n * rM e (dualCyclotomicTwist h ρ' g).val = (dualCyclotomicTwist h ρ₀ g).val * TraceFormMatrix.trM e n := by
  rw [dualTwist_val, dualTwist_val, restrictScalarsMatrix_smul, Matrix.mul_smul, TraceFormMatrix.traceFormMatrix_mul_restrictScalarsMatrix,
    show (ρ₀ g)⁻¹.val = rM e (ρ' g)⁻¹.val by rw [restrictScalarsMatrix_inv, ← h0, Matrix.coe_units_inv],
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.smul_mul]

theorem aS_unit {c : ℤ_[p]} (hc : c ≠ 0) : IsUnit (coeffToPolynomialPeriods p ℤ_[p] c) := by
  rw [PadicInt.unitCoeff_spec hc, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff hc).isUnit.map _).mul (SublatticePrimePowerUnit.pS_unit p _)

theorem admissible_of_restrictScalars (hO : T.PeriodFormalOperations p) (hA : Coef p A) (H : Subgroup (Γ p)) (ρ' : Γ p → GL (Fin n) A)
    (ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]) (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (adm : IsSemistableBoundedWeights H ρ₀ h) :
    IsSpannedByInvariantPeriods H ρ' h := by
  obtain ⟨-, -, -, -, -, hres⟩ := PeriodPolynomialScalars.exists_restriction_of_scalars_polynomialPeriods hO hA e ρ' H h
  obtain ⟨P, Q, hP, hPQ⟩ := adm
  obtain ⟨P', Q', h1, h2, -⟩ := hres (n * d) P (Q * (uM e n).map (coeffToPolynomialPeriods p ℤ_[p]))
    (fun g hg => by rw [← h0]; exact hP g hg)
    (by rw [← Matrix.mul_assoc, hPQ, Matrix.smul_mul, Matrix.one_mul])
  exact ⟨n * d, P', Q', h1, h2⟩

theorem admissible_dualTwist_of_restrictScalars [IsDomain A] (hO : T.PeriodFormalOperations p) (hA : Coef p A) (H : Subgroup (Γ p))
    (ρ' : Γ p → GL (Fin n) A) (ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (adm : IsSemistableBoundedWeights H ρ₀ h) : IsSpannedByInvariantPeriods H (dualCyclotomicTwist h ρ') h := by
  obtain ⟨Pd, Qd, hPd, hPQd⟩ := hO.dual ℤ_[p] (n * d) h H ρ₀ ((fn p) ℤ_[p] isFiniteFlatAlgebra_padicInt_self).1 adm
  obtain ⟨-, -, -, -, -, hres⟩ := PeriodPolynomialScalars.exists_restriction_of_scalars_polynomialPeriods hO hA e (dualCyclotomicTwist h ρ') H h
  set D := TraceFormMatrix.trM e n with hD
  have hdet : D.det ≠ 0 := TraceFormMatrix.traceFormMatrix_det_ne_zero e n
  have hk : ∀ g, rM e (dualCyclotomicTwist h ρ' g).val * D.adjugate = D.adjugate * (dualCyclotomicTwist h ρ₀ g).val := fun g => by
    apply smul_right_injective _ hdet
    calc D.det • (rM e (dualCyclotomicTwist h ρ' g).val * D.adjugate) =
          D.adjugate * (D * rM e (dualCyclotomicTwist h ρ' g).val) * D.adjugate := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = D.adjugate * (dualCyclotomicTwist h ρ₀ g).val * (D * D.adjugate) := by
          rw [trM_key e ρ' ρ₀ h0 g]; simp only [Matrix.mul_assoc, ← hD]
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  obtain ⟨u, hu⟩ := aS_unit hdet
  have hinv : ∀ g ∈ H, (rM e (dualCyclotomicTwist h ρ' g).val).map (coeffToPolynomialPeriods p ℤ_[p]) *
      (D.adjugate.map (coeffToPolynomialPeriods p ℤ_[p]) * Pd).map (galoisActionPolynomial ℤ_[p] g) = D.adjugate.map (coeffToPolynomialPeriods p ℤ_[p]) * Pd := by
    intro g hg
    rw [Matrix.map_mul, SublatticePrimePowerUnit.map_coeffToPolynomialPeriods_galoisAction p, ← Matrix.mul_assoc, ← Matrix.map_mul, hk, Matrix.map_mul,
      Matrix.mul_assoc, hPd g hg]
  have hpq : D.adjugate.map (coeffToPolynomialPeriods p ℤ_[p]) * Pd *
      ((↑u⁻¹ : SemistablePeriodRing₂ p ℤ_[p]) • (Qd * (D * uM e n).map (coeffToPolynomialPeriods p ℤ_[p]))) =
      tSp p ℤ_[p] ^ h • (uM e n).map (coeffToPolynomialPeriods p ℤ_[p]) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Pd, hPQd, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, map_smul', ← hu, smul_comm ((↑u⁻¹ : SemistablePeriodRing₂ p ℤ_[p])), smul_smul, smul_smul, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨P', Q', h1, h2, -⟩ := hres (n * d) _ _ hinv hpq
  exact ⟨n * d, P', Q', h1, h2⟩

end SemistableCompatibility.CrystallineLimits.RestrictionScalarsAdmissible
end
end
section
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.LimitsOfData SemistableCompatibility.CrystallineLimits.LatticeQuotientNormDivisibility
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.VectorCoordinateSums
variable {p : ℕ} [Fact p.Prime]

theorem semistableWeights_congr {n : ℕ} {H : Subgroup (Γ p)} {ρ τ : LRep p n} {S : Set ℤ} (e : ∀ g ∈ H, ρ g = τ g)
    (h : SWt H ρ S) : SWt H τ S := by
  obtain ⟨⟨hr, W, hW⟩, hw⟩ := h
  refine ⟨⟨PerfectRingCohomology.PhiModuleAlgebra.rep_congr hr fun g hg => by rw [e g hg], W, fun g hg => ?_⟩, fun γ i hi => hw γ i ?_⟩
  · have := hW g hg
    simp only [act] at this ⊢
    rwa [← e g hg]
  · have hs : HodgeTateSpace H τ γ i = HodgeTateSpace H ρ γ i := by
      ext x
      exact ⟨fun hx => ⟨fun g hg => by rw [e g hg]; exact hx.1 g hg, hx.2⟩,
        fun hx => ⟨fun g hg => by rw [← e g hg]; exact hx.1 g hg, hx.2⟩⟩
    rwa [← hs]

theorem semistableWeights_Icc_of_boundedWeights (hO : SemistableCompatibility.T.PeriodFormalOperations p) (hSq : SemistableCompatibility.T.SqP p) (hInt : SemistableCompatibility.T.SemistableIntegralPeriods p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
    {N d h : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N}
    {ρ' : Γ p → GL (Fin N) (OE E)} (hρ : IsRepL H ρ) (he : ∀ g ∈ H, toL ρ' g = ρ g)
    (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (ρ₀ : Γ p → GL (Fin (N * d)) ℤ_[p])
    (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (hom : BreuilKisin.Hom H ρ₀) (adm : IsSemistableBoundedWeights H ρ₀ h) :
    SWt H ρ (Set.Icc 0 h) := by
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  have hA : Coef p (OE E) := ((BreuilKisin.fn p) _ ff).1
  have s := hSq (OE E) N h H ρ' ff inferInstance hρ.1 (RestrictionScalarsAdmissible.admissible_of_restrictScalars e hO hA H ρ' ρ₀ h0 adm)
    (RestrictionScalarsAdmissible.admissible_dualTwist_of_restrictScalars e hO hA H ρ' ρ₀ h0 adm)
  have hr' : IsRepL H (toL ρ') := PerfectRingCohomology.PhiModuleAlgebra.rep_congr hρ fun g hg => by rw [he g hg]
  exact semistableWeights_congr he ((hInt E N h H ρ' inferInstance hr').1.1 s)

def CoordinateMatrix {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d s : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (w : Fin s → Fin n → A) : Matrix (Fin (n * d)) (Fin s) ℤ_[p] :=
  Matrix.of fun c i => (bb n e).repr (w i) c

theorem coordinateMatrix_mulVec {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d s : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (w : Fin s → Fin n → A) (y : Fin s → ℤ_[p]) : CoordinateMatrix e w *ᵥ y = (bb n e).equivFun (∑ i, y i • w i) := by
  ext c; simp [CoordinateMatrix, Matrix.mulVec, dotProduct, map_sum, mul_comm]

theorem sum_U {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d s : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (w : Fin s → Fin n → A) (σ' : Γ p → GL (Fin n) A) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (h0 : ∀ g, (σ₀ g).val = rM e (σ' g).val) (c : Γ p →₀ (Fin s → ℤ_[p])) :
    (c.sum fun g y => (σ₀ g).val *ᵥ (CoordinateMatrix e w *ᵥ y)) =
      (bb n e).equivFun (c.sum fun g y => (σ' g).val *ᵥ ∑ i, y i • w i) := by
  rw [map_finsuppSum]; simp only [h0, restrictScalarsMatrix_mulVec, coordinateMatrix_mulVec, LinearEquiv.symm_apply_apply]

theorem sum_R {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (σ' : Γ p → GL (Fin n) A) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (h0 : ∀ g, (σ₀ g).val = rM e (σ' g).val) (c : Γ p →₀ (Fin (n * d) → ℤ_[p])) :
    (c.sum fun g y => (σ₀ g).val *ᵥ y) =
      (bb n e).equivFun (c.sum fun g y => (σ' g).val *ᵥ ∑ i, y i • bb n e i) := by
  rw [map_finsuppSum]; simp only [h0, restrictScalarsMatrix_mulVec, Module.Basis.equivFun_symm_apply]

theorem sum_coe {E : PadicCoeffField p} {n s : ℕ} {H : Subgroup (Γ p)} {σ : LRep p n} {σ' : Γ p → GL (Fin n) (OE E)}
    (he : ∀ g ∈ H, toL σ' g = σ g) (w : Fin s → Fin n → OE E) (u : Fin s → Fin n → Qp p)
    (hw : ∀ i a, ((w i a : OE E) : Qp p) = u i a) (c : Γ p →₀ (Fin s → ℤ_[p])) (hc : ∀ g ∈ c.support, g ∈ H) :
    (c.sum fun g y => (σ g).val *ᵥ ∑ i, y i • u i) =
      fun a => (((c.sum fun g y => (σ' g).val *ᵥ ∑ i, y i • w i) a : OE E) : Qp p) := by
  funext a
  simp only [Finsupp.sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun g hg => by rw [← he g (hc g hg)]]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Algebra.smul_def, ← hw, toL_val_apply]

end SemistableCompatibility.CrystallineLimits.VectorCoordinateSums
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData SemistableCompatibility.CrystallineLimits.LatticeQuotientNormDivisibility SemistableCompatibility.CrystallineLimits.VectorCoordinateSums
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.TorsionLiuBaseCase₂
variable {p : ℕ} [Fact p.Prime]

def TraceFormHypothesis (N : ℕ) (lo hi : ℤ) (H : Subgroup (Γ p)) (ρ : LRep p N) : Prop :=
  ∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i a, ‖x i a‖ ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p)
      (D : Set (Γ p)), D ⊆ H ∧ (H : Set (Γ p)) ⊆ closure D ∧
      (∀ j, SWt H (σ j) (Set.Icc lo hi) ∧ IsIntegralRepOn H (σ j) ∧ ∀ i a, ‖u j i a‖ ≤ 1) ∧
      ∀ c : Γ p →₀ (Fin s → ℤ_[p]), (∀ g ∈ c.support, g ∈ D) →
        (∀ j, (c.sum fun g y => (σ j g).val *ᵥ ∑ i, y i • u j i) = 0) →
        ∀ a, ‖(c.sum fun g y => (ρ g).val *ᵥ ∑ i, y i • x i) a‖ ≤ ‖(p : Qp p)‖ ^ m

theorem side (hO : SemistableCompatibility.T.PeriodFormalOperations p) (hInt : SemistableCompatibility.T.SemistableIntegralPeriods p) {n s h : ℕ} {H : Subgroup (Γ p)} {σ : LRep p n} (u : Fin s → Fin n → Qp p)
    (hc : SWt H σ (Set.Icc 0 h)) (hi : IsIntegralRepOn H σ) (hu : ∀ i a, ‖u i a‖ ≤ 1) :
    ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] (OE E))
      (σ' : Γ p → GL (Fin n) (OE E)) (w : Fin s → Fin n → OE E) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]),
      (∀ g ∈ H, toL σ' g = σ g) ∧ (∀ i a, ((w i a : OE E) : Qp p) = u i a) ∧
      (∀ g, (σ₀ g).val = rM e (σ' g).val) ∧ BreuilKisin.Hom H σ₀ ∧ IsSemistableBoundedWeights H σ₀ h := by
  have hr : IsRepL H σ := hc.1.1
  have : Finite (Set.range fun z : Fin s × Fin n => u z.1 z.2) := (Set.finite_range _).to_subtype
  have fd0 : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun z : Fin s × Fin n => u z.1 z.2)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨E, σ', hE, fdE, he⟩ := (PadicHodge.trans p).fld n H σ hr hi _ fd0
  have := fdE
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨σ₀, r, h0, hPQ, -, -⟩ := PeriodPolynomialScalars.exists_restriction_of_scalars_polynomialPeriods hO ((BreuilKisin.fn p) _ ff).1 e σ' H h
  have hadm : IsSemistableBoundedWeights H σ' h → IsSemistableBoundedWeights H σ₀ h := fun ⟨P, Q, a, b⟩ =>
    ⟨r P, r Q, (hPQ P Q a b).1, (hPQ P Q a b).2.1⟩
  have hw : ∀ i a, u i a ∈ OE E := fun i a =>
    ⟨hE (IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩), hu i a⟩
  refine ⟨E, fdE, d, e, σ', fun i a => ⟨u i a, hw i a⟩, σ₀, he, fun i a => rfl, h0,
    hom0 e h0 (hom_of hr he), hadm ?_⟩
  have hr' : IsRepL H (toL σ') := PerfectRingCohomology.PhiModuleAlgebra.rep_congr hr fun g hg => by rw [he g hg]
  have cw' : SWt H (toL σ') (Set.Icc 0 h) := semistableWeights_congr (fun g hg => (he g hg).symm) hc
  exact (hInt E n h H σ' fdE hr').1.2 cw'

theorem case0 (hO : SemistableCompatibility.T.PeriodFormalOperations p) (hSq : SemistableCompatibility.T.SqP p) (hInt : SemistableCompatibility.T.SemistableIntegralPeriods p) (hz : TLz p) (hq : TLq p) {N h : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N} (hρ : IsRepL H ρ)
    (hi : IsIntegralRepOn H ρ) (hy : TraceFormHypothesis N 0 h H ρ) : SWt H ρ (Set.Icc 0 h) := by
  have fd0 : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (∅ : Set (Qp p))) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => absurd hx (Set.notMem_empty x)
  obtain ⟨E, ρ', -, fdE, he⟩ := (PadicHodge.trans p).fld N H ρ hρ hi _ fd0
  have := fdE
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨ρ₀, -, h0, -, -, -⟩ := PeriodPolynomialScalars.exists_restriction_of_scalars_polynomialPeriods hO ((BreuilKisin.fn p) _ ff).1 e ρ' H h
  have hom : BreuilKisin.Hom H ρ₀ := hom0 e h0 (hom_of hρ he)
  refine semistableWeights_Icc_of_boundedWeights hO hSq hInt hρ he e ρ₀ h0 hom (hz (N * d) h H ρ₀ hρ.1 fun m => ?_)
  obtain ⟨J, fJ, n, σ, u, D, hDH, hcl, hσ, hrel⟩ :=
    hy m (N * d) (fun i a => ((bb N e i a : OE E) : Qp p)) fun i a => (bb N e i a).2.2
  choose E' fd' d' e' σ' w σ₀ hs using fun j => side hO hInt (u j) (hσ j).1 (hσ j).2.1 (hσ j).2.2
  refine hq (N * d) h m H ρ₀ J (fun j => n j * d' j) σ₀ (fun j => CoordinateMatrix (e' j) (w j)) D hom
    (fun j => ⟨(hs j).2.2.2.1, (hs j).2.2.2.2⟩) hDH ?_ ?_
  · intro g hg M
    have ev := (eventually_matrixDvd_restrictScalarsMatrix_sub hρ he e hg M).and
      (Filter.eventually_all.2 fun j => eventually_matrixDvd_restrictScalarsMatrix_sub (hσ j).1.1.1 (hs j).1 (e' j) hg M)
    obtain ⟨x, hxD, h1, h2⟩ := ((mem_closure_iff_frequently.1 (hcl hg)).and_eventually ev).exists
    refine ⟨x, hxD, ?_, fun j => ?_⟩
    · rw [h0, h0]; exact h1.2
    · rw [(hs j).2.2.1, (hs j).2.2.1]; exact (h2 j).2
  · intro c hc hj i
    have hcH : ∀ g ∈ c.support, g ∈ H := fun g hg => hDH (hc g hg)
    have hsig : ∀ j, (c.sum fun g y => (σ j g).val *ᵥ ∑ i, y i • u j i) = 0 := fun j => by
      have := hj j
      rw [sum_U (e' j) (w j) (σ' j) (σ₀ j) (hs j).2.2.1 c] at this
      rw [sum_coe (hs j).1 (w j) (u j) (hs j).2.1 c hcH, (LinearEquiv.map_eq_zero_iff _).1 this]
      funext a; simp
    have hb := hrel c hc hsig
    have eq := sum_coe he (fun i => bb N e i) (fun i a => ((bb N e i a : OE E) : Qp p)) (fun i a => rfl) c hcH
    rw [eq] at hb
    choose z hz using fun a => dvd_of_norm _ m (hb a)
    rw [sum_R e ρ' ρ₀ h0 c]
    have : (c.sum fun g y => (ρ' g).val *ᵥ ∑ i, y i • bb N e i) = ((p : ℤ_[p]) ^ m) • (fun a => z a) :=
      funext fun a => by rw [Pi.smul_apply, Algebra.smul_def, map_pow, map_natCast, ← hz a]
    rw [this, map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

end SemistableCompatibility.CrystallineLimits.TorsionLiuBaseCase₂
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin SemistableCompatibility.CrystallineLimits.LatticeQuotientNormDivisibility SemistableCompatibility.CrystallineLimits.TorsionLiuBaseCase₂
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.TorsionLiuLatticeTwist
variable {p : ℕ} [Fact p.Prime]

def twL {n : ℕ} (c : ℤ) (ρ : LRep p n) : LRep p n := fun g =>
  Matrix.GeneralLinearGroup.scalar (Fin n) (epsL g ^ c) * ρ g

theorem cyclotomicTwist_val {n : ℕ} (c : ℤ) (ρ : LRep p n) (g : Γ p) :
    (twL c ρ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val := by
  rw [twL, Units.val_mul, Matrix.smul_eq_diagonal_mul]; rfl

theorem localCyclotomicCharacter_mul (a b : Γ p) : epsL (a * b) = epsL a * epsL b := by
  rw [epsL, epsL, epsL, ← map_mul, ← map_mul]; rfl

theorem eps_alg (g : Γ p) (c : ℤ) : ((epsL g ^ c : (Qp p)ˣ) : Qp p) =
    algebraMap ℤ_[p] (Qp p) ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [epsL, ← map_zpow]; rfl

theorem norm_eps (g : Γ p) (c : ℤ) : ‖((epsL g ^ c : (Qp p)ˣ) : Qp p)‖ = 1 := by
  rw [eps_alg, norm_algebraMap_padicInt₂]; exact PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem eps_cont {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (c : ℤ) :
    ContinuousOn (fun g => ((epsL g ^ c : (Qp p)ˣ) : Qp p)) H := by
  have t := ((local_admissibility_laws p).twist 1 H 1 (twL c 1) c fun g _ => cyclotomicTwist_val c 1 g).1 ((local_admissibility_laws p).triv 1 H ho).1
  have h2 := ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn t.1.2.2
  refine h2.congr fun g _ => ?_
  show _ = (twL c 1 g).val 0 0
  rw [cyclotomicTwist_val]; simp

theorem rep_tw {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (c : ℤ) (h : IsRepL H ρ) : IsRepL H (twL c ρ) := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, cyclotomicTwist_val, cyclotomicTwist_val, cyclotomicTwist_val, h.2.1 a ha b hb, localCyclotomicCharacter_mul, mul_zpow, Units.val_mul,
      Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · exact ((eps_cont h.1 c).smul h.2.2).congr fun g _ => cyclotomicTwist_val c ρ g

theorem integral_cyclotomicTwist {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (c : ℤ) (h : IsIntegralRepOn H ρ) : IsIntegralRepOn H (twL c ρ) :=
  fun g hg i j => by
    rw [cyclotomicTwist_val, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_eps, one_mul]; exact h g hg i j

theorem semistableWeights_cyclotomicTwist {n : ℕ} {H : Subgroup (Γ p)} {ρ τ : LRep p n} {S : Set ℤ} (c : ℤ)
    (h : ∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) (cw : SWt H ρ S) :
    SWt H τ {i | i + c ∈ S} := by
  obtain ⟨-, h1, -, h4⟩ := (local_admissibility_laws p).twist n H ρ τ c h
  exact ⟨h1 cw.1, fun γ i hi => cw.2 γ (i + c) (by rwa [← h4])⟩

def tc {s : ℕ} (c : ℤ) (f : Γ p →₀ (Fin s → ℤ_[p])) : Γ p →₀ (Fin s → ℤ_[p]) :=
  Finsupp.onFinset f.support (fun g => ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) • f g)
    fun g hg => Finsupp.mem_support_iff.2 fun h0 => hg (by rw [h0, smul_zero])

theorem sum_tw {n s : ℕ} (c : ℤ) (σ : LRep p n) (u : Fin s → Fin n → Qp p) (f : Γ p →₀ (Fin s → ℤ_[p])) :
    ((tc c f).sum fun g y => (σ g).val *ᵥ ∑ i, y i • u i) =
      f.sum fun g y => (twL c σ g).val *ᵥ ∑ i, y i • u i := by
  rw [tc, Finsupp.onFinset_sum _ (fun g => by simp)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun g _ => ?_
  show _ = (twL c σ g).val *ᵥ ∑ i, f g i • u i
  rw [cyclotomicTwist_val, Matrix.smul_mulVec, eps_alg]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mulVec_smul, algebraMap_smul]

theorem hy_cyclotomicTwist {N : ℕ} {lo hi : ℤ} {H : Subgroup (Γ p)} {ρ : LRep p N} (hl : lo ≤ hi) (hy : TraceFormHypothesis N lo hi H ρ) :
    TraceFormHypothesis N 0 ((hi - lo).toNat) H (twL lo ρ) := by
  intro m s x hx
  obtain ⟨J, fJ, n, σ, u, D, hDH, hcl, hσ, hrel⟩ := hy m s x hx
  have hS : {i : ℤ | i + lo ∈ Set.Icc lo hi} = Set.Icc 0 ((hi - lo).toNat : ℤ) := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; omega
  refine ⟨J, fJ, n, fun j => twL lo (σ j), u, D, hDH, hcl, fun j => ⟨hS ▸ semistableWeights_cyclotomicTwist lo
    (fun g _ => cyclotomicTwist_val lo (σ j) g) (hσ j).1, integral_cyclotomicTwist lo (hσ j).2.1, (hσ j).2.2⟩, fun c hc hj a => ?_⟩
  have := hrel (tc lo c) (fun g hg => hc g (Finsupp.support_onFinset_subset hg))
    (fun j => by rw [sum_tw]; exact hj j) a
  rwa [sum_tw] at this

theorem torsionLiu_of_integral_and_rational (hO : SemistableCompatibility.T.PeriodFormalOperations p) (hSq : SemistableCompatibility.T.SqP p) (hInt : SemistableCompatibility.T.SemistableIntegralPeriods p) (hz : TLz p) (hq : TLq p) :
    TorsionLiu p := by
  intro N lo hi H ρ hl hρ hi hy
  have c0 := case0 hO hSq hInt hz hq (rep_tw lo hρ) (integral_cyclotomicTwist lo hi) (hy_cyclotomicTwist hl hy)
  have := semistableWeights_cyclotomicTwist (-lo) (ρ := twL lo ρ) (τ := ρ) (fun g _ => by
    rw [cyclotomicTwist_val, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]) c0
  convert this using 1
  ext i; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; omega

end SemistableCompatibility.CrystallineLimits.TorsionLiuLatticeTwist
end
end
section
namespace SemistableCompatibility.CrystallineLimits
theorem torsionLiuFromParts_holds (p : ℕ) [Fact p.Prime] : TorsionLiuFromParts p := fun _ hO hInt hSq hz hq => TorsionLiuLatticeTwist.torsionLiu_of_integral_and_rational hO hSq hInt hz hq
end SemistableCompatibility.CrystallineLimits
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace SemistableCompatibility.CrystallineLimits
open SemistableCompatibility.T

theorem torsionLiu_of_laws (p : ℕ) [Fact p.Prime] : PeriodInvariants₂ p → PeriodFormalOperations p → SemistableIntegralPeriods p → SemistableLimitMonodromyBound p → SemistableLimitOverPadicInt p → SqP p → SemistableRepLaws p → TorsionLiu p :=
  fun hI hO hInt _ hL0 hSq _ => torsionLiuFromParts_holds p hI hO hInt hSq
    (torsionLiuIntegralReduction_holds p hI hO hL0 hSq (subLat_holds p) (sumZ_holds p))
    (torsionLiuRationalReduction_holds p hI hO (subLat_holds p) (sumZ_holds p))

section glob
variable (H : ∀ (p : ℕ) [Fact p.Prime], PeriodInvariants₂ p ∧ PeriodFormalOperations p ∧ SemistableIntegralPeriods p ∧ SemistableLimitMonodromyBound p ∧ SemistableLimitOverPadicInt p ∧ SqP p ∧ SemistableRepLaws p)
include H

theorem torsionLiu_holds (p : ℕ) [Fact p.Prime] : TorsionLiu p := by
  obtain ⟨a, b, c, d, e, f, g⟩ := H p
  exact torsionLiu_of_laws p a b c d e f g

theorem modBox_of : ModBox :=
  (modularBoxImplication_holds (fun p _ => torsionLiu_holds H p) (fun p _ => (H p).2.2.2.2.2.2) boxCW_holds).1

theorem algBox_of : AlgBox :=
  (modularBoxImplication_holds (fun p _ => torsionLiu_holds H p) (fun p _ => (H p).2.2.2.2.2.2) boxCW_holds).2

theorem ptBox_of : PtBox := pointBoxImplication_holds (algBox_of H) FramedDeformation.CrystallineBox.tracesToMatrices_holds

theorem crLimS_of : CrystallineSemisimpleLimit := crystallineLimitImplication_holds (algBox_of H) FramedDeformation.CrystallineBox.tQs_holds

theorem _root_.SemistableCompatibility.semistableBox_closed_under_limits : SemistableCompatibility.T.SemistableBoxLimit := by
  intro l m _ lo hi hle k P r d hAt hrep hd0 hd1 h
  refine ptBox_of H l m lo hi k P r d hle hAt hrep hd0 hd1 fun n => ?_
  obtain ⟨Δ, iΔ, J, iJ, R, ρ, σ, hσ, hx, h0, hmul, hspan, htr⟩ := h n
  exact ⟨Δ, iΔ, J, iJ, fun _ => m, R, ρ, σ, loc k P, subset_rfl, subset_closure, fun j => (hσ j).2,
    fun g hg => hx g hg, h0, hmul, hspan, htr⟩
end glob
end SemistableCompatibility.CrystallineLimits
end
section

open Matrix Ideal

namespace SemistableCompatibility.JordanRankBounds
noncomputable section

def NilpotentJordanFormLaw : Prop := ∀ (F : Type) [Field F] [CharZero F] n (N N' : Matrix (Fin n) (Fin n) F), IsNilpotent N →
    (∃ J : Matrix (Fin n) (Fin n) ℤ, ∀ i, (N ^ i).rank = rkJ J i) ∧
    ((∀ i, (N ^ i).rank = (N' ^ i).rank) → ∃ Y : GL (Fin n) F, N' * Y.val = Y.val * N) ∧
    ∀ J : Matrix (Fin n) (Fin n) ℤ, (RkLe J N ↔ ∀ i, (N ^ i).rank ≤ rkJ J i) ∧
      ∀ i, ((J.map (Int.castRingHom F)) ^ i).rank = rkJ J i

variable {n : ℕ}

theorem minor_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (k s : ℕ) (r c : Fin s → Fin n) :
    (((M.map f) ^ k).submatrix r c).det = f (((M ^ k).submatrix r c).det) := by
  have e : (M.map f) ^ k = f.mapMatrix (M ^ k) := by rw [map_pow]; rfl
  rw [e, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, submatrix_map]

theorem nil_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {M : Matrix (Fin n) (Fin n) R}
    (h : IsNilpotent M) : IsNilpotent (M.map f) := h.map f.mapMatrix

theorem minor_J (hj : NilpotentJordanFormLaw) {J : Matrix (Fin n) (Fin n) ℤ} (hJ : IsNilpotent J) (k : ℕ)
    (r c : Fin (rkJ J k + 1) → Fin n) : ((J ^ k).submatrix r c).det = 0 := by
  have h := ((hj ℚ n (J.map (Int.castRingHom ℚ)) 0 (nil_map _ hJ)).2.2 J).1.2 (fun _ => le_rfl)
  have := h k r c
  rw [minor_map, eq_intCast] at this
  exact_mod_cast this

theorem rkLe_J (hj : NilpotentJordanFormLaw) {J : Matrix (Fin n) (Fin n) ℤ} (hJ : IsNilpotent J) (R : Type) [CommRing R] :
    RkLe J (J.map (Int.castRingHom R)) := fun k r c => by
  rw [minor_map, minor_J hj hJ, map_zero]

theorem rkLe_conj {R : Type} [CommRing R] {J : Matrix (Fin n) (Fin n) ℤ} {X : Matrix (Fin n) (Fin n) R}
    (u : GL (Fin n) R) (h : RkLe J X) : RkLe J (u.val * X * u⁻¹.val) := fun k r c => by
  rw [Units.conj_pow]
  exact SemistableCompatibility.minorVanishingMulStable_holds R n _ _ _ _ (h k) r c

theorem rkLe_inj {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f)
    {J : Matrix (Fin n) (Fin n) ℤ} {X : Matrix (Fin n) (Fin n) R} (h : RkLe J (X.map f)) : RkLe J X :=
  fun k r c => hf (by rw [← minor_map, h k r c, map_zero])

end
end SemistableCompatibility.JordanRankBounds
end
section

open Matrix Ideal SemistableCompatibility.JordanRankBounds

namespace SemistableCompatibility.JordanConjugacyDescent
noncomputable section
variable {n : ℕ} {F B : Type} [CommRing F] [CommRing B]

theorem map_eq_conj_of_mul_eq {i : F →+* B} {J : Matrix (Fin n) (Fin n) ℤ} {N : Matrix (Fin n) (Fin n) F} {u : GL (Fin n) B}
    (hu : N.map i * u.val = u.val * J.map (Int.castRingHom B)) :
    N.map i = u.val * J.map (Int.castRingHom B) * u⁻¹.val := by
  rw [← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem intCast_map_eq_conj_of_mul_eq {i : F →+* B} {J : Matrix (Fin n) (Fin n) ℤ} {N : Matrix (Fin n) (Fin n) F} {u : GL (Fin n) B}
    (hu : N.map i * u.val = u.val * J.map (Int.castRingHom B)) :
    J.map (Int.castRingHom B) = (u⁻¹).val * N.map i * (u⁻¹)⁻¹.val := by
  rw [inv_inv, Matrix.mul_assoc, hu, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem rkN {i : F →+* B} (hi : Function.Injective i) (hj : NilpotentJordanFormLaw) {J : Matrix (Fin n) (Fin n) ℤ}
    (hJ : IsNilpotent J) {N : Matrix (Fin n) (Fin n) F} {u : GL (Fin n) B}
    (hu : N.map i * u.val = u.val * J.map (Int.castRingHom B)) : RkLe J N :=
  rkLe_inj hi (by rw [map_eq_conj_of_mul_eq hu]; exact rkLe_conj u (rkLe_J hj hJ B))

theorem map_pow' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (q : ℕ) :
    (M ^ q).map f = (M.map f) ^ q := by
  rw [← RingHom.mapMatrix_apply, map_pow]; rfl

theorem isNilpotent_of_map_conj {i : F →+* B} (hi : Function.Injective i) {J : Matrix (Fin n) (Fin n) ℤ}
    (hJ : IsNilpotent J) {N : Matrix (Fin n) (Fin n) F} {u : GL (Fin n) B}
    (hu : N.map i * u.val = u.val * J.map (Int.castRingHom B)) : IsNilpotent N := by
  obtain ⟨q, hq⟩ := hJ
  refine ⟨q, Matrix.map_injective hi ?_⟩
  show (N ^ q).map i = (0 : Matrix (Fin n) (Fin n) F).map i
  rw [map_pow', map_eq_conj_of_mul_eq hu, Units.conj_pow, ← map_pow', hq]
  simp

theorem ex_Y [IsArtinianRing F] [Algebra ℚ F] {i : F →+* B} (hi : Function.Injective i) (hj : NilpotentJordanFormLaw)
    {J : Matrix (Fin n) (Fin n) ℤ} (hJ : IsNilpotent J) {N : Matrix (Fin n) (Fin n) F} {u : GL (Fin n) B}
    (hu : N.map i * u.val = u.val * J.map (Int.castRingHom B)) (m : Ideal F) [hm : m.IsMaximal] :
    ∃ Y : GL (Fin n) (F ⧸ m), N.map (Ideal.Quotient.mk m) * Y.val = Y.val * J.map (Int.castRingHom _) := by
  let := Ideal.Quotient.field m
  have : CharZero (F ⧸ m) := charZero_of_injective_algebraMap (algebraMap ℚ (F ⧸ m)).injective
  have hjk := hj (F ⧸ m) n (N.map (Ideal.Quotient.mk m)) 0 (nil_map _ (isNilpotent_of_map_conj hi hJ hu))
  obtain ⟨J', hJ'⟩ := hjk.1
  have up : RkLe J (N.map (Ideal.Quotient.mk m)) := fun k r c => by
    rw [minor_map, rkN hi hj hJ hu k r c, map_zero]
  have le1 := (hjk.2.2 J).1.1 up
  have up' : RkLe J' (N.map (Ideal.Quotient.mk m)) := (hjk.2.2 J').1.2 fun k => (hJ' k).le
  have mem : ∀ k (r c : Fin (rkJ J' k + 1) → Fin n), ((N ^ k).submatrix r c).det ∈ m := fun k r c =>
    Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← minor_map]; exact up' k r c)
  have zJ : RkLe J' (J.map (Int.castRingHom ℚ)) := fun k r c => by
    rw [minor_map, eq_intCast, Int.cast_eq_zero]
    by_contra hd
    have hB : (Int.castRingHom B) (((J ^ k).submatrix r c).det) ∈ m.map i := by
      rw [← minor_map, intCast_map_eq_conj_of_mul_eq hu, Units.conj_pow]
      have e : ((u⁻¹).val * (N.map i) ^ k * (u⁻¹)⁻¹.val).submatrix r c =
          (u⁻¹).val.submatrix r id * (N.map i) ^ k * ((u⁻¹)⁻¹).val.submatrix id c := by
        ext a b; simp [Matrix.mul_apply]
      rw [e]
      exact BreuilKisin.GaloisInvariantsOfPeriods.det_mem₂ _ _ _ _ fun f' f => by
        rw [minor_map]; exact Ideal.mem_map_of_mem _ (mem k f' f)
    have hU : IsUnit ((Int.castRingHom B) (((J ^ k).submatrix r c).det)) := by
      have h1 : IsUnit (algebraMap ℚ F (((J ^ k).submatrix r c).det : ℚ)) :=
        (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hd)).map _
      rw [map_intCast] at h1
      have := h1.map i
      rwa [map_intCast, ← eq_intCast (Int.castRingHom B)] at this
    exact BreuilKisin.GaloisInvariantsOfPeriods.notMem_map_of_mem_nonZeroDivisors_of_isArtinianRing i hi hU.mem_nonZeroDivisors m hm.ne_top hB
  have ge : ∀ k, rkJ J k ≤ ((N.map (Ideal.Quotient.mk m)) ^ k).rank := fun k => by
    rw [hJ' k]
    exact ((hj ℚ n (J.map (Int.castRingHom ℚ)) 0 (nil_map _ hJ)).2.2 J').1.1 zJ k
  have eq : ∀ k, ((J.map (Int.castRingHom (F ⧸ m))) ^ k).rank = ((N.map (Ideal.Quotient.mk m)) ^ k).rank :=
    fun k => by rw [(hjk.2.2 J).2 k]; exact le_antisymm (ge k) (le1 k)
  obtain ⟨Y, hY⟩ := (hj (F ⧸ m) n (J.map (Int.castRingHom _)) (N.map (Ideal.Quotient.mk m))
    (nil_map _ hJ)).2.1 eq
  exact ⟨Y, hY⟩

theorem exists_conj_of_artinian [IsArtinianRing F] [Algebra ℚ F] {i : F →+* B} (hi : Function.Injective i) (hj : NilpotentJordanFormLaw)
    {J : Matrix (Fin n) (Fin n) ℤ} (hJ : IsNilpotent J) {N : Matrix (Fin n) (Fin n) F} {u : GL (Fin n) B}
    (hu : N.map i * u.val = u.val * J.map (Int.castRingHom B)) :
    ∃ U : GL (Fin n) F, N * U.val = U.val * J.map (Int.castRingHom F) := by
  have hY : ∀ m : MaximalSpectrum F, ∃ Y : GL (Fin n) (F ⧸ m.asIdeal),
      N.map (Ideal.Quotient.mk m.asIdeal) * Y.val = Y.val * J.map (Int.castRingHom _) := fun m =>
    have := m.isMaximal; ex_Y hi hj hJ hu m.asIdeal
  choose Y hY using hY
  have hs := fun (m : MaximalSpectrum F) (x : F ⧸ m.asIdeal) => Ideal.Quotient.mk_surjective x
  choose lift hlift using hs
  have co : Pairwise (Function.onFun IsCoprime fun m : MaximalSpectrum F => m.asIdeal) :=
    fun _ _ h => MaximalSpectrum.isCoprime_of_ne h
  choose c hc using fun x => Ideal.exists_forall_sub_mem_ideal co x
  let Y0 : Matrix (Fin n) (Fin n) F := of fun a b => c fun m => lift m ((Y m).val a b)
  have hY0 : ∀ m : MaximalSpectrum F, Y0.map (Ideal.Quotient.mk m.asIdeal) = (Y m).val := fun m =>
    Matrix.ext fun a b => by
      rw [map_apply, ← hlift m ((Y m).val a b)]
      exact Ideal.Quotient.eq.2 (hc _ m)
  have hdet : IsUnit Y0.det := by
    by_contra hn
    obtain ⟨m, hm, h2⟩ := exists_max_ideal_of_mem_nonunits hn
    have h3 := (Matrix.isUnit_iff_isUnit_det _).1 (Y ⟨m, hm⟩).isUnit
    rw [← hY0 ⟨m, hm⟩, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      Ideal.Quotient.eq_zero_iff_mem.2 h2] at h3
    have : Nontrivial (F ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
    exact not_isUnit_zero h3
  obtain ⟨U0, hU0⟩ := (Matrix.isUnit_iff_isUnit_det Y0).2 hdet
  let I : Ideal F := Ideal.jacobson ⊥
  have hI : ∀ t ∈ I, IsNilpotent t := fun t ht => by
    obtain ⟨q, hq⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := F)
    refine ⟨q, ?_⟩
    have := Ideal.pow_mem_pow ht q
    rw [hq] at this
    exact (Ideal.mem_bot).1 this
  have hD : ∀ a b, (N * Y0 - Y0 * J.map (Int.castRingHom F)) a b ∈ I := fun a b =>
    Ideal.mem_sInf.2 fun m ⟨_, hm⟩ => by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 := hY ⟨m, hm⟩
      rw [← hY0 ⟨m, hm⟩] at h1
      have eJ : (J.map (Int.castRingHom F)).map (Ideal.Quotient.mk m) = J.map (Int.castRingHom _) := by
        ext; simp
      have e : (N * Y0 - Y0 * J.map (Int.castRingHom F)).map (Ideal.Quotient.mk m) = 0 := by
        rw [← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul]
        simp only [RingHom.mapMatrix_apply]
        rw [h1, eJ, sub_self]
      have := congrFun (congrFun e a) b
      rwa [Matrix.map_apply, Matrix.zero_apply] at this
  let N' := (U0⁻¹).val * N * U0.val
  have hmem : ∀ a b, N' a b - J.map (Int.castRingHom F) a b ∈ I := fun a b => by
    have e : N' - J.map (Int.castRingHom F) = (U0⁻¹).val * (N * Y0 - Y0 * J.map (Int.castRingHom F)) := by
      rw [Matrix.mul_sub, ← hU0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have := congrFun (congrFun e a) b
    rw [Matrix.sub_apply] at this
    rw [this, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hD k b)
  have hrk : RkLe J N' := by
    have := rkLe_conj U0⁻¹ (rkN hi hj hJ hu)
    rwa [inv_inv] at this
  obtain ⟨v, -, hv⟩ := SemistableCompatibility.nilIdealJordanLifting_holds F n I J N' hI hJ hmem hrk
  have hNU : N * U0.val = U0.val * N' := by
    simp only [N']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  refine ⟨U0 * v, ?_⟩
  rw [Units.val_mul, ← Matrix.mul_assoc, hNU, Matrix.mul_assoc, hv, Matrix.mul_assoc]

end
end SemistableCompatibility.JordanConjugacyDescent
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Matrix

namespace SemistableCompatibility.ScalarSubringMembership
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem qA_mem_KS (K : PadicCoeffField p) (q : ℚ_[p]) : qA A q ∈ CoefficientUnramifiedSubring A K := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [map_zero]; exact zero_mem _
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hq)) (Padic.norm_p_lt_one (p := p))
  have h1 : ‖(p : ℚ_[p]) ^ c * q‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have := mul_lt_mul_of_pos_right hc (norm_pos_iff.2 hq)
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)] at this
    exact this.le
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = (p : ℚ_[p]) ^ c * q := ⟨⟨_, h1⟩, rfl⟩
  refine mem_KS_of_p_pow_mul_mem (c := c) ?_
  have e : (p : BmaxPlusWithCoefficients p A) ^ c * qA A q = aB A (algebraMap ℤ_[p] A z) * iB A 1 := by
    rw [map_one, mul_one, aB_alg, ← qA_coe_padicInt_eq_zB, hz, map_mul, map_pow, map_natCast]
  rw [e]
  exact mul_mem_coefficientUnramifiedSubring _ (mem_wittSubring_iff.1 (one_mem _))

end
end SemistableCompatibility.ScalarSubringMembership

namespace SemistableCompatibility
open SemistableCompatibility.ScalarSubringMembership
variable {p : ℕ} [Fact p.Prime]

theorem monodromyJordanConjugacy_of_jord (hj : SemistableCompatibility.JordanRankBounds.NilpotentJordanFormLaw) : SemistableCompatibility.T.MonodromyJordanConjugacy p := by
  intro E K n J N hE hK hJ hN ⟨u, hu⟩
  have : FiniteDimensional ℚ_[p] K := hK
  let _ : Algebra ℚ_[p] (BmaxPlusWithCoefficients p (OE E)) := (qA (p := p) (OE E)).toAlgebra
  let S : Subalgebra ℚ_[p] (BmaxPlusWithCoefficients p (OE E)) :=
    { CoefficientUnramifiedSubring (OE E) K with algebraMap_mem' := fun q => qA_mem_KS K q }
  let F := Algebra.adjoin ℚ_[p] (Set.range fun x : Fin n × Fin n => N x.1 x.2)
  have le : F ≤ S := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact hN x.1 x.2)
  have : Module.Finite ℚ_[p] F := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by
    rintro _ ⟨x, rfl⟩
    exact int_inv (BreuilKisin.fn p) (BreuilKisin.PointClosedness.ffO hE) K.fixingSubgroup_isOpen fun g hg => galois_fixes_coefficientUnramifiedSubring (hN x.1 x.2) hg)
  have : IsArtinianRing F := IsArtinianRing.of_finite ℚ_[p] F
  let _ : Algebra ℚ F := ((algebraMap ℚ_[p] F).comp (algebraMap ℚ ℚ_[p])).toAlgebra
  let NF : Matrix (Fin n) (Fin n) F := of fun a b => ⟨N a b, Algebra.subset_adjoin ⟨(a, b), rfl⟩⟩
  have hNF : NF.map F.val.toRingHom = N := by ext; rfl
  obtain ⟨U, hU⟩ := SemistableCompatibility.JordanConjugacyDescent.exists_conj_of_artinian (i := F.val.toRingHom) Subtype.val_injective hj hJ (N := NF)
    (u := u) (by rw [hNF]; exact hu)
  let f : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)) := F.val.toRingHom.mapMatrix
  refine ⟨Units.map f.toMonoidHom U, fun a b => ⟨le (U.val a b).2, le ((U⁻¹).val a b).2⟩, ?_⟩
  have e := congrArg f hU
  rw [map_mul, map_mul] at e
  have eJ : f (J.map (Int.castRingHom F)) = J.map (Int.castRingHom _) := by ext; simp [f]
  have eN : f NF = N := hNF
  rw [eJ, eN] at e
  exact e

theorem monodromyJordanConjugacy_of_weilDeligneLaws (h : SemistableCompatibility.T.WeilDeligneLaws p) : SemistableCompatibility.T.MonodromyJordanConjugacy p := monodromyJordanConjugacy_of_jord h.jordanForm

end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility.MonodromyUniqueness
open PadicHodge PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods SemistableCompatibility.AdmissibleOfSemistable SemistableCompatibility.PeriodMatrixLaws
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} (h : E ≤ E') {n : ℕ}

theorem N_uniq [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] {P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))}
    {N N₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))} {W : GL (Fin n) (BmaxInvertT p (OE E'))[X]} {U : GL (Fin n) (BmaxInvertT p (OE E'))}
    (hPU : P.map (extendToLocalizedPolynomials h) = W.val * U.val.map C) (hN : (P.map fun f => derivative f) = -(P * N.map C))
    (hN₁ : (P.map fun f => derivative f) = -(P * N₁.map C)) : N = N₁ := by
  have e0 : P * N.map C = P * N₁.map C := neg_inj.1 (hN.symm.trans hN₁)
  have e1 := congrArg (·.map (extendToLocalizedPolynomials h)) e0
  simp only [Matrix.map_mul, hPU] at e1
  have eN : ∀ M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)), (M.map C).map (extendToLocalizedPolynomials h) = (M.map (extendToLocalizedPeriods h)).map C :=
    fun M => Matrix.ext fun a b => extendToLocalizedPolynomials_C h _
  rw [eN, eN] at e1
  let V : GL (Fin n) (BmaxInvertT p (OE E'))[X] := W * Units.map (C.mapMatrix : Matrix (Fin n) (Fin n) _ →+* _).toMonoidHom U
  have hV : V.val = W.val * U.val.map C := rfl
  rw [← hV] at e1
  have e2 := congrArg (V⁻¹.val * ·) e1
  simp only [← Matrix.mul_assoc, V.inv_mul, Matrix.one_mul] at e2
  exact Matrix.map_injective (extendToLocalizedPeriods_injective h) (Matrix.map_injective C_injective e2)

theorem nilpotentType_of_map_conj (hj : SemistableCompatibility.JordanRankBounds.NilpotentJordanFormLaw) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] K]
    {J : Matrix (Fin n) (Fin n) ℤ} (hJ : IsNilpotent J) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    (hN : ∀ i j, N i j ∈ K0 (OE E) K) {B : Type} [CommRing B] {i : BmaxPlusWithCoefficients p (OE E) →+* B}
    (hi : Function.Injective i) {u : GL (Fin n) B}
    (hu : N.map i * u.val = u.val * J.map (Int.castRingHom B)) : TyN J N := by
  have hE : FiniteDimensional ℚ_[p] E := inferInstance
  let _ : Algebra ℚ_[p] (BmaxPlusWithCoefficients p (OE E)) := (qA (p := p) (OE E)).toAlgebra
  let S : Subalgebra ℚ_[p] (BmaxPlusWithCoefficients p (OE E)) :=
    { CoefficientUnramifiedSubring (OE E) K with algebraMap_mem' := fun q => SemistableCompatibility.ScalarSubringMembership.qA_mem_KS K q }
  let F := Algebra.adjoin ℚ_[p] (Set.range fun x : Fin n × Fin n => N x.1 x.2)
  have le : F ≤ S := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact hN x.1 x.2)
  have : Module.Finite ℚ_[p] F := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by
    rintro _ ⟨x, rfl⟩
    exact int_inv (BreuilKisin.fn p) (BreuilKisin.PointClosedness.ffO hE) K.fixingSubgroup_isOpen fun g hg => galois_fixes_coefficientUnramifiedSubring (hN x.1 x.2) hg)
  have : IsArtinianRing F := IsArtinianRing.of_finite ℚ_[p] F
  let _ : Algebra ℚ F := ((algebraMap ℚ_[p] F).comp (algebraMap ℚ ℚ_[p])).toAlgebra
  let NF : Matrix (Fin n) (Fin n) F := Matrix.of fun a b => ⟨N a b, Algebra.subset_adjoin ⟨(a, b), rfl⟩⟩
  have hNF : NF.map F.val.toRingHom = N := by ext; rfl
  have hNi : NF.map (i.comp F.val.toRingHom) = N.map i := by ext; rfl
  obtain ⟨U, hU⟩ := SemistableCompatibility.JordanConjugacyDescent.exists_conj_of_artinian (i := i.comp F.val.toRingHom) (hi.comp Subtype.val_injective) hj hJ
    (N := NF) (u := u) (by rw [hNi]; exact hu)
  let f : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)) := F.val.toRingHom.mapMatrix
  refine ⟨Units.map f.toMonoidHom U, ?_⟩
  have e := congrArg f hU
  rw [map_mul, map_mul] at e
  have eJ : f (J.map (Int.castRingHom F)) = J.map (Int.castRingHom _) := by ext; simp [f]
  have eN : f NF = N := hNF
  rw [eJ, eN] at e
  exact e

end
end SemistableCompatibility.MonodromyUniqueness
end
section

open scoped Matrix
open Matrix

namespace SemistableCompatibility.NilpotentRankConjugacy
open SemistableCompatibility.JordanRankBounds SemistableCompatibility.JordanConjugacyDescent
noncomputable section
variable {n : ℕ}

theorem rkLe_map_iff {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f)
    (J : Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin n) R) : RkLe J (X.map f) ↔ RkLe J X :=
  ⟨rkLe_inj hf, fun h k r c => by rw [minor_map, h k r c, map_zero]⟩

theorem rkLe_conj_iff {R : Type} [CommRing R] (J : Matrix (Fin n) (Fin n) ℤ) {X Y : Matrix (Fin n) (Fin n) R}
    (u : GL (Fin n) R) (h : X * u.val = u.val * Y) : RkLe J X ↔ RkLe J Y := by
  have e1 : X = u.val * Y * u⁻¹.val := by rw [← h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e2 : Y = u⁻¹.val * X * u⁻¹⁻¹.val := by
    rw [inv_inv, Matrix.mul_assoc, h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  exact ⟨fun hX => e2 ▸ rkLe_conj u⁻¹ hX, fun hY => e1 ▸ rkLe_conj u hY⟩

theorem rkLe_smul {R : Type} [CommRing R] (J : Matrix (Fin n) (Fin n) ℤ) (s : R) {X : Matrix (Fin n) (Fin n) R}
    (h : RkLe J X) : RkLe J (s • X) := fun k r c => by
  have e : (s • X) ^ k = (s ^ k • (1 : Matrix (Fin n) (Fin n) R)) * X ^ k * 1 := by
    rw [smul_pow, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [e]
  exact SemistableCompatibility.minorVanishingMulStable_holds R n _ _ _ _ (h k) r c

theorem rkLe_smul_iff {R : Type} [CommRing R] (J : Matrix (Fin n) (Fin n) ℤ) {s : R} (hs : IsUnit s)
    (X : Matrix (Fin n) (Fin n) R) : RkLe J (s • X) ↔ RkLe J X := by
  refine ⟨fun h => ?_, rkLe_smul J s⟩
  have := rkLe_smul J hs.unit⁻¹.val h
  rwa [smul_smul, show (hs.unit⁻¹.val * s) = 1 from hs.val_inv_mul, one_smul] at this

theorem rkLe_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {J : Matrix (Fin n) (Fin n) ℤ}
    {X : Matrix (Fin n) (Fin n) R} (h : RkLe J X) : RkLe J (X.map f) := fun k r c => by
  rw [minor_map, h k r c, map_zero]

theorem rank_pow_eq_of_conj (hj : NilpotentJordanFormLaw) {B : Type} [CommRing B] (hB : Function.Injective (Int.castRingHom B))
    {J J₀ : Matrix (Fin n) (Fin n) ℤ} (hJ : IsNilpotent J) (hJ₀ : IsNilpotent J₀) (u : GL (Fin n) B)
    (h : J.map (Int.castRingHom B) * u.val = u.val * J₀.map (Int.castRingHom B)) (i : ℕ) :
    rkJ J₀ i = rkJ J i := by
  have a : RkLe J J₀ := (rkLe_map_iff hB J J₀).1 ((rkLe_conj_iff J u h).1 (rkLe_J hj hJ B))
  have b : RkLe J₀ J := (rkLe_map_iff hB J₀ J).1 ((rkLe_conj_iff J₀ u h).2 (rkLe_J hj hJ₀ B))
  have a' := ((hj ℚ n (J₀.map (Int.castRingHom ℚ)) 0 (nil_map _ hJ₀)).2.2 J).1.1
    (rkLe_map (Int.castRingHom ℚ) a) i
  have b' := ((hj ℚ n (J.map (Int.castRingHom ℚ)) 0 (nil_map _ hJ)).2.2 J₀).1.1
    (rkLe_map (Int.castRingHom ℚ) b) i
  exact le_antisymm a' b'

theorem exists_conj_of_rank_pow_eq (hj : NilpotentJordanFormLaw) {J J₀ : Matrix (Fin n) (Fin n) ℤ} (hJ₀ : IsNilpotent J₀)
    (h : ∀ i, rkJ J₀ i = rkJ J i) (B : Type) [CommRing B] [Algebra ℚ B] :
    ∃ u : GL (Fin n) B, J.map (Int.castRingHom B) * u.val = u.val * J₀.map (Int.castRingHom B) := by
  obtain ⟨Y, hY⟩ := (hj ℚ n (J₀.map (Int.castRingHom ℚ)) (J.map (Int.castRingHom ℚ)) (nil_map _ hJ₀)).2.1 h
  let f : Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) B := (algebraMap ℚ B).mapMatrix
  refine ⟨Units.map f.toMonoidHom Y, ?_⟩
  have e := congrArg f hY
  rw [map_mul, map_mul] at e
  have eJ : ∀ M : Matrix (Fin n) (Fin n) ℤ, f (M.map (Int.castRingHom ℚ)) = M.map (Int.castRingHom B) :=
    fun M => by ext; simp [f]
  rw [eJ, eJ] at e
  exact e

theorem nil_of_conj {B : Type} [CommRing B] (hB : Function.Injective (Int.castRingHom B))
    {J J₀ : Matrix (Fin n) (Fin n) ℤ} (hJ₀ : IsNilpotent J₀) (u : GL (Fin n) B)
    (h : J.map (Int.castRingHom B) * u.val = u.val * J₀.map (Int.castRingHom B)) : IsNilpotent J :=
  isNilpotent_of_map_conj (F := ℤ) (B := B) (i := Int.castRingHom B) hB hJ₀ (N := J) (u := u) h

end
end SemistableCompatibility.NilpotentRankConjugacy
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
open PadicHodge PadicHodge.W BreuilKisin SemistableCompatibility.AdmissibleOfSemistable SemistableCompatibility.PeriodMatrixLaws SemistableCompatibility.NilpotentRankConjugacy SemistableCompatibility.MonodromyInWeilDeligneBasis
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem weilDeligneOfPeriodMatrix_of_laws (_hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) (hS : T.SStMax p) (hL : T.WeilDeligneLaws p) :
    T.WeilDeligneOfPeriodMatrix p := by
  intro E n c H ρ P Q N fd hρ hP hPQ hN
  have hj : SemistableCompatibility.JordanRankBounds.NilpotentJordanFormLaw := hL.jordanForm
  have hSS : SSt H (toL ρ) := (hS n E H ρ fd hρ).2 ⟨E, le_rfl, P, Q, c, 0, fd, hPQ, fun g hg => by
    rw [pow_zero, one_smul]; exact hP g hg⟩
  obtain ⟨r, J₀, hw⟩ := hL.ex n H H (toL ρ) hρ le_rfl hSS
  obtain ⟨E', le, H', W, fd', hO, hle, hW, hD⟩ := SemistableCompatibility.WeilDeligneBasisForm.weilDeligne_basis_form E H ρ hw
  obtain ⟨U, hPU, hUN⟩ := SemistableCompatibility.WeilDeligneComparison.periodMatrix_eq_weilDeligne_mul_const le hC hI hO (fun g hg => hP g (hle hg)) hPQ hN hW hD
  have hQ : Function.Injective (Int.castRingHom (Qp p)) := (Int.castRingHom (Qp p)).injective_int
  have hB := int_inj E'
  have hJ₀ : IsNilpotent J₀ := by
    obtain ⟨k, hk⟩ := (hL.str n H (toL ρ) r _ hw).1
    exact ⟨k, Matrix.map_injective hQ (show (J₀ ^ k).map (Int.castRingHom (Qp p)) =
      (0 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (Qp p)) by rw [SemistableCompatibility.JordanConjugacyDescent.map_pow', hk]; simp)⟩
  have hrk : ∀ J : Matrix (Fin n) (Fin n) ℤ, RkLe J J₀ ↔ RkLe J (J₀.map (Int.castRingHom (Qp p))) :=
    fun J => (rkLe_map_iff hQ J J₀).symm
  refine ⟨r, J₀.map (Int.castRingHom _), hw, fun J => ?_, fun J => ?_, fun J => ?_⟩
  · calc RkLe J N ↔ RkLe J (N.map (extendToLocalizedPeriods le)) := (rkLe_map_iff (extendToLocalizedPeriods_injective le) J N).symm
      _ ↔ RkLe J (J₀.map (Int.castRingHom (BmaxInvertT p (OE E')))) := (rkLe_conj_iff J U hUN.symm).symm
      _ ↔ RkLe J J₀ := rkLe_map_iff hB J J₀
      _ ↔ _ := hrk J
  · have hu : IsUnit (-C ((bT p _ (tB p (OE E'))) ^ c) : (BmaxInvertT p (OE E'))[X]) :=
      ((tT_unit.pow c).map C).neg
    have eJ : (J₀.map (Int.castRingHom (BmaxInvertT p (OE E')))).map C = J₀.map (Int.castRingHom (BmaxInvertT p (OE E'))[X]) :=
      Matrix.ext fun a b => by simp
    calc RkLe J ((P.map fun f => derivative f) * Q) ↔ RkLe J (((P.map fun f => derivative f) * Q).map (extendToLocalizedPolynomials le)) :=
          (rkLe_map_iff (extendToLocalizedPolynomials_injective le) J _).symm
      _ ↔ RkLe J (W.val * (J₀.map (Int.castRingHom (BmaxInvertT p (OE E')))).map C * W⁻¹.val) := by
          rw [theta_eq le hPQ hN hPU hUN]; exact rkLe_smul_iff J hu _
      _ ↔ RkLe J ((J₀.map (Int.castRingHom (BmaxInvertT p (OE E')))).map C) :=
          rkLe_conj_iff J W (by rw [Matrix.mul_assoc, W.inv_mul, Matrix.mul_one])
      _ ↔ RkLe J J₀ := by rw [eJ]; exact rkLe_map_iff (intCast_localizedPeriodPolynomial_injective E') J J₀
      _ ↔ _ := hrk J
  · have hN₀ : IsNilpotent (J₀.map (Int.castRingHom (Qp p))) := (hL.str n H (toL ρ) r _ hw).1
    have hrkN : ∀ i, ((J₀.map (Int.castRingHom (Qp p))) ^ i).rank = rkJ J₀ i :=
      ((hj (Qp p) n _ 0 hN₀).2.2 J₀).2
    simp_rw [hrkN]
    constructor
    · rintro ⟨u, hu⟩
      let f : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)) →+* Matrix (Fin n) (Fin n) (BmaxInvertT p (OE E')) := (extendToLocalizedPeriods le).mapMatrix
      let w : GL (Fin n) (BmaxInvertT p (OE E')) := U * Units.map f.toMonoidHom u
      have e1 := congrArg f hu
      rw [map_mul, map_mul] at e1
      have eJ : f (J.map (Int.castRingHom _)) = J.map (Int.castRingHom _) := by ext; simp [f]
      rw [eJ] at e1
      have h' : J₀.map (Int.castRingHom (BmaxInvertT p (OE E'))) * w.val = w.val * J.map (Int.castRingHom _) := by
        change _ * (U.val * f u.val) = U.val * f u.val * _
        rw [← Matrix.mul_assoc, ← hUN, Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg (U.val * ·) e1
      have h'' : J.map (Int.castRingHom (BmaxInvertT p (OE E'))) * w⁻¹.val = w⁻¹.val * J₀.map (Int.castRingHom _) := by
        have := congrArg (fun M => w⁻¹.val * M * w⁻¹.val) h'
        simp only [Matrix.mul_assoc, w.mul_inv, Matrix.mul_one] at this
        simp only [← Matrix.mul_assoc, w.inv_mul, Matrix.one_mul] at this
        exact this.symm
      have hJ := nil_of_conj hB hJ₀ w⁻¹ h''
      exact fun i => (SemistableCompatibility.NilpotentRankConjugacy.rank_pow_eq_of_conj hj hB hJ₀ hJ w h' i).symm
    · intro h
      obtain ⟨K, fdK, hKle⟩ := SemistableCompatibility.PeriodMatrixDerivative.exists_fixingSubgroup_le hρ.1
      obtain ⟨a, N₁, -, hN₁, -, -, hK0, -, -⟩ := hI.phi (OE E) K n c ρ P Q ⟨inferInstance, inferInstance⟩ fdK
        (fun g hg => hP g (hKle hg)) hPQ
      obtain rfl : N = N₁ := SemistableCompatibility.MonodromyUniqueness.N_uniq le hPU hN hN₁
      let _ : Algebra ℚ (BmaxInvertT p (OE E')) := ((padicToPeriodRingInvT E').comp (algebraMap ℚ ℚ_[p])).toAlgebra
      obtain ⟨V, hV⟩ := exists_conj_of_rank_pow_eq hj hJ₀ h (BmaxInvertT p (OE E'))
      have hJ := nil_of_conj hB hJ₀ V hV
      refine SemistableCompatibility.MonodromyUniqueness.nilpotentType_of_map_conj (K := K) hj hJ (fun i j => (hK0 i j).2.2) (extendToLocalizedPeriods_injective le) (u := U⁻¹ * V⁻¹) ?_
      have e1 : N.map (extendToLocalizedPeriods le) = U⁻¹.val * J₀.map (Int.castRingHom _) * U.val := by
        rw [Matrix.mul_assoc, ← hUN, ← Matrix.mul_assoc, U.inv_mul, Matrix.one_mul]
      have e2 : J₀.map (Int.castRingHom (BmaxInvertT p (OE E'))) * V⁻¹.val = V⁻¹.val * J.map (Int.castRingHom _) := by
        have := congrArg (fun M => V⁻¹.val * M * V⁻¹.val) hV
        simp only [Matrix.mul_assoc, V.mul_inv, Matrix.mul_one] at this
        simp only [← Matrix.mul_assoc, V.inv_mul, Matrix.one_mul] at this
        exact this.symm
      rw [e1, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.val, U.mul_inv, Matrix.one_mul,
        Matrix.mul_assoc, e2, ← Matrix.mul_assoc]

end SemistableCompatibility
end
section

namespace SemistableCompatibility.A

theorem weilDeligneOfPeriodMatrix_holds (p : ℕ) [Fact p.Prime] : T.WeilDeligneOfPeriodMatrix p :=
  _root_.SemistableCompatibility.weilDeligneOfPeriodMatrix_of_laws (exponentialLaws_holds p) (logCocycleLaws_holds p) (ivP p) (sStMax p) (weilDeligneLaws_holds p)
theorem intP (p : ℕ) [Fact p.Prime] : T.SemistableIntegralPeriods p :=
  _root_.SemistableCompatibility.intP_of_weilDeligneLaws (exponentialLaws_holds p) (logCocycleLaws_holds p) (ivP p) (intP1 p) (weilDeligneOfPeriodMatrix_holds p) (weilDeligneLaws_holds p)
theorem realN (p : ℕ) [Fact p.Prime] : T.MonodromyDatumPoints p :=
  _root_.SemistableCompatibility.realN_of_weilDeligneLaws (exponentialLaws_holds p) (logCocycleLaws_holds p) (ivP p) (realN1 p) (weilDeligneOfPeriodMatrix_holds p) (weilDeligneLaws_holds p)

end SemistableCompatibility.A

end
