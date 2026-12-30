import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace DerivationFiniteGenerators
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E)

abbrev pt0 : PolarisedDeformation.Pt A := (Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp x₀

theorem basePoint_apply (a : A.R) : pt0 A x₀ a = ((x₀ a : LocalLiftingRing.OE E) : Qp p) := rfl

variable {A x₀}

theorem der_one {I : Ideal A.R} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p} (hD : D ∈ PolarisedDeformation.Tan A I (pt0 A x₀)) : D 1 = 0 := by
  have := hD.1 1 1
  rw [mul_one, basePoint_apply] at this
  simp only [_root_.map_one, OneMemClass.coe_one, one_mul] at this
  have h2 : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

theorem der_alg {I : Ideal A.R} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p} (hD : D ∈ PolarisedDeformation.Tan A I (pt0 A x₀)) (o : LocalLiftingRing.OE E) :
    D (algebraMap (LocalLiftingRing.OE E) A.R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, D.map_smul, der_one hD, smul_zero]

variable (A x₀)

theorem gens : ∃ (r : ℕ) (v : Fin r → A.R), (∀ t, x₀ (v t) = 0) ∧
    ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t := by
  obtain ⟨r, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family).1
    (IsNoetherian.noetherian (RingHom.ker x₀ : Ideal A.R))
  refine ⟨r, v, fun t => ?_, fun a => ?_⟩
  · have : v t ∈ RingHom.ker x₀ := by rw [← hv]; exact Submodule.subset_span ⟨t, rfl⟩
    exact this
  · have : a - algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) ∈ RingHom.ker x₀ := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes]; simp
    rw [← hv] at this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A.R).1 this
    refine ⟨c, ?_⟩
    simp only [smul_eq_mul] at hc
    rw [hc]; ring

variable {A x₀}

theorem der_sum {I : Ideal A.R} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p} (hD : D ∈ PolarisedDeformation.Tan A I (pt0 A x₀)) {r : ℕ}
    (v : Fin r → A.R) (hv : ∀ t, x₀ (v t) = 0) (a : A.R) (c : Fin r → A.R)
    (ha : a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t) :
    D a = ∑ t, ((x₀ (c t) : LocalLiftingRing.OE E) : Qp p) * D (v t) := by
  conv_lhs => rw [ha]
  rw [map_add, der_alg hD, zero_add, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hD.1, basePoint_apply, basePoint_apply, hv t]
  simp

end
end DerivationFiniteGenerators
end PeriodModule
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace DerivationCoordinates
open DerivationFiniteGenerators
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}

def xE (x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (a : A.R) : E := ⟨((x₀ a : LocalLiftingRing.OE E) : Qp p), (LocalLiftingRing.mem_coefficientRing_iff.1 (x₀ a).2).1⟩

variable {κ : Type} [Fintype κ] {I : Ideal A.R} (Ds : κ → PolarisedDeformation.Tan A I (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)

def W : Submodule E (Qp p) := Submodule.span E (Set.range fun q : κ × Fin r => (Ds q.1 : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (v q.2))

theorem memW (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)
    (j : κ) (a : A.R) : (Ds j : A.R →ₗ[LocalLiftingRing.OE E] Qp p) a ∈ W Ds v := by
  obtain ⟨c, ha⟩ := hc a
  rw [der_sum (Ds j).2 v hv a c ha]
  refine Submodule.sum_mem _ fun t _ => ?_
  exact Submodule.smul_mem (W Ds v) (xE x₀ (c t)) (Submodule.subset_span ⟨(j, t), rfl⟩)

instance : FiniteDimensional E (W Ds v) := FiniteDimensional.span_of_finite E (Set.finite_range _)

variable (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)

def derivationCoordinate (j : κ) (s : Fin (Module.finrank E (W Ds v))) (a : A.R) : E :=
  (Module.finBasis E (W Ds v)).repr ⟨_, memW Ds v hv hc j a⟩ s

theorem derivation_eq_sum_coord (j : κ) (a : A.R) : (Ds j : A.R →ₗ[LocalLiftingRing.OE E] Qp p) a =
    ∑ s, ((derivationCoordinate Ds v hv hc j s a : E) : Qp p) * ((Module.finBasis E (W Ds v) s : W Ds v) : Qp p) := by
  have := congrArg (fun w : W Ds v => (w : Qp p)) ((Module.finBasis E (W Ds v)).sum_repr ⟨_, memW Ds v hv hc j a⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at this
  rw [← this]; rfl

theorem derivationCoord_add (j : κ) (s) (a b : A.R) : derivationCoordinate Ds v hv hc j s (a + b) = derivationCoordinate Ds v hv hc j s a + derivationCoordinate Ds v hv hc j s b := by
  simp only [derivationCoordinate]
  rw [← Finsupp.add_apply, ← map_add]
  congr 2
  exact Subtype.ext (map_add _ _ _)

theorem crd_leibniz (j : κ) (s) (a b : A.R) : derivationCoordinate Ds v hv hc j s (a * b) =
    xE x₀ a * derivationCoordinate Ds v hv hc j s b + xE x₀ b * derivationCoordinate Ds v hv hc j s a := by
  simp only [derivationCoordinate]
  have e : (⟨_, memW Ds v hv hc j (a * b)⟩ : W Ds v) =
      xE x₀ a • ⟨_, memW Ds v hv hc j b⟩ + xE x₀ b • ⟨_, memW Ds v hv hc j a⟩ :=
    Subtype.ext ((Ds j).2.1 a b)
  rw [e, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    smul_eq_mul]

theorem derivationCoord_eq_zero (j : κ) (s) (a : A.R) (h : (Ds j : A.R →ₗ[LocalLiftingRing.OE E] Qp p) a = 0) : derivationCoordinate Ds v hv hc j s a = 0 := by
  simp only [derivationCoordinate]
  have e : (⟨_, memW Ds v hv hc j a⟩ : W Ds v) = 0 := Subtype.ext h
  rw [e, map_zero, Finsupp.zero_apply]

theorem crd_eq_sum_of_eq_add_sum (j : κ) (s) (a : A.R) (c : Fin r → A.R)
    (ha : a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t) :
    derivationCoordinate Ds v hv hc j s a = ∑ t, xE x₀ (c t) * derivationCoordinate Ds v hv hc j s (v t) := by
  simp only [derivationCoordinate]
  have e : (⟨_, memW Ds v hv hc j a⟩ : W Ds v) = ∑ t, xE x₀ (c t) • ⟨_, memW Ds v hv hc j (v t)⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact der_sum (Ds j).2 v hv a c ha
  rw [e, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

end
end DerivationCoordinates
end PeriodModule
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace DerivationCoordinateBound
open DerivationFiniteGenerators DerivationCoordinates
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
  {κ : Type} [Fintype κ] {I : Ideal A.R} (Ds : κ → PolarisedDeformation.Tan A I (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)
  (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)

def CoordinateBound : ℝ := ∑ q : κ × Fin (Module.finrank E (W Ds v)), ∑ t, ‖((derivationCoordinate Ds v hv hc q.1 q.2 (v t) : E) : Qp p)‖ + 1

theorem zero_lt_Mb : 0 < CoordinateBound Ds v hv hc := by
  unfold CoordinateBound
  have : 0 ≤ ∑ q : κ × Fin (Module.finrank E (W Ds v)), ∑ t, ‖((derivationCoordinate Ds v hv hc q.1 q.2 (v t) : E) : Qp p)‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

theorem norm_crd_le_Mb (j : κ) (s) (a : A.R) : ‖((derivationCoordinate Ds v hv hc j s a : E) : Qp p)‖ ≤ CoordinateBound Ds v hv hc := by
  obtain ⟨c, ha⟩ := hc a
  rw [crd_eq_sum_of_eq_add_sum Ds v hv hc j s a c ha]
  push_cast
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ t, ‖((xE x₀ (c t) : E) : Qp p) * ((derivationCoordinate Ds v hv hc j s (v t) : E) : Qp p)‖ ≤
      ∑ t, ‖((derivationCoordinate Ds v hv hc j s (v t) : E) : Qp p)‖ := by
    refine Finset.sum_le_sum fun t _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (LocalLiftingRing.nle (x₀ (c t)))
  refine h1.trans ?_
  unfold CoordinateBound
  have h2 := Finset.single_le_sum (f := fun q : κ × Fin (Module.finrank E (W Ds v)) =>
    ∑ t, ‖((derivationCoordinate Ds v hv hc q.1 q.2 (v t) : E) : Qp p)‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.mem_univ (j, s))
  simp only at h2
  linarith

theorem exists_N : ∃ N : ℕ, ‖(p : Qp p)‖ ^ N * CoordinateBound Ds v hv hc ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 (zero_lt_Mb Ds v hv hc)) (LocalLiftingRing.norm_l (l := p))
  refine ⟨N, ?_⟩
  have := (lt_div_iff₀ (zero_lt_Mb Ds v hv hc)).1 (by rwa [one_div] at hN ⊢)
  linarith

end
end DerivationCoordinateBound
end PeriodModule
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped PeriodModule.TorsionFreeQuotientRing

namespace PeriodModule
namespace IntegralDualNumberPoint
open TorsionFreeQuotientRing DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
  {κ : Type} [Fintype κ] {I : Ideal A.R} (Ds : κ → PolarisedDeformation.Tan A I (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)
  (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)
  (N : ℕ) (hN : ‖(p : Qp p)‖ ^ N * CoordinateBound Ds v hv hc ≤ 1)

def dI (j : κ) (s : Fin (Module.finrank E (W Ds v))) (a : A.R) : OE E :=
  ⟨(p : Qp p) ^ N * ((derivationCoordinate Ds v hv hc j s a : E) : Qp p), show _ ∈ E ∧ _ from
    ⟨mul_mem (pow_mem (IntermediateField.natCast_mem E p) N) (SetLike.coe_mem _), by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (norm_crd_le_Mb Ds v hv hc j s a) (pow_nonneg (norm_nonneg _) N)).trans hN⟩⟩

theorem coe_dI_eq_prime_pow_mul_crd (j : κ) (s) (a : A.R) :
    ((dI Ds v hv hc N hN j s a : OE E) : Qp p) = (p : Qp p) ^ N * ((derivationCoordinate Ds v hv hc j s a : E) : Qp p) := rfl

theorem integralDerivation_add (j : κ) (s) (a b : A.R) : dI Ds v hv hc N hN j s (a + b) = dI Ds v hv hc N hN j s a + dI Ds v hv hc N hN j s b :=
  Subtype.ext (by
    simp only [Subalgebra.coe_add, coe_dI_eq_prime_pow_mul_crd, derivationCoord_add, IntermediateField.coe_add]; ring)

theorem dI_leibniz (j : κ) (s) (a b : A.R) : dI Ds v hv hc N hN j s (a * b) =
    eqv E (x₀ a) * dI Ds v hv hc N hN j s b + eqv E (x₀ b) * dI Ds v hv hc N hN j s a :=
  Subtype.ext (by
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, coe_dI_eq_prime_pow_mul_crd, crd_leibniz, IntermediateField.coe_add,
      IntermediateField.coe_mul, eqv_val]
    simp only [xE]; ring)

theorem dI_eq_zero_of_derivation_eq_zero (j : κ) (s) (a : A.R) (h : (Ds j : A.R →ₗ[LocalLiftingRing.OE E] Qp p) a = 0) : dI Ds v hv hc N hN j s a = 0 :=
  Subtype.ext (by simp [coe_dI_eq_prime_pow_mul_crd, derivationCoord_eq_zero Ds v hv hc j s a h])

theorem integralDerivation_algebraMap (j : κ) (s) (o : LocalLiftingRing.OE E) : dI Ds v hv hc N hN j s (algebraMap (LocalLiftingRing.OE E) A.R o) = 0 :=
  dI_eq_zero_of_derivation_eq_zero Ds v hv hc N hN j s _ (der_alg (Ds j).2 o)

def yD (j : κ) (s : Fin (Module.finrank E (W Ds v))) : A.R →+* IntegralDualNumber E where
  toFun a := TrivSqZeroExt.inl (eqv E (x₀ a)) + TrivSqZeroExt.inr (dI Ds v hv hc N hN j s a)
  map_one' := by
    have : dI Ds v hv hc N hN j s 1 = 0 := dI_eq_zero_of_derivation_eq_zero Ds v hv hc N hN j s 1 (der_one (Ds j).2)
    simp [this]
  map_mul' a b := by
    ext
    · simp
    · simp [dI_leibniz]; ring
  map_zero' := by
    have : dI Ds v hv hc N hN j s 0 = 0 := by
      have := integralDerivation_add Ds v hv hc N hN j s 0 0
      simpa using this
    simp [this]
  map_add' a b := by
    ext
    · simp
    · simp [integralDerivation_add]

theorem fst_yD_eq (j : κ) (s) (a : A.R) : (yD Ds v hv hc N hN j s a).fst = eqv E (x₀ a) := by simp [yD]
theorem snd_yD_eq_dI (j : κ) (s) (a : A.R) : (yD Ds v hv hc N hN j s a).snd = dI Ds v hv hc N hN j s a := by simp [yD]

end
end IntegralDualNumberPoint
end PeriodModule
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped PeriodModule.TorsionFreeQuotientRing

namespace PeriodModule
namespace DualNumberPointProjection
open TorsionFreeQuotientRing TorsionFreeQuotientLift DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem finiteFree_DN (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : BreuilKisin.FF p (IntegralDualNumber E) :=
  ⟨inferInstanceAs (Module.Finite ℤ_[p] (OE E × OE E)), inferInstanceAs (Module.Free ℤ_[p] (OE E × OE E))⟩

theorem integralDualNumber_eq_zero_of_prime_mul (E : PadicCoeffField p) (c : IntegralDualNumber E) (h : (p : IntegralDualNumber E) * c = 0) : c = 0 := by
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
    TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, smul_zero, add_zero, smul_eq_mul] at h1 h2
  exact TrivSqZeroExt.ext (ringOfIntegers_prime_torsionFree E _ h1) (ringOfIntegers_prime_torsionFree E _ h2)

theorem integralDualNumber_isNilpotent_of_proj_eq_zero (E : PadicCoeffField p) (c : IntegralDualNumber E) (h : prE E c = 0) : IsNilpotent c := by
  refine ⟨2, ?_⟩
  have : c = TrivSqZeroExt.inr c.snd := TrivSqZeroExt.ext h rfl
  rw [this, pow_two, TrivSqZeroExt.inr_mul_inr]

variable {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
  {κ : Type} [Fintype κ] {I : Ideal A.R} (Ds : κ → PolarisedDeformation.Tan A I (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)
  (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)
  (N : ℕ) (hN : ‖(p : Qp p)‖ ^ N * CoordinateBound Ds v hv hc ≤ 1)

theorem yD_algebraMap_eq_inl (j : κ) (s) (o : LocalLiftingRing.OE E) :
    yD Ds v hv hc N hN j s (algebraMap (LocalLiftingRing.OE E) A.R o) = TrivSqZeroExt.inl (eqv E o) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_yD_eq, AlgHom.commutes]; rfl
  · rw [snd_yD_eq_dI, integralDerivation_algebraMap]; rfl

theorem yD_algebraMap_padicInt (j : κ) (s) (a : ℤ_[p]) :
    yD Ds v hv hc N hN j s (algebraMap ℤ_[p] A.R a) = algebraMap ℤ_[p] (IntegralDualNumber E) a := by
  rw [algebraMap_padicInt_eq_algebraMap_zO, yD_algebraMap_eq_inl, TrivSqZeroExt.algebraMap_eq_inl']
  rfl

def yQ (j : κ) (s : Fin (Module.finrank E (W Ds v))) : Q A →ₐ[ℤ_[p]] IntegralDualNumber E :=
  liftQ A (yD Ds v hv hc N hN j s) (integralDualNumber_eq_zero_of_prime_mul E) (yD_algebraMap_padicInt Ds v hv hc N hN j s)

theorem yQ_comp_quotient_mk (j : κ) (s) : ((yQ Ds v hv hc N hN j s : Q A →ₐ[ℤ_[p]] IntegralDualNumber E) : Q A →+* IntegralDualNumber E).comp
    (Ideal.Quotient.mk (tI A)) = yD Ds v hv hc N hN j s := liftQ_comp _ _ _ _

theorem yQ_comp_oQ (j : κ) (s) : (yQ Ds v hv hc N hN j s).comp (integersToQuotient A) = inE E :=
  AlgHom.ext fun a => by
    rw [yQ, quotientLift_comp_structureMap_apply, yD_algebraMap_eq_inl]
    rfl

def x0R (x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) : A.R →+* OE E := (eqv E).toRingHom.comp x₀.toRingHom

theorem prE_comp_yQ_comp_quotient_mk (j : κ) (s) : (((prE E).comp (yQ Ds v hv hc N hN j s) : Q A →ₐ[ℤ_[p]] OE E) : Q A →+* OE E).comp
    (Ideal.Quotient.mk (tI A)) = x0R x₀ :=
  RingHom.ext fun a => by
    show prE E ((yQ Ds v hv hc N hN j s) (Ideal.Quotient.mk (tI A) a)) = _
    rw [yQ, liftQ_mk]
    exact fst_yD_eq Ds v hv hc N hN j s a

theorem prE_comp_yQ_comp_oQ (j : κ) (s) : ((prE E).comp (yQ Ds v hv hc N hN j s)).comp (integersToQuotient A) = inc (le_refl E) := by
  rw [AlgHom.comp_assoc, yQ_comp_oQ]
  exact AlgHom.ext fun a => rfl

end
end DualNumberPointProjection
end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace BasePointWedgeDual
open TorsionFreeQuotientRing PeriodFamilyCongruence DerivationFiniteGenerators DualNumberPointProjection
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem wdg_congr_on_subgroup {R : Type} [CommRing R] {m : ℕ} (H : Subgroup (Γ p)) (i : ℕ)
    {ρ' ρ'' : Γ p → Matrix (Fin m) (Fin m) R} {η' η'' : Γ p → Rˣ}
    (hρ : ∀ h ∈ H, ρ' h = ρ'' h) (hη : ∀ h ∈ H, η' h = η'' h) : ∀ h ∈ H, twistedExteriorPower₂ i ρ' η' h = twistedExteriorPower₂ i ρ'' η'' h :=
  fun h hh => by simp only [twistedExteriorPower₂, hρ h hh, hη h hh]

theorem dual_congrH {R : Type} [CommRing R] {m : ℕ} (H : Subgroup (Γ p)) {ρ' ρ'' : Γ p → Matrix (Fin m) (Fin m) R}
    (hρ : ∀ h ∈ H, ρ' h = ρ'' h) : ∀ h ∈ H, dualMatrixRep₄ ρ' h = dualMatrixRep₄ ρ'' h :=
  fun h hh => by simp only [dualMatrixRep₄, hρ _ (inv_mem hh)]

theorem inverseCharacter_congr {R : Type} [CommRing R] (H : Subgroup (Γ p)) {η' η'' : Γ p → Rˣ}
    (hη : ∀ h ∈ H, η' h = η'' h) : ∀ h ∈ H, inverseCharacter₄ η' h = inverseCharacter₄ η'' h :=
  fun h hh => by simp only [inverseCharacter₄, hη h hh]

theorem isContinuousRep_congr₂ {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
    {V V' : Γ p → Matrix ι ι R} (h : Rp H V) (hV : ∀ g ∈ H, V g = V' g) : Rp H V' where
  op := h.op
  one := by rw [← hV 1 H.one_mem]; exact h.one
  mul a ha b hb := by rw [← hV _ (mul_mem ha hb), ← hV a ha, ← hV b hb]; exact h.mul a ha b hb
  cts k := (h.cts k).imp fun U hU => ⟨hU.1, fun g hg gH => by rw [← hV g gH]; exact hU.2 g hg gH⟩

theorem inc_refl (E : PadicCoeffField p) : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) := AlgHom.ext fun _ => rfl

variable {E : PadicCoeffField p} {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p)
  (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E)
  (ρ₀ : Γ p → GL (Fin m) (OE E)) (η₀ : ℕ → Γ p → (OE E)ˣ)
  (hρ₀ : ∀ γ ∈ localGaloisComap j k P, ∀ a b, (((ρ₀ γ).val a b : OE E) : Qp p) = x₀ (ρ (res j γ) a b))
  (hη₀ : ∀ i, ∀ γ ∈ localGaloisComap j k P, ((η₀ i γ : (OE E)ˣ) : Qp p) = x₀ ((η i (res j γ) : A.Rˣ) : A.R))
include hρ₀ hη₀

theorem fB_x0R_eq_wdg (i : ℕ) : ∀ h ∈ localGaloisComap j k P, fB j ρ η (x0R x₀) i h = twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i) h :=
  wdg_congr_on_subgroup _ i (fun h hh => Matrix.ext fun a b => Subtype.ext (hρ₀ h hh a b).symm)
    (fun h hh => Units.ext (Subtype.ext (hη₀ i h hh).symm))

theorem dualWedgeFamily_basePoint (i : ℕ) : ∀ h ∈ localGaloisComap j k P,
    fD j ρ η (x0R x₀) i h = twistedExteriorPower₂ i (dualMatrixRep₄ fun h => (ρ₀ h).val) (inverseCharacter₄ (η₀ i)) h :=
  wdg_congr_on_subgroup _ i (dual_congrH _ fun h hh => Matrix.ext fun a b => Subtype.ext (hρ₀ h hh a b).symm)
    (inverseCharacter_congr _ fun h hh => Units.ext (Subtype.ext (hη₀ i h hh).symm))

theorem base_point_isPeriodDeRhamPoint [FiniteDimensional ℚ_[p] E] (g : ℕ) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ)
    (hB : ∀ i, 1 ≤ i → i ≤ m → HasPer (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g (kB i))
    (hDR : ∀ δ, IsA δ → PhiModuleTheory.T.IsTauDeRham (localGaloisComap j k P) (toL ρ₀) δ (lo δ) (hi δ)) :
    IsPeriodDeRhamPoint A k P j ρ η g kB IsA lo hi (pt0 A x₀) := by
  refine ⟨E, le_refl E, x0R x₀, ⟨inferInstance, fun a => rfl⟩, fun o => ?_, fun i hi1 hi2 => ?_, fun δ hδ => ?_⟩
  · show ((x₀ (algebraMap (LocalLiftingRing.OE E) A.R o) : LocalLiftingRing.OE E) : Qp p) = o
    rw [AlgHom.commutes]; rfl
  · rw [inc_refl]
    exact (hasPer_congr _ (fB_x0R_eq_wdg k P j ρ η x₀ ρ₀ η₀ hρ₀ hη₀ i) _ g (kB i)).2 (hB i hi1 hi2)
  · refine DeRhamBoxCongruence.isTauDeRham_congr _ (fun h hh => (DeRhamBoxCongruence.mL_eq_toL_of_eqOn _ _ ρ₀
      (fun h hh => Matrix.ext fun a b => Subtype.ext (hρ₀ h hh a b).symm) h hh).symm) _ _ _ (hDR δ hδ)

end
end BasePointWedgeDual
end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace BasePointContinuity
open LocalSubgroupPeriodRank
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {m c : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld)
    (P : Ideal Zb) (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (ϖ : LocalLiftingRing.OE E)
    (hI : PadicHodge.Ind j P)
    (hρc : ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N → ∀ a b,
      (ρ h - 1) a b ∈ IsLocalRing.maximalIdeal A.R ^ K)
    (hηc : ∀ i, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
      ((η i h : A.Rˣ) : A.R) - 1 ∈ IsLocalRing.maximalIdeal A.R ^ K)
include hI hρc hηc

theorem cont_base (i K : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ localGaloisComap j k P, h ∈ U →
      (∀ a b, (ρ (res j h) - 1) a b ∈ maximalIdeal A.R ^ K) ∧
      ((η i (res j h) : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K := by
  obtain ⟨N1, f1, g1⟩ := hρc K
  obtain ⟨N2, f2, g2⟩ := hηc i K
  obtain ⟨o1, m1⟩ := open_loc j P hI N1 f1
  obtain ⟨o2, m2⟩ := open_loc j P hI N2 f2
  refine ⟨localGaloisComap j N1 P ⊓ localGaloisComap j N2 P, by rw [Subgroup.coe_inf]; exact o1.inter o2, fun h hh hU => ?_⟩
  exact ⟨g1 _ hh (m1 h hU.1), g2 _ hh (m2 h hU.2)⟩
end

theorem diag_sub {R : Type} [CommRing R] (I : Ideal R) (x : R) (h : x - 1 ∈ I) :
    ∀ a b, (Matrix.diagonal (fun _ : Fin 1 => x) - 1) a b ∈ I := by
  intro a b
  rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact h
  · simp

variable (h3 : AdicFamilyPadicContinuity p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {m c : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld)
    (P : Ideal Zb) (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (ϖ : LocalLiftingRing.OE E)
    (hI : PadicHodge.Ind j P) (hk : FiniteDimensional ℚ k)
    (hϖ : ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) (hc : 1 ≤ c)
    (hρm : ∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ (a * b) = ρ a * ρ b) (hρ1 : ρ 1 = 1)
    (hρc : ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N → ∀ a b,
      (ρ h - 1) a b ∈ IsLocalRing.maximalIdeal A.R ^ K)
    (hρv : ∀ h ∈ loc k P, ∀ a b, (ρ h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c})
    (hηm : ∀ i, ∀ a ∈ loc k P, ∀ b ∈ loc k P, η i (a * b) = η i a * η i b)
    (hηc : ∀ i, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
      ((η i h : A.Rˣ) : A.R) - 1 ∈ IsLocalRing.maximalIdeal A.R ^ K)
    (hηv : ∀ i h, h ∈ loc k P → ((η i h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c})
include h3 hI hk hϖ hc hρm hρ1 hρc hρv hηm hηc hηv

theorem isContinuousRep_restrict_local : Rp (localGaloisComap j k P) (fun γ => ρ (res j γ)) :=
  h3 E A (Fin m) _ _ ϖ c (open_loc j P hI k hk).1 hc hϖ (by simp [hρ1])
    (fun a ha b hb => by simp only [map_mul]; exact hρm _ ha _ hb)
    (fun K => (cont_base E A k P j ρ η hI hρc hηc 0 K).imp fun _ hU => ⟨hU.1, fun h hh hu => (hU.2 h hh hu).1⟩)
    (fun h hh => hρv _ hh)

theorem isContinuousRep_character_restrict_local (i : ℕ) :
    Rp (localGaloisComap j k P) (fun γ => Matrix.diagonal fun _ : Fin 1 => ((η i (res j γ) : A.Rˣ) : A.R)) :=
  h3 E A (Fin 1) _ _ ϖ c (open_loc j P hI k hk).1 hc hϖ
    (by simp only [map_one]; rw [eta_one _ _ (hηm i)]; simp)
    (fun a ha b hb => by
      simp only [map_mul]; rw [hηm i _ ha _ hb, Matrix.diagonal_mul_diagonal]; simp)
    (fun K => (cont_base E A k P j ρ η hI hρc hηc i K).imp fun _ hU =>
      ⟨hU.1, fun h hh hu => diag_sub _ _ (hU.2 h hh hu).2⟩)
    (fun h hh => diag_sub _ _ (hηv i _ hh))

end
end BasePointContinuity
end PeriodModule
end
section

open scoped Matrix PeriodModule.TorsionFreeQuotientRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DualNumberPointPeriod
open TorsionFreeQuotientRing PeriodFamilyCongruence TorsionFreeQuotientLift PeriodLocusIdeal DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint DualNumberPointProjection BasePointWedgeDual
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (h1 : PerCl p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb}
  {j : Qb →+* Qp p} {ρ : G → Matrix (Fin m) (Fin m) A.R} {η : ℕ → G → A.Rˣ} {g : ℕ} {kB : ℕ → Sg E → ℕ} {IsA : Γ p → Prop} {lo hi : Γ p → ℤ}
  {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {ρ₀ : Γ p → GL (Fin m) (OE E)} {η₀ : ℕ → Γ p → (OE E)ˣ}
  {κ : Type} [Fintype κ] (Ds : κ → PolarisedDeformation.Tan A (PeriodPointIdeal A k P j ρ η g kB IsA lo hi) (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)
  (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)
  (N : ℕ) (hN : ‖(p : Qp p)‖ ^ N * CoordinateBound Ds v hv hc ≤ 1)
  (hBig : Big (localGaloisComap j k P) E)
  (hρ₀ : ∀ γ ∈ localGaloisComap j k P, ∀ a b, (((ρ₀ γ).val a b : OE E) : Qp p) = x₀ (ρ (res j γ) a b))
  (hη₀ : ∀ i, ∀ γ ∈ localGaloisComap j k P, ((η₀ i γ : (OE E)ˣ) : Qp p) = x₀ ((η i (res j γ) : A.Rˣ) : A.R))
  (hB : ∀ i, 1 ≤ i → i ≤ m → HasPer (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g (kB i))
  (hDR : ∀ δ, IsA δ → PhiModuleTheory.T.IsTauDeRham (localGaloisComap j k P) (toL ρ₀) δ (lo δ) (hi δ))
include hρ₀ hη₀ hB hDR

theorem yD_eq_zero_of_mem_XI (q : κ) (s) (b : A.R) (hb : b ∈ PeriodPointIdeal A k P j ρ η g kB IsA lo hi) : yD Ds v hv hc N hN q s b = 0 := by
  have h0 : pt0 A x₀ b = 0 := by
    have := (Submodule.mem_iInf _).1 hb (pt0 A x₀)
    exact RingHom.mem_ker.1 ((Submodule.mem_iInf _).1 this (base_point_isPeriodDeRhamPoint k P j ρ η x₀ ρ₀ η₀ hρ₀ hη₀ g kB IsA lo hi hB hDR))
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_yD_eq]
    exact Subtype.ext (by rw [eqv_val]; exact h0)
  · rw [snd_yD_eq_dI]
    exact dI_eq_zero_of_derivation_eq_zero Ds v hv hc N hN q s b ((Ds q).2.2 b hb)

omit hB hDR in
theorem prB (q : κ) (s) (i : ℕ) : bcR (((prE E).comp (yQ Ds v hv hc N hN q s) : Q A →ₐ[ℤ_[p]] OE E) : Q A →+* OE E)
    (fB j ρ η (Ideal.Quotient.mk (tI A)) i) = fB j ρ η (x0R x₀) i := by
  rw [baseChange_wedgeFamily, prE_comp_yQ_comp_quotient_mk]

include h1 hBig in
theorem exists_period_derivation_ne_zero (hRp : ∀ i, Rp (localGaloisComap j k P) (fB j ρ η (Ideal.Quotient.mk (tI A)) i))
    (hlB : ∀ i, 1 ≤ i → i ≤ m → ∀ x x', Per (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g 0 x →
      Per (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g 0 x' →
      ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l)
    (q : κ) (s) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ m) :
    ∃ z, Per (localGaloisComap j k P) (fB j ρ η (yD Ds v hv hc N hN q s) i) (inE E) g (kB i) z ∧ baseChangePeriodVector (prE E) z ≠ 0 := by
  have key := exists_period_baseChange_ne_zero h1 A k P j ρ η g kB IsA lo hi i hi1 hi2 hBig (hRp i) (IntegralDualNumber E) (yQ Ds v hv hc N hN q s) (prE E)
    (finiteFree_DN E) (prE_comp_yQ_comp_oQ Ds v hv hc N hN q s) (integralDualNumber_isNilpotent_of_proj_eq_zero E)
    (fun b hb => by
      show (yQ Ds v hv hc N hN q s) (Ideal.Quotient.mk (tI A) b) = 0
      rw [yQ, liftQ_mk]; exact yD_eq_zero_of_mem_XI Ds v hv hc N hN hρ₀ hη₀ hB hDR q s b hb)
    (by
      rw [prB Ds v hv hc N hN hρ₀ hη₀ q s i, inc_refl]
      exact (hasPer_congr _ (fB_x0R_eq_wdg k P j ρ η x₀ ρ₀ η₀ hρ₀ hη₀ i) _ g (kB i)).2 (hB i hi1 hi2))
    (by
      rw [prB Ds v hv hc N hN hρ₀ hη₀ q s i, inc_refl]
      intro x x' hx hx'
      refine hlB i hi1 hi2 x x' ?_ ?_
      · exact (per_congr _ (fB_x0R_eq_wdg k P j ρ η x₀ ρ₀ η₀ hρ₀ hη₀ i) _ g 0 x).1 (per_zero _ _ _ g _ x hx)
      · exact (per_congr _ (fB_x0R_eq_wdg k P j ρ η x₀ ρ₀ η₀ hρ₀ hη₀ i) _ g 0 x').1 (per_zero _ _ _ g _ x' hx'))
  rw [baseChange_wedgeFamily, yQ_comp_quotient_mk, yQ_comp_oQ] at key
  exact key

end
end DualNumberPointPeriod
end PeriodModule
end
