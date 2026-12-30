import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UnitriangularElimination
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.Eigenbasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.BoundedBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.FirstOrderPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.DualNumberComponents
section

open PadicHodge PadicHodge.G PhiModuleTheory.T.DualNumberMap

namespace PhiModuleTheory.T.DualNumberFreeNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem ffC : BreuilKisin.FF p (DualNumber (OE E)) :=
  ⟨inferInstanceAs (Module.Finite ℤ_[p] (OE E × OE E)), inferInstanceAs (Module.Free ℤ_[p] (OE E × OE E))⟩

instance freeC : Module.Free ℤ_[p] (DualNumber (OE E)) := ffC.2
instance finC : Module.Finite ℤ_[p] (DualNumber (OE E)) := ffC.1

variable (E) in
abbrev bas := Module.finBasis ℤ_[p] (DualNumber (OE E))

theorem dualNumber_finiteBasis : BreuilKisin.T.FiniteFlatCoefficientCoordinates p (DualNumber (OE E)) (bas E) := ((BreuilKisin.fn p) (DualNumber (OE E)) ffC).2 _ _
theorem dualNumber_isCoefficientRing : Coef p (DualNumber (OE E)) := ((BreuilKisin.fn p) (DualNumber (OE E)) ffC).1

def phi (δ : Γ p) : OE E →+* BdRPlus p :=
  (fD p).comp (((δ⁻¹ : Γ p) : Qp p ≃+* Qp p).toRingHom.comp (OE E).val.toRingHom)
omit [FiniteDimensional ℚ_[p] E] in
theorem phi_apply (δ : Γ p) (c : OE E) : phi δ c = fD p (δ⁻¹ (c : Qp p)) := rfl

omit [FiniteDimensional ℚ_[p] E] in
theorem phi_algebraMap_padicInt (δ : Γ p) (r : ℤ_[p]) : phi δ (algebraMap ℤ_[p] (OE E) r) = aD p (algebraMap _ _ r) := by
  rw [phi_apply]
  have e1 : ((algebraMap ℤ_[p] (OE E) r : OE E) : Qp p) = algebraMap ℚ_[p] (Qp p) (algebraMap ℤ_[p] ℚ_[p] r) :=
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) r
  rw [e1, AlgEquiv.commutes, algClosureToBdRPlus_padic]
  exact qD_eq_aD_algebraMap r

def psi (δ : Γ p) : DualNumber (OE E) →+* DualNumber (BdRPlus p) := dmap (phi δ)

omit [FiniteDimensional ℚ_[p] E] in
theorem psi_zp (δ : Γ p) (r : ℤ_[p]) :
    psi δ (algebraMap ℤ_[p] (DualNumber (OE E)) r) = TrivSqZeroExt.inl (aD p (algebraMap _ _ r)) := by
  rw [TrivSqZeroExt.algebraMap_eq_inl', psi, dmap_map_inl, phi_algebraMap_padicInt]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ex_pi (δ : Γ p) : ∃ π : BdRPlusWithCoefficients p (DualNumber (OE E)) →+* DualNumber (BdRPlus p),
    (∀ c, π (coeffAinfToBdRPlus p (DualNumber (OE E)) (aR p (DualNumber (OE E)) c)) = psi δ c) ∧ ∀ b, π (jD p _ b) = TrivSqZeroExt.inl b := by
  have hD : Function.Bijective fun b : Fin _ → BdRPlus p =>
      ∑ i, jD p (DualNumber (OE E)) (b i) * ((coeffAinfToBdRPlus p _).comp (aR p _)) (bas E i) := by
    have heq : (fun b : Fin _ → BdRPlus p =>
        ∑ i, jD p (DualNumber (OE E)) (b i) * ((coeffAinfToBdRPlus p _).comp (aR p _)) (bas E i)) =
        fun b => ∑ i, coeffAinfToBdRPlus p _ (aR p _ (bas E i)) * jD p _ (b i) :=
      funext fun b => Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [heq]; exact dualNumber_finiteBasis.D
  have hs : ∀ {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℤ_[p] R] [Fintype ι] (f : R →+* S)
      (b : Module.Basis ι ℤ_[p] R) (x : R),
      f x = ∑ i, f (algebraMap ℤ_[p] R (b.repr x i)) * f (b i) := fun f b x => by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, Algebra.smul_def, map_mul]
  obtain ⟨π, h1, h2⟩ := ex_map (jD p (DualNumber (OE E))) ((coeffAinfToBdRPlus p _).comp (aR p _)) (bas E)
    (TrivSqZeroExt.inlHom (BdRPlus p) (BdRPlus p)) (psi δ) (fun x => ⟨fun i =>
      aD p (algebraMap ℤ_[p] (Ainf p) ((bas E).repr x i)), by
        first
        | refine (hs ((coeffAinfToBdRPlus p _).comp (aR p (DualNumber (OE E)))) (bas E) x).trans ?_
          simp only [RingHom.comp_apply, aR_alg, jD_aD_eq_rD_iR]
          done
        | conv_lhs => rw [← (bas E).sum_repr x]
          simp only [RingHom.comp_apply, map_sum, Algebra.smul_def, map_mul, aR_alg, jD_aD_eq_rD_iR], by
        first
        | refine (hs (psi δ) (bas E) x).trans ?_
          simp only [psi_zp, TrivSqZeroExt.inlHom_apply]
          done
        | conv_lhs => rw [← (bas E).sum_repr x]
          simp only [map_sum, Algebra.smul_def, map_mul, psi_zp, TrivSqZeroExt.inlHom_apply]⟩) hD
  exact ⟨π, h1, h2⟩

def piC (δ : Γ p) : BdRPlusWithCoefficients p (DualNumber (OE E)) →+* DualNumber (BdRPlus p) := (ex_pi δ).choose
theorem componentProjection_coefficient (δ : Γ p) (c) : piC δ (coeffAinfToBdRPlus p (DualNumber (OE E)) (aR p (DualNumber (OE E)) c)) = psi δ c := (ex_pi δ).choose_spec.1 c
theorem componentProjection_deRhamInclusion (δ : Γ p) (b) : piC δ (jD p (DualNumber (OE E)) b) = TrivSqZeroExt.inl b := (ex_pi δ).choose_spec.2 b

theorem D_extC {T : Type} [CommRing T] {f g : BdRPlusWithCoefficients p (DualNumber (OE E)) →+* T}
    (h1 : ∀ b, f (jD p (DualNumber (OE E)) b) = g (jD p (DualNumber (OE E)) b)) (h2 : ∀ c, f (coeffAinfToBdRPlus p (DualNumber (OE E)) (aR p (DualNumber (OE E)) c)) = g (coeffAinfToBdRPlus p (DualNumber (OE E)) (aR p (DualNumber (OE E)) c)))
    (y) : f y = g y := by
  obtain ⟨b, rfl⟩ := (dualNumber_finiteBasis (p := p) (E := E)).D.2 y
  simp [h1, h2]

theorem componentProjection_galois (δ g : Γ p) (hg : ∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) (y : BdRPlusWithCoefficients p (DualNumber (OE E))) :
    piC δ (gD (DualNumber (OE E)) g y) = dmap (σDp g) (piC δ y) :=
  D_extC (f := (piC δ).comp (gD (DualNumber (OE E)) g)) (g := (dmap (σDp g)).comp (piC δ))
    (fun b => by simp only [RingHom.comp_apply, jσ, componentProjection_deRhamInclusion, dmap_map_inl]) (fun c => by
      simp only [RingHom.comp_apply, gD_rD_eq_rD_galois, Mor.morphism_map_coeff]
      show piC δ (coeffAinfToBdRPlus p (DualNumber (OE E)) (aR p (DualNumber (OE E)) c)) = _
      rw [componentProjection_coefficient]
      ext
      · rw [dualNumberMap_fst₂, psi, dualNumberMap_fst₂, phi_apply, galois_algClosureToBdRPlus, hg _ c.fst.2.1]
      · rw [dualNumberMap_snd₂, psi, dualNumberMap_snd₂, phi_apply, galois_algClosureToBdRPlus, hg _ c.snd.2.1]) y

omit [FiniteDimensional ℚ_[p] E] in
theorem norm_term (δ : Γ p) (c : OE E) (b : Ainf p) : ‖thD p (phi δ c * aD p b)‖ ≤ 1 := by
  rw [map_mul, phi_apply, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p b).2)
  rw [PadicComplex.norm_extends]
  rw [norm_gal]; exact c.2.2

theorem norm_sum {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]) (h : ∀ i, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ 1)
    (fun a b ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) (by simp)
    (fun i _ => h i)

theorem norm_theta_componentProjection_le_one (δ : Γ p) (r : AinfWithCoefficients p (DualNumber (OE E))) :
    ‖thD p (piC δ (coeffAinfToBdRPlus p (DualNumber (OE E)) r)).fst‖ ≤ 1 ∧ ‖thD p (piC δ (coeffAinfToBdRPlus p (DualNumber (OE E)) r)).snd‖ ≤ 1 := by
  obtain ⟨b, rfl⟩ := (dualNumber_finiteBasis (p := p) (E := E)).R.2 r
  have e : ∀ i, piC δ (coeffAinfToBdRPlus p (DualNumber (OE E)) (aR p (DualNumber (OE E)) (bas E i) * iR p (DualNumber (OE E)) (b i))) =
      psi δ (bas E i) * TrivSqZeroExt.inl (aD p (b i)) := fun i => by
    rw [map_mul, map_mul, componentProjection_coefficient, ← jD_aD_eq_rD_iR, componentProjection_deRhamInclusion]
  simp only [map_sum, e, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
  refine ⟨norm_sum _ _ fun i => ?_, norm_sum _ _ fun i => ?_⟩
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, psi, dualNumberMap_fst₂]
    exact norm_term δ _ _
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, psi, dualNumberMap_fst₂,
      dualNumberMap_snd₂, smul_zero, zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact norm_term δ _ _

end
end PhiModuleTheory.T.DualNumberFreeNorm
end
section

open PadicHodge PadicHodge.G Ideal PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness PhiModuleTheory.T.DualNumberMap PhiModuleTheory.T.DualNumberFreeNorm

namespace PhiModuleTheory.T.DualNumberEvaluation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
variable (x : A →ₐ[ℤ_[p]] DualNumber (OE E)) (δ : Γ p)

def ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p) := (piC δ).comp (xD x)

theorem ev_apply (y : BdRPlusWithCoefficients p A) : ev x δ y = piC δ (xD x y) := rfl
theorem ev_deRhamInclusion (b : BdRPlus p) : ev x δ (jD p A b) = TrivSqZeroExt.inl b := by rw [ev_apply, xD_jD_eq_jD, componentProjection_deRhamInclusion]
theorem ev_coefficient (a : A) : ev x δ (coeffAinfToBdRPlus p A (aR p A a)) = psi δ (x a) := by
  rw [ev_apply, xD_rD_eq_rD_mx, Mor.morphism_map_coeff]; exact componentProjection_coefficient δ (x a)
theorem ev_xi : ev x δ (xiD p A) = TrivSqZeroExt.inl (xiBdRPlus p) := by rw [ev_apply, xD_xiD, ← jD_xB_eq_xiD, componentProjection_deRhamInclusion]
theorem ev_galois (g : Γ p) (hg : ∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) (y : BdRPlusWithCoefficients p A) :
    ev x δ (gD A g y) = dmap (σDp g) (ev x δ y) := by
  rw [ev_apply, xD_gD_comm, componentProjection_galois δ g hg, ev_apply]
theorem norm_ev (r : AinfWithCoefficients p A) :
    ‖thD p (ev x δ (coeffAinfToBdRPlus p A r)).fst‖ ≤ 1 ∧ ‖thD p (ev x δ (coeffAinfToBdRPlus p A r)).snd‖ ≤ 1 := by
  rw [ev_apply, xD_rD_eq_rD_mx]; exact norm_theta_componentProjection_le_one δ _

theorem ker_le : span {xiD p A} ≤ RingHom.ker ((dmap (thD p)).comp (ev x δ)) := by
  rw [span_le, Set.singleton_subset_iff]
  show dmap (thD p) (ev x δ (xiD p A)) = 0
  rw [ev_xi, dmap_map_inl, thetaBdR_xi, TrivSqZeroExt.inl_zero]

def eL (hA : Coef p A) : Lam hA →+* DualNumber ℂ_[p] :=
  Ideal.Quotient.lift (span {xiD p A}) ((dmap (thD p)).comp (ev x δ)) (ker_le x δ)

variable {hA : Coef p A}
theorem residueEvaluation_theta (y : BdRPlusWithCoefficients p A) : eL x δ hA (th hA y) = dmap (thD p) (ev x δ y) := Ideal.Quotient.lift_mk _ _ _

theorem residueEvaluation_algebraMap (z : ℂ_[p]) : eL x δ hA (algebraMap ℂ_[p] (Lam hA) z) = TrivSqZeroExt.inl z := by
  obtain ⟨b, rfl⟩ := G.thetaBdR_surjective (p := p) z
  rw [alg_def, algebraMap_theta_eq_theta_inclusion, residueEvaluation_theta, ev_deRhamInclusion, dmap_map_inl]

theorem norm_residueEvaluation_le (y : Lam hA) : ‖(eL x δ hA y).fst‖ ≤ ‖y‖ ∧ ‖(eL x δ hA y).snd‖ ≤ ‖y‖ := by
  obtain ⟨z, hz⟩ := exists_norm_eq_coordSupNorm y
  rw [norm_def]
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero] at hz
    rw [eq_zero_of_nm_eq_zero hz.symm, map_zero]
    simp only [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, norm_zero]
    exact ⟨coordSupNorm_nonneg _, coordSupNorm_nonneg _⟩
  have hw : ‖z⁻¹ • y‖ ≤ 1 := by
    rw [norm_def, nm_smul, norm_inv, hz]
    by_cases hy : nm y = 0
    · rw [hy, mul_zero]; exact zero_le_one
    · rw [inv_mul_cancel₀ hy]
  obtain ⟨r, hr⟩ := ball hw
  have ey : y = algebraMap ℂ_[p] (Lam hA) z * th hA (coeffAinfToBdRPlus p A r) := by
    rw [← hr, ← Algebra.smul_def, smul_inv_smul₀ hz0]
  have e : eL x δ hA y = TrivSqZeroExt.inl z * dmap (thD p) (ev x δ (coeffAinfToBdRPlus p A r)) := by
    rw [ey, map_mul, residueEvaluation_algebraMap, residueEvaluation_theta]
  obtain ⟨h1, h2⟩ := norm_ev x δ r
  rw [e, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
  simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, dualNumberMap_fst₂, dualNumberMap_snd₂, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_mul, add_zero, norm_mul, hz]
  exact ⟨mul_le_of_le_one_right (coordSupNorm_nonneg y) h1, mul_le_of_le_one_right (coordSupNorm_nonneg y) h2⟩

end
end PhiModuleTheory.T.DualNumberEvaluation
end
section

open PadicHodge PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness PhiModuleTheory.T.AdditiveSectionConstruction PhiModuleTheory.T.QuotientGaloisInvariants
  PhiModuleTheory.T.DualNumberMap PhiModuleTheory.T.DualNumberFreeNorm PhiModuleTheory.T.DualNumberEvaluation

namespace PhiModuleTheory.T
noncomputable section

namespace DualNumberPoints
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem points (hA : Coef p A) (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] DualNumber (OE E)) (δ : Γ p)
    (hE : FiniteDimensional ℚ_[p] E) :
    ∃ (ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)) (eL : Lam hA →+* DualNumber ℂ_[p]),
      (∀ y, thD p (ev y).fst = (eL (th hA y)).fst ∧ thD p (ev y).snd = (eL (th hA y)).snd) ∧
      (∀ b, ev (jD p A b) = TrivSqZeroExt.inl b) ∧
      (∀ a, (ev (coeffAinfToBdRPlus p A (aR p A a))).fst = G.fD p (δ⁻¹ ((x a).fst : OE E)) ∧
        (ev (coeffAinfToBdRPlus p A (aR p A a))).snd = G.fD p (δ⁻¹ ((x a).snd : OE E))) ∧
      (∀ y, ‖(eL y).fst‖ ≤ ‖y‖ ∧ ‖(eL y).snd‖ ≤ ‖y‖) ∧
      (∀ z : ℂ_[p], eL (algebraMap _ _ z) = TrivSqZeroExt.inl z) ∧
      ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ y,
        (ev (gD A g y)).fst = σDp g (ev y).fst ∧ (ev (gD A g y)).snd = σDp g (ev y).snd := by
  have := hE
  refine ⟨DualNumberEvaluation.ev x δ, DualNumberEvaluation.eL x δ hA, fun y => ?_, ev_deRhamInclusion x δ, fun a => ?_, norm_residueEvaluation_le x δ,
    residueEvaluation_algebraMap x δ, fun g hg y => ?_⟩
  · rw [residueEvaluation_theta, dualNumberMap_fst₂, dualNumberMap_snd₂]; exact ⟨rfl, rfl⟩
  · rw [ev_coefficient, psi, dualNumberMap_fst₂, dualNumberMap_snd₂, phi_apply, phi_apply]; exact ⟨rfl, rfl⟩
  · rw [ev_galois x δ g hg y, dualNumberMap_fst₂, dualNumberMap_snd₂]; exact ⟨rfl, rfl⟩
end DualNumberPoints

theorem firstOrderSpecialization₃ (p : ℕ) [Fact p.Prime] : FirstOrderSpecialization₂ p := by
  intro A _ _ hA
  exact ⟨Lam hA, inferInstance, inferInstance, inferInstance, inferInstance, familyDeRhamRingTopology hA, sgL hA, CoordinateIndexSet hA,
    cL hA, th hA, ell hA, isIsometricSemilinearAction_coefficients, isFixedOrthonormalBasis_coefficients, AdicThickeningExists.difd_of_coef hA, gD_fixes_rD_aR, fun _ => norm_theta_integral_le_one _, fix_top hA,
    rDa_cont hA, fun E x δ hE => SpecializationPoints.points p hA E x δ hE,
    fun E x δ hE => DualNumberPoints.points hA E x δ hE⟩

end
end PhiModuleTheory.T
end
section

namespace PhiModuleTheory.T
variable (p : ℕ) [Fact p.Prime]
theorem clAeMain : PeriodModule.ClAe p :=
  clAe p (normalisedTracesExist_holds p) (tateSenCoordinatewise_holds p) (decBMain p) (evP p) (critPMain p) (firstOrderSpecialization₃ p) (dualNumberBlockProperties₂ p) (deRhamBasis_laws p)
end PhiModuleTheory.T
end
