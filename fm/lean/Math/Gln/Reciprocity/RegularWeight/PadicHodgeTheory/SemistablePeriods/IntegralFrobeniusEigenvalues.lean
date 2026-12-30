import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IdempotentInvariants
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.FiniteFieldOfDefinition
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.OrthogonalIdempotentBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
section

open scoped TensorProduct
open PadicHodge PadicHodge.Z PadicHodge.W SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective

namespace SemistableCompatibility.FrobeniusEigenvalueIntegral
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fB_apply_aB {A : Type} [CommRing A] [Algebra ℤ_[p] A] (a : A) : BreuilKisin.fB (p := p) A (BreuilKisin.aB A a) = BreuilKisin.aB A a := by
  change (mφ p A).B (rB p _ (aR p _ a)) = rB p _ (aR p _ a)
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_coeff]
  rfl

theorem slope {A : Type} [CommRing A] [Algebra ℤ_[p] A] {X : BmaxPlusWithCoefficients p A} {π u : A} {k0 : ℕ}
    (hu : π ^ k0 = p * u) (h : X = BreuilKisin.aB A π * BreuilKisin.fB A X) : X = 0 := by
  have it : ∀ m, X = BreuilKisin.aB A (π ^ m) * (BreuilKisin.fB A)^[m] X := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      conv_lhs => rw [h, ih]
      rw [map_mul, fB_apply_aB, Function.iterate_succ_apply', ← mul_assoc, ← map_mul, pow_succ']
  obtain ⟨n, Y, hY⟩ := exists_p_pow_mul_eq_mB X
  have itM : ∀ m, (BreuilKisin.fB A)^[m] (mB p A Y) = mB p A ((mφ p A).M^[m] Y) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; exact Mor.B_alg _ _
  have hYm : ∀ m, Y = aM p A (aR p A (π ^ m)) * (mφ p A).M^[m] Y := fun m => by
    apply amax_to_bmaxPlus_injective
    have e1 : ∀ m, (BreuilKisin.fB A)^[m] ((p : BmaxPlusWithCoefficients p A) ^ n * X) = (p : BmaxPlusWithCoefficients p A) ^ n * (BreuilKisin.fB A)^[m] X := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', map_mul, map_pow, map_natCast]
    rw [map_mul, ← itM, ← hY, e1, show mB p A (aM p A (aR p A (π ^ m))) = BreuilKisin.aB A (π ^ m) from rfl,
      mul_left_comm, ← it m]
  have hY0 : Y = 0 := M_haus fun j => by
    rw [hYm (k0 * j), pow_mul, hu, mul_pow, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast,
      mul_assoc]
    exact dvd_mul_right _ _
  have : (p : BmaxPlusWithCoefficients p A) ^ n * X = 0 := by rw [hY, hY0, map_zero]
  exact (isUnit_p_bmaxPlusWithCoefficients.pow n).mul_right_eq_zero.1 this

theorem int_eig {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E) {X : BmaxPlusWithCoefficients p (OE E)} (hX : X ≠ 0) {c : Qp p}
    (hcE : c ∈ E) (h : frobeniusTensor (jJ E fd X) = algebraMap _ _ c * jJ E fd X) : ‖c‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  have c0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hc; linarith
  have hπ : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  have hp : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨k0, hk⟩ := exists_pow_lt_of_lt_one hp hπ
  let π : OE E := ⟨c⁻¹, ⟨inv_mem hcE, hπ.le⟩⟩
  let u : OE E := ⟨c⁻¹ ^ k0 / p, ⟨div_mem (pow_mem (inv_mem hcE) _) (natCast_mem _ _), by
    rw [norm_div, norm_pow]; exact (div_le_one hp).2 hk.le⟩⟩
  have hu : π ^ k0 = p * u := Subtype.ext (by
    show c⁻¹ ^ k0 = ((p : OE E) : Qp p) * (c⁻¹ ^ k0 / p)
    rw [show ((p : OE E) : Qp p) = (p : Qp p) from map_natCast (OE E).val p, mul_comm,
      div_mul_cancel₀ _ (norm_pos_iff.1 hp)])
  refine hX (slope hu (jJ_injective fd ?_))
  rw [map_mul, jJ_aB_eq_algebraMap, jJ_fB, h, ← mul_assoc, ← map_mul]
  show jJ E fd X = algebraMap _ _ (c⁻¹ * c) * jJ E fd X
  rw [inv_mul_cancel₀ c0, map_one, one_mul]

end
end SemistableCompatibility.FrobeniusEigenvalueIntegral
end
section

open scoped TensorProduct
open PadicHodge PadicHodge.Z PadicHodge.W

namespace SemistableCompatibility.EigenvalueNormDivisibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ew (b : ℕ) (g : Γ p) : Qp p := ((epsL g ^ (-(b : ℤ)) : (Qp p)ˣ) : Qp p)

theorem exists_ew_eq_algebraMap (b : ℕ) (g : Γ p) : ∃ z : ℤ_[p], ew b g = algebraMap ℤ_[p] (Qp p) z :=
  ⟨((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-(b : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]), by
    rw [ew, epsL, ← map_zpow]; rfl⟩

theorem ew_mem_OE (b : ℕ) (g : Γ p) (E : PadicCoeffField p) : ew b g ∈ OE E := by
  obtain ⟨z, hz⟩ := exists_ew_eq_algebraMap b g
  rw [hz]
  exact (OE E).algebraMap_mem z

theorem ew_mul_epsL_pow (b : ℕ) (g : Γ p) : ew b g * (epsL g : Qp p) ^ b = 1 := by
  rw [ew, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one]

theorem ew_map_mul (b : ℕ) (g h : Γ p) : ew b (g * h) = ew b g * ew b h := by
  rw [ew, ew, ew, cyclotomicCharacter_map_mul, mul_zpow, Units.val_mul]

theorem continuous_twistCharacter (b : ℕ) : Continuous (ew (p := p) b) := cont_eps _

theorem sTT_tT_pow (b : ℕ) (g : Γ p) : galoisActionTensor g ((tT p).val ^ b) =
    algebraMap (Qp p) (TT p) ((epsL g : Qp p) ^ b) * (tT p).val ^ b := by
  rw [map_pow, tT_σ, mul_pow, map_pow]

theorem sTT_tT_inv_pow (b : ℕ) (g : Γ p) : galoisActionTensor g ((tT p)⁻¹.val ^ b) =
    algebraMap (Qp p) (TT p) (ew b g) * (tT p)⁻¹.val ^ b := by
  have h1 : galoisActionTensor g ((tT p)⁻¹.val ^ b) * galoisActionTensor g ((tT p).val ^ b) = 1 := by
    rw [← map_mul, ← mul_pow, Units.inv_mul, one_pow, map_one]
  rw [sTT_tT_pow] at h1
  have h2 : algebraMap (Qp p) (TT p) ((epsL g : Qp p) ^ b) * (tT p).val ^ b *
      (algebraMap (Qp p) (TT p) (ew b g) * (tT p)⁻¹.val ^ b) = 1 := by
    rw [mul_mul_mul_comm, ← map_mul, mul_comm _ (ew b g), ew_mul_epsL_pow, ← mul_pow, Units.mul_inv, one_pow, map_one,
      one_mul]
  calc galoisActionTensor g ((tT p)⁻¹.val ^ b)
      = galoisActionTensor g ((tT p)⁻¹.val ^ b) * (algebraMap (Qp p) (TT p) ((epsL g : Qp p) ^ b) * (tT p).val ^ b *
        (algebraMap (Qp p) (TT p) (ew b g) * (tT p)⁻¹.val ^ b)) := by rw [h2, mul_one]
    _ = algebraMap (Qp p) (TT p) (ew b g) * (tT p)⁻¹.val ^ b := by rw [← mul_assoc, h1, one_mul]

theorem fTT_tT_pow (b : ℕ) : frobeniusTensor ((tT p).val ^ b) = algebraMap (Qp p) (TT p) ((p : Qp p) ^ b) * (tT p).val ^ b := by
  rw [map_pow, tT_φ, mul_pow, map_pow, map_natCast]

theorem fTT_tT_inv_pow (b : ℕ) : frobeniusTensor ((tT p)⁻¹.val ^ b) =
    algebraMap (Qp p) (TT p) ((p : Qp p)⁻¹ ^ b) * (tT p)⁻¹.val ^ b := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : frobeniusTensor ((tT p)⁻¹.val ^ b) * frobeniusTensor ((tT p).val ^ b) = 1 := by
    rw [← map_mul, ← mul_pow, Units.inv_mul, one_pow, map_one]
  rw [fTT_tT_pow] at h1
  have h2 : algebraMap (Qp p) (TT p) ((p : Qp p) ^ b) * (tT p).val ^ b *
      (algebraMap (Qp p) (TT p) ((p : Qp p)⁻¹ ^ b) * (tT p)⁻¹.val ^ b) = 1 := by
    rw [mul_mul_mul_comm, ← map_mul, ← mul_pow, mul_inv_cancel₀ hp, ← mul_pow, Units.mul_inv, one_pow, one_pow,
      map_one, one_mul]
  calc frobeniusTensor ((tT p)⁻¹.val ^ b)
      = frobeniusTensor ((tT p)⁻¹.val ^ b) * (algebraMap (Qp p) (TT p) ((p : Qp p) ^ b) * (tT p).val ^ b *
        (algebraMap (Qp p) (TT p) ((p : Qp p)⁻¹ ^ b) * (tT p)⁻¹.val ^ b)) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem aeval_map {κ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : κ → R) (F : MvPolynomial κ ℤ) :
    f (MvPolynomial.aeval x F) = MvPolynomial.aeval (f ∘ x) F :=
  MvPolynomial.comp_aeval_apply (f := x) f.toIntAlgHom F

theorem dvd_norm {E : PadicCoeffField p} (z : OE E) (m : ℕ) (hz : ‖(z : Qp p)‖ ≤ ‖(p : Qp p) ^ m‖) :
    (p : OE E) ^ m ∣ z := by
  have hp : (p : Qp p) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨⟨(z : Qp p) / (p : Qp p) ^ m, ⟨div_mem z.2.1 (pow_mem (natCast_mem _ _) _), by
    rw [norm_div]; exact div_le_one_of_le₀ hz (norm_nonneg _)⟩⟩, Subtype.ext ?_⟩
  change (z : Qp p) = (((p : OE E) ^ m : OE E) : Qp p) * ((z : Qp p) / (p : Qp p) ^ m)
  rw [show (((p : OE E) ^ m : OE E) : Qp p) = (p : Qp p) ^ m from by
    rw [SubmonoidClass.coe_pow]; exact congrArg (· ^ m) (map_natCast (OE E).val p), mul_div_cancel₀ _ hp]

end
end SemistableCompatibility.EigenvalueNormDivisibility
end
section

open scoped TensorProduct Classical
open PadicHodge PadicHodge.Z PadicHodge.W SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective

namespace SemistableCompatibility.IntegralScalingConstruction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_lt_one_algClosure : ‖(p : Qp p)‖ < 1 := by rw [npQ]; exact norm_p_lt

theorem ex_N (y : Qp p) : ∃ n : ℕ, ‖(p : Qp p) ^ n * y‖ ≤ 1 := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hy)) (norm_p_lt_one_algClosure (p := p))
  refine ⟨n, ?_⟩
  rw [norm_mul, norm_pow]
  calc ‖(p : Qp p)‖ ^ n * ‖y‖ ≤ ‖y‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
    _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)

theorem build {κ : Type} [Fintype κ] {E0 : PadicCoeffField p} (fd0 : FiniteDimensional ℚ_[p] E0) {z : κ → TT p}
    {c : κ → Qp p} (hc : ∀ k, c k ≠ 0) (hz : ∀ k, z k ∈ F0 p)
    (hφ : ∀ k, frobeniusTensor (z k) = algebraMap _ _ (c k) * z k) :
    ∃ (E' : PadicCoeffField p) (_ : E0 ≤ E') (fd' : FiniteDimensional ℚ_[p] E') (N : ℕ) (X : κ → BmaxPlusWithCoefficients p (OE E')),
      ∀ k, jJ E' fd' (X k) = algebraMap (Qp p) (TT p) ((p : Qp p) ^ N) * z k := by
  choose ι s u w hr using fun k => FrobeniusOnTensor.rep_B0 (hc k) (hz k) (hφ k)
  let S : Finset (Qp p) := Finset.univ.biUnion fun k => (s k).image (u k)
  let F := IntermediateField.adjoin ℚ_[p] (S : Set (Qp p))
  have : FiniteDimensional ℚ_[p] F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have fd' : FiniteDimensional ℚ_[p] (E0 ⊔ F : PadicCoeffField p) := inferInstance
  choose Nf hNf using ex_N (p := p)
  let N := ∑ y ∈ S, Nf y
  have hmem : ∀ k, ∀ j ∈ s k, (p : Qp p) ^ N * u k j ∈ OE (E0 ⊔ F) := fun k j hj => by
    have hyS : u k j ∈ S := Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ hj⟩
    refine ⟨mul_mem (pow_mem (natCast_mem _ _) _) ((le_sup_right : F ≤ E0 ⊔ F)
      (IntermediateField.subset_adjoin _ _ hyS)), ?_⟩
    have hle : Nf (u k j) ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hyS
    rw [show N = (N - Nf (u k j)) + Nf (u k j) by omega, pow_add, mul_assoc, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) norm_p_lt_one_algClosure.le) (norm_nonneg _) (hNf _)
  refine ⟨E0 ⊔ F, le_sup_left, fd', N, fun k => ∑ j ∈ (s k).attach,
    BreuilKisin.aB (OE (E0 ⊔ F)) ⟨_, hmem k j.1 j.2⟩ * (mx (Algebra.ofId ℤ_[p] (OE (E0 ⊔ F)))).B (w k j.1), fun k => ?_⟩
  rw [map_sum, hr k, Finset.mul_sum, ← Finset.sum_attach (s k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jJ_aB_mul_eq_tmul, FrobeniusOnTensor.alg_tmul]

end
end SemistableCompatibility.IntegralScalingConstruction
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.W SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective SemistableCompatibility.EigenvalueNormDivisibility

namespace SemistableCompatibility.GaloisFrobeniusTwist
noncomputable section
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]

theorem jJ_rB_aR_eq_tmul_one {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E) (a : OE E) :
    jJ E fd (rB p (OE E) (aR p (OE E) a)) = (a : Qp p) ⊗ₜ[ℤ_[p]] (1 : B1 p) := jJ_aB_eq_algebraMap fd a

theorem gal_iff {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E) (g : Γ p) (M : Matrix σ σ (OE E))
    (X : σ → BmaxPlusWithCoefficients p (OE E)) :
    (M.map (BreuilKisin.aB _)) *ᵥ (fun s => BreuilKisin.gB _ g (X s)) = X ↔
      (M.map (fun z => (z : Qp p))).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (jJ E fd (X s))) =
        fun s => jJ E fd (X s) := by
  constructor
  · intro h
    funext s
    have := congrArg (jJ E fd) (congrFun h s)
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul, jJ_rB_aR_eq_tmul_one, jJ_gB] using this
  · intro h
    funext s
    apply jJ_injective fd
    have := congrFun h s
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul, jJ_rB_aR_eq_tmul_one, jJ_gB] using this

theorem phi_iff {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E) (a : OE E) (X : BmaxPlusWithCoefficients p (OE E)) :
    BreuilKisin.fB _ X = BreuilKisin.aB _ a * X ↔ frobeniusTensor (jJ E fd X) = algebraMap (Qp p) (TT p) a * jJ E fd X := by
  rw [← jJ_fB, ← jJ_aB_eq_algebraMap fd, ← map_mul]
  exact (jJ_injective fd).eq_iff.symm

theorem gal_scale (g : Γ p) (M : Matrix σ σ (Qp p)) (v : σ → TT p) (q : TT p) (hq : galoisActionTensor g q = q)
    (h : M.map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (v s)) = v) :
    M.map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (q * v s)) = fun s => q * v s := by
  funext s
  have := congrFun h s
  simp only [Matrix.mulVec, dotProduct, map_mul, hq] at this ⊢
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gal_tw (b : ℕ) (g : Γ p) (M : Matrix σ σ (Qp p)) (v : σ → TT p)
    (h : M.map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (v s)) = v) :
    (ew b g • M).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g ((tT p).val ^ b * v s)) =
      fun s => (tT p).val ^ b * v s := by
  funext s
  have := congrFun h s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, sTT_tT_pow]
    at this ⊢
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e := ew_mul_epsL_pow b g
  calc algebraMap (Qp p) (TT p) (ew b g) * algebraMap (Qp p) (TT p) (M s t) *
        (algebraMap (Qp p) (TT p) ((epsL g : Qp p) ^ b) * (tT p).val ^ b * galoisActionTensor g (v t))
      = algebraMap (Qp p) (TT p) (ew b g * (epsL g : Qp p) ^ b) * ((tT p).val ^ b *
        (algebraMap (Qp p) (TT p) (M s t) * galoisActionTensor g (v t))) := by rw [map_mul]; ring
    _ = _ := by rw [e, map_one, one_mul]

theorem phi_tw (b : ℕ) (c : Qp p) (x : TT p) (h : frobeniusTensor x = algebraMap (Qp p) (TT p) c * x) :
    frobeniusTensor ((tT p).val ^ b * x) = algebraMap (Qp p) (TT p) ((p : Qp p) ^ b * c) * ((tT p).val ^ b * x) := by
  rw [map_mul, fTT_tT_pow, h, map_mul]
  ring

end
end SemistableCompatibility.GaloisFrobeniusTwist
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.Z PadicHodge.W SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective SemistableCompatibility.EigenvalueNormDivisibility SemistableCompatibility.GaloisFrobeniusTwist

namespace SemistableCompatibility.TwistedRepresentationUnit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def twL {σ : Type} (b : ℕ) (E : PadicCoeffField p) (H : Subgroup (Γ p)) (r : Γ p → Matrix σ σ (Qp p))
    (hr : ∀ g ∈ H, ∀ s t, r g s t ∈ E ∧ ‖r g s t‖ ≤ 1) : Γ p → Matrix σ σ (OE E) :=
  fun g => Matrix.of fun s t => if h : g ∈ H then ⟨ew b g * r g s t, mul_mem (ew_mem_OE b g E) (hr g h s t)⟩ else 0

theorem coe_twistedLattice_apply {σ : Type} (b : ℕ) (E : PadicCoeffField p) (H : Subgroup (Γ p)) (r : Γ p → Matrix σ σ (Qp p))
    (hr : ∀ g ∈ H, ∀ s t, r g s t ∈ E ∧ ‖r g s t‖ ≤ 1) {g : Γ p} (hg : g ∈ H) (s t : σ) :
    ((twL b E H r hr g s t : OE E) : Qp p) = ew b g * r g s t := by
  simp [twL, hg]

theorem twistedLattice_map_coe {σ : Type} (b : ℕ) (E : PadicCoeffField p) (H : Subgroup (Γ p)) (r : Γ p → Matrix σ σ (Qp p))
    (hr : ∀ g ∈ H, ∀ s t, r g s t ∈ E ∧ ‖r g s t‖ ≤ 1) {g : Γ p} (hg : g ∈ H) :
    (twL b E H r hr g).map (fun z => (z : Qp p)) = ew b g • r g := by
  ext s t
  simp [coe_twistedLattice_apply b E H r hr hg]

theorem unit_pt (N b : ℕ) : IsUnit (algebraMap (Qp p) (TT p) ((p : Qp p) ^ N) * (tT p).val ^ b) :=
  ((IsUnit.mk0 _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))).map _).mul
    ((tT p).isUnit.pow b)

end
end SemistableCompatibility.TwistedRepresentationUnit
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.Z PadicHodge.W SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective SemistableCompatibility.EigenvalueNormDivisibility SemistableCompatibility.GaloisFrobeniusTwist SemistableCompatibility.TwistedRepresentationUnit

namespace SemistableCompatibility.PeriodMatrixLevel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem level {ι : Type} [Fintype ι] {σ : ι → Type} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (b : ℕ) {E0 : PadicCoeffField p} (fd0 : FiniteDimensional ℚ_[p] E0)
    (𝓕 : Set (MvPolynomial (Σ i, σ i) ℤ))
    (h𝓕 : ∀ F ∈ 𝓕, ∃ d, MvPolynomial.IsWeightedHomogeneous (fun v : Σ i, σ i => Finsupp.single v.1 1) F d)
    (r : ∀ i, Γ p → Matrix (σ i) (σ i) (Qp p)) (hrm : ∀ i, ∀ g ∈ H, ∀ h ∈ H, r i (g * h) = r i g * r i h)
    (hrc : ∀ i, ContinuousOn (r i) H) (hr1 : ∀ i, ∀ g ∈ H, ∀ s t, ‖r i g s t‖ ≤ 1)
    (c : ι → Qp p) (hc : ∀ i, c i ≠ 0) (xx : ∀ i, σ i → TT p) (hx0 : ∀ i, xx i ≠ 0)
    (hxg : ∀ i, ∀ g ∈ H, (r i g).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (xx i s)) = xx i)
    (hxf : ∀ i s, frobeniusTensor (xx i s) = algebraMap _ _ (c i) * xx i s)
    (hxF : ∀ i s, (tT p).val ^ b * xx i s ∈ F0 p)
    (hrel : ∀ F ∈ 𝓕, MvPolynomial.aeval (fun v : Σ i, σ i => xx v.1 v.2) F = 0) :
    ∃ (E' : PadicCoeffField p) (_ : E0 ≤ E') (fd' : FiniteDimensional ℚ_[p] E')
      (hr' : ∀ i, ∀ g ∈ H, ∀ s t, r i g s t ∈ E' ∧ ‖r i g s t‖ ≤ 1) (a' : ι → OE E')
      (X : ∀ i, σ i → BmaxPlusWithCoefficients p (OE E')), (∀ i, (a' i : Qp p) = (p : Qp p) ^ b * c i) ∧ (∀ i, X i ≠ 0) ∧
      (∀ i, ∀ g ∈ H, (twL b E' H (r i) (hr' i) g).map (BreuilKisin.aB _) *ᵥ (fun s => BreuilKisin.gB _ g (X i s)) = X i) ∧
      (∀ i s, BreuilKisin.fB _ (X i s) = BreuilKisin.aB _ (a' i) * X i s) ∧
      ∀ F ∈ 𝓕, MvPolynomial.aeval (fun v : Σ i, σ i => X v.1 v.2) F = 0 := by
  choose Er fdr hEr using fun i => FiniteFieldOfDefinition.fld_of hH (hrm i) (hrc i)
  let C := IntermediateField.adjoin ℚ_[p] (Set.range c)
  have : FiniteDimensional ℚ_[p] C := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have : ∀ i, FiniteDimensional ℚ_[p] (Er i) := fdr
  have fd1 : FiniteDimensional ℚ_[p] (E0 ⊔ ((⨆ i, Er i) ⊔ C) : PadicCoeffField p) := inferInstance
  obtain ⟨E', h1, fd', N, X', hX'⟩ := IntegralScalingConstruction.build (κ := Σ i, σ i) fd1
    (z := fun k => (tT p).val ^ b * xx k.1 k.2) (c := fun k => (p : Qp p) ^ b * c k.1)
    (fun k => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (hc k.1))
    (fun k => hxF k.1 k.2) (fun k => phi_tw b _ _ (hxf k.1 k.2))
  have le0 : E0 ≤ E' := le_trans le_sup_left h1
  have leR : ∀ i, Er i ≤ E' := fun i => le_trans (le_trans (le_iSup Er i) le_sup_left) (le_trans le_sup_right h1)
  have leC : C ≤ E' := le_trans (le_trans le_sup_right le_sup_right) h1
  have hr' : ∀ i, ∀ g ∈ H, ∀ s t, r i g s t ∈ E' ∧ ‖r i g s t‖ ≤ 1 := fun i g hg s t =>
    ⟨leR i (hEr i g hg s t), hr1 i g hg s t⟩
  let X : ∀ i, σ i → BmaxPlusWithCoefficients p (OE E') := fun i s => X' ⟨i, s⟩
  have hX : ∀ i s, jJ E' fd' (X i s) = algebraMap (Qp p) (TT p) ((p : Qp p) ^ N) * ((tT p).val ^ b * xx i s) :=
    fun i s => hX' ⟨i, s⟩
  have hXφ : ∀ i s, frobeniusTensor (jJ E' fd' (X i s)) = algebraMap (Qp p) (TT p) ((p : Qp p) ^ b * c i) * jJ E' fd' (X i s) :=
    fun i s => by rw [hX, map_mul, AlgHom.commutes, phi_tw b _ _ (hxf i s)]; ring
  have hX0 : ∀ i, X i ≠ 0 := fun i e => by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 (hx0 i)
    have := hX i s
    rw [show X i s = 0 from congrFun e s, map_zero, ← mul_assoc] at this
    exact hs ((unit_pt N b).mul_right_eq_zero.1 this.symm)
  have hmem : ∀ i, (p : Qp p) ^ b * c i ∈ OE E' := fun i => by
    refine ⟨mul_mem (pow_mem (natCast_mem _ _) _) (leC (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)), ?_⟩
    obtain ⟨s, hs⟩ := Function.ne_iff.1 (hX0 i)
    exact FrobeniusEigenvalueIntegral.int_eig fd' hs (mul_mem (pow_mem (natCast_mem _ _) _)
      (leC (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))) (hXφ i s)
  refine ⟨E', le0, fd', hr', fun i => ⟨_, hmem i⟩, X, fun i => rfl, hX0, fun i g hg => ?_, fun i s => ?_, fun F hF => ?_⟩
  · rw [gal_iff fd', twistedLattice_map_coe _ _ _ _ _ hg]
    funext s
    simp only [hX]
    exact congrFun (gal_scale g _ _ _ (AlgHom.commutes _ _) (gal_tw b g _ _ (hxg i g hg))) s
  · exact (phi_iff fd' _ _).2 (hXφ i s)
  · apply jJ_injective fd'
    obtain ⟨d, hd⟩ := h𝓕 F hF
    rw [map_zero, aeval_map]
    have : (⇑(jJ E' fd') ∘ fun v : Σ i, σ i => X v.1 v.2) = fun v =>
        (algebraMap (Qp p) (TT p) ((p : Qp p) ^ N) * (tT p).val ^ b) * xx v.1 v.2 := by
      funext v
      simp only [Function.comp_apply, hX, mul_assoc]
    rw [this, DegreeWeightScaling.scale hd]
    exact mul_eq_zero_of_right _ (hrel F hF)

end
end SemistableCompatibility.PeriodMatrixLevel
end
section

open scoped TensorProduct Matrix Classical Topology
open PadicHodge PadicHodge.Z PadicHodge.W SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective SemistableCompatibility.TwistedRepresentationUnit Filter

namespace SemistableCompatibility.UntwistedPeriodMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_mulVec_sTT_tT_inv_pow_mul {σ : Type} [Fintype σ] (b : ℕ) (g : Γ p) (M : Matrix σ σ (Qp p)) (v : σ → TT p)
    (h : (EigenvalueNormDivisibility.ew b g • M).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (v s)) = v) :
    M.map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g ((tT p)⁻¹.val ^ b * v s)) =
      fun s => (tT p)⁻¹.val ^ b * v s := by
  funext s
  have := congrFun h s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    EigenvalueNormDivisibility.sTT_tT_inv_pow] at this ⊢
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem le_one_of {x y : Qp p} (hx : ‖x - y‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at this
  exact this.trans (max_le hx hy)

theorem perT_core (hL : T.IntegralPeriodLimit p) : T.BoundedPolePeriodLimit p := by
  intro H ι _ σ _ _ ρ ρs a as b 𝓕 x hH hρm hρc hρ1 ha0 hρsm hρsc hconv has h𝓕 hx0 hxg hxf hxF hrel
  choose Er fdr hEr using fun i => FiniteFieldOfDefinition.fld_of hH (hρm i) (hρc i)
  let C := IntermediateField.adjoin ℚ_[p] (Set.range a)
  have : FiniteDimensional ℚ_[p] C := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have : ∀ i, FiniteDimensional ℚ_[p] (Er i) := fdr
  let E0 : PadicCoeffField p := (⨆ i, Er i) ⊔ C
  have fd0 : FiniteDimensional ℚ_[p] E0 := inferInstance
  have hρE : ∀ i, ∀ g ∈ H, ∀ s t, ρ i g s t ∈ E0 ∧ ‖ρ i g s t‖ ≤ 1 := fun i g hg s t =>
    ⟨(le_sup_left : _ ≤ E0) ((le_iSup Er i) (hEr i g hg s t)), hρ1 i g hg s t⟩
  have haE : ∀ i, a i ∈ E0 := fun i => (le_sup_right : C ≤ E0) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have hne : ∀ᶠ m in Filter.atTop, ∀ i, as m i ≠ 0 := Filter.eventually_all.2 fun i => (has i).eventually_ne (ha0 i)
  have h1 : ∀ᶠ m in Filter.atTop, ∀ i, ∀ g ∈ H, ∀ s t, ‖ρs m i g s t‖ ≤ 1 :=
    (hconv 1 one_pos).mono fun m hm i g hg s t => le_one_of (hm i g hg s t) (hρ1 i g hg s t)
  have hint : ∀ i, ‖(p : Qp p) ^ b * a i‖ ≤ 1 := fun i => by
    have hev : ∀ᶠ m in Filter.atTop, ‖(p : Qp p) ^ b * as m i‖ ≤ 1 := (hne.and h1).mono fun m hm => by
      obtain ⟨E', -, -, -, a', -, e1, -⟩ := PeriodMatrixLevel.level (σ := σ) hH b fd0 𝓕 h𝓕 (ρs m) (hρsm m) (hρsc m) hm.2
        (as m) hm.1 (x m) (hx0 m) (hxg m) (hxf m) (hxF m) (hrel m)
      rw [← e1 i]
      exact (a' i).2.2
    exact le_of_tendsto (((has i).const_mul ((p : Qp p) ^ b)).norm) hev
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let ρL : ∀ i, Γ p → Matrix (σ i) (σ i) (OE E0) := fun i => twL b E0 H (ρ i) (hρE i)
  let aL : ι → OE E0 := fun i => ⟨(p : Qp p) ^ b * a i, ⟨mul_mem (pow_mem (natCast_mem _ _) _) (haE i), hint i⟩⟩
  have haL : ∀ i, aL i ≠ 0 := fun i e => mul_ne_zero (pow_ne_zero _ hp0) (ha0 i) (congrArg Subtype.val e)
  have hmL : ∀ i, ∀ g ∈ H, ∀ h ∈ H, ρL i (g * h) = ρL i g * ρL i h := fun i g hg h hh => by
    have inj : Function.Injective (fun M : Matrix (σ i) (σ i) (OE E0) => M.map (fun z => (z : Qp p))) :=
      Matrix.map_injective Subtype.val_injective
    have e : ∀ M N : Matrix (σ i) (σ i) (OE E0), (M * N).map (fun z => (z : Qp p)) =
        M.map (fun z => (z : Qp p)) * N.map (fun z => (z : Qp p)) := fun M N =>
      Matrix.map_mul (f := (OE E0).val.toRingHom)
    apply inj
    simp only [ρL]
    rw [e, twistedLattice_map_coe _ _ _ _ _ (mul_mem hg hh), twistedLattice_map_coe _ _ _ _ _ hg, twistedLattice_map_coe _ _ _ _ _ hh, hρm i g hg h hh,
      EigenvalueNormDivisibility.ew_map_mul, smul_mul_smul_comm]
  have hcL : ∀ i, ContinuousOn (ρL i) H := fun i => by
    refine continuousOn_pi.2 fun s => continuousOn_pi.2 fun t => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.subtype_mk (((EigenvalueNormDivisibility.continuous_twistCharacter b).comp continuous_subtype_val).mul
      ((hρc i).domRestrict.matrix_elem s t)) (fun g : H => show _ ∈ OE E0 from
        mul_mem (EigenvalueNormDivisibility.ew_mem_OE b (g : Γ p) E0) (show ρ i (g : Γ p) s t ∈ OE E0 from hρE i g g.2 s t))).congr
      fun g => ?_
    exact Subtype.ext (coe_twistedLattice_apply b E0 H (ρ i) (hρE i) g.2 s t).symm
  have key := hL E0 H ι σ ρL aL 𝓕 fd0 hH haL hmL hcL h𝓕
  obtain ⟨E'', h, y, fd'', hy0, hyg, hyf, hyrel⟩ := key (fun m => by
    have hδ : (0 : ℝ) < ‖(p : Qp p) ^ m‖ := norm_pos_iff.2 (pow_ne_zero _ hp0)
    have hca : ∀ᶠ k in atTop, ∀ i, ‖as k i - a i‖ ≤ ‖(p : Qp p) ^ m‖ := Filter.eventually_all.2 fun i =>
      ((has i).eventually (Metric.closedBall_mem_nhds (a i) hδ)).mono fun k hk => by
        rwa [dist_eq_norm] at hk
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ((hconv _ hδ).and (hca.and (hne.and h1))).exists
    obtain ⟨E', h0, fd', hr', a', X, ha', hX0, hXg, hXf, hXrel⟩ := PeriodMatrixLevel.level (σ := σ) hH b fd0 𝓕 h𝓕
      (ρs k) (hρsm k) (hρsc k) hk4 (as k) hk3 (x k) (hx0 k) (hxg k) (hxf k) (hxF k) (hrel k)
    refine ⟨E', h0, fun i => twL b E' H (ρs k i) (hr' i), a', X, fd', fun i g hg s t => ?_, fun i => ?_,
      hX0, hXg, hXf, hXrel⟩
    · apply EigenvalueNormDivisibility.dvd_norm
      have e1 : ((twL b E' H (ρs k i) (hr' i) g s t - inc h0 (ρL i g s t) : OE E') : Qp p) =
          EigenvalueNormDivisibility.ew b g * (ρs k i g s t - ρ i g s t) := by
        rw [AddSubgroupClass.coe_sub, coe_twistedLattice_apply _ _ _ _ _ hg]
        change _ - ((twL b E0 H (ρ i) (hρE i) g s t : OE E0) : Qp p) = _
        rw [coe_twistedLattice_apply _ _ _ _ _ hg]
        ring
      rw [e1, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (EigenvalueNormDivisibility.ew_mem_OE b g E0).2).trans (hk1 i g hg s t)
    · apply EigenvalueNormDivisibility.dvd_norm
      have e1 : ((a' i - inc h0 (aL i) : OE E') : Qp p) = (p : Qp p) ^ b * (as k i - a i) := by
        rw [AddSubgroupClass.coe_sub, ha' i]
        change _ - (p : Qp p) ^ b * a i = _
        ring
      rw [e1, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hk2 i)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) IntegralScalingConstruction.norm_p_lt_one_algClosure.le)
  have hJ0 : ∀ i, ∃ s, jJ E'' fd'' (y i s) ≠ 0 := fun i => by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 (hy0 i)
    exact ⟨s, fun e => hs (jJ_injective fd'' (e.trans (map_zero _).symm))⟩
  have ut : IsUnit ((tT p)⁻¹.val ^ b) := (tT p)⁻¹.isUnit.pow b
  refine ⟨fun i s => (tT p)⁻¹.val ^ b * jJ E'' fd'' (y i s), fun i e => ?_, fun i g hg => ?_, fun i s => ?_,
    fun i s => ?_, fun F hF => ?_⟩
  · obtain ⟨s, hs⟩ := hJ0 i
    exact hs (ut.mul_right_eq_zero.1 (congrFun e s))
  · have := (GaloisFrobeniusTwist.gal_iff fd'' g _ (y i)).1 (hyg i g hg)
    have e2 : ((ρL i g).map (inc h)).map (fun z => (z : Qp p)) = EigenvalueNormDivisibility.ew b g • ρ i g := by
      rw [Matrix.map_map]
      exact twistedLattice_map_coe b E0 H (ρ i) (hρE i) hg
    rw [e2] at this
    exact galois_mulVec_sTT_tT_inv_pow_mul b g (ρ i g) _ this
  · beta_reduce
    have := (GaloisFrobeniusTwist.phi_iff fd'' _ _).1 (hyf i s)
    rw [map_mul, EigenvalueNormDivisibility.fTT_tT_inv_pow, this]
    calc algebraMap (Qp p) (TT p) ((p : Qp p)⁻¹ ^ b) * (tT p)⁻¹.val ^ b *
          (algebraMap (Qp p) (TT p) (((inc h (aL i)) : OE E'') : Qp p) * jJ E'' fd'' (y i s))
        = algebraMap (Qp p) (TT p) ((p : Qp p)⁻¹ ^ b * ((p : Qp p) ^ b * a i)) *
          ((tT p)⁻¹.val ^ b * jJ E'' fd'' (y i s)) := by
            rw [map_mul _ ((p : Qp p)⁻¹ ^ b), show (((inc h (aL i)) : OE E'') : Qp p) = (p : Qp p) ^ b * a i from rfl]
            ring
      _ = _ := by rw [← mul_assoc ((p : Qp p)⁻¹ ^ b), ← mul_pow, inv_mul_cancel₀ hp0, one_pow, one_mul]
  · rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    exact CoefficientTensorInjective.jJ_mem_F0 fd'' _
  · beta_reduce
    obtain ⟨d, hd⟩ := h𝓕 F hF
    refine (DegreeWeightScaling.scale hd _ (fun v => jJ E'' fd'' (y v.1 v.2))).trans ?_
    have e3 := EigenvalueNormDivisibility.aeval_map (jJ E'' fd'') (fun v : Σ i, σ i => y v.1 v.2) F
    rw [hyrel F hF, map_zero] at e3
    exact mul_eq_zero_of_right _ e3.symm

end
end SemistableCompatibility.UntwistedPeriodMatrix
end
section

open scoped TensorProduct Matrix
open Polynomial PadicHodge PadicHodge.Z PadicHodge.W Matrix
open SemistableCompatibility.FrobeniusDiagonalBase

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eig_holds : T.Eig p := by
  intro n f H ρ A α β hH hE hC hF hc hα hβ
  obtain ⟨D, hD1, hD2⟩ := FrobeniusEigenvalueBasis.exists_invariant_frobenius_eigenbasis hE hF hc hα hβ
  let B := coeffTensorMap (Qp p) (βT (p := p) ℤ_[p])
  refine ⟨Matrix.GeneralLinearGroup.map B.toRingHom D, fun g hg => ?_, ?_⟩
  · have := congrArg (·.map B) (hD1 g hg)
    simp only [act] at this
    change acT galoisActionTensor ρ g (D.val.map B) = D.val.map B
    simp only [acT]
    conv_rhs => rw [← this]
    rw [matrix_map_mul_algHom₄, map_alg]
    congr 1
    ext i j
    exact (cm_comm (σB g) (σT ℤ_[p] g) (βT (p := p) ℤ_[p]) (βT_σ g) _).symm
  · change (D.val.map B).map frobeniusTensor = D.val.map B * _
    rw [show (D.val.map B).map frobeniusTensor = (D.val.map frobeniusTensorBcris).map B by
      ext i j
      exact (cm_comm φB (φT (p := p)) (βT (p := p) ℤ_[p]) βT_φ _).symm, hD2, matrix_map_mul_algHom₄, map_diagonal_algebraMap]

theorem perT_of (hL : T.IntegralPeriodLimit p) : T.BoundedPolePeriodLimit p := UntwistedPeriodMatrix.perT_core hL

end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
structure RationalHodgePeriodMatrix (K : PadicCoeffField p) (u : Fl p) (N h : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]) where
  P : Matrix (Fin N) (Fin N) (B0 p)
  Q : Matrix (Fin N) (Fin N) (B0 p)
  A0 : GL (Fin N) (B0 p)
  inv : ∀ g ∈ K.fixingSubgroup, σF g u = u → (ρ g).val.map (aB ℤ_[p]) * P.map (gB ℤ_[p] g) = P
  PQ : P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p))
  phi : P.map (fB _) = P * A0.val
  k0 : ∀ i j, A0.val i j ∈ K0 ℤ_[p] K ∧ A0⁻¹.val i j ∈ K0 ℤ_[p] K
  hod : ∃ (M : GL (Fin N) (BdRPlus p)) (lam : Fin N → ℕ) (G : Matrix (Fin N) (Fin N) (BdRPlus p)),
    P.map ιp = M.val * (Matrix.diagonal fun l => aD p (xi p) ^ lam l) * G ∧
    ∀ i j, ∃ c : ℕ, ∃ s ∈ Sfr K u, aD p (xi p) ^ h ∣ (p : BdRPlus p) ^ c * G i j - aD p s
def SmS {A : Type} [CommRing A] [Algebra ℤ_[p] A] (m : ℕ) (f : SemistablePeriodRing₂ p A) : Prop := ∀ k, IsPowMultipleOfAmax p A m (f.coeff k)

namespace T
variable (p)
def Lam : Prop := ∀ (K : PadicCoeffField p) (u : Fl p), Un K u → ∃ (lam : B0 p) (l : BdRPlus p),
  fB ℤ_[p] lam = p * lam ∧ (∀ g, σDp g l = l + ιp (logKummerCocycle ℤ_[p] g)) ∧
  (∀ g ∈ K.fixingSubgroup, σF g u = u → gB ℤ_[p] g lam = lam + logKummerCocycle ℤ_[p] g) ∧
  (∀ h : ℕ, ∃ c : ℕ, ∃ s ∈ Sfr K u, aD p (xi p) ^ h ∣ (p : BdRPlus p) ^ c * (l - ιp lam) - aD p s) ∧
  ∃ τ ∈ K.fixingSubgroup, ∃ (k : ℕ) (z : ℤ_[p]), z ≠ 0 ∧
    (p : B0 p) ^ k * (logKummerCocycle ℤ_[p] τ - (gB ℤ_[p] τ lam - lam)) = W.zB p ℤ_[p] z * tB p ℤ_[p]
def UBc : Prop := ∀ (K : PadicCoeffField p) (u : Fl p) (h : ℕ), Un K u → ∃ c : ℕ,
  ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]) (π : RationalHodgePeriodMatrix K u N h ρ),
    ∃ (Y : GL (Fin N) (B0 p)) (B : Matrix (Fin N) (Fin N) (B0 p)),
      (∀ i j, Y.val i j ∈ K0 ℤ_[p] K ∧ Y⁻¹.val i j ∈ K0 ℤ_[p] K) ∧
      (∀ i j, IsPowMultipleOfAmax p _ 0 ((p : B0 p) ^ c * (π.P * Y⁻¹.val) i j) ∧ IsPowMultipleOfAmax p _ 0 ((p : B0 p) ^ c * (Y.val * π.Q) i j) ∧
        IsPowMultipleOfAmax p _ 0 ((Y.val * π.A0.val * Y⁻¹.val.map (fB _)) i j) ∧ IsPowMultipleOfAmax p _ 0 (B i j)) ∧
      Y.val * π.A0.val * Y⁻¹.val.map (fB _) * B = (p : B0 p) ^ h • (1 : Matrix (Fin N) (Fin N) _)
def UniformBoundImplication : Prop := NilpotentExpLaws p → LogCocycleLaws p → PeriodInvariants₂ p → Lam p → UBc p → SemistableUniformBound p
def SemistableLimitOverPadicInt : Prop := ∀ (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h N n : ℕ)
    (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p]) (U : Matrix (Fin N) (Fin n) ℤ_[p]) (Nk : ℕ → ℕ)
    (ρk : ∀ k, Γ p → GL (Fin (Nk k)) ℤ_[p]) (Uk : ∀ k, Matrix (Fin (Nk k)) (Fin n) ℤ_[p])
    (G : ∀ k, Matrix (Fin N) (Fin (Nk k)) ℤ_[p]) (T : ∀ k, Matrix (Fin (Nk k)) (Fin (Nk (k + 1))) ℤ_[p]),
    (∀ k, IsSemistableBoundedWeights K.fixingSubgroup (ρk k) h) →
    (∀ k, ∀ g ∈ K.fixingSubgroup, T k * (ρk (k + 1) g).val = (ρk k g).val * T k) →
    (∀ k, T k * Uk (k + 1) = Uk k) → (∀ k, DvdMatrix ((p : ℤ_[p]) ^ k) (G (k + 1) - G k * T k)) →
    (∀ k, ∀ g ∈ K.fixingSubgroup, DvdMatrix ((p : ℤ_[p]) ^ k) (ρ g * G k - G k * (ρk k g).val)) →
    (∀ k, DvdMatrix ((p : ℤ_[p]) ^ k) (U - G k * Uk k)) →
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (SemistablePeriodRing₂ p ℤ_[p])) (Q : Matrix (Fin d) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) (c : ℕ),
      (∀ g ∈ K.fixingSubgroup, (ρ g).map (coeffToPolynomialPeriods p ℤ_[p]) * P.map (galoisActionPolynomial ℤ_[p] g) = P) ∧
      P * Q = tSp p ℤ_[p] ^ h • U.map (coeffToPolynomialPeriods p ℤ_[p]) ∧
      ∀ k (Pk Qk : Matrix (Fin (Nk k)) (Fin (Nk k)) (SemistablePeriodRing₂ p ℤ_[p])), HasInvariantPeriodColumns K.fixingSubgroup (ρk k) Pk →
        Pk * Qk = tSp p ℤ_[p] ^ h • (1 : Matrix (Fin (Nk k)) (Fin (Nk k)) _) →
        (∀ i j, SmS 0 ((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c *
          ((Pk.map fun f => derivative f : Matrix (Fin (Nk k)) (Fin (Nk k)) _) * Qk) i j)) ∧
        ∀ i j, SmS k ((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c *
          ((P.map fun f => derivative f : Matrix (Fin N) (Fin d) _) * Q - (G k).map (coeffToPolynomialPeriods p ℤ_[p]) *
            ((Pk.map fun f => derivative f : Matrix (Fin (Nk k)) (Fin (Nk k)) _) * Qk) *
              (Uk k).map (coeffToPolynomialPeriods p ℤ_[p])) i j)
def WdTw : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ τ : LRep p n) (c : ℤ) r N,
  (∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) → IsWeilDeligneRepOf H ρ r N → ∃ r', IsWeilDeligneRepOf H τ r' N
def BaseLimitImplication : Prop := LogCocycleLaws p → PeriodInvariants₂ p → SemistableUniformBound p → SemistableLimitOverPadicInt p
def MonodromyLimitImplication : Prop := PeriodInvariants₂ p → PeriodFormalOperations p → SemistableLimitOverPadicInt p → SemistableLimitMonodromyBound p
end T
end
end SemistableCompatibility
end
section

open Polynomial PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem gSp_C (g : Γ p) (b : BmaxPlusWithCoefficients p A) : galoisActionPolynomial A g (C b) = C (gB A g b) := by
  simp [galoisActionPolynomial]
theorem gSp_X (g : Γ p) : galoisActionPolynomial A g (X : SemistablePeriodRing₂ p A) = X + C (logKummerCocycle A g) := by
  simp [galoisActionPolynomial]
theorem fSp_C (b : BmaxPlusWithCoefficients p A) : fSp p A (C b) = C (fB A b) := by
  simp [fSp]
theorem fSp_X : fSp p A (X : SemistablePeriodRing₂ p A) = (p : SemistablePeriodRing₂ p A) * X := by
  simp [fSp]
theorem gSp_apply (g : Γ p) (f : SemistablePeriodRing₂ p A) :
    galoisActionPolynomial A g f = f.eval₂ (C.comp (gB A g)) (X + C (logKummerCocycle A g)) := rfl
theorem fSp_apply (f : SemistablePeriodRing₂ p A) :
    fSp p A f = f.eval₂ (C.comp (fB A)) ((p : SemistablePeriodRing₂ p A) * X) := rfl
theorem logKummerCocycle_mul (g h : Γ p) : logKummerCocycle (p := p) A (g * h) = logKummerCocycle A g + gB A g (logKummerCocycle A h) := by
  rw [logKummerCocycle, logKummerCocycle, logKummerCocycle, logTeichmuller_kummerCocycle_mul, map_add, map_add, Mor.B_alg, Mor.M_cM _ (good_σ g)]; rfl
theorem frobenius_logKummerCocycle (g : Γ p) : fB A (logKummerCocycle (p := p) A g) = p * logKummerCocycle A g := by
  rw [logKummerCocycle, Mor.B_alg, Mor.M_cM _ good_φ]
  exact (congrArg (fun y => mB p _ (cM p _ y)) (frobenius_logTeichmuller (galois_pb_eq_kum_mul_and_untilt_kum g).2)).trans (by simp)
theorem baseChange_logKummerCocycle {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (g : Γ p) :
    (mx x).B (logKummerCocycle (p := p) A g) = logKummerCocycle A' g := by
  rw [logKummerCocycle, Mor.B_alg, logKummerCocycle]
  refine congrArg _ (compMap_comp _ _ _ _ _ _ _ _ _ (fun z => Subtype.ext ?_) _)
  exact RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (j := (mx x).P.comp (iP p A)) (k := iP p A') (RingHom.ext fun y => by
      simp [iP_algebraMap, Mor.P_alg, Mor.morphism_map_ainf, mx])) z.1
theorem gSp_mul (g h : Γ p) (f : SemistablePeriodRing₂ p A) : galoisActionPolynomial A (g * h) f = galoisActionPolynomial A g (galoisActionPolynomial A h f) := by
  have : galoisActionPolynomial A (g * h) = (galoisActionPolynomial A g).comp (galoisActionPolynomial A h) := Polynomial.ringHom_ext
    (fun b => by simp [gSp_C, σB_mul]) (by simp [gSp_X, gSp_C, logKummerCocycle_mul, add_assoc])
  rw [this]; rfl
theorem fSp_gSp (g : Γ p) (f : SemistablePeriodRing₂ p A) : fSp p A (galoisActionPolynomial A g f) = galoisActionPolynomial A g (fSp p A f) := by
  have : (fSp p A).comp (galoisActionPolynomial A g) = (galoisActionPolynomial A g).comp (fSp p A) := Polynomial.ringHom_ext
    (fun b => by simp [gSp_C, fSp_C, σB_φB]) (by simp [gSp_X, fSp_X, fSp_C, frobenius_logKummerCocycle, mul_add])
  exact RingHom.congr_fun this f
section
variable {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A')
theorem mx_B_gB (g : Γ p) (b : BmaxPlusWithCoefficients p A) : (mx x).B (gB A g b) = gB A' g ((mx x).B b) :=
  (Mor.sq (mσ A g) (mx x) (mx x) (mσ A' g) (fun _ => rfl) (fun _ => rfl)).2.2.1 b
theorem xSp_C (b : BmaxPlusWithCoefficients p A) : xSp x (C b) = C ((mx x).B b) := by simp [xSp]
theorem xSp_X : xSp x (X : SemistablePeriodRing₂ p A) = X := by simp [xSp]
theorem xSp_gSp (g : Γ p) (f : SemistablePeriodRing₂ p A) : xSp x (galoisActionPolynomial A g f) = galoisActionPolynomial A' g (xSp x f) := by
  have : (xSp x).comp (galoisActionPolynomial A g) = (galoisActionPolynomial A' g).comp (xSp x) := Polynomial.ringHom_ext
    (fun b => by simp only [RingHom.comp_apply, gSp_C, xSp_C, mx_B_gB])
    (by simp only [RingHom.comp_apply, gSp_X, xSp_X, xSp_C, map_add, baseChange_logKummerCocycle])
  exact RingHom.congr_fun this f
theorem xSp_fSp (f : SemistablePeriodRing₂ p A) : xSp x (fSp p A f) = fSp p A' (xSp x f) := by
  have : (xSp x).comp (fSp p A) = (fSp p A').comp (xSp x) := Polynomial.ringHom_ext
    (fun b => by simp only [RingHom.comp_apply, fSp_C, xSp_C, coeffMap_frobenius_comm])
    (by simp only [RingHom.comp_apply, fSp_X, xSp_X, map_mul, map_natCast])
  exact RingHom.congr_fun this f
theorem derivative_xSp (f : SemistablePeriodRing₂ p A) : derivative (xSp x f) = xSp x (derivative f) :=
  (Polynomial.derivative_map f _)
end
theorem derivative_gSp (g : Γ p) (f : SemistablePeriodRing₂ p A) :
    derivative (galoisActionPolynomial A g f) = galoisActionPolynomial A g (derivative f) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, gSp_C, gSp_X, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, derivative_add, derivative_X, add_zero, mul_one, map_natCast]
theorem derivative_fSp (f : SemistablePeriodRing₂ p A) :
    derivative (fSp p A f) = (p : SemistablePeriodRing₂ p A) * fSp p A (derivative f) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, fSp_C, fSp_X, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, derivative_X, mul_one, map_natCast, derivative_natCast]
    cases n with
    | zero => simp
    | succ n => simp; ring
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial

set_option linter.unusedSectionVars false
namespace SemistableCompatibility.PeriodPolynomialScalars
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d n : ℕ}

theorem galoisActionPolynomial_coeffToPolynomialPeriods (g : Γ p) (a : A) : galoisActionPolynomial A g (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A a := by
  rw [RingHom.comp_apply, gSp_C]
  exact congrArg C ((Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_coeff _ _)))
theorem baseChange_coeffToPolynomialPeriods {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (a : A) :
    xSp x (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A' (x a) := by
  rw [RingHom.comp_apply, xSp_C, x_aB]; rfl
theorem der_aS (a : A) (f : SemistablePeriodRing₂ p A) : derivative (coeffToPolynomialPeriods p A a * f) = coeffToPolynomialPeriods p A a * derivative f := by
  rw [derivative_mul, RingHom.comp_apply, derivative_C, zero_mul, zero_add]

set_option maxHeartbeats 800000 in
theorem exists_restriction_of_scalars_polynomialPeriods (hO : T.PeriodFormalOperations p) (hA : Coef p A) (e : Module.Basis (Fin d) ℤ_[p] A) (ρ : Γ p → GL (Fin n) A)
    (H : Subgroup (Γ p)) (h : ℕ) :
    ∃ (ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
      (r : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A) →+* Matrix (Fin (n * d)) (Fin (n * d)) (SemistablePeriodRing₂ p ℤ_[p])),
      (∀ g, (ρ₀ g).val = rM e (ρ g).val) ∧
      (∀ P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A), HasInvariantPeriodColumns H ρ P →
        P * Q = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _) →
        HasInvariantPeriodColumns H ρ₀ (r P) ∧ r P * r Q = tSp p ℤ_[p] ^ h • (1 : Matrix (Fin (n * d)) (Fin (n * d)) _) ∧
        r ((P.map fun f => derivative f) * Q) = (r P).map (fun f => derivative f) * r Q) ∧
      (∀ (X : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)) i j, X i j = ∑ l, coeffToPolynomialPeriods p A (e l) *
        xSp (Algebra.ofId ℤ_[p] A) ((r X * (uM e n).map (coeffToPolynomialPeriods p ℤ_[p])) (finProdFinEquiv (i, l)) j)) ∧
      ∀ (s : ℕ) (P : Matrix (Fin (n * d)) (Fin s) (SemistablePeriodRing₂ p ℤ_[p])) (Q : Matrix (Fin s) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])),
        (∀ g ∈ H, (rM e (ρ g).val).map (coeffToPolynomialPeriods p ℤ_[p]) * P.map (galoisActionPolynomial ℤ_[p] g) = P) →
        P * Q = tSp p ℤ_[p] ^ h • (uM e n).map (coeffToPolynomialPeriods p ℤ_[p]) →
        ∃ (P' : Matrix (Fin n) (Fin s) (SemistablePeriodRing₂ p A)) (Q' : Matrix (Fin s) (Fin n) (SemistablePeriodRing₂ p A)),
          HasInvariantPeriodColumns H ρ P' ∧ P' * Q' = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _) ∧
          ∀ i j, ((P'.map fun f => derivative f) * Q') i j = ∑ l, coeffToPolynomialPeriods p A (e l) *
            xSp (Algebra.ofId ℤ_[p] A) (((P.map fun f => derivative f) * Q) (finProdFinEquiv (i, l)) j) := by
  obtain ⟨r, r₀, c, c1, c2, c3, c4, -, c5, c6⟩ := hO.res A n d e
  have c0 : ∀ y : Fin (n * d) → ℤ_[p], c (coeffToPolynomialPeriods p ℤ_[p] ∘ y) = coeffToPolynomialPeriods p A ∘ (bb n e).equivFun.symm y := fun y => by
    funext i
    simp only [c1, Function.comp_apply, baseChange_coeffToPolynomialPeriods, bb_equivFun_symm_eq_sum, map_sum, Algebra.smul_def, map_mul, Algebra.ofId_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm (coeffToPolynomialPeriods p A (e k)) _
  have aS_inj : Function.Injective (coeffToPolynomialPeriods p A) := C_injective.comp (aB_inj hA)
  have hr : ∀ a, r₀ a = rM e a := fun a => Matrix.toLin'.injective (LinearMap.ext fun y => by
    have := c2 (a.map (coeffToPolynomialPeriods p A)) (coeffToPolynomialPeriods p ℤ_[p] ∘ y)
    rw [c3, c0, show (r₀ a).map (coeffToPolynomialPeriods p ℤ_[p]) *ᵥ (coeffToPolynomialPeriods p ℤ_[p] ∘ y) = coeffToPolynomialPeriods p ℤ_[p] ∘ (r₀ a *ᵥ y) from
      funext fun i => (RingHom.map_mulVec _ _ _ _).symm, c0] at this
    have h2 : (bb n e).equivFun.symm (r₀ a *ᵥ y) = a *ᵥ (bb n e).equivFun.symm y := funext fun i =>
      aS_inj ((congrFun this i).trans (RingHom.map_mulVec _ _ _ _).symm)
    obtain ⟨x, rfl⟩ := (bb n e).equivFun.surjective y
    simp only [Matrix.toLin'_apply, rM]
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply] at h2
    rw [h2]
    exact (LinearMap.toMatrix_mulVec_repr (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p]) x).symm)
  have e2 : ∀ j, (bb n e).equivFun.symm (fun a => uM e n a j) = Pi.single j 1 := fun j => by
    rw [LinearEquiv.symm_apply_eq]; ext a
    simp only [uM, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
    congr 2; ext b; by_cases b = j <;> simp [*]
  have cS : ∀ j, c (coeffToPolynomialPeriods p ℤ_[p] ∘ fun a => uM e n a j) = Pi.single j 1 := fun j => by
    rw [c0, e2]; funext i; by_cases hij : i = j <;> simp [hij]
  have cs : ∀ b y, c (b • y) = xSp (Algebra.ofId ℤ_[p] A) b • c y := fun b y => by
    funext i; simp [c1, Finset.mul_sum, mul_left_comm]
  refine ⟨fun g => Units.map r₀.toMonoidHom (ρ g), r, fun g => hr _, fun P Q h1 h2 => ⟨fun g hg => ?_, ?_, ?_⟩,
    fun X i j => ?_, fun s P Q h1 h2 => ?_⟩
  · have := congrArg r (h1 g hg)
    rw [map_mul, c3, c4] at this
    exact this
  · rw [← map_mul, h2, ← c6, map_pow, xSp_C, coeffMap_period_t]
  · rw [map_mul, c5]
  · have := congrFun (c2 X (coeffToPolynomialPeriods p ℤ_[p] ∘ fun a => uM e n a j)) i
    rw [cS, c1] at this
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [← this]
    simp only [Matrix.mul_apply, Matrix.map_apply, Function.comp_apply]
  have cg : ∀ g y, c (galoisActionPolynomial ℤ_[p] g ∘ y) = galoisActionPolynomial A g ∘ c y := fun g y => by
    funext i
    simp only [c1, Function.comp_apply, map_sum, map_mul, xSp_gSp, galoisActionPolynomial_coeffToPolynomialPeriods]
  refine ⟨Matrix.of fun i j => c (fun a => P a j) i, Q.map (xSp (Algebra.ofId ℤ_[p] A)), fun g hg => ?_, ?_,
    fun i j => ?_⟩
  · refine Matrix.ext fun i j => ?_
    have := c2 ((ρ g).val.map (coeffToPolynomialPeriods p A)) (galoisActionPolynomial ℤ_[p] g ∘ fun a => P a j)
    have e1 : (rM e (ρ g).val).map (coeffToPolynomialPeriods p ℤ_[p]) *ᵥ (galoisActionPolynomial ℤ_[p] g ∘ fun a => P a j) = fun a => P a j := by
      funext a
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply] using
        congrFun (congrFun (h1 g hg) a) j
    rw [c3, hr, cg, e1] at this
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Matrix.of_apply] using (congrFun this i).symm
  · refine Matrix.ext fun i j => ?_
    have e1 : ∑ k, Q k j • (fun a => P a k) = tSp p ℤ_[p] ^ h • (coeffToPolynomialPeriods p ℤ_[p] ∘ fun a => uM e n a j) := by
      funext a
      simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun h2 a) j
    have := congrFun (congrArg c e1) i
    rw [map_sum, cs, cS, map_pow, xSp_C, coeffMap_period_t] at this
    simp only [cs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (c (fun a => P a k) i) _, this]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, c1, map_sum, der_aS, derivative_xSp, map_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
end
end SemistableCompatibility.PeriodPolynomialScalars
end
section

open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
open TeichmullerPowerCongruence TeichmullerLogExistence KummerCocycleNotCoboundary UniformiserLogCocycle PeriodApproximation
variable (p : ℕ) [Fact p.Prime]

theorem lamHolds : T.Lam p := by
  intro K u hu
  have := hu.1
  obtain ⟨-, π, ⟨hπK, hπ0, -⟩, hπu⟩ := id hu
  obtain ⟨lam, e, he, hphi, hG⟩ := ex_lam hu
  obtain ⟨l, -, hl⟩ := PadicHodge.Z.ex_ell (p := p)
  obtain ⟨lu, hlu1, hlu2⟩ := exists_log_bdr_galois_eq_add_log hπK hπ0 hπu
  refine ⟨lam, l, hphi, fun g => hl g, fun g hg hgu => ?_, fun h => ?_, cl5 hu lam e he hG⟩
  · refine (hG g hg 1 (by rw [hgu, one_mul]) (map_one _)).trans ?_
    rw [logTeichmuller_one, map_zero, map_zero, mul_zero, sub_zero]; rfl
  · have hinv : ∀ g ∈ K.fixingSubgroup, σDp g (l - ιp lam - (e : BdRPlus p) * lu) * 1 =
        (l - ιp lam - (e : BdRPlus p) * lu) * σDp g 1 := fun g hg' => by
      obtain ⟨k, hk, hk1⟩ := exists_galois_eq_mul_untilt_eq_one hu hg'
      rw [map_one, mul_one, mul_one, map_sub, map_sub, map_mul, map_natCast, hl g, ← ιp_σ,
        show (mσ ℤ_[p] g).B lam = gB ℤ_[p] g lam from rfl, hG g hg' k hk hk1, hlu2 g hg' k hk hk1]
      simp only [map_add, map_sub, map_mul, map_natCast]
      ring
    obtain ⟨κ, hκ, hD⟩ := BreuilKisin.LimitsOfData.ratio (K := K) _ 1 one_ne_zero hinv
    obtain ⟨c, s, hs, d⟩ := approx (BreuilKisin.sf' p K u hu) hπK hlu1 hκ e h
    refine ⟨c, s, hs, ?_⟩
    rw [mul_one] at hD
    rw [show l - ιp lam = fD p κ + (e : BdRPlus p) * lu by rw [← hD]; ring]
    exact d

end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

open BreuilKisin
namespace SemistableCompatibility.RationalVectorModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev i0 : Ainf p →+* B0 p := iB ℤ_[p]
abbrev f0 : B0 p →+* B0 p := fB ℤ_[p]
abbrev Sm (m : ℕ) (y : B0 p) : Prop := IsPowMultipleOfAmax p ℤ_[p] m y

theorem ainf_to_relativeAinf_bijective (hF : T.Fn p) : Function.Bijective (iR p ℤ_[p]) := by
  have h := ((hF ℤ_[p] ⟨inferInstance, inferInstance⟩).2 1 (Module.Basis.singleton (Fin 1) ℤ_[p])).R
  have e : (fun b : Fin 1 → Ainf p => ∑ i, aR p ℤ_[p] (Module.Basis.singleton (Fin 1) ℤ_[p] i) *
      iR p ℤ_[p] (b i)) = iR p ℤ_[p] ∘ (Equiv.funUnique (Fin 1) (Ainf p)) := by
    funext b; simp
  rw [e] at h
  exact (Equiv.bijective_comp _ _).1 h
theorem i0_inj (hF : T.Fn p) : Function.Injective (i0 (p := p)) :=
  (completedAinf_to_bmaxPlus_injective coef_padicInt₂).comp (ainf_to_relativeAinf_bijective hF).1
theorem f_i (a : Ainf p) : f0 (i0 a) = i0 (φA a) :=
  (Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_ainf _ _))
theorem g_i (g : Γ p) (a : Ainf p) : gB ℤ_[p] g (i0 a) = i0 (σA g a) :=
  (Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_ainf _ _))
theorem frobenius_iterate_ainf (m : ℕ) (a : Ainf p) : f0^[m] (i0 a) = i0 (Φ m a) := by
  rw [← Φ_eq]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f_i]
theorem φΨ (a : Ainf p) : φA (Ψ 1 a) = a := (Φ_eq 1 _).trans (ΦΨ 1 a)
theorem Ψφ (a : Ainf p) : Ψ 1 (φA a) = a := (congrArg _ (Φ_eq 1 _)).trans (ΨΦ 1 a)
theorem φΨs (m : ℕ) (a : Ainf p) : φA (Ψ (m + 1) a) = Ψ m a :=
  WittVector.ext fun _ => tiltRoot_succ_pow m _
theorem p_ne : (p : B0 p) ≠ 0 := isUnit_p_bmaxPlusWithCoefficients.ne_zero

theorem pPowDivisible_zero (m : ℕ) : Sm m (0 : B0 p) := ⟨0, by simp⟩
theorem pPowDivisible_add {m : ℕ} {x y : B0 p} (h : Sm m x) (h' : Sm m y) : Sm m (x + y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨a + b, by rw [map_add, mul_add]⟩
theorem pPowDivisible_mul {m n : ℕ} {x y : B0 p} (h : Sm m x) (h' : Sm n y) : Sm (m + n) (x * y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨a * b, by rw [map_mul]; ring⟩
theorem pPowDivisible_mul_left {n : ℕ} {x y : B0 p} (h : Sm 0 x) (h' : Sm n y) : Sm n (x * y) := by
  simpa using pPowDivisible_mul h h'
theorem pPowDivisible_zero_ainf (a : Ainf p) : Sm 0 (i0 a) := ⟨aM p _ (iR p _ a), by rw [pow_zero, one_mul]; rfl⟩
theorem pPowDivisible_p_pow (k : ℕ) : Sm k ((p : B0 p) ^ k) := ⟨1, by simp⟩
theorem pPowDivisible_of_le {m n : ℕ} (h : m ≤ n) {x : B0 p} (h' : Sm n x) : Sm m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a, rfl⟩ := h'
  exact ⟨p ^ k * a, by simp [pow_add, mul_assoc]⟩
theorem pPowDivisible_sum {m : ℕ} {ι : Type} (s : Finset ι) {x : ι → B0 p} (h : ∀ i ∈ s, Sm m (x i)) :
    Sm m (∑ i ∈ s, x i) := Finset.sum_induction _ _ (fun _ _ => pPowDivisible_add) (pPowDivisible_zero m) h
theorem pPowDivisible_of_p_pow_mul {m k : ℕ} {x : B0 p} (h : Sm (k + m) ((p : B0 p) ^ k * x)) : Sm m x := by
  obtain ⟨a, e⟩ := h
  exact ⟨a, mul_left_cancel₀ (pow_ne_zero k p_ne) (by rw [e]; ring)⟩
theorem exists_pPowDivisible_zero_p_pow_mul (x : B0 p) : ∃ c : ℕ, Sm 0 ((p : B0 p) ^ c * x) := by
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB x
  exact ⟨n, z, by rw [e, pow_zero, one_mul]⟩
theorem exists_forall_pPowDivisible_zero_p_pow_mul {ι : Type} [Finite ι] (x : ι → B0 p) : ∃ c : ℕ, ∀ i, Sm 0 ((p : B0 p) ^ c * x i) := by
  choose c hc using fun i => exists_pPowDivisible_zero_p_pow_mul (x i)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, fun i => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hC ⟨i, rfl⟩)
  rw [pow_add, mul_assoc]
  exact pPowDivisible_mul_left (pPowDivisible_of_le (Nat.zero_le _) (pPowDivisible_p_pow k)) (hc i)
theorem eq_zero_of_forall_pPowDivisible₂ {x : B0 p} (h : ∀ k, Sm k x) : x = 0 := by
  obtain ⟨z, rfl⟩ := h 0
  rw [M_haus (z := z) fun n => ?_, map_zero, mul_zero]
  obtain ⟨w, e⟩ := h n
  exact ⟨w, amax_to_bmaxPlus_injective (by simpa using e)⟩
theorem mem_ideal_pow_of_pPowDivisible (hF : T.Fn p) {k : ℕ} {a : Ainf p} (h : Sm k (i0 a)) : a ∈ J0 p ^ k := by
  obtain ⟨z, e⟩ := h
  have h1 : iR p ℤ_[p] a ∈ CompletedAinfIdeal p ℤ_[p] ^ k := aM_dvd coef_padicInt₂ ⟨z, amax_to_bmaxPlus_injective (by
    rw [map_mul, map_pow, map_natCast, ← e]; rfl)⟩
  rwa [CompletedAinfIdeal, ← Ideal.map_pow, ← mem_comap, comap_map_of_bijective _ (ainf_to_relativeAinf_bijective hF)] at h1
theorem xi_div {k : ℕ} {y : B0 p} (h : xiBdRPlus p ^ k ∣ ιp y) : i0 (xi p) ^ k ∣ y := by
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB y
  have h1 : xiD p ℤ_[p] ^ k ∣ io coef_padicInt₂ (mB p _ z) := by
    rw [← e, map_mul]; exact ((dvd_ι k y).1 h).mul_left _
  obtain ⟨w, hw⟩ := (xiD_pow_dvd_io_mB_iff coef_padicInt₂ k z).1 h1
  have h2 : (p : B0 p) * mB p _ (TM p ℤ_[p]) = i0 (xi p) := by
    have := congrArg (mB p ℤ_[p]) (p_mul_TM_eq_aM_xR (p := p) (A := ℤ_[p]))
    rw [map_mul, map_natCast] at this; exact this
  refine ((isUnit_p_bmaxPlusWithCoefficients.pow (k + n)).dvd_mul_left).1 ⟨mB p _ w, ?_⟩
  rw [pow_add, mul_assoc, e, hw, ← h2, map_mul, map_pow]; ring

theorem i_mem {K : PadicCoeffField p} {v : Fl p} {s : Ainf p} (h : s ∈ Sfr K v) : i0 s ∈ RigidDiscClosure K v :=
  fun k => ⟨0, i0 s, s, h, by simp, by rw [sub_self]; exact pPowDivisible_zero k⟩

theorem mulVec_eq_smul_iff_of_factorization {D : Type} [CommRing D] {n : ℕ} (P G g W : Matrix (Fin n) (Fin n) D) (M : GL (Fin n) D)
    (Δ : Matrix (Fin n) (Fin n) D) {π x : D} (hπ : IsUnit π) (h : P = M.val * Δ * G)
    (hg : π • G = g + x • W) (y : Fin n → D) :
    (∃ w, P *ᵥ y = x • w) ↔ ∃ w, Δ *ᵥ (g *ᵥ y) = x • w := by
  have e : π • P *ᵥ y = M.val *ᵥ (Δ *ᵥ (g *ᵥ y)) + x • (M.val * Δ * W) *ᵥ y := by
    rw [← Matrix.smul_mulVec, h, ← Matrix.mul_smul, hg, Matrix.mul_add, Matrix.add_mulVec,
      Matrix.mul_smul, Matrix.smul_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  obtain ⟨u, rfl⟩ := hπ
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨M⁻¹.val *ᵥ (u.val • w - (M.val * Δ * W) *ᵥ y), ?_⟩
    rw [← Matrix.mulVec_smul, smul_sub, smul_comm, ← hw, e, add_sub_cancel_right,
      Matrix.mulVec_mulVec _ M⁻¹.val, Units.inv_mul, Matrix.one_mulVec]
  · rintro ⟨w, hw⟩
    refine ⟨u⁻¹.val • (M.val *ᵥ w + (M.val * Δ * W) *ᵥ y), ?_⟩
    rw [smul_comm, smul_add, ← Matrix.mulVec_smul, ← hw, ← e, smul_smul, Units.inv_mul, one_smul]

theorem hodge2 {K : PadicCoeffField p} {u : Fl p} (hU : Un K u) (hS : T.BreuilKisinRing p K u) {N h : ℕ} {ρ}
    (π : RationalHodgePeriodMatrix K u N h ρ) : ∃ (g : Fin N → Fin N → Ainf p) (lam : Fin N → ℕ), (∀ i j, g i j ∈ Sfr K u) ∧
    ∀ y, (∃ w, π.P.map ιp *ᵥ y = xiBdRPlus p ^ h • w) ↔ ∃ w, (Matrix.diagonal fun l => aD p (xi p) ^ lam l) *ᵥ
      ((Matrix.of fun i j => aD p (g i j)) *ᵥ y) = xiBdRPlus p ^ h • w := by
  obtain ⟨S, hSe⟩ := hS.ring 1 one_pos
  rw [pow_one] at hSe
  have mS : ∀ {a}, a ∈ S → a ∈ Sfr K u := fun h => hSe ▸ h
  have Sm' : ∀ {a}, a ∈ Sfr K u → a ∈ S := fun h => by rwa [← hSe] at h
  obtain ⟨M, lam, G, hM, hG⟩ := π.hod
  choose k s hs hd using fun ij : Fin N × Fin N => hG ij.1 ij.2
  obtain ⟨C, hC⟩ := (Set.finite_range k).bddAbove
  have : ∀ i j, ∃ s ∈ S, ∃ W, (p : BdRPlus p) ^ C * G i j = aD p s + xiBdRPlus p ^ h * W := fun i j => by
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (hC ⟨(i, j), rfl⟩)
    obtain ⟨W, hW⟩ := hd (i, j)
    refine ⟨p ^ d * s (i, j), mul_mem (pow_mem (natCast_mem _ _) _) (Sm' (hs _)), p ^ d * W, ?_⟩
    rw [e, map_mul, map_pow, map_natCast]
    linear_combination (p : BdRPlus p) ^ d * hW
  choose g hg W hW using this
  exact ⟨g, lam, fun i j => mS (hg i j), mulVec_eq_smul_iff_of_factorization (π.P.map ιp) G (Matrix.of fun i j => aD p (g i j)) (Matrix.of W) M
    _ (PadicHodge.G.isUnit_p_bdRPlus.pow C) (x := xiBdRPlus p ^ h) hM (Matrix.ext fun i j => hW i j)⟩
theorem hodge {K : PadicCoeffField p} {u : Fl p} (hU : Un K u) (hS : T.BreuilKisinRing p K u) {N h : ℕ} {ρ}
    (π : RationalHodgePeriodMatrix K u N h ρ) (l : B0 p →+ B0 p) (hl : ∀ s ∈ Sfr K u, ∀ b, l (i0 s * b) = i0 s * l b)
    (c : Fin N → B0 p) (hc : ∀ i, i0 (xi p) ^ h ∣ (π.P *ᵥ c) i) (i : Fin N) :
    xiBdRPlus p ^ h ∣ ιp ((π.P *ᵥ fun j => l (c j)) i) := by
  obtain ⟨S, hSe⟩ := hS.ring 1 one_pos
  rw [pow_one] at hSe
  have mS : ∀ {a}, a ∈ S → a ∈ Sfr K u := fun h => hSe ▸ h
  have Sm' : ∀ {a}, a ∈ Sfr K u → a ∈ S := fun h => by rwa [← hSe] at h
  obtain ⟨g, lam, hg, key⟩ := hodge2 hU hS π
  obtain ⟨E, hE, hEx⟩ := hS.eis
  have hEi := hEx.map (i0 (p := p))
  have e1 : ∀ (y : Fin N → B0 p) i, (π.P.map ιp *ᵥ (ιp ∘ y)) i = ιp ((π.P *ᵥ y) i) :=
    fun y i => (RingHom.map_mulVec _ _ _ _).symm
  have e2 : ∀ (y : Fin N → B0 p) i, ((Matrix.diagonal fun l => aD p (xi p) ^ lam l) *ᵥ
      ((Matrix.of fun i j => aD p (g i j)) *ᵥ (ιp ∘ y))) i =
      ιp (i0 (xi p) ^ lam i * ∑ j, i0 (g i j) * y j) := fun y i => by
    have : ∀ a, ιp (i0 a) = aD p a := ιp_i
    rw [Matrix.mulVec_diagonal, map_mul, map_pow, this, map_sum]
    simp only [map_mul, this]; rfl
  obtain ⟨w1, h1⟩ := (key (ιp ∘ c)).1 (by
    choose w hw using hc
    refine ⟨ιp ∘ w, funext fun i => ?_⟩
    rw [e1, hw, map_mul, map_pow]; exact congrArg (fun x => x ^ h * _) (ιp_i _))
  have h2 : ∀ i, i0 (xi p) ^ h ∣ i0 (xi p) ^ lam i * ∑ j, i0 (g i j) * l (c j) := fun i => by
    have h3 : i0 (xi p) ^ h ∣ i0 (xi p) ^ lam i * ∑ j, i0 (g i j) * c j :=
      xi_div (by rw [← e2, h1]; exact dvd_mul_right _ _)
    rw [← (hEi.pow_pow (n := h)).dvd_iff_dvd_left,
      ← ((hEi.pow_pow (n := lam i)).mul_right _).dvd_iff_dvd_right] at h3 ⊢
    obtain ⟨d, hd⟩ := h3
    have h4 := congrArg l hd
    rw [← map_pow, ← map_pow, hl _ (mS (pow_mem (Sm' hE) _)), hl _ (mS (pow_mem (Sm' hE) _)), map_sum,
      Finset.sum_congr rfl fun j _ => hl _ (hg i j) _, map_pow, map_pow] at h4
    exact ⟨_, h4⟩
  obtain ⟨w2, h3⟩ := (key (ιp ∘ fun j => l (c j))).2 (by
    choose w hw using h2
    refine ⟨ιp ∘ w, funext fun i => ?_⟩
    rw [e2, hw, map_mul, map_pow]; exact congrArg (fun x => x ^ h * _) (ιp_i _))
  rw [← e1, h3]; exact dvd_mul_right _ _
end
end SemistableCompatibility.RationalVectorModule
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

open BreuilKisin
namespace SemistableCompatibility.RationalVectorModule
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {u : Fl p} {N h : ℕ}

theorem l_mat {v : Fl p} {l : B0 p →+ B0 p} (hl : IsBoundedPowerSeriesFunctional K v l) {d : ℕ} (A : Matrix (Fin N) (Fin d) (B0 p))
    (hA : ∀ i j, A i j ∈ RigidDiscClosure K v) (y : Fin d → B0 p) : l ∘ (A *ᵥ y) = A *ᵥ (l ∘ y) := by
  funext i
  simp only [Function.comp, Matrix.mulVec, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => hl.lin _ (hA i j) _
theorem mv {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ} (A : Matrix (Fin N) (Fin d) R)
    (y : Fin d → R) : f ∘ (A *ᵥ y) = A.map f *ᵥ (f ∘ y) := funext fun _ => RingHom.map_mulVec _ _ _ _
theorem mu_ne : mu p ≠ 0 := fun h => mu_c0 (p := p) (by rw [h, map_zero])
theorem map_ainf_mu_ne_zero : i0 (mu p) ≠ 0 := fun h => tBmax_ne_zero (t_mu.eq_zero_iff.2 h)

section
variable {P : Matrix (Fin N) (Fin N) (B0 p)} (b : Bs h P)
theorem Y_mul_Z₂ : b.Y * b.Z = mu p ^ h • (1 : Matrix (Fin N) (Fin N) _) :=
  mul_comm_of_smul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ mu_ne)) b.ZY
theorem Z_inj {x y : Fin N → B0 p} (e : b.Z.map i0 *ᵥ x = b.Z.map i0 *ᵥ y) : x = y := by
  have := congrArg (b.Y.map i0 *ᵥ ·) e
  simp only [Matrix.mulVec_mulVec, ← Matrix.map_mul, Y_mul_Z₂, map_smul_one, Matrix.smul_mulVec,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, map_pow] at this
  exact smul_right_injective _ (pow_ne_zero h map_ainf_mu_ne_zero) this
theorem map_ainf_mul_left_cancel {x y : Matrix (Fin N) (Fin N) (B0 p)} (e : b.Z.map i0 * x = b.Z.map i0 * y) : x = y := by
  ext i j
  exact congrFun (Z_inj b (x := fun i => x i j) (y := fun i => y i j)
    (funext fun k => congrFun (congrFun e k) j)) i
theorem mul_inv_matrix_eq_map : P * b.X⁻¹.val = b.Z.map i0 := by 
  rw [Units.mul_inv_eq_iff_eq_mul, b.ZX]
end
theorem map_ainf_map_frobenius {d : ℕ} (A : Matrix (Fin N) (Fin d) (Ainf p)) : (A.map i0).map f0 = (A.map φA).map i0 :=
  Matrix.ext fun _ _ => f_i _
variable {ρ : Γ p → GL (Fin N) ℤ_[p]} (π : RationalHodgePeriodMatrix K u N h ρ) (b : Bs h π.P)
theorem matrix_intertwines_frobenius : b.X.val * π.A0.val = b.𝒜.map i0 * b.X.val.map f0 := by
  refine map_ainf_mul_left_cancel b ?_
  rw [← Matrix.mul_assoc, b.ZX, ← π.phi, ← Matrix.mul_assoc, ← Matrix.map_mul, ← b.phi, ← map_ainf_map_frobenius,
    ← Matrix.map_mul, b.ZX]
theorem A0_mul_X_inv_map : π.A0.val * b.X⁻¹.val.map f0 = b.X⁻¹.val * b.𝒜.map i0 := by
  rw [← Units.inv_mul_cancel_left b.X (π.A0.val * _), ← Matrix.mul_assoc b.X.val, matrix_intertwines_frobenius,
    Matrix.mul_assoc (b.𝒜.map _), ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

def ConjugatedOperator (l : B0 p →+ B0 p) (a : Fin N → Ainf p) : Fin N → B0 p :=
  b.X.val *ᵥ (l ∘ (b.X⁻¹.val *ᵥ (i0 ∘ a)))
def IsFrobeniusIterateImage (m : ℕ) (β w : B0 p) : Prop := ∃ z, w = f0^[m] z ∧ Sm 0 (β * z)
theorem frobenius_iterate_eq_pow (m : ℕ) : f0^[m] = ⇑((f0 (p := p)) ^ m) := (RingHom.coe_pow _ _).symm
theorem IsFrobeniusIterateImage.add {m : ℕ} {β x y : B0 p} (h : IsFrobeniusIterateImage m β x) (h' : IsFrobeniusIterateImage m β y) : IsFrobeniusIterateImage m β (x + y) := by
  obtain ⟨a, rfl, ha⟩ := h; obtain ⟨c, rfl, hc⟩ := h'
  exact ⟨a + c, by rw [frobenius_iterate_eq_pow, map_add], mul_add β a c ▸ pPowDivisible_add ha hc⟩
theorem IsFrobeniusIterateImage.sum {m : ℕ} {β : B0 p} {ι : Type} (s : Finset ι) {x : ι → B0 p} (h : ∀ i, IsFrobeniusIterateImage m β (x i)) :
    IsFrobeniusIterateImage m β (∑ i ∈ s, x i) := Finset.sum_induction _ _ (fun _ _ => IsFrobeniusIterateImage.add)
  ⟨0, by rw [frobenius_iterate_eq_pow, map_zero], by rw [mul_zero]; exact pPowDivisible_zero 0⟩ fun i _ => h i
theorem IsFrobeniusIterateImage.mul {m : ℕ} {β x : B0 p} (a : Ainf p) (h : IsFrobeniusIterateImage m β x) : IsFrobeniusIterateImage m β (i0 a * x) := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨i0 (Ψ m a) * z, ?_, mul_left_comm β _ z ▸ pPowDivisible_mul_left (pPowDivisible_zero_ainf _) hz⟩
  rw [frobenius_iterate_eq_pow, map_mul, ← frobenius_iterate_eq_pow, frobenius_iterate_ainf, ΦΨ]
theorem loss_pow {a c : B0 p} (H : ∀ w, Sm 0 (a * w) → Sm 0 (c * w)) (k : ℕ) (w : B0 p)
    (e : Sm 0 (a ^ k * w)) : Sm 0 (c ^ k * w) := by
  induction k generalizing w with
  | zero => simpa using e
  | succ k ih =>
    rw [pow_succ, mul_assoc] at e
    have := ih _ e
    rw [mul_left_comm] at this
    rw [pow_succ', mul_assoc]; exact H _ this
theorem frobenius_iterate_succ_ainf_inverse (m : ℕ) (a : Ainf p) : f0^[m + 1] (i0 (Ψ m a)) = i0 (φA a) := by
  rw [Function.iterate_succ_apply', frobenius_iterate_ainf, ΦΨ, f_i]

theorem step_id (hS : T.BreuilKisinRing p K u) {l l0 : B0 p →+ B0 p} (hl : IsBoundedPowerSeriesFunctional K (u ^ p) l)
    (h0 : ∀ y, f0 (l0 y) = l (f0 y)) {E : Ainf p} (hE : E ∈ Sfr K u) (Bp : Matrix (Fin N) (Fin N) (Ainf p))
    (hB : b.𝒜.map (Ψ 1) * Bp = E ^ h • (1 : Matrix (Fin N) (Fin N) _)) (a : Fin N → Ainf p) :
    f0 ∘ ((b.𝒜.map (Ψ 1)).map i0 *ᵥ ConjugatedOperator π b l0 (Bp *ᵥ (Ψ 1 ∘ a))) = i0 (φA E) ^ h • ConjugatedOperator π b l a := by
  obtain ⟨O, hO, hK⟩ := hS.closure_subring p (Fact.out : p.Prime).pos
  have eA : (b.𝒜.map (Ψ 1)).map φA = b.𝒜 := Matrix.ext fun _ _ => φΨ _
  have hB' : b.𝒜 * Bp.map φA = φA E ^ h • (1 : Matrix (Fin N) (Fin N) _) := by
    have := congrArg (·.map (φA (p := p)).toRingHom) hB
    simp only [Matrix.map_mul, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), map_pow] at this
    rw [← eA]; exact this
  have e0 : ∀ y : Fin N → B0 p, f0 ∘ (l0 ∘ y) = l ∘ (f0 ∘ y) := fun y => funext fun _ => h0 _
  have e1 : f0 ∘ (i0 ∘ (Bp *ᵥ (Ψ 1 ∘ a))) = (Bp.map φA).map i0 *ᵥ (i0 ∘ a) := by
    rw [mv, mv, map_ainf_map_frobenius]; congr 1; funext i; exact (f_i _).trans (congrArg _ (φΨ _))
  rw [ConjugatedOperator, ConjugatedOperator, mv, mv, map_ainf_map_frobenius, eA, Matrix.mulVec_mulVec, ← matrix_intertwines_frobenius, ← Matrix.mulVec_mulVec, e0,
    ← l_mat hl _ (fun i j => hO ▸ hK (π.k0 i j).1), mv, e1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, A0_mul_X_inv_map,
    Matrix.mul_assoc, ← Matrix.map_mul, hB', map_smul_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, ← Matrix.mulVec_smul b.X.val]
  congr 1
  funext i
  have : i0 (φA E) ∈ (O : Set (B0 p)) := hO ▸ i_mem (hS.phi.1.1 hE)
  rw [map_pow]
  exact hl.lin _ (by rw [← hO]; exact pow_mem this h) _

theorem div0 (hU : Un K u) (hS : T.BreuilKisinRing p K u) (l0 : B0 p →+ B0 p)
    (hl : ∀ s ∈ Sfr K u, ∀ b, l0 (i0 s * b) = i0 s * l0 b) {E : Ainf p} (hE : xi p ∣ E)
    (Bp : Matrix (Fin N) (Fin N) (Ainf p))
    (hB : b.𝒜.map (Ψ 1) * Bp = E ^ h • (1 : Matrix (Fin N) (Fin N) _)) (a : Fin N → Ainf p) (i) :
    i0 (xi p) ^ h ∣ ((b.𝒜.map (Ψ 1)).map i0 *ᵥ ConjugatedOperator π b l0 (Bp *ᵥ a)) i := by
  have eZ : b.Z = b.Z.map (Ψ 1) * b.𝒜.map (Ψ 1) := by
    rw [← Matrix.map_mul, ← b.phi]; exact Matrix.ext fun _ _ => (Ψφ _).symm
  have eY : b.Y.map (Ψ 1) * b.Z.map (Ψ 1) = mu1 p ^ h • (1 : Matrix (Fin N) (Fin N) _) := by
    rw [← Matrix.map_mul, Y_mul_Z₂, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), map_pow, mu, map_sub,
      iterFrobeniusInv_teichmuller, map_one, mu1,
      show rt 1 (ep p ^ p) = ep p by simpa using tiltRoot_apply_pow 1 (ep p)]
  have H := hodge hU hS π l0 hl (b.X⁻¹.val *ᵥ (i0 ∘ (Bp *ᵥ a))) fun i => by
    rw [Matrix.mulVec_mulVec, mul_inv_matrix_eq_map, ← mv, Matrix.mulVec_mulVec, eZ, Matrix.mul_assoc, hB, Matrix.mul_smul,
      Matrix.smul_mulVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
    exact (pow_dvd_pow_of_dvd (map_dvd _ hE) _).mul_right _
  set w := (b.𝒜.map (Ψ 1)).map i0 *ᵥ ConjugatedOperator π b l0 (Bp *ᵥ a) with hw
  have e : (π.P *ᵥ fun j => l0 ((b.X⁻¹.val *ᵥ (i0 ∘ (Bp *ᵥ a))) j)) = (b.Z.map (Ψ 1)).map i0 *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← eZ, ConjugatedOperator, Matrix.mulVec_mulVec, b.ZX]; rfl
  rw [e] at H
  have e2 : i0 (mu1 p) ^ h * w i = ∑ j, i0 (Ψ 1 (b.Y i j)) * ((b.Z.map (Ψ 1)).map i0 *ᵥ w) j := by
    have : (b.Y.map (Ψ 1)).map i0 *ᵥ ((b.Z.map (Ψ 1)).map i0 *ᵥ w) = i0 (mu1 p) ^ h • w := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, eY, map_smul_one,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mulVec, Matrix.one_mulVec, map_pow]
    exact (congrFun this i).symm
  have hu : IsUnit (ιp (i0 (mu1 p))) := by
    have h1 := (isUnit_mu_bdRPlusWithCoefficients (p := p) (A := ℤ_[p])).map eD.symm.toRingHom
    rw [← io_rB_eq_rD coef_padicInt₂] at h1; exact h1
  refine xi_div ((hu.pow h).dvd_mul_left.1 ?_)
  rw [← map_pow ιp, ← map_mul, e2, map_sum]
  exact Finset.dvd_sum fun j _ => by rw [map_mul]; exact (H j).mul_left _

theorem claim (hR : T.CoefficientPeriodRingProperties p ℤ_[p]) (hU : Un K u) (hS : T.BreuilKisinRing p K u)
    (hP : ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∃ l' : Fin p → B0 p →+ B0 p, (∀ i, IsBoundedPowerSeriesFunctional K (u ^ p) (l' i)) ∧
      ∀ b, l (fB _ b) = ∑ i, iB _ (tm (u ^ p)) ^ i.val * fB _ (l' i b)) :
    ∃ C : ℕ, ∀ m, ∃ y, y * rt m (pb p) ^ (2 * h) ∣ pb p ^ (2 * h) ∧
      ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∀ a i, IsFrobeniusIterateImage m (i0 (tm y) * (p : B0 p) ^ C) (ConjugatedOperator π b l a i) := by
  obtain ⟨c1, h1⟩ := exists_forall_pPowDivisible_zero_p_pow_mul fun ij : Fin N × Fin N => b.X.val ij.1 ij.2
  obtain ⟨c2, h2⟩ := exists_forall_pPowDivisible_zero_p_pow_mul fun ij : Fin N × Fin N => b.X⁻¹.val ij.1 ij.2
  refine ⟨c1 + (p + c2), fun m => ?_⟩
  induction m with
  | zero =>
    refine ⟨1, by simp [tiltRoot_zero], fun l hl a i => ⟨ConjugatedOperator π b l a i, rfl, ?_⟩⟩
    rw [tiltTeichmuller_one, map_one, one_mul, ConjugatedOperator, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine pPowDivisible_sum _ fun j _ => ?_
    rw [pow_add, mul_mul_mul_comm]
    refine pPowDivisible_mul_left (h1 (i, j)) ?_
    rw [Function.comp_apply, ← Nat.cast_pow, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine hl.bdd 0 _ (pPowDivisible_sum _ fun k _ => ?_)
    rw [pow_add, mul_assoc, ← mul_assoc (_ ^ c2), zero_add]
    exact pPowDivisible_mul (pPowDivisible_p_pow p) (pPowDivisible_mul_left (h2 (j, k)) (pPowDivisible_zero_ainf _))
  | succ m ih =>
    obtain ⟨y, hy, ih⟩ := ih
    refine ⟨y * rt m (pb p) ^ h, Dvd.dvd.trans ?_ hy, fun l hl a i => ?_⟩
    · rw [mul_assoc, two_mul h, pow_add (rt m _), ← two_mul, pow_mul]
      refine mul_dvd_mul_left _ (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd ?_ _))
      rw [← tiltRoot_succ_pow m]; exact pow_dvd_pow _ (Fact.out : p.Prime).two_le
    obtain ⟨l', hl', e'⟩ := hP l hl
    let l0 : B0 p →+ B0 p := ∑ k : Fin p, (AddMonoidHom.mulLeft (i0 (tm u ^ k.val))).comp (l' k)
    have e0 : ∀ x, l0 x = ∑ k : Fin p, i0 (tm u ^ k.val) * l' k x := fun x => by
      simp [l0, AddMonoidHom.finsetSum_apply]
    have h0 : ∀ x, f0 (l0 x) = l (f0 x) := fun x => by
      rw [e0, e', map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, f_i, map_pow φA, frobenius_teichmuller_ainf₂, map_pow]
    have hl0 : ∀ s ∈ Sfr K u, ∀ x, l0 (i0 s * x) = i0 s * l0 x := fun s hs x => hR.phi_inj (by
      rw [h0, map_mul f0, map_mul f0, h0, f_i]; exact hl.lin _ (i_mem (hS.phi.1.1 hs)) _)
    obtain ⟨E, hE, hEx⟩ := hS.eis
    obtain ⟨w, hw⟩ := hEx.symm
    let Bp := w.val ^ h • b.ℬ.map (Ψ 1)
    have hB : b.𝒜.map (Ψ 1) * Bp = E ^ h • (1 : Matrix (Fin N) (Fin N) _) := by
      rw [Matrix.mul_smul, ← Matrix.map_mul, b.ht, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _),
        smul_smul, map_pow, Ψφ, ← mul_pow, mul_comm, hw]
    have hid := congrFun (step_id π b hS hl h0 hE Bp hB a) i
    have hd := div0 π b hU hS l0 hl0 hEx.symm.dvd Bp hB (Ψ 1 ∘ a) i
    have hG : IsFrobeniusIterateImage m (i0 (tm y) * (p : B0 p) ^ (c1 + (p + c2)))
        (((b.𝒜.map (Ψ 1)).map i0 *ᵥ ConjugatedOperator π b l0 (Bp *ᵥ (Ψ 1 ∘ a))) i) := by
      rw [Matrix.mulVec, dotProduct]
      refine IsFrobeniusIterateImage.sum _ fun j => IsFrobeniusIterateImage.mul (Ψ 1 (b.𝒜 i j)) ?_
      have : ∀ a, ConjugatedOperator π b l0 a j = ∑ k : Fin p, i0 (tm u ^ k.val) * ConjugatedOperator π b (l' k) a j := fun a => by
        simp only [ConjugatedOperator, Matrix.mulVec, dotProduct, Function.comp_apply, e0, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      rw [this]
      exact IsFrobeniusIterateImage.sum _ fun k => IsFrobeniusIterateImage.mul _ (ih _ (hl' k) _ _)
    obtain ⟨z, hz, hz'⟩ := hG
    rw [Function.comp_apply, hz, Pi.smul_apply, smul_eq_mul, ← Function.iterate_succ_apply' f0] at hid
    rw [hz] at hd
    have hA : ∀ k, Associated (i0 (Ψ k E) ^ h) (i0 (Ψ k (xi p)) ^ h) :=
      fun k => ((hEx.map (Ψ k)).map i0).pow_pow
    have hdiv : i0 (Ψ m (xi p)) ^ h ∣ z := by
      cases m with
      | zero => exact hd
      | succ k =>
        obtain ⟨z0, e, -⟩ := ih l hl a i
        refine hR.xi_div k h z ((hA k).symm.dvd.trans ⟨z0, hR.phi_inj.iterate (k + 1) ?_⟩)
        rw [← Function.iterate_succ_apply f0, hid, e, frobenius_iterate_eq_pow, map_mul, map_pow, ← frobenius_iterate_eq_pow, frobenius_iterate_succ_ainf_inverse]
    obtain ⟨z1, rfl⟩ := (hA m).dvd.trans hdiv
    have hne : i0 (φA E) ≠ 0 := fun e => xB_ne_zero (p := p) (by
      have e1 : i0 E = 0 := hR.phi_inj (by rw [f_i, e, map_zero])
      have e2 := (hEx.map (i0 (p := p))).eq_zero_iff.1 e1
      rw [xiBdRPlus, ← ιp_i]; exact (congrArg ιp e2).trans (map_zero _))
    refine ⟨z1, mul_left_cancel₀ (pow_ne_zero h hne) ?_, ?_⟩
    · rw [← hid, frobenius_iterate_eq_pow, map_mul, map_pow, ← frobenius_iterate_eq_pow, frobenius_iterate_succ_ainf_inverse]
    · obtain ⟨w', hw'⟩ := hEx
      have h3 := pPowDivisible_mul_left (pPowDivisible_zero_ainf (Ψ m w'.val ^ h)) hz'
      have h4 := loss_pow (hR.loss m) h (i0 (tm y) * (p : B0 p) ^ (c1 + (p + c2)) * z1) (by
        convert h3 using 1; rw [← hw', map_mul, map_mul, map_pow]; ring)
      convert h4 using 1
      rw [tiltTeichmuller_mul, tiltTeichmuller_pow, map_mul, map_pow]; ring

theorem exists_p_pow_smul_conjugatedOperator_integral (hF : T.Fn p) (hR : T.CoefficientPeriodRingProperties p ℤ_[p]) (hU : Un K u) (hS : T.BreuilKisinRing p K u)
    (hP : ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∃ l' : Fin p → B0 p →+ B0 p, (∀ i, IsBoundedPowerSeriesFunctional K (u ^ p) (l' i)) ∧
      ∀ b, l (fB _ b) = ∑ i, iB _ (tm (u ^ p)) ^ i.val * fB _ (l' i b)) :
    ∃ C : ℕ, ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∀ a, ∃ a' : Fin N → Ainf p,
      i0 ∘ a' = (p : B0 p) ^ C • ConjugatedOperator π b l a := by
  obtain ⟨C, H⟩ := claim π b hR hU hS hP
  refine ⟨2 * h + C, fun l hl a => ?_⟩
  have : ∀ i, ∃ r, i0 r = (p : B0 p) ^ (2 * h + C) * ConjugatedOperator π b l a i := fun i => by
    obtain ⟨r, hr⟩ := hR.bdd (2 * h + C) (ConjugatedOperator π b l a i) fun m => by
      obtain ⟨y, hy, H⟩ := H m
      obtain ⟨z, e, hz⟩ := H l hl a i
      obtain ⟨d, hd⟩ := (dvd_mul_right _ _).trans hy
      refine ⟨z, ?_, e⟩
      rw [pow_add, mul_assoc]
      refine loss_pow hR.loss' _ _ ?_
      convert pPowDivisible_mul_left (pPowDivisible_zero_ainf (tm d)) hz using 1
      rw [← map_pow, ← tiltTeichmuller_pow, hd, tiltTeichmuller_mul, map_mul]; ring
    obtain ⟨r, rfl⟩ := (ainf_to_relativeAinf_bijective hF).2 r
    exact ⟨r, hr.symm⟩
  choose r hr using this
  exact ⟨r, funext hr⟩
end
end SemistableCompatibility.RationalVectorModule

end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

open BreuilKisin
namespace SemistableCompatibility.RationalVectorModule
noncomputable section
section
variable {S V : Type} [CommRing S] [AddCommGroup V] [Module S V] (I : Ideal S) (M : Submodule S V)
def Ind {d : ℕ} (m : Fin d → V) : Prop :=
  (∀ i, m i ∈ M) ∧ ∀ s : Fin d → S, ∑ i, s i • m i ∈ I • M → ∀ i, s i ∈ I
theorem ex_max (hI : ∀ s, s ∉ I → IsUnit s) (N : ℕ) (hN : ∀ d (m : Fin d → V), Ind I M m → d ≤ N) :
    ∃ (d : ℕ) (m : Fin d → V), Ind I M m ∧
      M ≤ LinearMap.range (Fintype.linearCombination S m) ⊔ I • M := by
  classical
  let Q := fun d => ∃ m : Fin d → V, Ind I M m
  have h0 : Q 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  obtain ⟨m, hm⟩ : Q (Nat.findGreatest Q N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨_, m, hm, fun x hx => ?_⟩
  have h1 : ¬ Ind I M (Fin.cons x m : Fin (_ + 1) → V) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hN _ _ h) (⟨_, h⟩ : Q _)
  by_contra hn
  refine h1 ⟨Fin.cases hx hm.1, fun s hs => ?_⟩
  rw [Fin.sum_univ_succ] at hs
  simp only [Fin.cons_zero, Fin.cons_succ] at hs
  have h2 : s 0 ∈ I := by
    by_contra h
    obtain ⟨w, hw⟩ := hI _ h
    refine hn ?_
    have : x = -(w⁻¹.val • ∑ i, s (Fin.succ i) • m i) + w⁻¹.val • (s 0 • x + ∑ i, s (Fin.succ i) • m i) := by
      rw [smul_add, smul_smul, ← hw, Units.inv_mul, one_smul]; abel
    rw [this]
    exact add_mem (Submodule.mem_sup_left (neg_mem (Submodule.smul_mem _ _ ⟨fun i => s i.succ, rfl⟩)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hs))
  exact Fin.cases h2 (hm.2 _ ((Submodule.add_mem_iff_right _ (Submodule.smul_mem_smul h2 hx)).1 hs))
theorem le_pow {N' : Submodule S V} (h : M ≤ N' ⊔ I • M) (k : ℕ) : M ≤ N' ⊔ I ^ k • M := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans (sup_le le_sup_left ((Submodule.smul_mono le_rfl h).trans ?_))
    rw [Submodule.smul_sup, pow_succ, mul_smul]
    exact sup_le_sup_right Submodule.smul_le_right _
theorem gen_step {d : ℕ} (F : (Fin d → S) →ₗ[S] V) (h : M ≤ LinearMap.range F ⊔ I • M) (n : ℕ) (x : V)
    (hx : x ∈ I ^ n • M) : ∃ s, (∀ i, s i ∈ I ^ n) ∧ x - F s ∈ I ^ (n + 1) • M := by
  refine Submodule.smul_induction_on hx (fun r hr y hy => ?_) ?_
  · obtain ⟨_, ⟨s, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (h hy)
    refine ⟨r • s, fun i => mul_mem_right _ _ hr, ?_⟩
    rw [map_smul, smul_add, add_sub_cancel_left, pow_succ, mul_smul]
    exact Submodule.smul_mem_smul hr hz
  · rintro x y ⟨s, a, b⟩ ⟨t, c, e⟩
    exact ⟨s + t, fun i => add_mem (a i) (c i), by rw [map_add, add_sub_add_comm]; exact add_mem b e⟩
end

theorem gen {A : Type} [CommRing A] (J : Ideal A) [IsAdicComplete J A] (S : Subring A)
    (hS : ∀ a, (∀ k, ∃ s ∈ S, a - s ∈ J ^ k) → a ∈ S) (I : Ideal S) (hI : ∀ s ∈ I, s.1 ∈ J) {N d : ℕ}
    (M : Submodule S (Fin N → A)) (m : Fin d → Fin N → A)
    (h : M ≤ LinearMap.range (Fintype.linearCombination S m) ⊔ I • M) (x) (hx : x ∈ M) :
    ∃ s : Fin d → S, x = ∑ i, s i • m i := by
  choose! f h1 h2 using gen_step I M _ h
  let t : ℕ → Fin d → S := fun n => Nat.rec 0 (fun n t => t + f n (x - Fintype.linearCombination S m t)) n
  have h3 : ∀ n, x - Fintype.linearCombination S m (t n) ∈ I ^ n • M := fun n => by
    induction n with
    | zero => simpa [t] using hx
    | succ n ih =>
      have := h2 n _ ih
      rwa [sub_sub, ← map_add] at this
  have hJ : ∀ {n} {s : S}, s ∈ I ^ n → s.1 ∈ J ^ n := fun h => map_mem_pow S.subtype hI h
  choose L hL using fun i => prec_seq J (fun n => (t n i).1) fun n => by
    have := hJ (h1 n _ (h3 n) i)
    simpa [t] using this
  refine ⟨fun i => ⟨L i, hS _ fun k => ⟨_, (t k i).2, hL i k⟩⟩, funext fun j =>
    sub_eq_zero.1 (haus_eq J fun n => ?_)⟩
  have h4 : (x - Fintype.linearCombination S m (t n)) j ∈ J ^ n :=
    Submodule.smul_induction_on (p := fun y : Fin N → A => y j ∈ J ^ n) (h3 n)
      (fun r hr y _ => mul_mem_right _ _ (hJ hr)) fun _ _ => add_mem
  have := sub_mem h4 (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem_right (m i j) _ (hL i n))
  convert this using 1
  simp [Fintype.linearCombination_apply, Subring.smul_def, sub_mul]

theorem inv_mem_GL {B : Type} [CommRing B] (O : Subring B) (hO : ∀ o ∈ O, ∀ t, o * t = 1 → t ∈ O) {N : ℕ}
    (G : GL (Fin N) B) (h : ∀ i j, G.val i j ∈ O) (i j) : G⁻¹.val i j ∈ O := by
  let R : Matrix (Fin N) (Fin N) O := Matrix.of fun i j => ⟨_, h i j⟩
  have e : R.map O.subtype = G.val := rfl
  have e1 : R.det.1 * G⁻¹.val.det = 1 := by
    have : R.det.1 = G.val.det := O.subtype.map_det R
    rw [this, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hu : IsUnit R.det := IsUnit.of_mul_eq_one ⟨_, hO _ R.det.2 _ e1⟩ (Subtype.ext e1)
  have e2 : G.val * R⁻¹.map O.subtype = 1 := by
    rw [← e, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Units.inv_eq_of_mul_eq_one_right e2]
  exact (R⁻¹ i j).2

variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {u : Fl p}
theorem p_prime : Prime (p : Ainf p) := ⟨p_ne_A, fun h => by simpa [c0_p] using (A_unit _).1 h,
  fun a b => by simp only [p_dvd_iff, map_mul, mul_eq_zero]; exact id⟩
theorem tilt_eq_zero_of_forall_pFlat_pow_dvd {x : Fl p} (h : ∀ k, pb p ^ k ∣ x) : x = 0 :=
  have := tilt_isAdicComplete_span_pb (p := p); haus_dvd _ h
theorem closed' {δ : Ainf p} (h0 : δ ≠ 0) (y : Ainf p) (h : ∀ k, ∃ s, y - δ * s ∈ J0 p ^ k) : δ ∣ y := by
  obtain ⟨a, d, hd, rfl⟩ := WittVector.exists_eq_pow_p_mul δ h0
  clear h0
  induction a generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at h ⊢
    refine A_closed _ _ hd fun k => ?_
    obtain ⟨s, hs⟩ := h k
    rw [← add_sub_cancel (d * s) y]
    exact add_mem (mem_sup_left (mem_span_singleton.2 (dvd_mul_right _ _))) (mem_sup_right hs)
  | succ a ih =>
    obtain ⟨y, rfl⟩ := (p_dvd_iff y).2 (tilt_eq_zero_of_forall_pFlat_pow_dvd fun k => by
      obtain ⟨s, hs⟩ := h k
      have := mem_span_singleton_pow_iff_pow_dvd.1 (map_mem_pow c0 (K := span {pb p})
        (fun x hx => mem_span_singleton.2 ((mem_J x).1 hx)) hs)
      rwa [map_sub, map_mul, map_mul, map_pow, c0_p, zero_pow a.succ_ne_zero, zero_mul, zero_mul,
        sub_zero] at this)
    have hR : Reg (p : Ainf p) (tm (pb p)) := ⟨fun x e => (mul_eq_zero.1 e).resolve_left p_ne_A,
      fun x e => (p_prime.dvd_or_dvd e).resolve_left (by rw [p_dvd_iff, coeffZero_teichmuller]; exact pFlat_ne_zero₇)⟩
    rw [pow_succ', mul_assoc]
    refine mul_dvd_mul_left _ (ih y fun k => (h (k + 1)).imp fun s hs => ?_)
    rw [ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat] at hs ⊢
    exact hR.mem k _ (by convert hs using 1; ring)

theorem u_ne (hU : Un K u) : u ≠ 0 := by
  obtain ⟨-, π, hπ, e⟩ := hU
  rintro rfl
  rw [untilt_zero] at e
  exact hπ.2.1 (by simpa using congrArg norm e.symm)
theorem u_lt (hU : Un K u) : nF (u ^ p) < 1 := by
  obtain ⟨-, π, hπ, e⟩ := hU
  rw [tiltNorm_pow₃]
  refine pow_lt_one₀ (tiltNorm_nonneg₄ _) ?_ (Fact.out : p.Prime).ne_zero
  rw [nF, e, PadicComplex.norm_extends]; exact hπ.2.2.1
theorem teichmuller_ne_zero_tilt {v : Fl p} (h : v ≠ 0) : tm v ≠ 0 := fun e => h (by rw [← coeffZero_teichmuller v, e, map_zero])
theorem s_cons {v : Fl p} {a s : Ainf p} (ha : a ∈ WittResidueFieldSet K) (hs : s ∈ Sfr K v) : a + tm v * s ∈ Sfr K v := by
  obtain ⟨c, hc, h⟩ := hs
  refine ⟨fun i => Nat.rec a (fun i _ => c i) i, fun i => by cases i <;> simp [*], fun N => ?_⟩
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', pow_succ']
    convert mul_dvd_mul_left (tm v) (h N) using 1
    simp only [mul_sub, Finset.mul_sum, pow_succ', mul_left_comm (tm v), Nat.rec_zero]; ring
theorem s_dec {v : Fl p} (hv : v ≠ 0) {s : Ainf p} (hs : s ∈ Sfr K v) :
    ∃ a ∈ WittResidueFieldSet K, ∃ s' ∈ Sfr K v, s = a + tm v * s' := by
  obtain ⟨c, hc, h⟩ := hs
  obtain ⟨s', e⟩ := h 1
  simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one] at e
  refine ⟨c 0, hc 0, s', ⟨fun i => c (i + 1), fun i => hc _, fun N => ?_⟩, by rw [← e]; ring⟩
  rw [← mul_dvd_mul_iff_left (teichmuller_ne_zero_tilt hv), ← pow_succ']
  convert h (N + 1) using 1
  rw [Finset.sum_range_succ', mul_sub, ← e]
  simp only [Finset.mul_sum, pow_succ', mul_left_comm (tm v)]; ring
theorem zero_mem_wittResidueField : (0 : Ainf p) ∈ WittResidueFieldSet K := fun i =>
  ⟨⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩, fun _ _ => by simp⟩
theorem s_nonunit (hU : Un K u) (hS : T.BreuilKisinRing p K u) {s : Ainf p} (hs : s ∈ Sfr K (u ^ p))
    (hn : ¬ IsUnit s) : ∃ a ∈ Sfr K (u ^ p), ∃ b ∈ Sfr K (u ^ p), s = a * p + b * tm (u ^ p) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨a, ha, b, hb, rfl⟩ := s_dec (pow_ne_zero p (u_ne hU)) hs
  have h0 : c0 a = 0 := by
    by_contra h
    obtain ⟨f, hf, e⟩ := (ha 0).1
    have h1 : IsUnit (c0 a) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt)
      refine IsUnit.of_mul_eq_one (c0 a ^ k) (mul_left_cancel₀ h ?_)
      change c0 a ^ p ^ f = c0 a at e
      rw [hk] at e; rw [mul_one]; linear_combination e
    refine hn ((A_unit _).2 ((integerTilt_isUnit_iff_tiltNorm_eq_one _).2 ((tiltNorm_le_one₃ _).antisymm ?_)))
    have h2 := tiltNorm_sub_le_max₂ (c0 (a + tm (u ^ p) * b)) (u ^ p * c0 b)
    rw [map_add, map_mul, coeffZero_teichmuller, add_sub_cancel_right, (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 h1, tiltNorm_mul₂] at h2
    rw [map_add, map_mul, coeffZero_teichmuller]
    exact (le_max_iff.1 h2).resolve_right
      ((mul_le_of_le_one_right (tiltNorm_nonneg₄ _) (tiltNorm_le_one₃ _)).trans_lt (u_lt hU)).not_ge
  obtain ⟨a', rfl⟩ := (p_dvd_iff a).2 h0
  obtain ⟨S, hSe⟩ := hS.ring p hp
  have := s_cons ha (hSe ▸ S.zero_mem : 0 ∈ Sfr K (u ^ p))
  rw [mul_zero, add_zero] at this
  exact ⟨a', hS.sat p hp _ this, b, hb, by ring⟩
theorem o_inv {v : Fl p} {l : B0 p →+ B0 p} (hl : IsBoundedPowerSeriesFunctional K v l) (h1 : l 1 = 1) {o t : B0 p}
    (ho : o ∈ RigidDiscClosure K v) (e : o * t = 1) : t ∈ RigidDiscClosure K v := by
  have h2 : o * l t = 1 := by rw [← hl.lin o ho, e, h1]
  have : t = l t := by linear_combination l t * e - t * h2
  exact this ▸ hl.mem t
end
end SemistableCompatibility.RationalVectorModule
end
