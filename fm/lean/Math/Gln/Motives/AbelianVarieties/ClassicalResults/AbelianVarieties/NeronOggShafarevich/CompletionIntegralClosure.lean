import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DiscreteValuationRings.AdicCompletion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Completion.AdicCompletionFaithfullyFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfAdicComplete

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open TensorProduct IsLocalRing
open scoped nonZeroDivisors

theorem complete : LComplete := by
  intro R K _ _ _ _ _ _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨_, _, _, irr, -, app⟩ := IsDiscreteValuationRing.adicCompletion_isDomain_isDiscreteValuationRing_isAdicComplete R ϖ hϖ
  have := IsLocalRing.faithfullyFlat_adicCompletion_maximalIdeal R
  let R' := AdicCompletion (maximalIdeal R) R
  have := HenselianLocalRing.of_isAdicComplete_maximalIdeal R'
  have inj : Function.Injective (algebraMap R (FractionRing R')) := by
    rw [IsScalarTower.algebraMap_eq R R' (FractionRing R')]
    exact (IsFractionRing.injective R' _).comp (FaithfulSMul.algebraMap_injective R R')
  let : Algebra K (FractionRing R') := (IsFractionRing.lift inj).toAlgebra
  have : IsScalarTower R K (FractionRing R') := .of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
  have dvd (x : R') (hx : x ≠ 0) : ∃ r : R, r ≠ 0 ∧ x ∣ algebraMap R R' r := by
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx irr
    exact ⟨ϖ ^ n, pow_ne_zero _ hϖ.ne_zero, by rw [map_pow]; exact hn.dvd⟩
  have : IsLocalization (Algebra.algebraMapSubmonoid R' R⁰) (FractionRing R') :=
    (IsLocalization.iff_of_le_of_exists_dvd (M := Algebra.algebraMapSubmonoid R' R⁰) R'⁰
      (map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective R R') le_rfl) fun x hx => by
        obtain ⟨r, hr, h⟩ := dvd x (nonZeroDivisors.ne_zero hx)
        exact ⟨_, ⟨r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩, h⟩).2 inferInstance
  have : Algebra.IsPushout R R' K (FractionRing R') := Algebra.isPushout_of_isLocalization R⁰ K R' (FractionRing R')
  refine ⟨{ R' := R', K' := FractionRing R', approx := fun r x hr => ?_, dvd := dvd }⟩
  obtain ⟨n, c, hc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hϖ
  obtain ⟨a, ha⟩ := app n x
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 ha
  refine ⟨a, algebraMap R R' c * y, ?_⟩
  rw [← mul_assoc, ← map_mul, hc, map_pow, ← hy, add_sub_cancel]

theorem isIntegral_of_one_tmul {P P' C : Type} [CommRing P] [CommRing P'] [CommRing C] [Algebra P P'] [Algebra P C] [Module.FaithfullyFlat P P'] {c : C}
    (h : IsIntegral P' ((1 : P') ⊗ₜ[P] c)) : IsIntegral P c := by
  let B := Algebra.adjoin P {c}
  have : Algebra.FiniteType P B := (Subalgebra.fg_iff_finiteType _).1 ⟨{c}, by simp [B]⟩
  let f := Algebra.TensorProduct.map (AlgHom.id P' P') B.val
  have hf : Function.Injective f := Module.Flat.lTensor_preserves_injective_linearMap (M := P') B.val.toLinearMap Subtype.val_injective
  have le : B ≤ ((integralClosure P' (P' ⊗[P] C)).restrictScalars P).comap Algebra.TensorProduct.includeRight :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 h)
  have : Algebra.IsIntegral P' (P' ⊗[P] B) := ⟨fun x => by
    induction x with
    | zero => exact isIntegral_zero
    | add x y hx hy => exact hx.add hy
    | tmul p b =>
      have : IsIntegral P' ((1 : P') ⊗ₜ[P] b) := (isIntegral_algHom_iff f hf).1 (le b.2)
      simpa [TensorProduct.smul_tmul'] using this.smul p⟩
  have : Module.Finite P' (P' ⊗[P] B) := Algebra.IsIntegral.finite
  have : Module.Finite P B := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat P'
  exact (Algebra.IsIntegral.isIntegral (R := P) (⟨c, Algebra.self_mem_adjoin_singleton P c⟩ : B)).map B.val

theorem integral : LIntegral := by
  intro R K _ _ _ _ _ _ D P P' C _ _ _ _ _ _ _ _ _ hp _ h
  have := hp.symm
  let e := Algebra.IsPushout.equiv R P D.R' P'
  have : Module.FaithfullyFlat P P' := .of_linearEquiv P _ e.symm.toLinearEquiv
  have app (r : R) (hr : r ≠ 0) (x : P') : ∃ (a : P) (y : P'), x = a • 1 + algebraMap R P r • y := by
    obtain ⟨x, rfl⟩ := e.surjective x
    induction x with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, s, hx⟩ := hx
      obtain ⟨b, t, hy⟩ := hy
      exact ⟨a + b, s + t, by rw [map_add, hx, hy, add_smul, smul_add]; ring⟩
    | tmul p x =>
      obtain ⟨a, y, rfl⟩ := D.approx r x hr
      refine ⟨p * algebraMap R P a, algebraMap P P' p * algebraMap D.R' P' y, ?_⟩
      simp only [e, Algebra.IsPushout.equiv_tmul, map_add, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
      ring
  have key (x : P' ⊗[P] C) : ∃ c z, x = 1 ⊗ₜ c + (toIntegralClosure P P' C z).1 := by
    induction x with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, s, rfl⟩ := hx
      obtain ⟨b, t, rfl⟩ := hy
      exact ⟨a + b, s + t, by rw [map_add, tmul_add, Subalgebra.coe_add]; ring⟩
    | tmul p c =>
      obtain ⟨r, hr, hc⟩ := h c
      obtain ⟨a, y, rfl⟩ := app r hr p
      refine ⟨a • c, y ⊗ₜ ⟨_, hc⟩, ?_⟩
      rw [add_tmul, smul_tmul, smul_tmul]
      rfl
  refine ⟨toIntegralClosure_injective_of_flat, fun x => ?_⟩
  obtain ⟨c, z, hx⟩ := key x
  have hc : IsIntegral P c := isIntegral_of_one_tmul (P' := P') (by
    rw [← sub_eq_iff_eq_add.2 hx]
    exact (x - toIntegralClosure P P' C z).2)
  exact ⟨1 ⊗ₜ ⟨c, hc⟩ + z, Subtype.ext (by rw [map_add, hx]; rfl)⟩

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
