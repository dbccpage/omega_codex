import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.LocalizationQuotient
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Gln.Reciprocity.RegularWeight.Families.Patching.PowerSeriesTorsion
import Gln.Reciprocity.RegularWeight.Families.Patching.CommonAnnihilators
section

noncomputable section
namespace ChangeOfWeight
namespace FlatTensorLength
open Module TensorProduct

variable {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T'] (P' : Ideal T') [P'.IsPrime]

def locEq (M : Type) [AddCommGroup M] [Module T M] :
    LocalizedModule P'.primeCompl (T' ⊗[T] M) ≃ₗ[Localization.AtPrime P']
      Localization.AtPrime P' ⊗[T] M :=
  ((TensorProduct.isBaseChange T M T').comp
    (IsLocalizedModule.isBaseChange P'.primeCompl (Localization.AtPrime P')
      (LocalizedModule.mkLinearMap P'.primeCompl (T' ⊗[T] M)))).equiv.symm

theorem lengthAtPrime_tensor_of_flat [Module.Flat T T'] (M : Type) [AddCommGroup M] [Module T M]
    (hM : IsFiniteLength (Localization.AtPrime (P'.comap (algebraMap T T')))
      (LocalizedModule (P'.comap (algebraMap T T')).primeCompl M)) :
    lgP P' (T' ⊗[T] M) = lgP (P'.comap (algebraMap T T')) M *
      length (Localization.AtPrime P') (Localization.AtPrime P' ⧸
        (P'.comap (algebraMap T T')).map (algebraMap T (Localization.AtPrime P'))) := by
  set P := P'.comap (algebraMap T T') with hP
  let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime P') :=
    (Localization.localRingHom _ P' (algebraMap T T') rfl).toAlgebra
  have tw : IsScalarTower T (Localization.AtPrime P) (Localization.AtPrime P') :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp only [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply T T' (Localization.AtPrime P')]
      exact (Localization.localRingHom_to_map _ _ _ rfl x).symm
  have fT : Module.Flat T (Localization.AtPrime P') := by
    have : Module.Flat T' (Localization.AtPrime P') := IsLocalization.flat _ P'.primeCompl
    exact Module.Flat.trans T T' _
  have fR : Module.Flat (Localization.AtPrime P) (Localization.AtPrime P') := by
    have h := isLocalizedModule_id P.primeCompl (Localization.AtPrime P') (Localization.AtPrime P)
    exact Module.Flat.isBaseChange T (Localization.AtPrime P) (Localization.AtPrime P') _
      ((isLocalizedModule_iff_isBaseChange P.primeCompl _ _).mp h)
  have e2 : (Localization.AtPrime P') ⊗[Localization.AtPrime P] LocalizedModule P.primeCompl M ≃ₗ[Localization.AtPrime P']
      Localization.AtPrime P' ⊗[T] M :=
    ((IsLocalizedModule.isBaseChange P.primeCompl (Localization.AtPrime P)
      (LocalizedModule.mkLinearMap P.primeCompl M)).comp
      (TensorProduct.isBaseChange (Localization.AtPrime P) (LocalizedModule P.primeCompl M)
        (Localization.AtPrime P'))).equiv.symm
  have hm : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
      (algebraMap (Localization.AtPrime P) (Localization.AtPrime P')) =
      P.map (algebraMap T (Localization.AtPrime P')) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  unfold lgP
  rw [(locEq P' M).length_eq, ← e2.length_eq, len_tensor _ hM, hm]

theorem fib_ne_zero :
    length (Localization.AtPrime P') (Localization.AtPrime P' ⧸
      (P'.comap (algebraMap T T')).map (algebraMap T (Localization.AtPrime P'))) ≠ 0 := by
  have hle : (P'.comap (algebraMap T T')).map (algebraMap T (Localization.AtPrime P')) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime P') := by
    rw [IsScalarTower.algebraMap_eq T T' (Localization.AtPrime P'), ← Ideal.map_map,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono Ideal.map_comap_le
  have hne : (P'.comap (algebraMap T T')).map (algebraMap T (Localization.AtPrime P')) ≠ ⊤ :=
    fun h => (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (h ▸ hle))
  have : Nontrivial (Localization.AtPrime P' ⧸
      (P'.comap (algebraMap T T')).map (algebraMap T (Localization.AtPrime P'))) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  exact (length_pos_iff.mpr this).ne'

theorem lengthAtPrime_tensor_of_flat_general [Module.Flat T T'] (M : Type) [AddCommGroup M] [Module T M] :
    lgP P' (T' ⊗[T] M) = lgP (P'.comap (algebraMap T T')) M *
      length (Localization.AtPrime P') (Localization.AtPrime P' ⧸
        (P'.comap (algebraMap T T')).map (algebraMap T (Localization.AtPrime P'))) := by
  by_cases hM : IsFiniteLength (Localization.AtPrime (P'.comap (algebraMap T T')))
      (LocalizedModule (P'.comap (algebraMap T T')).primeCompl M)
  · exact lengthAtPrime_tensor_of_flat P' M hM
  have htop : lgP (P'.comap (algebraMap T T')) M = ⊤ := by
    unfold lgP; by_contra h; exact hM (length_ne_top_iff.mp h)
  rw [htop, ENat.top_mul (fib_ne_zero (T := T) P')]
  set P := P'.comap (algebraMap T T') with hP
  let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime P') :=
    (Localization.localRingHom _ P' (algebraMap T T') rfl).toAlgebra
  have tw : IsScalarTower T (Localization.AtPrime P) (Localization.AtPrime P') :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp only [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply T T' (Localization.AtPrime P')]
      exact (Localization.localRingHom_to_map _ _ _ rfl x).symm
  have fT : Module.Flat T (Localization.AtPrime P') := by
    have : Module.Flat T' (Localization.AtPrime P') := IsLocalization.flat _ P'.primeCompl
    exact Module.Flat.trans T T' _
  have fR : Module.Flat (Localization.AtPrime P) (Localization.AtPrime P') := by
    have h := isLocalizedModule_id P.primeCompl (Localization.AtPrime P') (Localization.AtPrime P)
    exact Module.Flat.isBaseChange T (Localization.AtPrime P) (Localization.AtPrime P') _
      ((isLocalizedModule_iff_isBaseChange P.primeCompl _ _).mp h)
  have lh : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime P')) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have ff : Module.FaithfullyFlat (Localization.AtPrime P) (Localization.AtPrime P') :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have e2 : (Localization.AtPrime P') ⊗[Localization.AtPrime P] LocalizedModule P.primeCompl M ≃ₗ[Localization.AtPrime P']
      Localization.AtPrime P' ⊗[T] M :=
    ((IsLocalizedModule.isBaseChange P.primeCompl (Localization.AtPrime P)
      (LocalizedModule.mkLinearMap P.primeCompl M)).comp
      (TensorProduct.isBaseChange (Localization.AtPrime P) (LocalizedModule P.primeCompl M)
        (Localization.AtPrime P'))).equiv.symm
  have hle := length_le_length_baseChange_of_faithfullyFlat (R := Localization.AtPrime P) (S := Localization.AtPrime P') (LocalizedModule P.primeCompl M)
  have h2 : length (Localization.AtPrime P) (LocalizedModule P.primeCompl M) = ⊤ := htop
  unfold lgP
  rw [(locEq P' M).length_eq, ← e2.length_eq]
  rw [h2] at hle
  exact top_le_iff.mp hle

end FlatTensorLength
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthMaximalIdeal
open Module

variable {B : Type} [CommRing B] [IsLocalRing B]

theorem alg_surj : Function.Surjective (algebraMap B (Localization.AtPrime (IsLocalRing.maximalIdeal B))) := by
  intro z
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (IsLocalRing.maximalIdeal B).primeCompl z
  have hs : IsUnit (s : B) := by
    by_contra h; exact s.2 ((IsLocalRing.mem_maximalIdeal _).mpr h)
  refine ⟨x * ↑hs.unit⁻¹, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc, hs.val_inv_mul, mul_one]

theorem lengthAtPrime_maximalIdeal_eq_length (N : Type) [AddCommGroup N] [Module B N] :
    lgP (IsLocalRing.maximalIdeal B) N = length B N := by
  unfold lgP
  rw [← length_eq_of_surjective (R := Localization.AtPrime (IsLocalRing.maximalIdeal B)) alg_surj]
  symm
  refine (LinearEquiv.ofBijective (LocalizedModule.mkLinearMap (IsLocalRing.maximalIdeal B).primeCompl N)
    ⟨?_, ?_⟩).length_eq
  · refine (injective_iff_map_eq_zero _).mpr fun n hn => ?_
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := (IsLocalRing.maximalIdeal B).primeCompl)
      (f := LocalizedModule.mkLinearMap (IsLocalRing.maximalIdeal B).primeCompl N) (hn.trans (map_zero _).symm)
    rw [smul_zero, Submonoid.smul_def] at hs
    have hu : IsUnit (s : B) := by
      by_contra h; exact s.2 ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [← one_smul B n, ← hu.unit.inv_mul, mul_smul, IsUnit.unit_spec, hs, smul_zero]
  · intro y
    obtain ⟨⟨n, s⟩, hs⟩ := IsLocalizedModule.surj (IsLocalRing.maximalIdeal B).primeCompl
      (LocalizedModule.mkLinearMap (IsLocalRing.maximalIdeal B).primeCompl N) y
    have hu : IsUnit (s : B) := by
      by_contra h; exact s.2 ((IsLocalRing.mem_maximalIdeal _).mpr h)
    refine ⟨(↑hu.unit⁻¹ : B) • n, ?_⟩
    dsimp only at hs
    rw [Submonoid.smul_def] at hs
    rw [LinearMap.map_smul, ← hs, smul_smul, hu.val_inv_mul, one_smul]

end LocalLengthMaximalIdeal
end ChangeOfWeight
end
end
section

open PowerSeries

noncomputable section
namespace ChangeOfWeight

theorem powerSeriesGoingDown_holds : T.PowerSeriesGoingDown := by
  intro R _ _ a u q _ ξ' _ hφ hu hq hmin
  have hfl : Module.Flat R (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') := PowerSeriesFlatness.flatB a u ξ' hu
  let mk := Ideal.Quotient.mk (Ideal.span {PowerSeriesFlatness.phL a u ξ'})
  let θ : R⟦X⟧ →+* PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' := mk.comp (algebraMap R⟦X⟧ (Localization.AtPrime ξ'))
  have hθC : ∀ r : R, θ (C r) = algebraMap R (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') r := fun r => rfl
  have hθφ : θ (PowerSeriesModuleOperator.phi a u) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hker : RingHom.ker mk ≤ IsLocalRing.maximalIdeal (Localization.AtPrime ξ') := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime ξ') ξ' _).2 hφ
  let M : Ideal (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') := (IsLocalRing.maximalIdeal (Localization.AtPrime ξ')).map mk
  have hMp : M.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hMc : ∀ f, θ f ∈ M ↔ f ∈ ξ' := by
    intro f
    have h1 : M.comap mk = IsLocalRing.maximalIdeal (Localization.AtPrime ξ') := by
      rw [Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective, sup_eq_left.2 hker]
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime ξ') ξ' f, ← h1]
    rfl
  have hle : q ≤ M.under R := fun r hr => by
    show algebraMap R (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') r ∈ M
    rw [← hθC, hMc]
    exact hq (Ideal.mem_map_of_mem _ hr)
  obtain ⟨P, hPM, hPp, hPq⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := R) (S := PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') (p := q) (q := M.under R) M hle
  have hPr : ∀ r : R, θ (C r) ∈ P ↔ r ∈ q := fun r => by
    rw [hθC, hPq.over]; rfl
  have hQ : P.comap θ = ξ' := by
    refine hmin _ (Ideal.comap_isPrime θ P) (Ideal.map_le_iff_le_comap.2 fun r hr => (hPr r).2 hr) ?_
      fun f hf => (hMc f).1 (hPM hf)
    rw [Ideal.mem_comap, hθφ]; exact P.zero_mem
  ext r
  rw [← hQ]
  exact hPr r

end ChangeOfWeight
end
end
section

open PowerSeries Module
open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace PcH

variable {R : Type} [CommRing R] [IsNoetherianRing R] (a u : R) (ξ' : Ideal R⟦X⟧) [ξ'.IsPrime]
  (M : Type) [AddCommGroup M] [Module R M]

def psi : Localization.AtPrime ξ' ⊗[R] M →ₗ[Localization.AtPrime ξ'] PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' ⊗[R] M :=
  TensorProduct.AlgebraTensorModule.map
    (Ideal.Quotient.mkₐ (Localization.AtPrime ξ') (Ideal.span {PowerSeriesFlatness.phL a u ξ'})).toLinearMap LinearMap.id

omit [IsNoetherianRing R] in
theorem psi_eq (y : Localization.AtPrime ξ' ⊗[R] M) : psi a u ξ' M y = (PowerSeriesFlatness.mkB a u ξ').rTensor M y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul l m => rfl
  | add x z hx hz => rw [map_add, map_add, hx, hz]

omit [IsNoetherianRing R] in
theorem span_kill (r : R⟦X⟧) (hr : r ∈ Ideal.span {PowerSeriesModuleOperator.phi a u}) (w : PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' ⊗[R] M) : r • w = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have h0 : algebraMap R⟦X⟧ (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') (c * PowerSeriesModuleOperator.phi a u) = 0 := by
    rw [IsScalarTower.algebraMap_apply R⟦X⟧ (Localization.AtPrime ξ') (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ'), map_mul,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rw [← algebraMap_smul (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ'), h0]
  exact zero_smul (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') w

def th0 : PowerSeriesModuleOperator.PowerSeriesBaseChange R M →ₗ[R⟦X⟧] PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' ⊗[R] M :=
  ((psi a u ξ' M).restrictScalars R⟦X⟧).comp (PowerSeriesFlatness.iota ξ' M)

def th1 : Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R M) →ₗ[R⟦X⟧] PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' ⊗[R] M :=
  Submodule.liftQ _ (th0 a u ξ' M) (Submodule.smul_le.2 fun r hr n _ => by
    rw [LinearMap.mem_ker, LinearMap.map_smul]
    exact span_kill a u ξ' M r hr _)

omit [IsNoetherianRing R] in
theorem th1_mk (m : PowerSeriesModuleOperator.PowerSeriesBaseChange R M) :
    th1 a u ξ' M (Submodule.Quotient.mk m) = psi a u ξ' M (PowerSeriesFlatness.iota ξ' M m) := rfl

omit [IsNoetherianRing R] in
theorem th1_loc : IsLocalizedModule ξ'.primeCompl (th1 a u ξ' M) := by
  have hl := PowerSeriesFlatness.iota_loc ξ' M
  have hz : ∀ m, th1 a u ξ' M m = 0 → ∃ c : ξ'.primeCompl, (c : R⟦X⟧) • m = 0 := by
    intro m hm
    induction m using Submodule.Quotient.induction_on with
    | H m =>
      rw [th1_mk, psi_eq] at hm
      obtain ⟨y, hy⟩ := (rTensor_exact M (PowerSeriesFlatness.exact_mk a u ξ') (PowerSeriesFlatness.mkB_surj a u ξ') _).mp hm
      rw [PowerSeriesFlatness.rTensor_mulLeftPhi] at hy
      obtain ⟨⟨p, s⟩, hs⟩ := IsLocalizedModule.surj ξ'.primeCompl (PowerSeriesFlatness.iota ξ' M) y
      have hs' : (s : R⟦X⟧) • y = PowerSeriesFlatness.iota ξ' M p := by rw [← Submonoid.smul_def]; exact hs
      have h1 : PowerSeriesFlatness.iota ξ' M ((s : R⟦X⟧) • m) = PowerSeriesFlatness.iota ξ' M (PowerSeriesModuleOperator.phi a u • p) := by
        rw [LinearMap.map_smul, LinearMap.map_smul, ← hy, ← hs', PowerSeriesFlatness.phL, algebraMap_smul, smul_comm]
      obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := ξ'.primeCompl) h1
      refine ⟨c * s, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submonoid.coe_mul, mul_smul]
      have hc' : (c : R⟦X⟧) • (s : R⟦X⟧) • m = (c : R⟦X⟧) • PowerSeriesModuleOperator.phi a u • p := hc
      rw [hc']
      exact Submodule.smul_mem _ _ (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  refine ⟨fun s => ?_, fun w => ?_, fun {x y} h => ?_⟩
  · rw [Module.End.isUnit_iff]
    have hu : IsUnit (algebraMap R⟦X⟧ (Localization.AtPrime ξ') s) :=
      IsLocalization.map_units (Localization.AtPrime ξ') s
    have e : ∀ w : PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' ⊗[R] M, algebraMap R⟦X⟧ (Module.End R⟦X⟧ (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' ⊗[R] M)) s w =
        algebraMap R⟦X⟧ (Localization.AtPrime ξ') s • w := fun w => by
      rw [algebraMap_smul]; rfl
    rw [funext e]
    exact hu.smul_bijective
  · obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective M (PowerSeriesFlatness.mkB_surj a u ξ') w
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalizedModule.surj ξ'.primeCompl (PowerSeriesFlatness.iota ξ' M) y
    have hs' : (s : R⟦X⟧) • y = PowerSeriesFlatness.iota ξ' M p := by rw [← Submonoid.smul_def]; exact hs
    refine ⟨⟨Submodule.Quotient.mk p, s⟩, ?_⟩
    show (s : R⟦X⟧) • (PowerSeriesFlatness.mkB a u ξ').rTensor M y = th1 a u ξ' M (Submodule.Quotient.mk p)
    rw [th1_mk, ← hs', LinearMap.map_smul_of_tower, psi_eq]
  · obtain ⟨c, hc⟩ := hz (x - y) (by rw [map_sub, h, sub_self])
    refine ⟨c, ?_⟩
    rw [smul_sub, sub_eq_zero] at hc
    exact hc

omit [IsNoetherianRing R] in
theorem length_eq_length_tensor_powerSeries : lgP ξ' (Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R M)) = length (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' ⊗[R] M) := by
  have := th1_loc a u ξ' M
  unfold lgP
  rw [((IsLocalizedModule.iso ξ'.primeCompl (th1 a u ξ' M)).extendScalarsOfIsLocalization ξ'.primeCompl
    (Localization.AtPrime ξ')).length_eq]
  exact length_eq_of_surjective Ideal.Quotient.mk_surjective

end PcH
end ChangeOfWeight
end
end
section

open PowerSeries Module
open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace LocalizedFiniteLength

theorem len_fin {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B] (J : Ideal B)
    (h : ∀ Q : Ideal B, Q.IsPrime → J ≤ Q → Q = IsLocalRing.maximalIdeal B) : length B (B ⧸ J) < ⊤ := by
  have hd : Ring.KrullDimLE 0 (B ⧸ J) := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    have h1 : I.comap (Ideal.Quotient.mk J) = IsLocalRing.maximalIdeal B :=
      h _ (Ideal.comap_isPrime _ I) fun x hx => by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact I.zero_mem
    have h2 : (I.comap (Ideal.Quotient.mk J)).IsMaximal := h1 ▸ IsLocalRing.maximalIdeal.isMaximal B
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' (Ideal.Quotient.mk J)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective) I h2
  have ha : IsArtinianRing (B ⧸ J) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  rw [length_eq_of_surjective (S := B) (R := B ⧸ J) Ideal.Quotient.mk_surjective, lt_top_iff_ne_top]
  exact length_ne_top

theorem loc_len (R B : Type) [CommRing R] [CommRing B] [Algebra R B] [IsNoetherianRing B] [IsLocalRing B]
    [Module.Flat R B] : ∃ e : ℕ∞, e ≠ 0 ∧
      ((∀ Q : Ideal B, Q.IsPrime → ((IsLocalRing.maximalIdeal B).comap (algebraMap R B)).map (algebraMap R B) ≤ Q →
        IsLocalRing.maximalIdeal B ≤ Q) → e < ⊤) ∧
      ∀ (M : Type) [AddCommGroup M] [Module R M],
        length B (B ⊗[R] M) = lgP ((IsLocalRing.maximalIdeal B).comap (algebraMap R B)) M * e := by
  refine ⟨_, FlatTensorLength.fib_ne_zero (T := R) (IsLocalRing.maximalIdeal B), fun hmin => ?_, fun M _ _ => ?_⟩
  · refine len_fin _ fun Q hQ hJ => le_antisymm (IsLocalRing.le_maximalIdeal hQ.ne_top) ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    refine hmin _ (Ideal.comap_isPrime _ Q) (Ideal.map_le_iff_le_comap.2 fun r hr => ?_)
    have h1 := hJ (Ideal.mem_map_of_mem _ hr)
    rw [IsScalarTower.algebraMap_apply R B] at h1
    exact h1
  · rw [← LocalLengthMaximalIdeal.lengthAtPrime_maximalIdeal_eq_length (B ⊗[R] M), FlatTensorLength.lengthAtPrime_tensor_of_flat_general]

end LocalizedFiniteLength

theorem powerSeriesQuotientLength_holds : T.PowerSeriesQuotientLength := by
  intro R _ _ a u ξ' _ hφ hu
  have hfl : Module.Flat R (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') := PowerSeriesFlatness.flatB a u ξ' hu
  let mk := Ideal.Quotient.mk (Ideal.span {PowerSeriesFlatness.phL a u ξ'})
  have hker : Ideal.span {PowerSeriesFlatness.phL a u ξ'} ≤ IsLocalRing.maximalIdeal (Localization.AtPrime ξ') := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime ξ') ξ' _).2 hφ
  have hnt : Nontrivial (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') := Ideal.Quotient.nontrivial_iff.2 fun h =>
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (h ▸ hker))
  have hloc : IsLocalRing (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') := IsLocalRing.of_surjective' mk Ideal.Quotient.mk_surjective
  let θ : R⟦X⟧ →+* PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ' := mk.comp (algebraMap R⟦X⟧ (Localization.AtPrime ξ'))
  have hθC : ∀ r : R, θ (C r) = algebraMap R (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') r := fun r => rfl
  have hθφ : θ (PowerSeriesModuleOperator.phi a u) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hmk : (IsLocalRing.maximalIdeal (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ')).comap mk =
      IsLocalRing.maximalIdeal (Localization.AtPrime ξ') :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective mk Ideal.Quotient.mk_surjective)
  have hMc : ∀ f, θ f ∈ IsLocalRing.maximalIdeal (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ') ↔ f ∈ ξ' := by
    intro f
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime ξ') ξ' f, ← hmk]
    rfl
  have hc : (IsLocalRing.maximalIdeal (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ')).comap (algebraMap R (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ')) =
      ξ'.comap (C : R →+* R⟦X⟧) := by
    ext r; rw [Ideal.mem_comap, Ideal.mem_comap, ← hθC, hMc]
  obtain ⟨e, he, hfin, hlen⟩ := LocalizedFiniteLength.loc_len R (PowerSeriesFlatness.LocalizedPrincipalQuotient a u ξ')
  refine ⟨e, he, fun hmin => hfin fun Q hQ hJ => ?_, fun M _ _ _ => ?_⟩
  · have hQ1 : Q.comap θ = ξ' := by
      refine hmin _ (Ideal.comap_isPrime θ _) (Ideal.map_le_iff_le_comap.2 fun r hr => ?_) ?_
        fun f hf => (hMc f).1 (IsLocalRing.le_maximalIdeal hQ.ne_top hf)
      · rw [← hc] at hr
        exact hJ (Ideal.mem_map_of_mem _ hr)
      · rw [Ideal.mem_comap, hθφ]; exact Ideal.zero_mem _
    have h1 : IsLocalRing.maximalIdeal (Localization.AtPrime ξ') ≤ Q.comap mk := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      exact hQ1.ge
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact h1 (hmk.le hx)
  · exact (PcH.length_eq_length_tensor_powerSeries a u ξ' M).trans ((hlen M).trans (congrArg (· * e) (CommonAnnihilator₂.lengthAtPrime_congr_prime hc M)))

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthUnderSaturation

theorem ker_mk_comp {G R : Type} [CommRing G] [CommRing R] (π : G →+* R) (Q : Ideal R) :
    RingHom.ker ((Ideal.Quotient.mk Q).comp π) = Q.comap π := by
  ext g
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

def quotEquivG {G R : Type} [CommRing G] [CommRing R] (π : G →+* R) (hπ : Function.Surjective π)
    (Q : Ideal R) (P₀ : Ideal G) (h : Q.comap π = P₀) : G ⧸ P₀ ≃+* R ⧸ Q :=
  (Ideal.quotEquivOfEq (by rw [ker_mk_comp, h])).trans
    (RingHom.quotientKerEquivOfSurjective (f := (Ideal.Quotient.mk Q).comp π)
      (Ideal.Quotient.mk_surjective.comp hπ))

theorem quotEquivG_natCast {G R : Type} [CommRing G] [CommRing R] (π : G →+* R) (hπ : Function.Surjective π)
    (Q : Ideal R) (P₀ : Ideal G) (h : Q.comap π = P₀) (n : ℕ) :
    quotEquivG π hπ Q P₀ h (n : G ⧸ P₀) = (n : R ⧸ Q) := map_natCast _ n

theorem dimEq {G R : Type} [CommRing G] [CommRing R] (p : ℕ) (π : G →+* R) (hπ : Function.Surjective π)
    (P : Ideal (Localization.Away ((p : ℕ) : G))) [P.IsPrime] (Q : Ideal R) [Q.IsPrime]
    (hPQ : Q.comap π = P.comap (algebraMap G _)) :
    ringKrullDim (Localization.Away ((p : ℕ) : G) ⧸ P) = ringKrullDim (Localization.Away ((p : ℕ) : R ⧸ Q)) := by
  let P₀ : Ideal G := P.comap (algebraMap G (Localization.Away ((p : ℕ) : G)))
  letI : Algebra (G ⧸ P₀) (Localization.Away ((p : ℕ) : G) ⧸ P) :=
    (Ideal.quotientMap P (algebraMap G (Localization.Away ((p : ℕ) : G))) le_rfl).toAlgebra
  haveI hL : IsLocalization ((Submonoid.powers ((p : ℕ) : G)).map (Ideal.Quotient.mk P₀))
      (Localization.Away ((p : ℕ) : G) ⧸ P) :=
    IsLocalization.of_surjective (Submonoid.powers ((p : ℕ) : G)) (Localization.Away ((p : ℕ) : G))
      (Ideal.Quotient.mk P₀) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
      (RingHom.ext fun _ => rfl)
      (by rw [Ideal.mk_ker, Ideal.mk_ker, IsLocalization.map_under (Submonoid.powers ((p : ℕ) : G))])
  let e := quotEquivG π hπ Q P₀ hPQ
  have H : ((Submonoid.powers ((p : ℕ) : G)).map (Ideal.Quotient.mk P₀)).map e.toMonoidHom =
      Submonoid.powers ((p : ℕ) : R ⧸ Q) := by
    rw [Submonoid.map_powers, Submonoid.map_powers, map_natCast]
    congr 1
    exact quotEquivG_natCast π hπ Q P₀ hPQ p
  exact ringKrullDim_eq_of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.Away ((p : ℕ) : G) ⧸ P)
      (Localization.Away ((p : ℕ) : R ⧸ Q)) e H)

end LengthUnderSaturation
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem lengthTransferUpToTorsion_holds : T.LengthTransferUpToTorsion := by
  intro G R _ _ p π K N _ _ _ _ κ hπ hκ hker hsurj P _ Q _ hPQ
  exact LengthUnderSaturation.lengthAtPrime_localizationAway_eq_of_comap_eq p π K N κ hπ hκ hker hsurj P Q hPQ

theorem dimensionTransferUpToTorsion_holds : T.DimensionTransferUpToTorsion := by
  intro G R _ _ p π hπ P _ Q _ hPQ
  exact LengthUnderSaturation.dimEq p π hπ P Q hPQ

end ChangeOfWeight
end
end
section

open Polynomial

noncomputable section
namespace ChangeOfWeight
namespace TorsionLatticeAction

theorem rhoEx {H K : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, CommRing (K n)] [∀ n, Algebra (K n) (H n)]
    (y : ∀ n, H n) (hg : ∀ n, Algebra.adjoin (K n) {y n} = ⊤) {R : Type} [CommRing R] (π : (∀ n, H n) →+* R)
    (hπ : Function.Surjective π) (hy : π y = 0) (κ : ℕ → ℕ)
    (hz : ∀ i (g : ∀ n, H n), (∀ n, i ≤ κ n → g n = 0) → π g = 0)
    (huniq : ∀ c : ℕ → ∀ n, H n, (∀ i n, ∃ k : K n, c i n = algebraMap (K n) (H n) k) →
      (∀ k, ∃ r, 0 = ∑ i ∈ Finset.range k, c i * y ^ i + y ^ k * r) → ∀ i, π (c i) = 0) :
    ∃ (ρ : (∀ n, H n) →+* PowerSeries R) (cf : ℕ → (∀ n, H n) → ∀ n, H n), Function.Surjective ρ ∧
      (∀ g : ∀ n, H n, (∀ n, ∃ k : K n, g n = algebraMap (K n) (H n) k) → ρ g = PowerSeries.C (π g)) ∧
      ρ y = PowerSeries.X ∧ (∀ g, PowerSeries.constantCoeff (ρ g) = π g) ∧
      (∀ i g n, ∃ k : K n, cf i g n = algebraMap (K n) (H n) k) ∧
      (∀ g i, PowerSeries.coeff i (ρ g) = π (cf i g)) ∧
      ∀ g k, ∃ r, g = ∑ i ∈ Finset.range k, cf i g * y ^ i + y ^ k * r := by
  let y' : ∀ n, (K n)[X] := fun _ => X
  have ht' : ∀ n, Transcendental (K n) (y' n) := fun n => Polynomial.transcendental_X (K n)
  have hg' : ∀ n, Algebra.adjoin (K n) {y' n} = ⊤ := fun n => Polynomial.adjoin_X
  let ev : (∀ n, (K n)[X]) →+* (∀ n, H n) :=
    RingHom.pi fun n => (aeval (y n) : (K n)[X] →ₐ[K n] H n).toRingHom.comp (Pi.evalRingHom (fun n => (K n)[X]) n)
  have hev : ∀ g n, ev g n = aeval (y n) (g n) := fun _ _ => rfl
  have hevs : Function.Surjective ev := by
    intro g
    have h : ∀ n, ∃ P : (K n)[X], aeval (y n) P = g n := fun n => by
      have hm : g n ∈ Algebra.adjoin (K n) {y n} := by rw [hg n]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
      exact hm
    choose P hP using h
    exact ⟨P, funext hP⟩
  have hevy : ev y' = y := funext fun n => by rw [hev]; exact aeval_X _
  have hyc : ∀ i g n, ∃ k : K n, ev (ScaledCohomologyLattices.yc y' ht' hg' i g) n = algebraMap (K n) (H n) k := fun i g n =>
    ⟨_, by rw [hev]; exact AlgHom.commutes _ _⟩
  have htr : ∀ g k, ∃ r, ev g = ∑ i ∈ Finset.range k, ev (ScaledCohomologyLattices.yc y' ht' hg' i g) * y ^ i + y ^ k * r := by
    intro g k
    obtain ⟨r, hr⟩ := ScaledCohomologyLattices.trunc_g y' ht' hg' g k
    refine ⟨ev r, ?_⟩
    conv_lhs => rw [hr]
    simp only [map_add, map_sum, map_mul, map_pow, hevy]
  have hy' : (π.comp ev) y' = 0 := by rw [RingHom.comp_apply, hevy, hy]
  have hker : RingHom.ker ev ≤ RingHom.ker (ScaledCohomologyLattices.rho y' ht' hg' (π.comp ev)) := by
    intro g h
    rw [RingHom.mem_ker] at h ⊢
    ext i
    rw [ScaledCohomologyLattices.rho_coeff, map_zero]
    exact huniq (fun i => ev (ScaledCohomologyLattices.yc y' ht' hg' i g)) (fun i n => hyc i g n) (fun k => h ▸ htr g k) i
  obtain ⟨ρ, hρ⟩ := CommonAnnihilator₂.lift_pt ev hevs _ hker
  have hρg : ∀ g, ρ (ev g) = ScaledCohomologyLattices.rho y' ht' hg' (π.comp ev) g := fun g => by rw [← hρ]; rfl
  refine ⟨ρ, fun i g => ev (ScaledCohomologyLattices.yc y' ht' hg' i (Function.surjInv hevs g)), fun F => ?_, fun g h => ?_, ?_,
    fun g => ?_, fun i g n => hyc i _ n, fun g i => ?_, fun g k => ?_⟩
  · obtain ⟨g, hg⟩ := ScaledCohomologyLattices.rho_surj y' ht' hg' (π.comp ev) (hπ.comp hevs) hy' κ
      (fun i g h => hz i _ fun n hn => by rw [hev, h n hn, map_zero]) F
    exact ⟨ev g, by rw [hρg, hg]⟩
  · choose k hk using h
    have e : ev (fun n => algebraMap (K n) (K n)[X] (k n)) = g := funext fun n => by
      rw [hev, hk]; exact AlgHom.commutes _ _
    rw [← e, hρg, ScaledCohomologyLattices.rho_C y' ht' hg' (π.comp ev) _ k fun _ => rfl]; rfl
  · rw [← hevy, hρg, ScaledCohomologyLattices.rho_y]
  · obtain ⟨g, rfl⟩ := hevs g
    rw [hρg, ScaledCohomologyLattices.rho_const y' ht' hg' _ hy']; rfl
  · conv_lhs => rw [← Function.surjInv_eq hevs g]
    rw [hρg, ScaledCohomologyLattices.rho_coeff]; rfl
  · have := htr (Function.surjInv hevs g) k
    rwa [Function.surjInv_eq hevs g] at this

end TorsionLatticeAction
end ChangeOfWeight
end
end
