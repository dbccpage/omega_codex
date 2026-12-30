import Gln.Reciprocity.RegularWeight.Families.Patching.CommonAnnihilators
import Gln.Reciprocity.RegularWeight.Families.Patching.PowerSeriesFlatness
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
section

open PowerSeries
open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace PowerSeriesBoundedTorsion

variable {R : Type} [CommRing R] [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]

def cf : PowerSeriesModuleOperator.PowerSeriesBaseChange R M ≃ₗ[R] (ℕ → M) := (TensorProduct.comm R R⟦X⟧ M) ≪≫ₗ PowerSeriesQuotientDimension.psTens R M

theorem cf_tmul_eq_coeff_smul (g : R⟦X⟧) (x : M) (m : ℕ) : cf M (g ⊗ₜ x) m = coeff m g • x := by
  simp [cf, PowerSeriesQuotientDimension.psTens_tmul]

theorem cf_C_smul (c : R) (f : PowerSeriesModuleOperator.PowerSeriesBaseChange R M) (m : ℕ) : cf M ((C c : R⟦X⟧) • f) m = c • cf M f m := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul g x => rw [TensorProduct.smul_tmul', smul_eq_mul, cf_tmul_eq_coeff_smul, cf_tmul_eq_coeff_smul, coeff_C_mul, mul_smul]
  | add f g hf hg => rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hf, hg, smul_add]

theorem moduleCoeff_X_smul (f : PowerSeriesModuleOperator.PowerSeriesBaseChange R M) (m : ℕ) :
    cf M ((X : R⟦X⟧) • f) m = if m = 0 then 0 else cf M f (m - 1) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul g x =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, cf_tmul_eq_coeff_smul, cf_tmul_eq_coeff_smul]
    rcases m with _ | m
    · simp
    · simp [coeff_succ_X_mul]
  | add f g hf hg =>
    rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hf, hg]
    split_ifs <;> simp

theorem moduleCoeff_phi_smul (a u : R) (f : PowerSeriesModuleOperator.PowerSeriesBaseChange R M) (m : ℕ) :
    cf M (PowerSeriesModuleOperator.phi a u • f) m = a • cf M f m - u • (if m = 0 then 0 else cf M f (m - 1)) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul g x =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, cf_tmul_eq_coeff_smul, cf_tmul_eq_coeff_smul, PowerSeriesModuleOperator.phi, sub_mul, map_sub, coeff_C_mul,
      mul_assoc, coeff_C_mul, sub_smul, mul_smul, mul_smul]
    rcases m with _ | m
    · simp
    · simp [coeff_succ_X_mul, cf_tmul_eq_coeff_smul]
  | add f g hf hg =>
    rw [smul_add, map_add, Pi.add_apply, hf, hg, map_add, Pi.add_apply, Pi.add_apply]
    split_ifs <;> simp [smul_add] <;> abel

omit [IsNoetherianRing R] [Module.Finite R M] in
theorem ker_stab [IsNoetherian R M] (a : R) : ∃ N : ℕ, ∀ k, ∀ v : M, a ^ k • v = 0 → a ^ N • v = 0 := by
  let F : ℕ →o Submodule R M := ⟨fun k => LinearMap.ker (LinearMap.lsmul R M (a ^ k)), fun i j hij v hv => by
    simp only [LinearMap.mem_ker, LinearMap.lsmul_apply] at hv ⊢
    rw [← Nat.add_sub_cancel' hij, pow_add, mul_comm, mul_smul, hv, smul_zero]⟩
  have mem : ∀ k v, v ∈ F k ↔ a ^ k • v = 0 := fun k v => by
    change v ∈ LinearMap.ker (LinearMap.lsmul R M (a ^ k)) ↔ _
    simp
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  refine ⟨N, fun k v hv => ?_⟩
  rcases le_total k N with h | h
  · exact (mem N v).mp (F.monotone h ((mem k v).mpr hv))
  · have : v ∈ F k := (mem k v).mpr hv
    rw [← hN k h] at this
    exact (mem N v).mp this

theorem tor (a u : R) : ∃ N : ℕ, ∀ f : PowerSeriesModuleOperator.PowerSeriesBaseChange R M, PowerSeriesModuleOperator.phi a u • f = 0 → (C u ^ N : R⟦X⟧) • f = 0 := by
  obtain ⟨N, hN⟩ := ker_stab M a
  refine ⟨N, fun f hf => ?_⟩
  set g := cf M f with hg
  have hm : ∀ m, a • g m - u • (if m = 0 then 0 else g (m - 1)) = 0 := by
    intro m
    have := congrFun (congrArg (cf M) hf) m
    rw [moduleCoeff_phi_smul] at this
    simpa using this
  have h0 : a • g 0 = 0 := by simpa using hm 0
  have hs : ∀ m, a • g (m + 1) = u • g m := fun m => by
    have := hm (m + 1); simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
    exact sub_eq_zero.mp this
  have key : ∀ k m, a ^ k • g (m + k) = u ^ k • g m := by
    intro k; induction k with
    | zero => intro m; simp
    | succ k ih => intro m
                   rw [pow_succ, mul_smul, ← add_assoc, hs, smul_comm, ih, ← mul_smul, ← pow_succ']
  have kill : ∀ m, a ^ (m + 1) • g m = 0 := fun m => by
    have := key m 0; rw [zero_add] at this
    rw [pow_succ', mul_smul, this, smul_comm, h0, smul_zero]
  apply (cf M).injective
  funext m
  rw [← map_pow, cf_C_smul, map_zero, Pi.zero_apply, ← key N m]
  exact hN _ _ (kill (m + N))

end PowerSeriesBoundedTorsion

theorem powerSeries_torsion_holds : T.PowerSeriesBoundedTorsion₂ := fun _ _ _ a u M _ _ _ => PowerSeriesBoundedTorsion.tor M a u

end ChangeOfWeight
end
end
section

open PowerSeries
open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace PowerSeriesFlatness

variable {R : Type} [CommRing R] [IsNoetherianRing R] (a u : R) (ξ' : Ideal R⟦X⟧) [ξ'.IsPrime]

def phL : Localization.AtPrime ξ' := algebraMap R⟦X⟧ (Localization.AtPrime ξ') (PowerSeriesModuleOperator.phi a u)

abbrev LocalizedPrincipalQuotient : Type := Localization.AtPrime ξ' ⧸ Ideal.span {phL a u ξ'}

def iota (N : Type) [AddCommGroup N] [Module R N] :
    R⟦X⟧ ⊗[R] N →ₗ[R⟦X⟧] Localization.AtPrime ξ' ⊗[R] N :=
  TensorProduct.AlgebraTensorModule.map (Algebra.linearMap R⟦X⟧ (Localization.AtPrime ξ')) LinearMap.id

omit [IsNoetherianRing R] in
theorem iota_loc (N : Type) [AddCommGroup N] [Module R N] :
    IsLocalizedModule ξ'.primeCompl (iota ξ' N) := by
  rw [isLocalizedModule_iff_isBaseChange ξ'.primeCompl (Localization.AtPrime ξ')]
  refine IsBaseChange.of_comp (TensorProduct.isBaseChange R N R⟦X⟧) ?_
  have h := TensorProduct.isBaseChange R N (Localization.AtPrime ξ')
  convert h using 1
  ext n
  simp [iota]

omit [IsNoetherianRing R] in
theorem unit_kill {P : Type} [AddCommGroup P] [Module (Localization.AtPrime ξ') P] (w : R⟦X⟧) (hw : w ∉ ξ')
    (y : P) (h : algebraMap R⟦X⟧ (Localization.AtPrime ξ') w • y = 0) : y = 0 := by
  have hu : IsUnit (algebraMap R⟦X⟧ (Localization.AtPrime ξ') w) :=
    IsLocalization.map_units (Localization.AtPrime ξ') (⟨w, hw⟩ : ξ'.primeCompl)
  rw [← one_smul (Localization.AtPrime ξ') y, ← hu.unit.inv_mul, mul_smul, IsUnit.unit_spec, h, smul_zero]

theorem phi_inj (hu : (C u : R⟦X⟧) ∉ ξ') (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (y : Localization.AtPrime ξ' ⊗[R] N) (h : phL a u ξ' • y = 0) : y = 0 := by
  have hl := iota_loc ξ' N
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalizedModule.surj ξ'.primeCompl (iota ξ' N) y
  have hs' : (s : R⟦X⟧) • y = iota ξ' N p := by rw [← Submonoid.smul_def]; exact hs
  have hφ : PowerSeriesModuleOperator.phi a u • y = 0 := by
    rw [← algebraMap_smul (Localization.AtPrime ξ') (PowerSeriesModuleOperator.phi a u) y]; exact h
  have h1 : iota ξ' N (PowerSeriesModuleOperator.phi a u • p) = iota ξ' N 0 := by
    rw [LinearMap.map_smul, ← hs', smul_comm, hφ, smul_zero, map_zero]
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := ξ'.primeCompl) h1
  rw [smul_zero, Submonoid.smul_def, smul_comm] at ht
  obtain ⟨Nn, hN⟩ := PowerSeriesBoundedTorsion.tor N a u
  have h2 := hN _ ht
  have h3 : iota ξ' N (((C u : R⟦X⟧) ^ Nn * (t : R⟦X⟧)) • p) = 0 := by rw [mul_smul, h2, map_zero]
  rw [LinearMap.map_smul, ← hs', smul_smul] at h3
  have hw : (C u : R⟦X⟧) ^ Nn * (t : R⟦X⟧) * (s : R⟦X⟧) ∉ ξ' := by
    intro hm
    rcases (‹ξ'.IsPrime›).mem_or_mem hm with hm | hm
    · rcases (‹ξ'.IsPrime›).mem_or_mem hm with hm | hm
      · exact hu ((‹ξ'.IsPrime›).mem_of_pow_mem _ hm)
      · exact t.2 hm
    · exact s.2 hm
  refine unit_kill ξ' _ hw y ?_
  rw [algebraMap_smul]
  exact h3

theorem flat_localization_atPrime : Module.Flat R (Localization.AtPrime ξ') := by
  have : Module.Flat R R⟦X⟧ := PowerSeriesQuotientDimension.psFlatR R
  have : Module.Flat R⟦X⟧ (Localization.AtPrime ξ') := IsLocalization.flat _ ξ'.primeCompl
  exact Module.Flat.trans R R⟦X⟧ _

def mkB : Localization.AtPrime ξ' →ₗ[R] LocalizedPrincipalQuotient a u ξ' :=
  (Ideal.Quotient.mkₐ R (Ideal.span {phL a u ξ'})).toLinearMap
def mulLeftPhi : Localization.AtPrime ξ' →ₗ[R] Localization.AtPrime ξ' := LinearMap.mulLeft R (phL a u ξ')

omit [IsNoetherianRing R] in
theorem exact_mk : Function.Exact (mulLeftPhi a u ξ') (mkB a u ξ') := by
  intro y
  simp only [mkB, mulLeftPhi, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton', Set.mem_range, LinearMap.mulLeft_apply]
  simp only [mul_comm]

omit [IsNoetherianRing R] in
theorem mkB_surj : Function.Surjective (mkB a u ξ') := Ideal.Quotient.mk_surjective

omit [IsNoetherianRing R] in
theorem rTensor_mulLeftPhi (N : Type) [AddCommGroup N] [Module R N] (y : Localization.AtPrime ξ' ⊗[R] N) :
    (mulLeftPhi a u ξ').rTensor N y = phL a u ξ' • y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul l n => simp [mulLeftPhi, TensorProduct.smul_tmul']
  | add x z hx hz => simp [hx, hz]

omit [IsNoetherianRing R] in
theorem lTensor_smul_localization {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] (f : N →ₗ[R] N')
    (c : Localization.AtPrime ξ') (y : Localization.AtPrime ξ' ⊗[R] N) :
    f.lTensor (Localization.AtPrime ξ') (c • y) = c • f.lTensor (Localization.AtPrime ξ') y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul l n => simp [TensorProduct.smul_tmul']
  | add x z hx hz => simp [smul_add, hx, hz]

theorem flatB (hu : (C u : R⟦X⟧) ∉ ξ') : Module.Flat R (LocalizedPrincipalQuotient a u ξ') := by
  have fL := flat_localization_atPrime ξ'
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective I (mkB_surj a u ξ') w
  have hcomm : (mkB a u ξ').rTensor R (I.subtype.lTensor (Localization.AtPrime ξ') x) =
      I.subtype.lTensor (LocalizedPrincipalQuotient a u ξ') ((mkB a u ξ').rTensor I x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  rw [← hcomm] at hw
  obtain ⟨y, hy⟩ := (_root_.rTensor_exact R (exact_mk a u ξ') (mkB_surj a u ξ') _).mp hw
  rw [rTensor_mulLeftPhi] at hy
  have hexI := _root_.lTensor_exact (Localization.AtPrime ξ') (LinearMap.exact_subtype_mkQ I)
    (Submodule.mkQ_surjective I)
  have hq : I.mkQ.lTensor (Localization.AtPrime ξ') y = 0 := by
    apply phi_inj a u ξ' hu (R ⧸ I)
    rw [← lTensor_smul_localization, hy]
    exact hexI.apply_apply_eq_zero x
  obtain ⟨z, hz⟩ := (hexI y).mp hq
  have hx : x = phL a u ξ' • z := by
    apply Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype
    rw [lTensor_smul_localization, hz, hy]
  rw [hx, ← rTensor_mulLeftPhi]
  exact (_root_.rTensor_exact I (exact_mk a u ξ') (mkB_surj a u ξ')).apply_apply_eq_zero z

end PowerSeriesFlatness
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PowerSeries

noncomputable section
namespace ChangeOfWeight.PowerSeriesPointEvaluation

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem vals (fd : FiniteDimensional ℚ_[l] E) (A' : CompleteNoetherianLocalAlgebra E) (R : Type) [CommRing R] [Algebra A'.R R]
    [Module.Finite A'.R R] (z : R →+* Ql l)
    (hO : ∀ o : OE E, z (algebraMap A'.R R (algebraMap (OE E) A'.R o)) = (o : Ql l)) :
    ∃ (K : IntermediateField ℚ_[l] (Ql l)) (C : ℝ), FiniteDimensional ℚ_[l] K ∧ ∀ r, z r ∈ K ∧ ‖z r‖ ≤ C := by
  classical
  let y : A'.R →ₐ[OE E] Ql l :=
    { toRingHom := z.comp (algebraMap A'.R R)
      commutes' := fun o => hO o }
  have hfin : Module.Finite (OE E) y.range := PolarisedDeformation.ca1.fin_pt fd A' y
  obtain ⟨sA, hsA⟩ := hfin.fg_top
  obtain ⟨sR, hsR⟩ := (inferInstance : Module.Finite A'.R R).fg_top
  let T : Finset (Ql l) := Finset.image (fun g : y.range => (g : Ql l)) sA ∪ Finset.image z sR
  let K : IntermediateField ℚ_[l] (Ql l) := E ⊔ IntermediateField.adjoin ℚ_[l] (T : Set (Ql l))
  have hTK : ∀ x ∈ T, x ∈ K := fun x hx =>
    (le_sup_right : IntermediateField.adjoin ℚ_[l] (T : Set (Ql l)) ≤ K) (IntermediateField.subset_adjoin _ _ hx)
  have hEK : ∀ x ∈ E, x ∈ K := fun x hx => (le_sup_left : E ≤ K) hx
  have hfd : FiniteDimensional ℚ_[l] K := by
    have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (T : Set (Ql l))) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact IntermediateField.finiteDimensional_sup _ _
  have hrange : ∀ x : y.range, (x : Ql l) ∈ K := by
    intro x
    have hx : x ∈ Submodule.span (OE E) (sA : Set y.range) := hsA ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact hTK _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx)))
    | zero => exact K.zero_mem
    | add x x' _ _ h h' => exact K.add_mem h h'
    | smul o x _ h =>
      have e : ((o • x : y.range) : Ql l) = (o : Ql l) * (x : Ql l) := by
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        rfl
      rw [e]
      exact K.mul_mem (hEK _ (mem_coefficientRing_iff.1 o.2).1) h
  have hy : ∀ c : A'.R, y c ∈ K := fun c => hrange ⟨y c, y.mem_range_self c⟩
  let Cb : ℝ := ∑ s ∈ sR, ‖z s‖
  have hC : 0 ≤ Cb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have main : ∀ r : R, z r ∈ K ∧ ‖z r‖ ≤ Cb := by
    intro r
    have hr : r ∈ Submodule.span A'.R (sR : Set R) := hsR ▸ Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem x hx => exact ⟨hTK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))),
        Finset.single_le_sum (f := fun s => ‖z s‖) (fun _ _ => norm_nonneg _) (Finset.mem_coe.1 hx)⟩
    | zero => exact ⟨by simp, by simpa using hC⟩
    | add x x' _ _ h h' =>
      rw [map_add]
      exact ⟨K.add_mem h.1 h'.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.2 h'.2)⟩
    | smul c x _ h =>
      have e : z (c • x) = y c * z x := by
        rw [Algebra.smul_def, map_mul]
        rfl
      rw [e]
      refine ⟨K.mul_mem (hy c) h.1, ?_⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pt_le A' y c)).trans h.2
  exact ⟨K, Cb, hfd, main⟩

end ChangeOfWeight.PowerSeriesPointEvaluation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PowerSeries

noncomputable section

theorem ChangeOfWeight.powerSeries_point_holds : ChangeOfWeight.T.PowerSeriesPointExtension₂ := by
  intro l _ E A' R _ _ _ a u z fd hO hu hw
  obtain ⟨K, Cb, hfd, hK⟩ := ChangeOfWeight.PowerSeriesPointEvaluation.vals fd A' R z hO
  have : FiniteDimensional ℚ_[l] K.toSubalgebra.toSubmodule := hfd
  have hc : IsComplete ((K.toSubalgebra.toSubmodule : Submodule ℚ_[l] (Ql l)) : Set (Ql l)) :=
    Submodule.complete_of_finiteDimensional _
  have : CompleteSpace K := hc.completeSpace_coe
  let φ : R →+* K := z.codRestrict K fun r => (hK r).1
  have hφ : ∀ r, ‖φ r‖ ≤ Cb := fun r => (hK r).2
  let wK : K := φ a / φ u
  have hwK : ‖wK‖ < 1 := by
    change ‖((φ a / φ u : K) : Ql l)‖ < 1
    simpa [φ] using hw
  refine ⟨(K.val : K →+* Ql l).comp (ChangeOfWeight.PowerSeriesPointEvaluation.tsumEvalRingHom φ Cb hφ wK hwK), ?_, ?_⟩
  · rw [RingHom.comp_assoc, ChangeOfWeight.PowerSeriesPointEvaluation.tsumEvalRingHom_comp_C]
    ext r
    rfl
  · rw [RingHom.comp_apply, ChangeOfWeight.PowerSeriesPointEvaluation.tsumEvalRingHom_X]
    simp [wK, φ]

end
end
