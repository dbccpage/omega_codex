import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.InducedFunctionInclusion
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.ShiftedKernel
import Gln.Reciprocity.RegularWeight.Families.Patching.GeneratingSets
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IntegralCentralShift

theorem diag_mul {K : Type} [Field K] (m : ℕ) (x : Kˣ) (M : Matrix (Fin m) (Fin m) K) :
    ((diagonalUnitGL m (fun _ => x) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * M = (x : K) • M := by
  ext a b
  simp [diagonalUnitGL, Matrix.diagonal_mul]

theorem dpow_mul {K : Type} [Field K] (m : ℕ) (x : Kˣ) (k : ℕ) (M : Matrix (Fin m) (Fin m) K) :
    (((diagonalUnitGL m (fun _ => x)) ^ k : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * M = ((x : K) ^ k) • M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Units.val_mul, Matrix.mul_assoc, ih, Matrix.mul_smul, diag_mul, smul_smul]
    congr 1
    ring

theorem integral_of_mem_iwahoriSubgroup {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) :
    hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K) := hg.1.1

theorem shiftEx (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
    (K Gp' : Type) [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
    (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (Mo : Submonoid 𝔇.Gp)
    (hMo : ∀ g : 𝔇.Gp, hasIntegralEntries₂ L m ((ι g).1 : Matrix (Fin m) (Fin m) K) → (ι g).2 ∈ IwG' → g ∈ Mo)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) :
    ∃ k : ℕ, ∀ g, FinitelySupportedKernelOperator.extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → FinitelySupportedKernelOperator.centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo := by
  obtain ⟨_, S, hS⟩ := hκ
  choose af haf using fun s : GL (Fin m) K => IwahoriDoubleCosetFiniteness.exists_pow_smul_matrix_integral L (s : Matrix (Fin m) (Fin m) K)
  refine ⟨S.sup af, fun g hg => ?_⟩
  unfold FinitelySupportedKernelOperator.extendedKernel at hg
  split_ifs at hg with h2
  swap
  · exact absurd rfl hg
  obtain ⟨s, hs, a, ha, b, hb, he⟩ := hS _ hg
  have e1 : ι (FinitelySupportedKernelOperator.centralUniformizerElement 𝔇 L m ι ^ S.sup af * g) =
      ((diagonalUnitGL m (fun _ => L.ϖ)) ^ S.sup af * (ι g).1, (ι g).2) := by
    rw [map_mul, map_pow, FinitelySupportedKernelOperator.centralUniformizerElement, MulEquiv.apply_symm_apply]
    ext1
    · rfl
    · simp
  apply hMo
  · rw [e1, Units.val_mul, dpow_mul, he]
    show hasIntegralEntries₂ L m (((L.ϖ : K) ^ S.sup af) • ((a : Matrix (Fin m) (Fin m) K) * (s : Matrix (Fin m) (Fin m) K) *
      (b : Matrix (Fin m) (Fin m) K)))
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    exact hasIntegralEntries_mul₂ L m (hasIntegralEntries_mul₂ L m (integral_of_mem_iwahoriSubgroup L m ha) (haf s _ (Finset.le_sup hs))) (integral_of_mem_iwahoriSubgroup L m hb)
  · rw [e1]; exact h2

end IntegralCentralShift
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator
namespace Q

theorem qShiftExHolds : QShiftEx := fun A Δ Tp _ _ _ U 𝔇 K Gp' _ _ L m IwG' ι Mo hMo κ hκ =>
  IntegralCentralShift.shiftEx A Δ Tp U 𝔇 K Gp' L m IwG' ι Mo hMo κ hκ

theorem qTorsHolds : KernelUniformTorsionBound := fun A _ p K _ L m κ hκ h0 => IntegralCentralShift.tors A p K L m κ hκ h0

theorem qNumHolds : KernelCommonDenominator := fun A _ p K _ L m f hf => IntegralCentralShift.exists_pow_mul_integral₂ A p K L m f hf

theorem qLinApHolds : QLinAp := fun A Δ Tp _ _ _ U 𝔇 p V j F hF r y => IntegralCentralShift.linAp A Δ Tp U 𝔇 p V j F hF r y

end Q
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace ClassIndicatorHecke
open FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (nv : Tp → A) (t : Tp)

theorem shiftedActionKernel_classIndicator (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ')
    (hinj : Function.Injective 𝔇.emb) {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) 1 = nv t • psT 𝔇 V t W := by
  funext y
  rw [shiftedActionKernel_refl_apply, Pi.smul_apply]
  by_cases h : InCls 𝔇 t y
  · obtain ⟨δ, hδ, rfl⟩ := h
    have hm : (1 : 𝔇.Gp) * 𝔇.emb δ ∈ Mo := by rw [one_mul]; exact (hρ δ).1
    have h1 : classIndicator₂ 𝔇 t (𝔇.emb δ) = (1 : A) := if_pos ⟨δ, hδ, rfl⟩
    rw [dif_pos hm, h1, one_smul, classActionKernel_emb hinj δ hδ]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    have e : (⟨_, hm⟩ : Mo) = ⟨_, (hρ δ).1⟩ := Subtype.ext (by simp)
    rw [e]
    show Submodule.Quotient.mk (p := W.1) (ρ ⟨_, (hρ δ).1⟩ v) = nv t • Submodule.Quotient.mk (p := W.1) (V.act δ v)
    rw [rho_emb 𝔇 V Mo ρ nv hρ δ, hδ]
    rfl
  · have h1 : classIndicator₂ 𝔇 t y = (0 : A) := if_neg h
    have h2 : psT 𝔇 V t W y = 0 := dif_neg h
    rw [h2, smul_zero, h1]
    split_ifs <;> simp

theorem admissibleKernel_classIndicator (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ')
    (hinj : Function.Injective 𝔇.emb)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) : IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) 1 := by
  have e := shiftedActionKernel_classIndicator 𝔇 V Mo ρ nv t hρ hinj hW
  refine ⟨fun k k' g hk hk' => ?_, (classActionKernel_finite_support (W := W) (V := V) hfin).subset fun x hx h0 => hx ?_⟩
  · rw [e, Pi.smul_apply, Pi.smul_apply, classActionKernel_biequivariant hinj hCls k k' g hk hk']
    ext v
    simp
  · rw [e, Pi.smul_apply, h0, smul_zero]

theorem kernelHeckeOperator_classIndicator (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ')
    (hinj : Function.Injective 𝔇.emb)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (n j : ℕ) (v) :
    IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) 1 n j v = (𝔇.s n (nv t) * 𝔇.ut n t) • v := by
  have ok := admissibleKernel_classIndicator 𝔇 V Mo ρ nv t hρ hinj hCls hfin hW
  rw [kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ ok]
  have e := shiftedActionKernel_classIndicator 𝔇 V Mo ρ nv t hρ hinj hW
  rw [IwahoriHeckeAction.heckeOperator_congr 𝔇 n _ _ _ _ ok.1 ok.2 (by rw [← e]; exact ok.1) (by rw [← e]; exact ok.2) e,
    𝔇.hk_smul n _ _ _ (classActionKernel_biequivariant hinj hCls) (classActionKernel_finite_support hfin) (nv t) _ _ j v, hk_psT_eq_ut_smul hinj hCls hfin, mul_smul]

end
end ClassIndicatorHecke
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace ClassIndicatorHecke
open FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (nv : Tp → A) (t : Tp)

theorem kernelHeckeOperator_extendedKernel_comp_classIndicator (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite) (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1) (hinj : Function.Injective 𝔇.emb) (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (hIw : ∀ δ', 𝔇.cls δ' = t → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (k : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (n j : ℕ) (v) :
    IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (kernelTimesClassIndicator 𝔇 m ι t κ) (centralUniformizerElement 𝔇 L m ι ^ k) n j v = IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) n j (IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) (1) n j v) := by
  have o₁ := okK 𝔇 L m IwG' ι V Mo ρ nv hI hD hρ hnv κ hκ _ (zG_pow_mul_comm 𝔇 L m ι k) hW
  have o₂ := admissibleKernel_classIndicator 𝔇 V Mo ρ nv t hρ hinj hCls hfin hW
  have o₃ := okK_kernel_central_shift 𝔇 L m IwG' ι V Mo ρ nv t hI hD hρ hnv hCls hfin κ hκ _ (zG_pow_mul_comm 𝔇 L m ι k) hW
  rw [kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₁, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₂, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₃]
  exact 𝔇.hk_conv n _ _ _ _ _ _ o₁.1 o₁.2 o₂.1 o₂.2 o₃.1 o₃.2
    (convolution_extendedKernel_classIndicator 𝔇 L m IwG' ι V Mo ρ nv t hI hρ hCls hIw κ hκ k hv hW) j v

theorem kernelHeckeOperator_classIndicator_comp_extendedKernel (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite) (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1) (hinj : Function.Injective 𝔇.emb) (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (hIw : ∀ δ', 𝔇.cls δ' = t → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (k : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (n j : ℕ) (v) :
    IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (kernelTimesClassIndicator 𝔇 m ι t κ) (centralUniformizerElement 𝔇 L m ι ^ k) n j v = IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) (1) n j (IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) n j v) := by
  have o₁ := okK 𝔇 L m IwG' ι V Mo ρ nv hI hD hρ hnv κ hκ _ (zG_pow_mul_comm 𝔇 L m ι k) hW
  have o₂ := admissibleKernel_classIndicator 𝔇 V Mo ρ nv t hρ hinj hCls hfin hW
  have o₃ := okK_kernel_central_shift 𝔇 L m IwG' ι V Mo ρ nv t hI hD hρ hnv hCls hfin κ hκ _ (zG_pow_mul_comm 𝔇 L m ι k) hW
  rw [kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₁, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₂, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₃]
  exact 𝔇.hk_conv n _ _ _ _ _ _ o₂.1 o₂.2 o₁.1 o₁.2 o₃.1 o₃.2
    (convolution_classIndicator_extendedKernel 𝔇 L m IwG' ι V Mo ρ nv t hI hρ hCls hIw κ hκ k hv hW) j v

end
end ClassIndicatorHecke

namespace FinitelySupportedKernelOperator
namespace Q

theorem qCommHolds : KernelOperatorCommutesHecke := by
  intro A Δ Tp _ _ _ U 𝔇 K Gp' _ _ L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv hinj hCls t' hIw hfin κ hκ k hv x
  have oI := fun i => ClassIndicatorHecke.admissibleKernel_classIndicator 𝔇 V Mo ρ nv t' hρ hinj hCls hfin (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  have oK := shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ hκ k
  have o3 := fun i => ClassIndicatorHecke.okK_kernel_central_shift 𝔇 L m IwG' ι V Mo ρ nv t' hI hD hρ hnv hCls hfin κ hκ _
    (zG_pow_mul_comm 𝔇 L m ι k) (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  have hS : ∀ y, IwahoriHeckeAction.hkL 𝔇 (MulEquiv.refl _) V Mo ρ hac (ClassIndicatorHecke.classIndicator₂ 𝔇 t') 1 j y =
      (fun n => 𝔇.s n (nv t') * 𝔇.ut n t') • y :=
    fun y => limitHecke_eq_smul_self 𝔇 _ V Mo ρ hac j _ _ _ oI
      (fun i n v => ClassIndicatorHecke.kernelHeckeOperator_classIndicator 𝔇 V Mo ρ nv t' hρ hinj hCls hfin _ n j v) y
  rw [← hS x, ← hS]
  exact (limitHecke_eq_comp 𝔇 _ V Mo ρ hac j _ _ _ _ _ _ oK oI o3
      (fun i n v => ClassIndicatorHecke.kernelHeckeOperator_extendedKernel_comp_classIndicator 𝔇 L m IwG' ι V Mo ρ nv t' hI hD hρ hnv hinj hCls hIw hfin κ hκ k hv _ n j v)
      x).symm.trans
    (limitHecke_eq_comp 𝔇 _ V Mo ρ hac j _ _ _ _ _ _ oI oK o3
      (fun i n v => ClassIndicatorHecke.kernelHeckeOperator_classIndicator_comp_extendedKernel 𝔇 L m IwG' ι V Mo ρ nv t' hI hD hρ hnv hinj hCls hIw hfin κ hκ k hv _ n j v) x)

end Q
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace OperatorScalarIdentity

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ)

theorem alg_smul_mk (a : A) (v : Pk.PlainCohomologyLimit 𝔇 V j) (t : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) :
    (𝔇.alg p a • LocalizedModule.mk v t : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) = LocalizedModule.mk ((fun n => 𝔇.s n a) • v) t := by
  rw [PatchedFunctor.alg, RingHom.comp_apply, ← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]
  rfl

theorem localizedKernelOperator_mk (κ : GL (Fin m) K → A) (k : ℕ) (v : Pk.PlainCohomologyLimit 𝔇 V j) (t : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) :
    FinitelySupportedKernelOperator.opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k (LocalizedModule.mk v t) =
      LocalizedModule.mk (FinitelySupportedKernelOperator.opL 𝔇 L m IwG' ι V Mo ρ hac j κ k v) t := rfl

theorem s_smul_smul_eq_s_mul_smul (a b : A) (v : Pk.PlainCohomologyLimit 𝔇 V j) :
    (fun n => 𝔇.s n a) • (fun n => 𝔇.s n b) • v = (fun n => 𝔇.s n (a * b)) • v := by
  rw [smul_smul]
  congr 1
  funext n
  simp

theorem alg_split (b : A) (r k : ℕ) :
    𝔇.alg p (((p : ℕ) : A) ^ r * b ^ k) = 𝔇.alg p ((p : ℕ) : A) ^ r * 𝔇.alg p b ^ k := by
  rw [map_mul, map_pow, map_pow]

theorem invPrimeTr_mul : FinitelySupportedKernelOperator.invPrimeTr 𝔇 p * 𝔇.alg p ((p : ℕ) : A) = 1 := by
  unfold FinitelySupportedKernelOperator.invPrimeTr
  exact IsUnit.val_inv_mul (IwahoriHeckeAction.alg_p_unit p 𝔇)

theorem localizedKernelOperator_smul_eq_of_limit (κ κ' : GL (Fin m) K → A) (k k' : ℕ) (a b : A)
    (e : ∀ v, (fun n => 𝔇.s n a) • FinitelySupportedKernelOperator.opL 𝔇 L m IwG' ι V Mo ρ hac j κ k v =
      (fun n => 𝔇.s n b) • FinitelySupportedKernelOperator.opL 𝔇 L m IwG' ι V Mo ρ hac j κ' k' v) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    𝔇.alg p a • FinitelySupportedKernelOperator.opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y =
      𝔇.alg p b • FinitelySupportedKernelOperator.opM 𝔇 L m IwG' ι V Mo ρ hac p j κ' k' y := by
  induction y using LocalizedModule.induction_on with
  | h v t =>
    rw [localizedKernelOperator_mk, localizedKernelOperator_mk, alg_smul_mk, alg_smul_mk, e]

theorem smul_smul_eq_smul_of_smul_eq (a₁ a₂ s X Y q : 𝔇.Tr p) (u w : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j)
    (e : X • u = Y • w) (h₁ : s * Y = a₁ * a₂) (h₂ : s * X = q) : a₁ • a₂ • w = q • u := by
  rw [smul_smul, ← h₁, mul_smul, ← e, ← mul_smul, h₂]

end
end OperatorScalarIdentity
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace OperatorScalarIdentity

section
variable {A : Type} [CommRing A] {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m p : ℕ)

theorem goodKernel_numerator_section (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) (N : ℕ) :
    GoodK (iwahoriSubgroup L m) (fun x => IwahoriHeckeAction.invertPrimeNumerator p N (f x)) := by
  refine ⟨fun a ha c hc x => by simp only; rw [hf.1 a ha c hc], ?_⟩
  obtain ⟨S, hS⟩ := hf.2
  refine ⟨S, fun x hx => hS x fun h0 => hx ?_⟩
  simp only [IwahoriHeckeAction.invertPrimeNumerator, h0, if_true]

theorem commonDenominatorExponent_spec (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p)
    (hex : ∃ N, ∀ x, ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x) :
    (∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.invertPrimeNumerator p (FinitelySupportedKernelOperator.commonDenominatorExponent m p f) (f x)) =
      ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ FinitelySupportedKernelOperator.commonDenominatorExponent m p f * f x) ∧
    ∀ N, (∀ x, ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x) →
      FinitelySupportedKernelOperator.commonDenominatorExponent m p f ≤ N := by
  classical
  have hsp : ∀ x, ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ FinitelySupportedKernelOperator.commonDenominatorExponent m p f * f x := by
    unfold FinitelySupportedKernelOperator.commonDenominatorExponent; rw [dif_pos hex]; exact Nat.find_spec hex
  refine ⟨fun x => ?_, fun N hN => ?_⟩
  · unfold IwahoriHeckeAction.invertPrimeNumerator
    by_cases h0 : f x = 0
    · rw [if_pos h0, h0, mul_zero, map_zero]
    · rw [if_neg h0, dif_pos (hsp x)]
      exact (hsp x).choose_spec
  · unfold FinitelySupportedKernelOperator.commonDenominatorExponent; rw [dif_pos hex]; exact Nat.find_min' hex hN

theorem two_num (hQT : FinitelySupportedKernelOperator.Q.KernelUniformTorsionBound) (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (κ κ₀ : GL (Fin m) K → A)
    (hg : GoodK (iwahoriSubgroup L m) κ) (hg₀ : GoodK (iwahoriSubgroup L m) κ₀) (N₀ d : ℕ)
    (hκ : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ (N₀ + d) * f x)
    (hκ₀ : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ₀ x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N₀ * f x) :
    ∃ r : ℕ, (((p : ℕ) : A) ^ r) • κ = (((p : ℕ) : A) ^ (r + d)) • κ₀ := by
  have hD := FinitelySupportedKernelOperator.goodKernel_add hg (FinitelySupportedKernelOperator.goodKernel_smul hg₀ (-((p : ℕ) : A) ^ d))
  obtain ⟨r, hr⟩ := hQT A p K L m _ hD (fun x => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_neg, map_pow, map_natCast, hκ, hκ₀]
    ring)
  refine ⟨r, funext fun x => ?_⟩
  have h := hr x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h

end

theorem scal_one {T : Type} [CommRing T] (a P b C : T) (hp : a * P = 1) (hc : b * C = 1) (N₀ d r k k₀ : ℕ) :
    a ^ (r + (N₀ + d)) * b ^ (k + k₀) * (P ^ (r + d) * C ^ k) = a ^ N₀ * b ^ k₀ := by
  rw [show a ^ (r + (N₀ + d)) * b ^ (k + k₀) * (P ^ (r + d) * C ^ k) =
    a ^ N₀ * b ^ k₀ * ((a * P) ^ (r + d) * (b * C) ^ k) by ring, hp, hc, one_pow, one_pow, mul_one, mul_one]

theorem scal_two {T : Type} [CommRing T] (a P b C : T) (hp : a * P = 1) (hc : b * C = 1) (N₀ d r k k₀ : ℕ) :
    a ^ (r + (N₀ + d)) * b ^ (k + k₀) * (P ^ r * C ^ k₀) = a ^ (N₀ + d) * b ^ k := by
  rw [show a ^ (r + (N₀ + d)) * b ^ (k + k₀) * (P ^ r * C ^ k₀) =
    a ^ (N₀ + d) * b ^ k * ((a * P) ^ r * (b * C) ^ k₀) by ring, hp, hc, one_pow, one_pow, mul_one, mul_one]

end OperatorScalarIdentity
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator
namespace R

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ) (c : A) (ci : 𝔇.Tr p)

set_option maxHeartbeats 1000000 in
theorem rNormHolds : KernelActionNumeratorFormula 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci := by
  classical
  intro hH f hf N κ hκg hκf k hk y
  obtain ⟨hI, hD, hρ, hnv, -, -, hMo, ⟨hzM, hzc⟩, hci, hSE, hQT, -, -, -⟩ := hH
  have hex : ∃ N, ∀ x, ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x :=
    ⟨N, fun x => ⟨κ x, hκf x⟩⟩
  obtain ⟨hsp, hmin⟩ := OperatorScalarIdentity.commonDenominatorExponent_spec m p f hex
  have hrho : localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y = invPrimeTr 𝔇 p ^ commonDenominatorExponent m p f •
      (ci ^ kS 𝔇 L m IwG' ι Mo (fun x => IwahoriHeckeAction.invertPrimeNumerator p (commonDenominatorExponent m p f) (f x)) •
        opM 𝔇 L m IwG' ι V Mo ρ hac p j (fun x => IwahoriHeckeAction.invertPrimeNumerator p (commonDenominatorExponent m p f) (f x))
          (kS 𝔇 L m IwG' ι Mo (fun x => IwahoriHeckeAction.invertPrimeNumerator p (commonDenominatorExponent m p f) (f x))) y) := rfl
  rw [hrho]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hmin N fun x => ⟨κ x, hκf x⟩)
  subst hd
  have hg₀ := OperatorScalarIdentity.goodKernel_numerator_section L m p f hf (commonDenominatorExponent m p f)
  have hex2 := hSE A Δ Tp U 𝔇 K Gp' L m IwG' ι Mo hMo _ hg₀
  have hk₀ : ∀ g, extendedKernel 𝔇 m IwG' ι (fun x => IwahoriHeckeAction.invertPrimeNumerator p (commonDenominatorExponent m p f) (f x)) g ≠ 0 →
      centralUniformizerElement 𝔇 L m ι ^ kS 𝔇 L m IwG' ι Mo (fun x => IwahoriHeckeAction.invertPrimeNumerator p (commonDenominatorExponent m p f) (f x)) * g ∈ Mo := by
    unfold kS; rw [dif_pos hex2]; exact Nat.find_spec hex2
  obtain ⟨r, hr⟩ := OperatorScalarIdentity.two_num L m p hQT f κ _ hκg hg₀ (commonDenominatorExponent m p f) d hκf hsp
  set κ₀ : GL (Fin m) K → A := fun x => IwahoriHeckeAction.invertPrimeNumerator p (commonDenominatorExponent m p f) (f x) with hκ₀
  set k₀ := kS 𝔇 L m IwG' ι Mo κ₀ with hk₀d
  set N₀ := commonDenominatorExponent m p f with hN₀
  have e : ∀ v, (fun n => 𝔇.s n (((p : ℕ) : A) ^ r * c ^ k₀)) • opL 𝔇 L m IwG' ι V Mo ρ hac j κ k v =
      (fun n => 𝔇.s n (((p : ℕ) : A) ^ (r + d) * c ^ k)) • opL 𝔇 L m IwG' ι V Mo ρ hac j κ₀ k₀ v := by
    intro v
    have h1 := limitKernelOperator_smul 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv (((p : ℕ) : A) ^ r) κ hκg (k + k₀) v
    have h2 := limitKernelOperator_smul 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv (((p : ℕ) : A) ^ (r + d)) κ₀ hg₀ (k₀ + k) v
    rw [limitKernelOperator_shift 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv hzM c hzc κ hκg k k₀ hk v,
      OperatorScalarIdentity.s_smul_smul_eq_s_mul_smul] at h1
    rw [limitKernelOperator_shift 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv hzM c hzc κ₀ hg₀ k₀ k hk₀ v,
      OperatorScalarIdentity.s_smul_smul_eq_s_mul_smul] at h2
    have key : ∀ (F : GL (Fin m) K → A) (a b : ℕ), opL 𝔇 L m IwG' ι V Mo ρ hac j F (a + b) v =
        opL 𝔇 L m IwG' ι V Mo ρ hac j F (b + a) v := fun F a b =>
      congrArg (fun t => opL 𝔇 L m IwG' ι V Mo ρ hac j F t v) (Nat.add_comm a b)
    rewrite [← h1, ← h2, hr]
    exact key _ k k₀
  have eM := OperatorScalarIdentity.localizedKernelOperator_smul_eq_of_limit 𝔇 L m IwG' ι V Mo ρ hac p j κ κ₀ k k₀ _ _ e y
  rw [OperatorScalarIdentity.alg_split, OperatorScalarIdentity.alg_split] at eM
  have hs1 := OperatorScalarIdentity.scal_one _ _ _ _ (OperatorScalarIdentity.invPrimeTr_mul 𝔇 p) hci N₀ d r k k₀
  have hs2 := OperatorScalarIdentity.scal_two _ _ _ _ (OperatorScalarIdentity.invPrimeTr_mul 𝔇 p) hci N₀ d r k k₀
  exact OperatorScalarIdentity.smul_smul_eq_smul_of_smul_eq (𝔇 := 𝔇) (V := V) (p := p) (j := j) _ _ _ _ _ _ _ _ eM hs1 hs2

end
end R
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace OperatorScalarLinearity

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (p j : ℕ)

theorem alg_eq_algebraMap_scalar (a : A) : 𝔇.alg p a = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n a) := rfl

theorem localizedKernelOperator_algebraMap_smul (κ : GL (Fin m) K → A) (k : ℕ) (g : ∀ n, 𝔇.H n) (hg : ∀ n, g n ∈ 𝔇.H0 n) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    FinitelySupportedKernelOperator.opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) g • y) =
      algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) g • FinitelySupportedKernelOperator.opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y :=
by
  unfold FinitelySupportedKernelOperator.opM
  rw [← Localization.mk_one_eq_algebraMap]
  exact IwahoriHeckeAction.awayLocalizedAddHom_mk_smul _ _ _ g (fun x => IwahoriHeckeAction.limitHecke_smul 𝔇 _ V Mo ρ hac _ _ j g hg x) 1 y

theorem localizedKernelOperator_alg_smul (κ : GL (Fin m) K → A) (k : ℕ) (a : A) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    FinitelySupportedKernelOperator.opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k (𝔇.alg p a • y) =
      𝔇.alg p a • FinitelySupportedKernelOperator.opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y := by
  rw [alg_eq_algebraMap_scalar]
  exact localizedKernelOperator_algebraMap_smul 𝔇 L m IwG' ι V Mo ρ hac p j κ k _ (fun n => 𝔇.s0 n a) y

theorem localizedKernelActionAddHom_alg_smul (ci : 𝔇.Tr p) (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (a : A) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    FinitelySupportedKernelOperator.localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f (𝔇.alg p a • y) =
      𝔇.alg p a • FinitelySupportedKernelOperator.localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y := by
  simp only [FinitelySupportedKernelOperator.localizedKernelActionAddHom, FinitelySupportedKernelOperator.nOp, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
  rw [localizedKernelOperator_alg_smul, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm _ (𝔇.alg p a), mul_assoc]

end
end OperatorScalarLinearity

namespace FinitelySupportedKernelOperator
namespace R

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ) (c : A) (ci : 𝔇.Tr p)

theorem rLinHolds : KernelActionLocalizedLinear 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci := by
  intro h f r y
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hLA, -⟩ := h
  exact hLA A Δ Tp U 𝔇 p V j (localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f)
    (fun a y => OperatorScalarLinearity.localizedKernelActionAddHom_alg_smul 𝔇 L m IwG' ι V Mo ρ hac p j ci f a y) r y

end
end R
end FinitelySupportedKernelOperator
end ChangeOfWeight

end
end
