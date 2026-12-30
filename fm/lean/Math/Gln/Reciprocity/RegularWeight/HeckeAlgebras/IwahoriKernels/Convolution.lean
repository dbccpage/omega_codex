import Gln.Reciprocity.RegularWeight.Families.Patching.KernelScalarIdentities
import Gln.Reciprocity.RegularWeight.Families.Patching.IndicatorOperators
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace NearbyCycles
namespace HeckeKernelComposition

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i)

theorem quotientActionEnd_mul₄ {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (g h : Mi) :
    quotientActionEnd V Mi ac hW (g * h) = (quotientActionEnd V Mi ac hW g).comp (quotientActionEnd V Mi ac hW h) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  show Submodule.Quotient.mk (ac (g * h) x) = Submodule.Quotient.mk (ac g (ac h x))
  rw [map_mul, Module.End.mul_apply]

theorem hkU_comp {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ κ₁ κ₂ κ₃ : 𝒢 → A) (z z₁ z₂ z₃ : 𝒢) (j : ℕ)
    (h : ∀ n v, hkF 𝔇 gI V Mi ac hW κ z n j (hkF 𝔇 gI V Mi ac hW κ₁ z₁ n j v) =
      hkF 𝔇 gI V Mi ac hW κ₂ z₂ n j (hkF 𝔇 gI V Mi ac hW κ₃ z₃ n j v))
    (y : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    hkU 𝔇 gI V Mi ac hW κ z j (hkU 𝔇 gI V Mi ac hW κ₁ z₁ j y) =
      hkU 𝔇 gI V Mi ac hW κ₂ z₂ j (hkU 𝔇 gI V Mi ac hW κ₃ z₃ j y) := by
  unfold hkU
  rw [← ultraproductAddHom_comp, ← ultraproductAddHom_comp]
  refine ultraproductAddHom_ext U _ _ (fun n v => ?_) y
  show (hkC 𝔇 gI V Mi ac hW κ z n).hm j ((hkC 𝔇 gI V Mi ac hW κ₁ z₁ n).hm j v) =
    (hkC 𝔇 gI V Mi ac hW κ₂ z₂ n).hm j ((hkC 𝔇 gI V Mi ac hW κ₃ z₃ n).hm j v)
  rw [← AdditiveChainMap₂.cohomologyMap_comp₄, ← AdditiveChainMap₂.cohomologyMap_comp₄]
  exact AdditiveChainMap₂.cohomologyMap_ext _ _ j (fun w => h n w) v

theorem hkU_conv {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ κ₂ κ₃ : 𝒢 → A) (z z₂ z₃ : 𝒢) (j : ℕ)
    (h : ∀ n v, hkF 𝔇 gI V Mi ac hW κ z n j v =
      hkF 𝔇 gI V Mi ac hW κ₂ z₂ n j (hkF 𝔇 gI V Mi ac hW κ₃ z₃ n j v))
    (y : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    hkU 𝔇 gI V Mi ac hW κ z j y = hkU 𝔇 gI V Mi ac hW κ₂ z₂ j (hkU 𝔇 gI V Mi ac hW κ₃ z₃ j y) := by
  unfold hkU
  rw [← ultraproductAddHom_comp]
  refine ultraproductAddHom_ext U _ _ (fun n v => ?_) y
  show (hkC 𝔇 gI V Mi ac hW κ z n).hm j v =
    (hkC 𝔇 gI V Mi ac hW κ₂ z₂ n).hm j ((hkC 𝔇 gI V Mi ac hW κ₃ z₃ n).hm j v)
  rw [← AdditiveChainMap₂.cohomologyMap_comp₄]
  exact AdditiveChainMap₂.cohomologyMap_ext _ _ j (fun w => h n w) v

theorem limitHecke_apply_filtration₂ (κ : 𝒢 → A) (z : 𝒢) (j : ℕ) (o : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z)
    (x : Pk.PlainCohomologyLimit 𝔇 V j) (i : ℕ) :
    (hkL 𝔇 gI V Mi ac hac κ z j x).1 (FiltrationOpenSubmodule V i) = hkU 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z j (x.1 (FiltrationOpenSubmodule V i)) := by
  unfold hkL
  rw [dif_pos o]
  show Pk.plainUltraproductMap 𝔇 (Pk.qHom V (le_idx V (FiltrationOpenSubmodule V i))) j (hkU 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac (idx V (FiltrationOpenSubmodule V i))) κ z j
    (x.1 (FiltrationOpenSubmodule V (idx V (FiltrationOpenSubmodule V i))))) = _
  rw [hkU_nat 𝔇 gI V Mi ac (le_idx V (FiltrationOpenSubmodule V i)) _ _ κ z (o _) (o _), x.2 _ _ (le_idx V (FiltrationOpenSubmodule V i))]

theorem kL0_ext_of_Fi (j : ℕ) (x y : Pk.PlainCohomologyLimit 𝔇 V j) (h : ∀ i, x.1 (FiltrationOpenSubmodule V i) = y.1 (FiltrationOpenSubmodule V i)) : x = y := by
  refine Subtype.ext (funext fun W => ?_)
  rw [← x.2 _ _ (le_idx V W), ← y.2 _ _ (le_idx V W), h]

theorem limitHecke_comp₂ (κ κ₁ κ₂ κ₃ : 𝒢 → A) (z z₁ z₂ z₃ : 𝒢) (j : ℕ)
    (o : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z) (o₁ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₁ z₁)
    (o₂ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂) (o₃ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₃ z₃)
    (h : ∀ i n v, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z n j (hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₁ z₁ n j v) =
      hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂ n j (hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₃ z₃ n j v))
    (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    hkL 𝔇 gI V Mi ac hac κ z j (hkL 𝔇 gI V Mi ac hac κ₁ z₁ j x) =
      hkL 𝔇 gI V Mi ac hac κ₂ z₂ j (hkL 𝔇 gI V Mi ac hac κ₃ z₃ j x) := by
  refine kL0_ext_of_Fi 𝔇 V j _ _ fun i => ?_
  rw [limitHecke_apply_filtration₂ 𝔇 gI V Mi ac hac κ z j o, limitHecke_apply_filtration₂ 𝔇 gI V Mi ac hac κ₁ z₁ j o₁, limitHecke_apply_filtration₂ 𝔇 gI V Mi ac hac κ₂ z₂ j o₂,
    limitHecke_apply_filtration₂ 𝔇 gI V Mi ac hac κ₃ z₃ j o₃, hkU_comp 𝔇 gI V Mi ac _ κ κ₁ κ₂ κ₃ z z₁ z₂ z₃ j (h i)]

theorem limitHecke_convolution (κ κ₂ κ₃ : 𝒢 → A) (z z₂ z₃ : 𝒢) (j : ℕ)
    (o : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z)
    (o₂ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂) (o₃ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₃ z₃)
    (h : ∀ i n v, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z n j v =
      hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂ n j (hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₃ z₃ n j v))
    (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    hkL 𝔇 gI V Mi ac hac κ z j x = hkL 𝔇 gI V Mi ac hac κ₂ z₂ j (hkL 𝔇 gI V Mi ac hac κ₃ z₃ j x) := by
  refine kL0_ext_of_Fi 𝔇 V j _ _ fun i => ?_
  rw [limitHecke_apply_filtration₂ 𝔇 gI V Mi ac hac κ z j o, limitHecke_apply_filtration₂ 𝔇 gI V Mi ac hac κ₂ z₂ j o₂,
    limitHecke_apply_filtration₂ 𝔇 gI V Mi ac hac κ₃ z₃ j o₃, hkU_conv 𝔇 gI V Mi ac _ κ κ₂ κ₃ z z₂ z₃ j (h i)]

end
end HeckeKernelComposition
end NearbyCycles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace NearbyCycles
namespace KernelConvolutionFinite

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)

theorem conv_psi {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ κ₁ κ₂ : 𝒢 → A) (z z₁ z₂ : 𝒢) (hz : z = z₁ * z₂)
    (hz₂ : ∀ h, z₂ * h = h * z₂) (i₁ : ∀ g, κ₁ g ≠ 0 → z₁ * g ∈ Mi) (i₂ : ∀ g, κ₂ g ≠ 0 → z₂ * g ∈ Mi)
    (g : 𝔇.Gp)
    (fin : (Function.support fun x : 𝔇.Gp ⧸ 𝔇.IwG =>
      κ₁ (gI.symm x.out) * κ₂ ((gI.symm x.out)⁻¹ * gI.symm g)).Finite)
    (hsum : ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG, κ₁ (gI.symm x.out) * κ₂ ((gI.symm x.out)⁻¹ * gI.symm g) = κ (gI.symm g)) :
    quotientHeckeKernel 𝔇 gI V Mi ac hW κ z g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG,
      (quotientHeckeKernel 𝔇 gI V Mi ac hW κ₁ z₁ x.out).comp (quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂ (x.out⁻¹ * g)) := by
  classical
  set g' := gI.symm g with hg'
  set T : Module.End A (Pk.finiteQuotientModule V W).X := if hm : z * g' ∈ Mi then quotientActionEnd V Mi ac hW ⟨_, hm⟩ else 0 with hT
  have hterm : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, (quotientHeckeKernel 𝔇 gI V Mi ac hW κ₁ z₁ x.out).comp
      (quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂ (x.out⁻¹ * g)) = (κ₁ (gI.symm x.out) * κ₂ ((gI.symm x.out)⁻¹ * g')) • T := by
    intro x
    set h := gI.symm x.out with hh
    have e2 : gI.symm (x.out⁻¹ * g) = h⁻¹ * g' := by rw [map_mul, map_inv]
    by_cases c1 : κ₁ h = 0
    · have : quotientHeckeKernel 𝔇 gI V Mi ac hW κ₁ z₁ x.out = 0 := by unfold quotientHeckeKernel; split_ifs <;> simp [← hh, c1]
      rw [this, LinearMap.zero_comp, c1, zero_mul, zero_smul]
    by_cases c2 : κ₂ (h⁻¹ * g') = 0
    · have : quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂ (x.out⁻¹ * g) = 0 := by unfold quotientHeckeKernel; split_ifs <;> simp [e2, c2]
      rw [this, LinearMap.comp_zero, c2, mul_zero, zero_smul]
    have m1 := i₁ _ c1
    have m2 := i₂ _ c2
    have eq : z * g' = (z₁ * h) * (z₂ * (h⁻¹ * g')) := by
      rw [hz, ← mul_assoc z₂, hz₂ h⁻¹]; group
    have m3 : z * g' ∈ Mi := eq ▸ Mi.mul_mem m1 m2
    unfold quotientHeckeKernel
    rw [e2, dif_pos m1, dif_pos m2, hT, dif_pos m3,
      show (⟨_, m3⟩ : Mi) = ⟨_, m1⟩ * ⟨_, m2⟩ from Subtype.ext eq, HeckeKernelComposition.quotientActionEnd_mul₄ V Mi ac hW,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  rw [finsum_congr hterm, ← finsum_smul' fin T, hsum]
  unfold quotientHeckeKernel
  rw [← hg', hT]
  by_cases m : z * g' ∈ Mi
  · rw [dif_pos m, dif_pos m]
  · rw [dif_neg m, dif_neg m, smul_zero]

theorem kernel_eq_zero_of_mul_iwahori {a b : FiniteCoefficientModule A Δ} (ψ : 𝔇.Gp → (a.X →ₗ[A] b.X))
    (h : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 → ψ (𝔇.emb k * g * 𝔇.emb k') = (b.act k).comp ((ψ g).comp (a.act k')))
    (g i : 𝔇.Gp) (hi : i ∈ 𝔇.IwG) (h0 : ψ (g * i) = 0) : ψ g = 0 := by
  obtain ⟨k0, c0, e0⟩ := 𝔇.iwahori_surjective 1 𝔇.IwG.one_mem
  obtain ⟨k1, c1, e1⟩ := 𝔇.iwahori_surjective i⁻¹ (𝔇.IwG.inv_mem hi)
  have := h k0 k1 (g * i) c0 c1
  rw [e0, e1, one_mul, mul_assoc, mul_inv_cancel, mul_one, h0, LinearMap.zero_comp, LinearMap.comp_zero] at this
  exact this

theorem convFin {a b c : FiniteCoefficientModule A Δ} (ψ₁ : 𝔇.Gp → (b.X →ₗ[A] c.X)) (ψ₂ : 𝔇.Gp → (a.X →ₗ[A] b.X))
    (h₂ : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      ψ₂ (𝔇.emb k * g * 𝔇.emb k') = (b.act k).comp ((ψ₂ g).comp (a.act k')))
    (f₁ : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ₁ x.out ≠ 0}.Finite) (f₂ : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ₂ x.out ≠ 0}.Finite)
    (χ : 𝔇.Gp → (a.X →ₗ[A] c.X)) (hχ : ∀ g, χ g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG, (ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * g))) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | χ x.out ≠ 0}.Finite := by
  refine (Set.Finite.image2 (fun (y : 𝔇.Gp ⧸ 𝔇.IwG) (q : 𝔇.Gp ⧸ 𝔇.IwG) => y.out • q) f₁ f₂).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx
  rw [hχ] at hx
  obtain ⟨y, hy⟩ : ∃ y : 𝔇.Gp ⧸ 𝔇.IwG, (ψ₁ y.out).comp (ψ₂ (y.out⁻¹ * x.out)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (finsum_eq_zero_of_forall_eq_zero hc)
  have n1 : ψ₁ y.out ≠ 0 := fun e => hy (by rw [e, LinearMap.zero_comp])
  have n2 : ψ₂ (y.out⁻¹ * x.out) ≠ 0 := fun e => hy (by rw [e, LinearMap.comp_zero])
  obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul 𝔇.IwG (y.out⁻¹ * x.out)
  refine ⟨y, n1, (QuotientGroup.mk (y.out⁻¹ * x.out) : 𝔇.Gp ⧸ 𝔇.IwG), ?_, ?_⟩
  · show ψ₂ (Quotient.out (QuotientGroup.mk (y.out⁻¹ * x.out) : 𝔇.Gp ⧸ 𝔇.IwG)) ≠ 0
    rw [hi]
    exact fun e => n2 (kernel_eq_zero_of_mul_iwahori 𝔇 ψ₂ h₂ _ _ i.2 e)
  · show y.out • (QuotientGroup.mk (y.out⁻¹ * x.out) : 𝔇.Gp ⧸ 𝔇.IwG) = x
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left, QuotientGroup.out_eq']

end
end KernelConvolutionFinite
end NearbyCycles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace NearbyCycles
namespace ConvolutionSupport

section
variable {A : Type} [CommRing A] {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)

theorem out_mul (a : GL (Fin m) K) (y : GL (Fin m) K ⧸ iwahoriSubgroup L m) :
    ∃ i ∈ iwahoriSubgroup L m, (a • y).out = a * y.out * i := by
  obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (iwahoriSubgroup L m) (a * y.out)
  refine ⟨i, i.2, ?_⟩
  rw [← hi, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']

theorem cosetKernelConvolution_biinvariant₃ {b b' : GL (Fin m) K → A}
    (hb : ∀ a ∈ iwahoriSubgroup L m, ∀ c ∈ iwahoriSubgroup L m, ∀ x, b (a * x * c) = b x)
    (hb' : ∀ a ∈ iwahoriSubgroup L m, ∀ c ∈ iwahoriSubgroup L m, ∀ x, b' (a * x * c) = b' x) :
    ∀ a ∈ iwahoriSubgroup L m, ∀ c ∈ iwahoriSubgroup L m, ∀ x, cosetKernelConvolution₂ (iwahoriSubgroup L m) b b' (a * x * c) = cosetKernelConvolution₂ (iwahoriSubgroup L m) b b' x := by
  intro a ha c hc x
  unfold cosetKernelConvolution₂
  refine (finsum_eq_of_bijective (fun y => a • y) (MulAction.bijective a) fun y => ?_).symm
  obtain ⟨i, hi, e⟩ := out_mul L m a y
  show b y.out * b' (y.out⁻¹ * x) = b (a • y).out * b' ((a • y).out⁻¹ * (a * x * c))
  rw [e, show (a * y.out * i)⁻¹ * (a * x * c) = i⁻¹ * (y.out⁻¹ * x) * c by group, hb' _ ((iwahoriSubgroup L m).inv_mem hi) _ hc,
    show a * y.out * i = a * y.out * i from rfl, hb _ ha _ hi]

theorem finite_support_iwahori_cosets (hD : IwahoriDoubleCosetFinite) {b : GL (Fin m) K → A} (S : Finset (GL (Fin m) K))
    (hS : ∀ x, b x ≠ 0 → ∃ s ∈ S, ∃ a ∈ iwahoriSubgroup L m, ∃ c ∈ iwahoriSubgroup L m, x = a * s * c) :
    {c : GL (Fin m) K ⧸ iwahoriSubgroup L m | b c.out ≠ 0}.Finite := by
  refine (Set.Finite.biUnion S.finite_toSet fun s _ => hD K L m s).subset fun c hc => ?_
  obtain ⟨s, hs, a, ha, d, hd, e⟩ := hS _ hc
  refine Set.mem_biUnion hs ⟨⟨a, ha⟩, ?_⟩
  show (QuotientGroup.mk (a * s) : GL (Fin m) K ⧸ iwahoriSubgroup L m) = c
  conv_rhs => rw [← QuotientGroup.out_eq' c]
  rw [QuotientGroup.eq, e, show (a * s)⁻¹ * (a * s * d) = d by group]
  exact hd

theorem cosetKernelConvolution_finite_doubleCosets (hD : IwahoriDoubleCosetFinite) {b b' : GL (Fin m) K → A} (S S' : Finset (GL (Fin m) K))
    (hS : ∀ x, b x ≠ 0 → ∃ s ∈ S, ∃ a ∈ iwahoriSubgroup L m, ∃ c ∈ iwahoriSubgroup L m, x = a * s * c)
    (hS' : ∀ x, b' x ≠ 0 → ∃ s ∈ S', ∃ a ∈ iwahoriSubgroup L m, ∃ c ∈ iwahoriSubgroup L m, x = a * s * c) :
    ∃ T : Finset (GL (Fin m) K), ∀ x, cosetKernelConvolution₂ (iwahoriSubgroup L m) b b' x ≠ 0 →
      ∃ s ∈ T, ∃ a ∈ iwahoriSubgroup L m, ∃ c ∈ iwahoriSubgroup L m, x = a * s * c := by
  classical
  refine ⟨S.biUnion fun s => S'.biUnion fun s' => (hD K L m s').toFinset.image fun q => s * q.out, fun x hx => ?_⟩
  unfold cosetKernelConvolution₂ at hx
  obtain ⟨y, hy⟩ : ∃ y : GL (Fin m) K ⧸ iwahoriSubgroup L m, b y.out * b' (y.out⁻¹ * x) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (finsum_eq_zero_of_forall_eq_zero hc)
  obtain ⟨s, hs, a1, ha1, c1, hc1, e1⟩ := hS _ (left_ne_zero_of_mul hy)
  obtain ⟨s', hs', a2, ha2, c2, hc2, e2⟩ := hS' _ (right_ne_zero_of_mul hy)
  set q : GL (Fin m) K ⧸ iwahoriSubgroup L m := QuotientGroup.mk (c1 * a2 * s') with hq
  obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (iwahoriSubgroup L m) (c1 * a2 * s')
  have hqR : q ∈ (hD K L m s').toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨c1 * a2, (iwahoriSubgroup L m).mul_mem hc1 ha2⟩, rfl⟩
  refine ⟨s * q.out, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨s', hs', Finset.mem_image.2 ⟨q, hqR, rfl⟩⟩⟩,
    a1, ha1, (i : GL (Fin m) K)⁻¹ * c2, (iwahoriSubgroup L m).mul_mem ((iwahoriSubgroup L m).inv_mem i.2) hc2, ?_⟩
  have hx' : x = y.out * (y.out⁻¹ * x) := by group
  rw [hx', e2, e1, hq, hi]
  group

end
end ConvolutionSupport
end NearbyCycles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace NearbyCycles
namespace IwahoriCosetAtPlace

section
variable {A 𝒢 : Type} [CommRing A] [Group 𝒢] {Γ Tp : Type} [Group Γ] (P : HeckeMonoidDatum Γ 𝒢 Tp) {Gp : Type} [Group Gp]
  (IwG : Subgroup Gp) (gI : 𝒢 ≃* Gp) (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)]
  (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (v : Pl)

def iwahoriCosetAt (c : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m) : Gp ⧸ IwG :=
  QuotientGroup.mk (gI (ω.symm (Pi.mulSingle v c.out)))

variable {P IwG gI m K L ω v}

theorem rep_K (g2 : ∀ x, gI x ∈ IwG ↔ x ∈ P.K) (x : Gp ⧸ IwG) (r : 𝒢)
    (hr : (QuotientGroup.mk (gI r) : Gp ⧸ IwG) = x) : ∃ k ∈ P.K, gI.symm x.out = r * k := by
  have h1 : (gI r)⁻¹ * x.out ∈ IwG := by
    rw [← QuotientGroup.eq, hr, QuotientGroup.out_eq']
  refine ⟨r⁻¹ * gI.symm x.out, (g2 _).1 ?_, by group⟩
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply]
  exact h1

theorem iwahoriCosetAt_injective (g2 : ∀ x, gI x ∈ IwG ↔ x ∈ P.K) (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) :
    Function.Injective (iwahoriCosetAt IwG gI m K L ω v) := by
  intro c c' h
  unfold iwahoriCosetAt at h
  rw [QuotientGroup.eq, ← map_inv, ← map_mul, g2, hKi] at h
  have hv := h v
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply,
    Pi.mulSingle_eq_same, Pi.mulSingle_eq_same] at hv
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
  exact hv

theorem iwahoriCosetAt_mk (g2 : ∀ x, gI x ∈ IwG ↔ x ∈ P.K) (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m)
    (x : Gp ⧸ IwG) (hw : ∀ w, w ≠ v → ω (gI.symm x.out) w ∈ iwahoriSubgroup (L w) m) :
    iwahoriCosetAt IwG gI m K L ω v (QuotientGroup.mk (ω (gI.symm x.out) v)) = x := by
  set g := gI.symm x.out with hg
  set c1 : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m := QuotientGroup.mk (ω g v) with hc1
  have hout : (Quotient.out c1)⁻¹ * ω g v ∈ iwahoriSubgroup (L v) m := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  unfold iwahoriCosetAt
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  rw [QuotientGroup.eq, ← map_inv, show Quotient.out x = gI g by simp [hg], ← map_mul, g2, hKi]
  intro w
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply]
  by_cases hwv : w = v
  · subst hwv; rw [Pi.mulSingle_eq_same]; exact hout
  · rw [Pi.mulSingle_eq_of_ne hwv, inv_one, one_mul]; exact hw w hwv

theorem sum_re (g2 : ∀ x, gI x ∈ IwG ↔ x ∈ P.K) (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m)
    (t : Gp ⧸ IwG → A) (ht : ∀ x, t x ≠ 0 → ∀ w, w ≠ v → ω (gI.symm x.out) w ∈ iwahoriSubgroup (L w) m) :
    ∑ᶠ x, t x = ∑ᶠ c, t (iwahoriCosetAt IwG gI m K L ω v c) ∧
      ((Function.support (fun c => t (iwahoriCosetAt IwG gI m K L ω v c))).Finite → (Function.support t).Finite) := by
  have hsub : Function.support t ⊆ Set.range (iwahoriCosetAt IwG gI m K L ω v) := fun x hx =>
    ⟨_, iwahoriCosetAt_mk g2 hKi x (ht x hx)⟩
  refine ⟨?_, fun hf => (hf.image (iwahoriCosetAt IwG gI m K L ω v)).subset fun x hx => ?_⟩
  · rw [← finsum_mem_range (iwahoriCosetAt_injective g2 hKi), finsum_mem_def]
    refine finsum_congr fun x => ?_
    by_cases hx : x ∈ Set.range (iwahoriCosetAt IwG gI m K L ω v)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact Function.notMem_support.1 fun h => hx (hsub h)
  · obtain ⟨c, rfl⟩ := hsub hx
    exact ⟨c, hx, rfl⟩

omit [DecidableEq Pl] in
theorem kap_ne {b : GL (Fin m) (K v) → A} {h : 𝒢} (hn : singlePlaceKernel m K L ω v b h ≠ 0) :
    ∀ w, w ≠ v → ω h w ∈ iwahoriSubgroup (L w) m := by
  classical
  by_contra hc
  exact hn (by unfold singlePlaceKernel; rw [if_neg hc])

theorem kap_F (b : GL (Fin m) (K v) → A) (y : GL (Fin m) (K v)) :
    singlePlaceKernel m K L ω v b (ω.symm (Pi.mulSingle v y)) = b y := by
  classical
  unfold singlePlaceKernel
  rw [if_pos, MulEquiv.apply_symm_apply, Pi.mulSingle_eq_same]
  intro w hw
  rw [MulEquiv.apply_symm_apply, Pi.mulSingle_eq_of_ne hw]
  exact (iwahoriSubgroup (L w) m).one_mem

theorem inv_mulSingle_mul_apply_self (y : GL (Fin m) (K v)) (g : 𝒢) :
    ω ((ω.symm (Pi.mulSingle v y))⁻¹ * g) v = y⁻¹ * ω g v := by
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]

theorem inv_mulSingle_mul_apply_ne (y : GL (Fin m) (K v)) (g : 𝒢) {w : Pl} (hw : w ≠ v) :
    ω ((ω.symm (Pi.mulSingle v y))⁻¹ * g) w = ω g w := by
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hw, inv_one, one_mul]

theorem kap_Fg (b : GL (Fin m) (K v) → A) (y : GL (Fin m) (K v)) (g : 𝒢) [Decidable (∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m)] :
    singlePlaceKernel m K L ω v b ((ω.symm (Pi.mulSingle v y))⁻¹ * g) =
      if ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m then b (y⁻¹ * ω g v) else 0 := by
  classical
  unfold singlePlaceKernel
  have e : (∀ w, w ≠ v → ω ((ω.symm (Pi.mulSingle v y))⁻¹ * g) w ∈ iwahoriSubgroup (L w) m) ↔
      ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m :=
    forall_congr' fun w => imp_congr_right fun hw => by rw [inv_mulSingle_mul_apply_ne y g hw]
  by_cases h : ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m
  · rw [if_pos (e.2 h), if_pos h, inv_mulSingle_mul_apply_self]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h]

end
end IwahoriCosetAtPlace
end NearbyCycles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace NearbyCycles
namespace ConvolutionStructureConstants

section
variable {A 𝒢 : Type} [CommRing A] [Group 𝒢] {Γ Tp : Type} [Group Γ] {P : HeckeMonoidDatum Γ 𝒢 Tp} {Gp : Type} [Group Gp]
  {IwG : Subgroup Gp} {gI : 𝒢 ≃* Gp} {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)]
  {L : ∀ v, DiscretelyValuedFieldData (K v)} {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)} {v : Pl}

theorem convolution_term_eq (g2 : ∀ x, gI x ∈ IwG ↔ x ∈ P.K) (κ₁ κ₂ : 𝒢 → A)
    (h₁ : ∀ a ∈ P.K, ∀ c ∈ P.K, ∀ g, κ₁ (a * g * c) = κ₁ g) (h₂ : ∀ a ∈ P.K, ∀ c ∈ P.K, ∀ g, κ₂ (a * g * c) = κ₂ g)
    (g' : 𝒢) (c : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m) :
    κ₁ (gI.symm (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c).out) * κ₂ ((gI.symm (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c).out)⁻¹ * g') =
      κ₁ (ω.symm (Pi.mulSingle v c.out)) * κ₂ ((ω.symm (Pi.mulSingle v c.out))⁻¹ * g') := by
  obtain ⟨k, hk, e⟩ := IwahoriCosetAtPlace.rep_K g2 (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c) (ω.symm (Pi.mulSingle v c.out)) rfl
  rw [e]
  set r := ω.symm (Pi.mulSingle v c.out)
  have a1 : κ₁ (r * k) = κ₁ r := by simpa using h₁ 1 P.K.one_mem k hk r
  have a2 : κ₂ ((r * k)⁻¹ * g') = κ₂ (r⁻¹ * g') := by
    rw [show (r * k)⁻¹ * g' = k⁻¹ * (r⁻¹ * g') * 1 by group]
    exact h₂ _ (P.K.inv_mem hk) 1 P.K.one_mem _
  rw [a1, a2]

theorem sc_conv (g2 : ∀ x, gI x ∈ IwG ↔ x ∈ P.K) (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) (hD : IwahoriDoubleCosetFinite)
    {b b' : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b) (hb' : IsIwahoriBiinvariantKernel m K L b') (g' : 𝒢) :
    (Function.support fun x : Gp ⧸ IwG =>
      singlePlaceKernel m K L ω v b (gI.symm x.out) * singlePlaceKernel m K L ω v b' ((gI.symm x.out)⁻¹ * g')).Finite ∧
    ∑ᶠ x : Gp ⧸ IwG, singlePlaceKernel m K L ω v b (gI.symm x.out) * singlePlaceKernel m K L ω v b' ((gI.symm x.out)⁻¹ * g') =
      singlePlaceKernel m K L ω v (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) b b') g' := by
  classical
  obtain ⟨hsum, hfin⟩ := IwahoriCosetAtPlace.sum_re (A := A) g2 hKi
    (fun x : Gp ⧸ IwG => singlePlaceKernel m K L ω v b (gI.symm x.out) * singlePlaceKernel m K L ω v b' ((gI.symm x.out)⁻¹ * g'))
    (fun x hx => IwahoriCosetAtPlace.kap_ne (left_ne_zero_of_mul hx))
  have ht : ∀ c, singlePlaceKernel m K L ω v b (gI.symm (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c).out) *
      singlePlaceKernel m K L ω v b' ((gI.symm (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c).out)⁻¹ * g') =
      b c.out * (if ∀ w, w ≠ v → ω g' w ∈ iwahoriSubgroup (L w) m then b' (c.out⁻¹ * ω g' v) else 0) := fun c => by
    rw [convolution_term_eq g2 _ _ (kap_inv P m K L ω v hKi b hb.1) (kap_inv P m K L ω v hKi b' hb'.1), IwahoriCosetAtPlace.kap_F,
      IwahoriCosetAtPlace.kap_Fg]
  obtain ⟨S, hS⟩ := hb.2
  have hB := ConvolutionSupport.finite_support_iwahori_cosets (L v) m hD S hS
  refine ⟨hfin (hB.subset fun c hc => ?_), ?_⟩
  · simp only [Function.mem_support, ht] at hc
    exact left_ne_zero_of_mul hc
  rw [hsum, finsum_congr ht]
  unfold singlePlaceKernel
  by_cases hc : ∀ w, w ≠ v → ω g' w ∈ iwahoriSubgroup (L w) m
  · simp only [if_pos hc]
    rfl
  · simp only [if_neg hc, mul_zero, finsum_zero]

end
end ConvolutionStructureConstants

theorem iwahoriConvolution_holds : ChangeOfWeight.IwahoriHeckeAction.KernelConvolutionComp := by
  intro A Δ Tp Γ _ _ _ _ U p 𝔇 𝒢 _ gI V Mi ac hac j P e m Pl _ K _ L ω hs v b b' k k' hb hb' hk hk'
  have hG : IsIwahoriBiinvariantKernel m K L (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) b b') :=
    ⟨ConvolutionSupport.cosetKernelConvolution_biinvariant₃ (L v) m hb.1 hb'.1, ConvolutionSupport.cosetKernelConvolution_finite_doubleCosets (L v) m hs.hD hb.2.choose hb'.2.choose hb.2.choose_spec
      hb'.2.choose_spec⟩
  refine ⟨hG, fun y => ?_⟩
  have o := okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hG (k + k')
  have o₁ := okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb k
  have o₂ := okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb' k'
  have hF : ∀ i n w, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) b b'))
      (singlePlaceShiftElement m K L ω v ^ (k + k')) n j w = hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v b)
      (singlePlaceShiftElement m K L ω v ^ k) n j (hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v b') (singlePlaceShiftElement m K L ω v ^ k') n j w) := by
    intro i n w
    unfold hkF
    rw [dif_pos (o i), dif_pos (o₁ i), dif_pos (o₂ i)]
    refine 𝔇.hk_conv n _ _ _ _ _ _ (o₁ i).1 (o₁ i).2 (o₂ i).1 (o₂ i).2 (o i).1 (o i).2 (fun g => ?_) j w
    obtain ⟨hfin, hsum⟩ := ConvolutionStructureConstants.sc_conv (IwG := 𝔇.IwG) (gI := gI) hs.g2 hs.hKi hs.hD hb hb' (gI.symm g)
    exact KernelConvolutionFinite.conv_psi 𝔇 gI V Mi ac _ _ _ _ _ _ _ (pow_add _ k k') (singlePlaceShiftElement_pow_mul_comm m K L ω v k') hk hk' g hfin hsum
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold hkM
    rw [awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, HeckeKernelComposition.limitHecke_convolution 𝔇 gI V Mi ac hac _ _ _ _ _ _ j o o₁ o₂ hF x]
end NearbyCycles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace NearbyCycles
namespace KernelProductCommutation

section
variable {A 𝒢 : Type} [CommRing A] [Group 𝒢] {Γ Tp : Type} [Group Γ] {P : HeckeMonoidDatum Γ 𝒢 Tp} {Gp : Type} [Group Gp]
  {IwG : Subgroup Gp} {gI : 𝒢 ≃* Gp} {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)]
  {L : ∀ v, DiscretelyValuedFieldData (K v)} {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

variable (m K L ω) in
open Classical in
def kProd (v w : Pl) (b : GL (Fin m) (K v) → A) (b' : GL (Fin m) (K w) → A) : 𝒢 → A := fun g =>
  if ∀ u, u ≠ v → u ≠ w → ω g u ∈ iwahoriSubgroup (L u) m then b (ω g v) * b' (ω g w) else 0

omit [DecidableEq Pl] in
theorem kProd_symm (v w : Pl) (b : GL (Fin m) (K v) → A) (b' : GL (Fin m) (K w) → A) :
    kProd m K L ω w v b' b = kProd m K L ω v w b b' := by
  classical
  funext g
  unfold kProd
  have e : (∀ u, u ≠ w → u ≠ v → ω g u ∈ iwahoriSubgroup (L u) m) ↔ ∀ u, u ≠ v → u ≠ w → ω g u ∈ iwahoriSubgroup (L u) m :=
    forall_congr' fun u => ⟨fun h a c => h c a, fun h a c => h c a⟩
  by_cases h : ∀ u, u ≠ v → u ≠ w → ω g u ∈ iwahoriSubgroup (L u) m
  · rw [if_pos (e.2 h), if_pos h, mul_comm]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h]

omit [DecidableEq Pl] in
theorem kProd_biinvariant (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) (v w : Pl) (b : GL (Fin m) (K v) → A)
    (b' : GL (Fin m) (K w) → A) (hb : ∀ a ∈ iwahoriSubgroup (L v) m, ∀ c ∈ iwahoriSubgroup (L v) m, ∀ x, b (a * x * c) = b x)
    (hb' : ∀ a ∈ iwahoriSubgroup (L w) m, ∀ c ∈ iwahoriSubgroup (L w) m, ∀ x, b' (a * x * c) = b' x) :
    ∀ a ∈ P.K, ∀ c ∈ P.K, ∀ g, kProd m K L ω v w b b' (a * g * c) = kProd m K L ω v w b b' g := by
  classical
  intro a ha c hc g
  rw [hKi] at ha hc
  unfold kProd
  simp only [map_mul, Pi.mul_apply]
  rw [hb _ (ha v) _ (hc v), hb' _ (ha w) _ (hc w)]
  congr 1
  refine propext (forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ => ?_)
  constructor
  · intro h
    have := (iwahoriSubgroup (L u) m).mul_mem ((iwahoriSubgroup (L u) m).mul_mem ((iwahoriSubgroup (L u) m).inv_mem (ha u)) h)
      ((iwahoriSubgroup (L u) m).inv_mem (hc u))
    simpa [mul_assoc] using this
  · intro h
    exact (iwahoriSubgroup (L u) m).mul_mem ((iwahoriSubgroup (L u) m).mul_mem (ha u) h) (hc u)

theorem kernel_inv_mulSingle_mul_eq_ite {v w : Pl} (hvw : v ≠ w) (b' : GL (Fin m) (K w) → A) (y : GL (Fin m) (K v)) (g : 𝒢)
    [Decidable (y⁻¹ * ω g v ∈ iwahoriSubgroup (L v) m ∧ ∀ u, u ≠ v → u ≠ w → ω g u ∈ iwahoriSubgroup (L u) m)] :
    singlePlaceKernel m K L ω w b' ((ω.symm (Pi.mulSingle v y))⁻¹ * g) =
      if y⁻¹ * ω g v ∈ iwahoriSubgroup (L v) m ∧ ∀ u, u ≠ v → u ≠ w → ω g u ∈ iwahoriSubgroup (L u) m then b' (ω g w) else 0 := by
  classical
  unfold singlePlaceKernel
  have e : (∀ u, u ≠ w → ω ((ω.symm (Pi.mulSingle v y))⁻¹ * g) u ∈ iwahoriSubgroup (L u) m) ↔
      (y⁻¹ * ω g v ∈ iwahoriSubgroup (L v) m ∧ ∀ u, u ≠ v → u ≠ w → ω g u ∈ iwahoriSubgroup (L u) m) := by
    constructor
    · intro h
      refine ⟨?_, fun u huv huw => ?_⟩
      · have := h v hvw
        rwa [IwahoriCosetAtPlace.inv_mulSingle_mul_apply_self] at this
      · have := h u huw
        rwa [IwahoriCosetAtPlace.inv_mulSingle_mul_apply_ne y g huv] at this
    · rintro ⟨h1, h2⟩ u huw
      by_cases huv : u = v
      · subst huv; rw [IwahoriCosetAtPlace.inv_mulSingle_mul_apply_self]; exact h1
      · rw [IwahoriCosetAtPlace.inv_mulSingle_mul_apply_ne y g huv]; exact h2 u huv huw
  by_cases h : y⁻¹ * ω g v ∈ iwahoriSubgroup (L v) m ∧ ∀ u, u ≠ v → u ≠ w → ω g u ∈ iwahoriSubgroup (L u) m
  · rw [if_pos (e.2 h), if_pos h, IwahoriCosetAtPlace.inv_mulSingle_mul_apply_ne y g (Ne.symm hvw)]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h]

theorem sc_comm {v w : Pl} (hvw : v ≠ w) (g2 : ∀ x, gI x ∈ IwG ↔ x ∈ P.K)
    (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) (b : GL (Fin m) (K v) → A) (b' : GL (Fin m) (K w) → A)
    (hb : ∀ a ∈ iwahoriSubgroup (L v) m, ∀ c ∈ iwahoriSubgroup (L v) m, ∀ x, b (a * x * c) = b x)
    (hb' : ∀ a ∈ iwahoriSubgroup (L w) m, ∀ c ∈ iwahoriSubgroup (L w) m, ∀ x, b' (a * x * c) = b' x) (g' : 𝒢) :
    (Function.support fun x : Gp ⧸ IwG =>
      singlePlaceKernel m K L ω v b (gI.symm x.out) * singlePlaceKernel m K L ω w b' ((gI.symm x.out)⁻¹ * g')).Finite ∧
    ∑ᶠ x : Gp ⧸ IwG, singlePlaceKernel m K L ω v b (gI.symm x.out) * singlePlaceKernel m K L ω w b' ((gI.symm x.out)⁻¹ * g') =
      kProd m K L ω v w b b' g' := by
  classical
  obtain ⟨hsum, hfin⟩ := IwahoriCosetAtPlace.sum_re (A := A) (v := v) g2 hKi
    (fun x : Gp ⧸ IwG => singlePlaceKernel m K L ω v b (gI.symm x.out) * singlePlaceKernel m K L ω w b' ((gI.symm x.out)⁻¹ * g'))
    (fun x hx => IwahoriCosetAtPlace.kap_ne (left_ne_zero_of_mul hx))
  have ht : ∀ c, singlePlaceKernel m K L ω v b (gI.symm (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c).out) *
      singlePlaceKernel m K L ω w b' ((gI.symm (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c).out)⁻¹ * g') =
      b c.out * (if c.out⁻¹ * ω g' v ∈ iwahoriSubgroup (L v) m ∧ ∀ u, u ≠ v → u ≠ w → ω g' u ∈ iwahoriSubgroup (L u) m
        then b' (ω g' w) else 0) := fun c => by
    rw [ConvolutionStructureConstants.convolution_term_eq g2 _ _ (kap_inv P m K L ω v hKi b hb) (kap_inv P m K L ω w hKi b' hb'), IwahoriCosetAtPlace.kap_F,
      kernel_inv_mulSingle_mul_eq_ite hvw]
  set c0 : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m := QuotientGroup.mk (ω g' v) with hc0
  have hz : ∀ c, c ≠ c0 → singlePlaceKernel m K L ω v b (gI.symm (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c).out) *
      singlePlaceKernel m K L ω w b' ((gI.symm (IwahoriCosetAtPlace.iwahoriCosetAt IwG gI m K L ω v c).out)⁻¹ * g') = 0 := fun c hc => by
    rw [ht, if_neg, mul_zero]
    rintro ⟨h1, -⟩
    apply hc
    rw [← QuotientGroup.out_eq' c, hc0, QuotientGroup.eq]
    exact h1
  refine ⟨hfin ((Set.finite_singleton c0).subset fun c hc => ?_), ?_⟩
  · by_contra h
    exact hc (hz c h)
  rw [hsum, finsum_eq_single _ c0 hz, ht]
  obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (iwahoriSubgroup (L v) m) (ω g' v)
  rw [hc0, hi, show b (ω g' v * i) = b (ω g' v) by simpa using hb 1 (iwahoriSubgroup (L v) m).one_mem i i.2 (ω g' v),
    show (ω g' v * i)⁻¹ * ω g' v = (i : GL (Fin m) (K v))⁻¹ by group]
  unfold kProd
  by_cases h : ∀ u, u ≠ v → u ≠ w → ω g' u ∈ iwahoriSubgroup (L u) m
  · rw [if_pos ⟨(iwahoriSubgroup (L v) m).inv_mem i.2, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h, mul_zero]

end
end KernelProductCommutation
end NearbyCycles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace NearbyCycles

theorem iwahoriCommutation_holds : ChangeOfWeight.IwahoriHeckeAction.HeckeOperatorsCommute₃ := by
  intro A Δ Tp Γ _ _ _ _ U p 𝔇 𝒢 _ gI V Mi ac hac j P e m Pl _ K _ L ω hs v w hvw b b' k k' hb hb' hk hk' y
  have ov := okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb k
  have ow := okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb' k'
  have hzz : singlePlaceShiftElement m K L ω v ^ k * singlePlaceShiftElement m K L ω w ^ k' = singlePlaceShiftElement m K L ω w ^ k' * singlePlaceShiftElement m K L ω v ^ k :=
    (singlePlaceShiftElement_pow_mul_comm m K L ω w k' _).symm
  have hzc : ∀ h, singlePlaceShiftElement m K L ω v ^ k * singlePlaceShiftElement m K L ω w ^ k' * h = h * (singlePlaceShiftElement m K L ω v ^ k * singlePlaceShiftElement m K L ω w ^ k') :=
    fun h => by rw [mul_assoc, singlePlaceShiftElement_pow_mul_comm m K L ω w k' h, ← mul_assoc, singlePlaceShiftElement_pow_mul_comm m K L ω v k h, mul_assoc]
  have hF : ∀ i n u, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v b) (singlePlaceShiftElement m K L ω v ^ k) n j
      (hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω w b') (singlePlaceShiftElement m K L ω w ^ k') n j u) =
      hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω w b') (singlePlaceShiftElement m K L ω w ^ k') n j
      (hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v b) (singlePlaceShiftElement m K L ω v ^ k) n j u) := by
    intro i n u
    have c1 : ∀ g, quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (KernelProductCommutation.kProd m K L ω v w b b')
        (singlePlaceShiftElement m K L ω v ^ k * singlePlaceShiftElement m K L ω w ^ k') g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG,
        (quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v b) (singlePlaceShiftElement m K L ω v ^ k) x.out).comp
          (quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω w b') (singlePlaceShiftElement m K L ω w ^ k') (x.out⁻¹ * g)) :=
      fun g => by
        obtain ⟨hfin, hsum⟩ := KernelProductCommutation.sc_comm (IwG := 𝔇.IwG) (gI := gI) hvw hs.g2 hs.hKi b b' hb.1 hb'.1 (gI.symm g)
        exact KernelConvolutionFinite.conv_psi 𝔇 gI V Mi ac _ _ _ _ _ _ _ rfl (singlePlaceShiftElement_pow_mul_comm m K L ω w k') hk hk' g hfin hsum
    have c2 : ∀ g, quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (KernelProductCommutation.kProd m K L ω v w b b')
        (singlePlaceShiftElement m K L ω v ^ k * singlePlaceShiftElement m K L ω w ^ k') g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG,
        (quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω w b') (singlePlaceShiftElement m K L ω w ^ k') x.out).comp
          (quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v b) (singlePlaceShiftElement m K L ω v ^ k) (x.out⁻¹ * g)) :=
      fun g => by
        obtain ⟨hfin, hsum⟩ := KernelProductCommutation.sc_comm (IwG := 𝔇.IwG) (gI := gI) (Ne.symm hvw) hs.g2 hs.hKi b' b hb'.1 hb.1
          (gI.symm g)
        rw [KernelProductCommutation.kProd_symm] at hsum
        exact KernelConvolutionFinite.conv_psi 𝔇 gI V Mi ac _ _ _ _ _ _ _ hzz (singlePlaceShiftElement_pow_mul_comm m K L ω v k) hk' hk g hfin hsum
    have h3 := kernelEndomorphism_equivariant 𝔇 gI V Mi ac P e hs.g1 hs.g2 hs.hKM hs.action_eq_on_level (stable_filtration_step V Mi ac hac i)
      (KernelProductCommutation.kProd m K L ω v w b b') (KernelProductCommutation.kProd_biinvariant hs.hKi v w b b' hb.1 hb'.1) _ hzc
    have f3 := KernelConvolutionFinite.convFin 𝔇 _ _ (ow i).1 (ov i).2 (ow i).2 _ c1
    unfold hkF
    rw [dif_pos (ov i), dif_pos (ow i)]
    exact (𝔇.hk_conv n _ _ _ _ _ _ (ov i).1 (ov i).2 (ow i).1 (ow i).2 h3 f3 c1 j u).symm.trans
      (𝔇.hk_conv n _ _ _ _ _ _ (ow i).1 (ow i).2 (ov i).1 (ov i).2 h3 f3 c2 j u)
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold hkM
    rw [awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, HeckeKernelComposition.limitHecke_comp₂ 𝔇 gI V Mi ac hac _ _ _ _ _ _ _ _ j ov ow ow ov hF x]

end NearbyCycles
end
end
