import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.InducedFunctionInclusion
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.GeneratingSets
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.NilpotentEvaluation
import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)

def iwahoriCosetMap (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') : GL (Fin m) K ⧸ iwahoriSubgroup L m → 𝔇.Gp ⧸ 𝔇.IwG :=
  Quotient.map' (fun h => ι.symm (h, 1)) (fun h₁ h₂ e => by
    rw [QuotientGroup.leftRel_apply] at e ⊢
    rw [memIw 𝔇 L m IwG' ι hI]
    simp [e])

theorem fin_supp (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | extendedKernel 𝔇 m IwG' ι κ x.out ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := hκ.2
  refine (S.finite_toSet.biUnion fun s _ => (hD K L m s).image (iwahoriCosetMap 𝔇 L m IwG' ι hI)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq, extendedKernel] at hx
  split_ifs at hx with h2
  swap
  · exact absurd rfl hx
  obtain ⟨s, hs, a, ha, b, hb, e⟩ := hS _ hx
  refine Set.mem_biUnion hs ⟨QuotientGroup.mk ((⟨a, ha⟩ : iwahoriSubgroup L m) * s), ⟨⟨a, ha⟩, rfl⟩, ?_⟩
  rw [← QuotientGroup.out_eq' x]
  show QuotientGroup.mk (ι.symm (a * s, 1)) = QuotientGroup.mk x.out
  rw [QuotientGroup.eq, memIw 𝔇 L m IwG' ι hI]
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv,
    inv_one, one_mul]
  refine ⟨?_, h2⟩
  rw [e, inv_mul_cancel_left]
  exact hb

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (nv : Tp → A)

theorem shiftedActionKernel_refl_apply {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (κ : 𝔇.Gp → A) (zk y : 𝔇.Gp) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW κ zk y =
      open Classical in if h : zk * y ∈ Mo then κ y • IwahoriHeckeAction.quotientActionEnd V Mo ρ hW ⟨_, h⟩ else 0 := rfl

theorem quotientActionEnd_mul {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (a b : Mo) :
    IwahoriHeckeAction.quotientActionEnd V Mo ρ hW (a * b) = (IwahoriHeckeAction.quotientActionEnd V Mo ρ hW a).comp (IwahoriHeckeAction.quotientActionEnd V Mo ρ hW b) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  simp only [IwahoriHeckeAction.quotientActionEnd, map_mul]
  rfl

theorem rho_emb (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (δ : Δ) (h : 𝔇.emb δ ∈ Mo) :
    ρ ⟨_, h⟩ = nv (𝔇.cls δ) • V.act δ := by
  obtain ⟨h', e⟩ := hρ δ
  exact e

theorem quotientActionEnd_emb (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (δ : Δ) (hδ : 𝔇.cls δ = 1) (h : 𝔇.emb δ ∈ Mo) :
    IwahoriHeckeAction.quotientActionEnd V Mo ρ hW ⟨_, h⟩ = (Pk.finiteQuotientModule V W).act δ := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  show Submodule.Quotient.mk (ρ ⟨_, h⟩ v) = Submodule.Quotient.mk (V.act δ v)
  rw [rho_emb 𝔇 V Mo ρ nv hρ δ h, hδ, hnv, one_smul]

theorem okK (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (zk : 𝔇.Gp) (hz : ∀ g, zk * g = g * zk)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) :
    IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) zk := by
  refine ⟨fun k k' g hk hk' => ?_, (fin_supp 𝔇 L m IwG' ι hI hD κ hκ).subset fun x hx h0 => hx ?_⟩
  · have e1 : 𝔇.emb k ∈ Mo := (hρ k).1
    have e2 : 𝔇.emb k' ∈ Mo := (hρ k').1
    have hzy : zk * (𝔇.emb k * g * 𝔇.emb k') = 𝔇.emb k * (zk * g) * 𝔇.emb k' := by
      rw [← mul_assoc, ← mul_assoc, hz (𝔇.emb k), mul_assoc (𝔇.emb k) zk g]
    have hkap : extendedKernel 𝔇 m IwG' ι κ (𝔇.emb k * g * 𝔇.emb k') = extendedKernel 𝔇 m IwG' ι κ g :=
      extendedKernel_biinvariant 𝔇 L m IwG' ι hI κ hκ.1 _ _ g (𝔇.iwahori_emb_mem k hk) (𝔇.iwahori_emb_mem k' hk')
    rw [shiftedActionKernel_refl_apply, shiftedActionKernel_refl_apply]
    by_cases hm : zk * g ∈ Mo
    · have hm' : zk * (𝔇.emb k * g * 𝔇.emb k') ∈ Mo := by
        rw [hzy]; exact Mo.mul_mem (Mo.mul_mem e1 hm) e2
      rw [dif_pos hm', dif_pos hm, hkap]
      have e : (⟨_, hm'⟩ : Mo) = ⟨_, e1⟩ * ⟨_, hm⟩ * ⟨_, e2⟩ := Subtype.ext hzy
      rw [e, quotientActionEnd_mul, quotientActionEnd_mul, quotientActionEnd_emb 𝔇 V Mo ρ nv hρ hnv hW k hk, quotientActionEnd_emb 𝔇 V Mo ρ nv hρ hnv hW k' hk']
      ext v
      simp
    · have hm' : zk * (𝔇.emb k * g * 𝔇.emb k') ∉ Mo := by
        intro h
        apply hm
        obtain ⟨k₂, -, e₂⟩ := 𝔇.iwahori_surjective _ (𝔇.IwG.inv_mem (𝔇.iwahori_emb_mem k hk))
        obtain ⟨k₃, -, e₃⟩ := 𝔇.iwahori_surjective _ (𝔇.IwG.inv_mem (𝔇.iwahori_emb_mem k' hk'))
        have : zk * g = 𝔇.emb k₂ * (zk * (𝔇.emb k * g * 𝔇.emb k')) * 𝔇.emb k₃ := by
          rw [hzy, e₂, e₃]; group
        rw [this]
        exact Mo.mul_mem (Mo.mul_mem (hρ k₂).1 h) (hρ k₃).1
      rw [dif_neg hm', dif_neg hm]
      simp
  · rw [shiftedActionKernel_refl_apply]
    split_ifs
    · rw [h0, zero_smul]
    · rfl

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

theorem goodKernel_add {G A : Type} [Group G] [CommRing A] {H : Subgroup G} {f g : G → A} (hf : GoodK H f) (hg : GoodK H g) :
    GoodK H (f + g) := by
  classical
  refine ⟨fun a ha b hb x => by simp [hf.1 a ha b hb, hg.1 a ha b hb], ?_⟩
  obtain ⟨S, hS⟩ := hf.2
  obtain ⟨T, hT⟩ := hg.2
  refine ⟨S ∪ T, fun x hx => ?_⟩
  by_cases h : f x = 0
  · have : g x ≠ 0 := by simpa [h] using hx
    obtain ⟨s, hs, r⟩ := hT x this
    exact ⟨s, Finset.mem_union_right _ hs, r⟩
  · obtain ⟨s, hs, r⟩ := hS x h
    exact ⟨s, Finset.mem_union_left _ hs, r⟩

theorem goodKernel_smul {G A : Type} [Group G] [CommRing A] {H : Subgroup G} {f : G → A} (hf : GoodK H f) (c : A) :
    GoodK H (c • f) := by
  refine ⟨fun a ha b hb x => by simp [hf.1 a ha b hb], ?_⟩
  obtain ⟨S, hS⟩ := hf.2
  exact ⟨S, fun x hx => hS x fun h => hx (by simp [h])⟩

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i)

abbrev fG (i : ℕ) (κ : GL (Fin m) K → A) (k n j : ℕ) :=
  IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i) (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) n j

theorem extendedKernel_add (κ₁ κ₂ : GL (Fin m) K → A) : extendedKernel 𝔇 m IwG' ι (κ₁ + κ₂) = extendedKernel 𝔇 m IwG' ι κ₁ + extendedKernel 𝔇 m IwG' ι κ₂ := by
  funext g; simp only [extendedKernel, Pi.add_apply]; split_ifs <;> simp

theorem extendedKernel_smul (c : A) (κ : GL (Fin m) K → A) : extendedKernel 𝔇 m IwG' ι (c • κ) = c • extendedKernel 𝔇 m IwG' ι κ := by
  funext g; simp only [extendedKernel, Pi.smul_apply]; split_ifs <;> simp

theorem shiftedActionKernel_add {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (κ₁ κ₂ : 𝔇.Gp → A) (zk : 𝔇.Gp) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (κ₁ + κ₂) zk =
      IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW κ₁ zk + IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW κ₂ zk := by
  funext y; simp only [shiftedActionKernel_refl_apply, Pi.add_apply]; split_ifs <;> simp [add_smul]

theorem shiftedActionKernel_smul {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (c : A) (κ : 𝔇.Gp → A) (zk : 𝔇.Gp) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (c • κ) zk = c • IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW κ zk := by
  funext y; simp only [shiftedActionKernel_refl_apply, Pi.smul_apply]; split_ifs <;> simp [mul_smul]

theorem kernelHeckeOperator_eq_hecke {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (κ : 𝔇.Gp → A) (zk : 𝔇.Gp)
    (ok : IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW κ zk) (n j : ℕ) (v) :
    IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW κ zk n j v = 𝔇.hk n _ _ _ ok.1 ok.2 j v := by
  unfold IwahoriHeckeAction.hkF; rw [dif_pos ok]

theorem kernelHeckeOperator_add {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (κ₁ κ₂ : 𝔇.Gp → A) (zk : 𝔇.Gp)
    (o₁ : IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW κ₁ zk) (o₂ : IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW κ₂ zk)
    (o₃ : IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW (κ₁ + κ₂) zk) (n j : ℕ) (v) :
    IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (κ₁ + κ₂) zk n j v =
      IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW κ₁ zk n j v + IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW κ₂ zk n j v := by
  rw [kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ hW _ _ o₁, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ hW _ _ o₂, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ hW _ _ o₃]
  have e := shiftedActionKernel_add 𝔇 V Mo ρ hW κ₁ κ₂ zk
  rw [IwahoriHeckeAction.heckeOperator_congr 𝔇 n _ _ _ _ o₃.1 o₃.2 (by rw [← e]; exact o₃.1) (by rw [← e]; exact o₃.2) e]
  exact 𝔇.hk_add n _ _ _ _ o₁.1 o₁.2 o₂.1 o₂.2 _ _ j v

theorem kernelHeckeOperator_smul_kernel {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (c : A) (κ : 𝔇.Gp → A) (zk : 𝔇.Gp)
    (o₁ : IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW κ zk) (o₃ : IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW (c • κ) zk)
    (n j : ℕ) (v) :
    IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW (c • κ) zk n j v = 𝔇.s n c • IwahoriHeckeAction.hkF 𝔇 (MulEquiv.refl _) V Mo ρ hW κ zk n j v := by
  rw [kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ hW _ _ o₁, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ hW _ _ o₃]
  have e := shiftedActionKernel_smul 𝔇 V Mo ρ hW c κ zk
  rw [IwahoriHeckeAction.heckeOperator_congr 𝔇 n _ _ _ _ o₃.1 o₃.2 (by rw [← e]; exact o₃.1) (by rw [← e]; exact o₃.2) e]
  exact 𝔇.hk_smul n _ _ _ o₁.1 o₁.2 c _ _ j v

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

theorem finsum_inj {α β M : Type} [AddCommMonoid M] (e : β → α) (he : Injective e) (F : α → M)
    (hs : support F ⊆ Set.range e) : ∑ᶠ x, F x = ∑ᶠ y, F (e y) := by
  rw [← finsum_mem_univ (fun y => F (e y)), ← finsum_mem_image he.injOn, Set.image_univ, finsum_mem_def,
    Set.indicator_eq_self.2 hs]

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG')

theorem iwahoriCosetMap_mk (h : GL (Fin m) K) :
    iwahoriCosetMap 𝔇 L m IwG' ι hI (QuotientGroup.mk h) = QuotientGroup.mk (ι.symm (h, 1)) := rfl

theorem iwahoriCosetMap_injective : Injective (iwahoriCosetMap 𝔇 L m IwG' ι hI) := by
  intro a b e
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      rw [iwahoriCosetMap_mk, iwahoriCosetMap_mk, QuotientGroup.eq, memIw 𝔇 L m IwG' ι hI] at e
      rw [QuotientGroup.eq]
      simpa using e.1

theorem exists_out_iwahoriCosetMap_eq (y : GL (Fin m) K ⧸ iwahoriSubgroup L m) :
    ∃ w ∈ 𝔇.IwG, (iwahoriCosetMap 𝔇 L m IwG' ι hI y).out = ι.symm (y.out, 1) * w := by
  have e : iwahoriCosetMap 𝔇 L m IwG' ι hI y = QuotientGroup.mk (ι.symm (y.out, 1)) := by
    conv_lhs => rw [← QuotientGroup.out_eq' y]
    rfl
  have := QuotientGroup.eq.1 (e.symm.trans (QuotientGroup.out_eq' _).symm)
  exact ⟨_, this, by group⟩

include hI in
theorem extendedKernel_convolution (κ₁ κ₂ : GL (Fin m) K → A) (h₁ : ∀ a ∈ iwahoriSubgroup L m, ∀ b ∈ iwahoriSubgroup L m, ∀ x, κ₁ (a * x * b) = κ₁ x)
    (h₂ : ∀ a ∈ iwahoriSubgroup L m, ∀ b ∈ iwahoriSubgroup L m, ∀ x, κ₂ (a * x * b) = κ₂ x) (g : 𝔇.Gp) :
    extendedKernel 𝔇 m IwG' ι (cosetKernelConvolution₂ (iwahoriSubgroup L m) κ₁ κ₂) g =
      ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG, extendedKernel 𝔇 m IwG' ι κ₁ x.out * extendedKernel 𝔇 m IwG' ι κ₂ (x.out⁻¹ * g) := by
  rw [finsum_inj (iwahoriCosetMap 𝔇 L m IwG' ι hI) (iwahoriCosetMap_injective 𝔇 L m IwG' ι hI)]
  · have key : ∀ y : GL (Fin m) K ⧸ iwahoriSubgroup L m,
        extendedKernel 𝔇 m IwG' ι κ₁ (iwahoriCosetMap 𝔇 L m IwG' ι hI y).out * extendedKernel 𝔇 m IwG' ι κ₂ ((iwahoriCosetMap 𝔇 L m IwG' ι hI y).out⁻¹ * g) =
          κ₁ y.out * extendedKernel 𝔇 m IwG' ι κ₂ ((ι.symm (y.out, 1))⁻¹ * g) := by
      intro y
      obtain ⟨w, hw, e⟩ := exists_out_iwahoriCosetMap_eq 𝔇 L m IwG' ι hI y
      rw [e]
      have a1 := extendedKernel_biinvariant 𝔇 L m IwG' ι hI κ₁ h₁ 1 w (ι.symm (y.out, 1)) (𝔇.IwG.one_mem) hw
      have a2 := extendedKernel_biinvariant 𝔇 L m IwG' ι hI κ₂ h₂ w⁻¹ 1 ((ι.symm (y.out, 1))⁻¹ * g) (𝔇.IwG.inv_mem hw) (𝔇.IwG.one_mem)
      rw [one_mul] at a1
      rw [mul_one] at a2
      rw [a1, mul_inv_rev, mul_assoc, a2]
      congr 1
      simp [extendedKernel, IwG'.one_mem]
    simp_rw [key]
    unfold extendedKernel cosetKernelConvolution₂
    by_cases hg : (ι g).2 ∈ IwG'
    · rw [if_pos hg]
      refine finsum_congr fun y => ?_
      simp [hg]
    · rw [if_neg hg]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
      simp [hg]
  · intro x hx
    have h0 : extendedKernel 𝔇 m IwG' ι κ₁ x.out ≠ 0 := fun h => hx (by simp [h])
    have h2 : (ι x.out).2 ∈ IwG' := by
      by_contra h; exact h0 (by simp [extendedKernel, h])
    refine ⟨QuotientGroup.mk (ι x.out).1, ?_⟩
    rw [iwahoriCosetMap_mk]
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rw [QuotientGroup.eq, memIw 𝔇 L m IwG' ι hI]
    simpa using h2

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A)

open Classical in
def bQ {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (k : ℕ) (g : 𝔇.Gp) : Module.End A (Pk.finiteQuotientModule V W).X :=
  if h : centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo then IwahoriHeckeAction.quotientActionEnd V Mo ρ hW ⟨_, h⟩ else 0

theorem term_eq (κ₁ κ₂ : GL (Fin m) K → A) (k₁ k₂ : ℕ)
    (hv₁ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₁ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₁ * g ∈ Mo)
    (hv₂ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₂ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₂ * g ∈ Mo)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (a g : 𝔇.Gp) :
    (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ₁) (centralUniformizerElement 𝔇 L m ι ^ k₁) a).comp
      (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ₂) (centralUniformizerElement 𝔇 L m ι ^ k₂) (a⁻¹ * g)) =
      (extendedKernel 𝔇 m IwG' ι κ₁ a * extendedKernel 𝔇 m IwG' ι κ₂ (a⁻¹ * g)) • bQ 𝔇 L m ι V Mo ρ hW (k₁ + k₂) g := by
  rw [shiftedActionKernel_refl_apply, shiftedActionKernel_refl_apply]
  by_cases h1 : extendedKernel 𝔇 m IwG' ι κ₁ a = 0
  · split_ifs <;> simp [h1]
  by_cases h2 : extendedKernel 𝔇 m IwG' ι κ₂ (a⁻¹ * g) = 0
  · split_ifs <;> simp [h2]
  have m1 := hv₁ a h1
  have m2 := hv₂ _ h2
  have he : centralUniformizerElement 𝔇 L m ι ^ (k₁ + k₂) * g = (centralUniformizerElement 𝔇 L m ι ^ k₁ * a) * (centralUniformizerElement 𝔇 L m ι ^ k₂ * (a⁻¹ * g)) := by
    rw [mul_assoc, ← mul_assoc a, ← zG_pow_mul_comm 𝔇 L m ι k₂ a, pow_add]
    group
  have m3 : centralUniformizerElement 𝔇 L m ι ^ (k₁ + k₂) * g ∈ Mo := by rw [he]; exact Mo.mul_mem m1 m2
  rw [dif_pos m1, dif_pos m2]
  unfold bQ
  rw [dif_pos m3]
  have e : (⟨_, m3⟩ : Mo) = ⟨_, m1⟩ * ⟨_, m2⟩ := Subtype.ext he
  rw [e, quotientActionEnd_mul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

theorem shiftedActionKernel_convolution (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (κ₁ κ₂ : GL (Fin m) K → A) (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (g₂ : GoodK (iwahoriSubgroup L m) κ₂) (k₁ k₂ : ℕ)
    (hv₁ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₁ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₁ * g ∈ Mo)
    (hv₂ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₂ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₂ * g ∈ Mo)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (g : 𝔇.Gp) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι (cosetKernelConvolution₂ (iwahoriSubgroup L m) κ₁ κ₂)) (centralUniformizerElement 𝔇 L m ι ^ (k₁ + k₂)) g =
      ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG, (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ₁) (centralUniformizerElement 𝔇 L m ι ^ k₁) x.out).comp
        (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ₂) (centralUniformizerElement 𝔇 L m ι ^ k₂) (x.out⁻¹ * g)) := by
  refine Eq.trans ?_ (finsum_congr fun (x : 𝔇.Gp ⧸ 𝔇.IwG) => term_eq 𝔇 L m IwG' ι V Mo ρ κ₁ κ₂ k₁ k₂ hv₁ hv₂ hW x.out g).symm
  rw [← finsum_smul', ← extendedKernel_convolution 𝔇 L m IwG' ι hI κ₁ κ₂ g₁.1 g₂.1, shiftedActionKernel_refl_apply]
  · unfold bQ
    split_ifs <;> simp
  · refine (fin_supp 𝔇 L m IwG' ι hI hD κ₁ g₁).subset fun x hx h0 => hx ?_
    simp [h0]

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A)

theorem levelKernelOperator_convolution (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)
    (κ₁ κ₂ : GL (Fin m) K → A) (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (g₂ : GoodK (iwahoriSubgroup L m) κ₂) (k₁ k₂ : ℕ)
    (hv₁ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₁ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₁ * g ∈ Mo)
    (hv₂ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₂ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₂ * g ∈ Mo) (i n j : ℕ) (v) :
    fG 𝔇 L m IwG' ι V Mo ρ hac i (cosetKernelConvolution₂ (iwahoriSubgroup L m) κ₁ κ₂) (k₁ + k₂) n j v =
      fG 𝔇 L m IwG' ι V Mo ρ hac i κ₁ k₁ n j (fG 𝔇 L m IwG' ι V Mo ρ hac i κ₂ k₂ n j v) := by
  have o₁ := okK 𝔇 L m IwG' ι V Mo ρ nv hI hD hρ hnv κ₁ g₁ _ (zG_pow_mul_comm 𝔇 L m ι k₁) (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  have o₂ := okK 𝔇 L m IwG' ι V Mo ρ nv hI hD hρ hnv κ₂ g₂ _ (zG_pow_mul_comm 𝔇 L m ι k₂) (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  have o₃ := okK 𝔇 L m IwG' ι V Mo ρ nv hI hD hρ hnv _ (goodK_cosetKernelConvolution hD L m κ₁ κ₂ g₁ g₂) _
    (zG_pow_mul_comm 𝔇 L m ι (k₁ + k₂)) (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  unfold fG
  rw [kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₁, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₂, kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ o₃]
  exact 𝔇.hk_conv n _ _ _ _ _ _ o₁.1 o₁.2 o₂.1 o₂.2 o₃.1 o₃.2
    (shiftedActionKernel_convolution 𝔇 L m IwG' ι V Mo ρ hI hD κ₁ κ₂ g₁ g₂ k₁ k₂ hv₁ hv₂ _) j v

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  (V : ProfiniteCoefficientModule A Δ) (t : Tp) (W : Pk.OpenStableSubmodule V)

open Classical in
def psT : 𝔇.Gp → Module.End A (Pk.finiteQuotientModule V W).X := fun y =>
  if h : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y then (Pk.finiteQuotientModule V W).act h.choose else 0

variable {𝔇 V t W}

theorem classActionKernel_emb (hinj : Function.Injective 𝔇.emb) (δ : Δ) (hδ : 𝔇.cls δ = t) :
    psT 𝔇 V t W (𝔇.emb δ) = (Pk.finiteQuotientModule V W).act δ := by
  have h : ∃ δ', 𝔇.cls δ' = t ∧ 𝔇.emb δ' = 𝔇.emb δ := ⟨δ, hδ, rfl⟩
  unfold psT
  rw [dif_pos h, hinj h.choose_spec.2]

theorem not_img (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
    (k k' : Δ) (g : 𝔇.Gp) (hk : 𝔇.cls k = 1) (hk' : 𝔇.cls k' = 1) (hg : ¬ ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g) :
    ¬ ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = 𝔇.emb k * g * 𝔇.emb k' := by
  rintro ⟨δ, hδ, e⟩
  apply hg
  obtain ⟨k₂, h₂, e₂⟩ := 𝔇.iwahori_surjective _ (𝔇.IwG.inv_mem (𝔇.iwahori_emb_mem k hk))
  obtain ⟨k₃, h₃, e₃⟩ := 𝔇.iwahori_surjective _ (𝔇.IwG.inv_mem (𝔇.iwahori_emb_mem k' hk'))
  refine ⟨k₂ * δ * k₃, by rw [hCls k₂ δ k₃ h₂ h₃]; exact hδ, ?_⟩
  rw [map_mul, map_mul, e, e₂, e₃]; group

theorem classActionKernel_biequivariant (hinj : Function.Injective 𝔇.emb)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') :
    ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 → psT 𝔇 V t W (𝔇.emb k * g * 𝔇.emb k') =
      ((Pk.finiteQuotientModule V W).act k).comp ((psT 𝔇 V t W g).comp ((Pk.finiteQuotientModule V W).act k')) := by
  intro k k' g hk hk'
  by_cases hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
  · obtain ⟨δ, hδ, rfl⟩ := hg
    rw [← map_mul, ← map_mul, classActionKernel_emb hinj _ (by rw [hCls k δ k' hk hk']; exact hδ), classActionKernel_emb hinj δ hδ, map_mul,
      map_mul]
    rfl
  · unfold psT
    rw [dif_neg (not_img hCls k k' g hk hk' hg), dif_neg hg]
    simp

theorem classActionKernel_finite_support (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | psT 𝔇 V t W x.out ≠ 0}.Finite := by
  refine hfin.subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq, psT] at hx ⊢
  split_ifs at hx with h
  · obtain ⟨δ, hδ, e⟩ := h
    exact ⟨δ, hδ, by rw [e, QuotientGroup.out_eq']⟩
  · exact absurd rfl hx

theorem hk_psT_eq_ut_smul (hinj : Function.Injective 𝔇.emb)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) (n j : ℕ) (v) :
    𝔇.hk n (Pk.finiteQuotientModule V W) (Pk.finiteQuotientModule V W) (psT 𝔇 V t W) (classActionKernel_biequivariant hinj hCls) (classActionKernel_finite_support hfin) j v = 𝔇.ut n t • v :=
  𝔇.patchedHeckeKernelAction n _ t _ _ _ (fun δ hδ => classActionKernel_emb hinj δ hδ)
    (fun g hg => by unfold psT; rw [dif_neg]; rintro ⟨δ, hδ, e⟩; exact hg δ hδ e) j v

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A)

theorem shiftedActionKernel_eq_smul_classActionKernel (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hinj : Function.Injective 𝔇.emb)
    (t : Tp) (κ : GL (Fin m) K → A)
    (hκ : ∀ y, extendedKernel 𝔇 m IwG' ι κ y = open Classical in if ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y then 1 else 0)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ 0) = nv t • psT 𝔇 V t W := by
  funext y
  rw [shiftedActionKernel_refl_apply, hκ y, Pi.smul_apply]
  by_cases h : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y
  · obtain ⟨δ, hδ, rfl⟩ := h
    have hm : centralUniformizerElement 𝔇 L m ι ^ 0 * 𝔇.emb δ ∈ Mo := by rw [pow_zero, one_mul]; exact (hρ δ).1
    rw [dif_pos hm, if_pos ⟨δ, hδ, rfl⟩, one_smul, classActionKernel_emb hinj δ hδ]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    have e : (⟨_, hm⟩ : Mo) = ⟨_, (hρ δ).1⟩ := Subtype.ext (by simp)
    rw [e]
    show Submodule.Quotient.mk (p := W.1) (ρ ⟨_, (hρ δ).1⟩ v) = nv t • Submodule.Quotient.mk (p := W.1) (V.act δ v)
    rw [rho_emb 𝔇 V Mo ρ nv hρ δ, hδ]
    rfl
  · rw [if_neg h]
    have : psT 𝔇 V t W y = 0 := by unfold psT; rw [dif_neg h]
    rw [this, smul_zero]
    split_ifs <;> simp

theorem levelKernelOperator_class_indicator (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)
    (hinj : Function.Injective 𝔇.emb)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (t : Tp)
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (κ : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) κ)
    (hκ : ∀ y, extendedKernel 𝔇 m IwG' ι κ y = open Classical in if ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y then 1 else 0)
    (i n j : ℕ) (v) : fG 𝔇 L m IwG' ι V Mo ρ hac i κ 0 n j v = 𝔇.s n (nv t) • 𝔇.ut n t • v := by
  have ok := okK 𝔇 L m IwG' ι V Mo ρ nv hI hD hρ hnv κ hg (centralUniformizerElement 𝔇 L m ι ^ 0) (zG_pow_mul_comm 𝔇 L m ι 0)
    (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  unfold fG
  rw [kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ ok]
  have e := shiftedActionKernel_eq_smul_classActionKernel 𝔇 L m IwG' ι V Mo ρ nv hρ hinj t κ hκ (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  rw [IwahoriHeckeAction.heckeOperator_congr 𝔇 n _ _ _ _ ok.1 ok.2 (by rw [← e]; exact ok.1) (by rw [← e]; exact ok.2) e,
    𝔇.hk_smul n _ _ _ (classActionKernel_biequivariant hinj hCls) (classActionKernel_finite_support hfin) (nv t) _ _ j v, hk_psT_eq_ut_smul hinj hCls hfin]

theorem shiftedActionKernel_shift (hzM : centralUniformizerElement 𝔇 L m ι ∈ Mo) (c : A) (hzc : ∀ v, ρ ⟨_, hzM⟩ v = c • v) (κ : GL (Fin m) K → A)
    (k r : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo) {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ (k + r)) =
      c ^ r • IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) := by
  funext y
  rw [Pi.smul_apply, shiftedActionKernel_refl_apply, shiftedActionKernel_refl_apply]
  by_cases h0 : extendedKernel 𝔇 m IwG' ι κ y = 0
  · split_ifs <;> simp [h0]
  have h1 := hv y h0
  have he : centralUniformizerElement 𝔇 L m ι ^ (k + r) * y = centralUniformizerElement 𝔇 L m ι ^ r * (centralUniformizerElement 𝔇 L m ι ^ k * y) := by
    rw [add_comm k r, pow_add, mul_assoc]
  have h2 : centralUniformizerElement 𝔇 L m ι ^ (k + r) * y ∈ Mo := by rw [he]; exact Mo.mul_mem (Mo.pow_mem hzM r) h1
  rw [dif_pos h2, dif_pos h1]
  have e : (⟨_, h2⟩ : Mo) = ⟨_, hzM⟩ ^ r * ⟨_, h1⟩ := Subtype.ext (by rw [Submonoid.coe_mul, SubmonoidClass.coe_pow]; exact he)
  have hE : ρ ⟨_, hzM⟩ = c • 1 := LinearMap.ext fun v => by rw [hzc]; rfl
  rw [e]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  show Submodule.Quotient.mk (p := W.1) (extendedKernel 𝔇 m IwG' ι κ y • ρ (⟨_, hzM⟩ ^ r * ⟨_, h1⟩) v) =
    Submodule.Quotient.mk (p := W.1) (c ^ r • extendedKernel 𝔇 m IwG' ι κ y • ρ ⟨_, h1⟩ v)
  rw [map_mul, map_pow, hE, smul_pow, one_pow]
  congr 1
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
  exact smul_comm _ _ _

theorem levelKernelOperator_shift (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)
    (hzM : centralUniformizerElement 𝔇 L m ι ∈ Mo) (c : A) (hzc : ∀ v, ρ ⟨_, hzM⟩ v = c • v) (κ : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) κ)
    (k r : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo) (i n j : ℕ) (v) :
    fG 𝔇 L m IwG' ι V Mo ρ hac i κ (k + r) n j v = 𝔇.s n (c ^ r) • fG 𝔇 L m IwG' ι V Mo ρ hac i κ k n j v := by
  have ok := fun k => okK 𝔇 L m IwG' ι V Mo ρ nv hI hD hρ hnv κ hg (centralUniformizerElement 𝔇 L m ι ^ k) (zG_pow_mul_comm 𝔇 L m ι k)
    (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  unfold fG
  rw [kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ (ok (k + r)), kernelHeckeOperator_eq_hecke 𝔇 V Mo ρ _ _ _ (ok k)]
  have e := shiftedActionKernel_shift 𝔇 L m IwG' ι V Mo ρ hzM c hzc κ k r hv (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i)
  rw [IwahoriHeckeAction.heckeOperator_congr 𝔇 n _ _ _ _ (ok (k + r)).1 (ok (k + r)).2 (by rw [← e]; exact (ok (k + r)).1)
    (by rw [← e]; exact (ok (k + r)).2) e]
  exact 𝔇.hk_smul n _ _ _ (ok k).1 (ok k).2 (c ^ r) _ _ j v

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (j : ℕ)
  (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
  (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)

abbrev opL (κ : GL (Fin m) K → A) (k : ℕ) : Pk.PlainCohomologyLimit 𝔇 V j →+ Pk.PlainCohomologyLimit 𝔇 V j :=
  IwahoriHeckeAction.hkL 𝔇 (MulEquiv.refl _) V Mo ρ hac (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) j

include hI hD hρ hnv

theorem shiftedKernel_admissible (κ : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) κ) (k : ℕ) :
    ∀ i, IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ (IwahoriHeckeAction.stable_filtration_step V Mo ρ hac i) (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) :=
  fun i => okK 𝔇 L m IwG' ι V Mo ρ nv hI hD hρ hnv κ hg _ (zG_pow_mul_comm 𝔇 L m ι k) _

theorem limitKernelOperator_convolution (κ₁ κ₂ : GL (Fin m) K → A) (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (g₂ : GoodK (iwahoriSubgroup L m) κ₂) (k₁ k₂ : ℕ)
    (hv₁ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₁ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₁ * g ∈ Mo)
    (hv₂ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₂ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₂ * g ∈ Mo) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    opL 𝔇 L m IwG' ι V Mo ρ hac j (cosetKernelConvolution₂ (iwahoriSubgroup L m) κ₁ κ₂) (k₁ + k₂) x =
      opL 𝔇 L m IwG' ι V Mo ρ hac j κ₁ k₁ (opL 𝔇 L m IwG' ι V Mo ρ hac j κ₂ k₂ x) :=
  limitHecke_eq_comp 𝔇 _ V Mo ρ hac j _ _ _ _ _ _ (shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ₁ g₁ k₁)
    (shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ₂ g₂ k₂)
    (shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv _ (goodK_cosetKernelConvolution hD L m κ₁ κ₂ g₁ g₂) _)
    (fun i n v => levelKernelOperator_convolution 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ₁ κ₂ g₁ g₂ k₁ k₂ hv₁ hv₂ i n j v) x

theorem limitKernelOperator_add (κ₁ κ₂ : GL (Fin m) K → A) (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (g₂ : GoodK (iwahoriSubgroup L m) κ₂) (k : ℕ)
    (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    opL 𝔇 L m IwG' ι V Mo ρ hac j (κ₁ + κ₂) k x =
      opL 𝔇 L m IwG' ι V Mo ρ hac j κ₁ k x + opL 𝔇 L m IwG' ι V Mo ρ hac j κ₂ k x := by
  have o₃ := shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv _ (goodKernel_add g₁ g₂) k
  unfold opL
  rw [extendedKernel_add] at o₃ ⊢
  exact limitHecke_eq_add 𝔇 _ V Mo ρ hac j _ _ _ _ _ _ (shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ₁ g₁ k)
    (shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ₂ g₂ k) o₃
    (fun i n v => kernelHeckeOperator_add 𝔇 V Mo ρ _ _ _ _ ((shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ₁ g₁ k) i)
      ((shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ₂ g₂ k) i) (o₃ i) n j v) x

theorem limitKernelOperator_smul (a : A) (κ : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) κ) (k : ℕ) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    opL 𝔇 L m IwG' ι V Mo ρ hac j (a • κ) k x = (fun n => 𝔇.s n a) • opL 𝔇 L m IwG' ι V Mo ρ hac j κ k x := by
  have o₃ := shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv _ (goodKernel_smul hg a) k
  have o₁ := shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ hg k
  unfold opL
  rw [extendedKernel_smul] at o₃ ⊢
  exact limitHecke_eq_smul_limitHecke 𝔇 _ V Mo ρ hac j _ _ _ _ _ o₁ o₃
    (fun i n v => kernelHeckeOperator_smul_kernel 𝔇 V Mo ρ _ a _ _ (o₁ i) (o₃ i) n j v) x

theorem limitKernelOperator_shift (hzM : centralUniformizerElement 𝔇 L m ι ∈ Mo) (c : A) (hzc : ∀ v, ρ ⟨_, hzM⟩ v = c • v) (κ : GL (Fin m) K → A)
    (hg : GoodK (iwahoriSubgroup L m) κ) (k r : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo)
    (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    opL 𝔇 L m IwG' ι V Mo ρ hac j κ (k + r) x = (fun n => 𝔇.s n (c ^ r)) • opL 𝔇 L m IwG' ι V Mo ρ hac j κ k x :=
  limitHecke_eq_smul_limitHecke 𝔇 _ V Mo ρ hac j _ _ _ _ _ (shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ hg k)
    (shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ hg (k + r))
    (fun i n v => levelKernelOperator_shift 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv hzM c hzc κ hg k r hv i n j v) x

theorem limitKernelOperator_class_indicator (hinj : Function.Injective 𝔇.emb)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (t : Tp)
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (κ : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) κ)
    (hκ : ∀ y, extendedKernel 𝔇 m IwG' ι κ y = open Classical in if ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y then 1 else 0)
    (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    opL 𝔇 L m IwG' ι V Mo ρ hac j κ 0 x = (fun n => 𝔇.s n (nv t) * 𝔇.ut n t) • x :=
  limitHecke_eq_smul_self 𝔇 _ V Mo ρ hac j _ _ _ (shiftedKernel_admissible 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv κ hg 0)
    (fun i n v => by
      rw [levelKernelOperator_class_indicator 𝔇 L m IwG' ι V Mo ρ hac nv hI hD hρ hnv hinj hCls t hfin κ hg hκ i n j v, mul_smul]) x

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (p j : ℕ)

def opM (κ : GL (Fin m) K → A) (k : ℕ) : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j →+ IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j :=
  IwahoriHeckeAction.awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (opL 𝔇 L m IwG' ι V Mo ρ hac j κ k)
    (fun x => IwahoriHeckeAction.limitHecke_smul 𝔇 _ V Mo ρ hac _ _ j _ (IwahoriHeckeAction.p_H0 p 𝔇) x)

open Classical in
def kS (κ : GL (Fin m) K → A) : ℕ :=
  if h : ∃ k, ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo then Nat.find h else 0

def nOp (ci : 𝔇.Tr p) (κ : GL (Fin m) K → A) : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j →+ IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j :=
  (DistribSMul.toAddMonoidHom (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) (ci ^ kS 𝔇 L m IwG' ι Mo κ)).comp
    (opM 𝔇 L m IwG' ι V Mo ρ hac p j κ (kS 𝔇 L m IwG' ι Mo κ))

open Classical in
def commonDenominatorExponent (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) : ℕ :=
  if h : ∃ N, ∀ x, ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x then Nat.find h else 0

def invPrimeTr : 𝔇.Tr p := ((IwahoriHeckeAction.alg_p_unit p 𝔇).unit⁻¹ : (𝔇.Tr p)ˣ)

def localizedKernelActionAddHom (ci : 𝔇.Tr p) (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j →+ IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j :=
  (DistribSMul.toAddMonoidHom (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) (invPrimeTr 𝔇 p ^ commonDenominatorExponent m p f)).comp
    (nOp 𝔇 L m IwG' ι V Mo ρ hac p j ci fun x => IwahoriHeckeAction.invertPrimeNumerator p (commonDenominatorExponent m p f) (f x))

open Classical in
def localizedKernelActionEnd (ci : 𝔇.Tr p) (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) :
    letI : AddCommGroup (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := IwahoriHeckeAction.moduleAddCommGroup p 𝔇 V j
    letI : Module (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :=
      Module.compHom _ (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇))
    Module.End (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :=
  letI : AddCommGroup (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := IwahoriHeckeAction.moduleAddCommGroup p 𝔇 V j
  letI : Module (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :=
    Module.compHom _ (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇))
  if h : ∀ (r : IwahoriHeckeAction.Ap A p) y, localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f
      (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • y) =
      IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y then
    { toFun := localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f
      map_add' := map_add _
      map_smul' := fun r y => h r y }
  else 0

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator
namespace Q

def QShiftEx : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (K Gp' : Type) [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (Mo : Submonoid 𝔇.Gp),
  (∀ g : 𝔇.Gp, hasIntegralEntries₂ L m ((ι g).1 : Matrix (Fin m) (Fin m) K) → (ι g).2 ∈ IwG' → g ∈ Mo) →
  ∀ κ : GL (Fin m) K → A, GoodK (iwahoriSubgroup L m) κ → ∃ k : ℕ, ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo

def KernelUniformTorsionBound : Prop := ∀ (A : Type) [CommRing A] (p : ℕ) (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)
  (κ : GL (Fin m) K → A), GoodK (iwahoriSubgroup L m) κ → (∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ x) = 0) →
  ∃ r : ℕ, ∀ x, ((p : ℕ) : A) ^ r * κ x = 0

def KernelCommonDenominator : Prop := ∀ (A : Type) [CommRing A] (p : ℕ) (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)
  (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p), GoodK (iwahoriSubgroup L m) f →
  ∃ N : ℕ, ∀ x, ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x

def QLinAp : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (p : ℕ) (V : ProfiniteCoefficientModule A Δ) (j : ℕ) (F : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j →+ IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j),
  (∀ (a : A) y, F (𝔇.alg p a • y) = 𝔇.alg p a • F y) →
  ∀ (r : IwahoriHeckeAction.Ap A p) y, F (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • y) =
    IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • F y

def KernelOperatorCommutesHecke : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (K Gp' : Type) [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (j : ℕ),
  𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG' → IwahoriHeckeAction.IwahoriDoubleCosetFinite →
  (∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') → nv 1 = 1 →
  Function.Injective 𝔇.emb → (∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') →
  ∀ t' : Tp, (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) →
  {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t' ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite →
  ∀ κ : GL (Fin m) K → A, GoodK (iwahoriSubgroup L m) κ → ∀ k : ℕ,
  (∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo) → ∀ x : Pk.PlainCohomologyLimit 𝔇 V j,
  opL 𝔇 L m IwG' ι V Mo ρ hac j κ k ((fun n => 𝔇.s n (nv t') * 𝔇.ut n t') • x) =
    (fun n => 𝔇.s n (nv t') * 𝔇.ut n t') • opL 𝔇 L m IwG' ι V Mo ρ hac j κ k x

end Q
end FinitelySupportedKernelOperator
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

def LocalizedKernelActionHypotheses : Prop :=
  𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG' ∧ IwahoriHeckeAction.IwahoriDoubleCosetFinite ∧
  (∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') ∧ nv 1 = 1 ∧ Function.Injective 𝔇.emb ∧
  (∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') ∧
  (∀ g : 𝔇.Gp, hasIntegralEntries₂ L m ((ι g).1 : Matrix (Fin m) (Fin m) K) → (ι g).2 ∈ IwG' → g ∈ Mo) ∧
  (∃ hzM : centralUniformizerElement 𝔇 L m ι ∈ Mo, ∀ v, ρ ⟨_, hzM⟩ v = c • v) ∧ ci * 𝔇.alg p c = 1 ∧
  Q.QShiftEx ∧ Q.KernelUniformTorsionBound ∧ Q.KernelCommonDenominator ∧ Q.QLinAp ∧ Q.KernelOperatorCommutesHecke

def KernelActionNumeratorFormula : Prop := LocalizedKernelActionHypotheses 𝔇 L m IwG' ι V Mo ρ nv p c ci →
  ∀ (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p), GoodK (iwahoriSubgroup L m) f → ∀ (N : ℕ) (κ : GL (Fin m) K → A),
  GoodK (iwahoriSubgroup L m) κ → (∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x) →
  ∀ k : ℕ, (∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo) → ∀ y,
  localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y = (invPrimeTr 𝔇 p ^ N * ci ^ k) • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y

def KernelActionLocalizedLinear : Prop := LocalizedKernelActionHypotheses 𝔇 L m IwG' ι V Mo ρ nv p c ci →
  ∀ (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (r : IwahoriHeckeAction.Ap A p) y,
  localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • y) =
    IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y

end
end R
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
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (t : Tp)

def InCls (y : 𝔇.Gp) : Prop := ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y

open Classical in
def classIndicator₂ : 𝔇.Gp → A := fun y => if InCls 𝔇 t y then 1 else 0

open Classical in
def kernelTimesClassIndicator (κ : GL (Fin m) K → A) : 𝔇.Gp → A :=
  fun g => if InCls 𝔇 t (ι.symm (1, (ι g).2)) then κ (ι g).1 else 0

variable {𝔇 t}

theorem inClass_mul_iwahori (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
    {y u w : 𝔇.Gp} (hy : InCls 𝔇 t y) (hu : u ∈ 𝔇.IwG) (hw : w ∈ 𝔇.IwG) : InCls 𝔇 t (u * y * w) := by
  obtain ⟨δ, hδ, rfl⟩ := hy
  obtain ⟨k, hk, rfl⟩ := 𝔇.iwahori_surjective u hu
  obtain ⟨k', hk', rfl⟩ := 𝔇.iwahori_surjective w hw
  exact ⟨k * δ * k', by rw [hCls k δ k' hk hk', hδ], by rw [map_mul, map_mul]⟩

theorem inClass_of_mul_iwahori (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
    {y u w : 𝔇.Gp} (hy : InCls 𝔇 t (u * y * w)) (hu : u ∈ 𝔇.IwG) (hw : w ∈ 𝔇.IwG) : InCls 𝔇 t y := by
  have := inClass_mul_iwahori hCls hy (𝔇.IwG.inv_mem hu) (𝔇.IwG.inv_mem hw)
  simpa [mul_assoc] using this

theorem classIndicator_biinvariant (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
    {y u w : 𝔇.Gp} (hu : u ∈ 𝔇.IwG) (hw : w ∈ 𝔇.IwG) : (classIndicator₂ 𝔇 t (u * y * w) : A) = classIndicator₂ 𝔇 t y := by
  unfold classIndicator₂
  by_cases h : InCls 𝔇 t y
  · rw [if_pos h, if_pos (inClass_mul_iwahori hCls h hu hw)]
  · rw [if_neg h, if_neg fun h' => h (inClass_of_mul_iwahori hCls h' hu hw)]

theorem symm_mem_iwahori_of_mem_prod (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') {a : GL (Fin m) K} {b : Gp'}
    (ha : a ∈ iwahoriSubgroup L m) (hb : b ∈ IwG') : ι.symm (a, b) ∈ 𝔇.IwG := by
  rw [memIw 𝔇 L m IwG' ι hI]
  simpa using ⟨ha, hb⟩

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
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} {𝔇 : PatchedFunctor A Δ Tp U}
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) {t : Tp}
  (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG')
  (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
  (hIw : ∀ δ', 𝔇.cls δ' = t → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m)

theorem out_mk (y : 𝔇.Gp) : ∃ w ∈ 𝔇.IwG, (QuotientGroup.mk y : 𝔇.Gp ⧸ 𝔇.IwG).out = y * w := by
  have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk y : 𝔇.Gp ⧸ 𝔇.IwG)).symm
  exact ⟨_, this, by group⟩

include hI in
theorem extendedKernel_mul_symm_fst_mul (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (a : GL (Fin m) K) (w u : 𝔇.Gp)
    (hu : u ∈ 𝔇.IwG) (hw : w ∈ 𝔇.IwG) : extendedKernel 𝔇 m IwG' ι κ (u * ι.symm (a, 1) * w) = κ a := by
  rw [extendedKernel_biinvariant 𝔇 L m IwG' ι hI κ hκ.1 _ _ _ hu hw]
  simp [extendedKernel, IwG'.one_mem]

include hI hIw in
theorem t1_zero (κ : GL (Fin m) K → A) (g : 𝔇.Gp) (x : 𝔇.Gp ⧸ 𝔇.IwG)
    (hx : x ≠ QuotientGroup.mk (ι.symm ((ι g).1, 1))) :
    extendedKernel 𝔇 m IwG' ι κ x.out * classIndicator₂ 𝔇 t (x.out⁻¹ * g) = 0 := by
  by_contra h
  have a := left_ne_zero_of_mul h
  have b := right_ne_zero_of_mul h
  have a2 : (ι x.out).2 ∈ IwG' := by
    by_contra h'; exact a (by simp [extendedKernel, h'])
  have b2 : InCls 𝔇 t (x.out⁻¹ * g) := by
    by_contra h'; exact b (by simp [classIndicator₂, h'])
  obtain ⟨δ, hδ, e⟩ := b2
  have b3 := hIw δ hδ
  rw [e] at b3
  apply hx
  rw [← QuotientGroup.out_eq' x, QuotientGroup.eq, memIw 𝔇 L m IwG' ι hI]
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul,
    Prod.snd_inv, mul_one] at b3 ⊢
  exact ⟨b3, IwG'.inv_mem a2⟩

include hI hCls in
theorem t1_at (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (g : 𝔇.Gp) :
    extendedKernel 𝔇 m IwG' ι κ (QuotientGroup.mk (ι.symm ((ι g).1, 1)) : 𝔇.Gp ⧸ 𝔇.IwG).out *
      classIndicator₂ 𝔇 t ((QuotientGroup.mk (ι.symm ((ι g).1, 1)) : 𝔇.Gp ⧸ 𝔇.IwG).out⁻¹ * g) = kernelTimesClassIndicator 𝔇 m ι t κ g := by
  obtain ⟨w, hw, e⟩ := out_mk (ι.symm ((ι g).1, 1))
  rw [e]
  have k1 := extendedKernel_mul_symm_fst_mul L m IwG' ι hI κ hκ ((ι g).1) w 1 𝔇.IwG.one_mem hw
  rw [one_mul] at k1
  have eg : (ι.symm ((ι g).1, 1) * w)⁻¹ * g = w⁻¹ * ι.symm (1, (ι g).2) * 1 := by
    apply ι.injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, mul_one]
    ext <;> simp [mul_assoc]
  rw [k1, eg, classIndicator_biinvariant hCls (𝔇.IwG.inv_mem hw) 𝔇.IwG.one_mem]
  unfold classIndicator₂ kernelTimesClassIndicator
  split_ifs <;> simp

include hI hIw in
theorem t2_zero (κ : GL (Fin m) K → A) (g : 𝔇.Gp) (x : 𝔇.Gp ⧸ 𝔇.IwG)
    (hx : x ≠ QuotientGroup.mk (ι.symm (1, (ι g).2))) :
    classIndicator₂ 𝔇 t x.out * extendedKernel 𝔇 m IwG' ι κ (x.out⁻¹ * g) = 0 := by
  by_contra h
  have a := left_ne_zero_of_mul h
  have b := right_ne_zero_of_mul h
  have b2 : (ι (x.out⁻¹ * g)).2 ∈ IwG' := by
    by_contra h'; exact b (by unfold extendedKernel; rw [if_neg h'])
  have a2 : InCls 𝔇 t x.out := by
    by_contra h'; exact a (by simp [classIndicator₂, h'])
  obtain ⟨δ, hδ, e⟩ := a2
  have a3 := hIw δ hδ
  rw [e] at a3
  apply hx
  rw [← QuotientGroup.out_eq' x, QuotientGroup.eq, memIw 𝔇 L m IwG' ι hI]
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul,
    Prod.snd_inv, mul_one] at b2 ⊢
  exact ⟨(iwahoriSubgroup L m).inv_mem a3, b2⟩

include hI hCls in
theorem t2_at (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (g : 𝔇.Gp) :
    classIndicator₂ 𝔇 t (QuotientGroup.mk (ι.symm (1, (ι g).2)) : 𝔇.Gp ⧸ 𝔇.IwG).out *
      extendedKernel 𝔇 m IwG' ι κ ((QuotientGroup.mk (ι.symm (1, (ι g).2)) : 𝔇.Gp ⧸ 𝔇.IwG).out⁻¹ * g) =
      kernelTimesClassIndicator 𝔇 m ι t κ g := by
  obtain ⟨w, hw, e⟩ := out_mk (ι.symm (1, (ι g).2))
  rw [e]
  have k1 := extendedKernel_mul_symm_fst_mul L m IwG' ι hI κ hκ ((ι g).1) 1 w⁻¹ (𝔇.IwG.inv_mem hw) 𝔇.IwG.one_mem
  rw [mul_one] at k1
  have eg : (ι.symm (1, (ι g).2) * w)⁻¹ * g = w⁻¹ * ι.symm ((ι g).1, 1) := by
    apply ι.injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    ext <;> simp [mul_assoc]
  have i1 := classIndicator_biinvariant (t := t) hCls (y := ι.symm (1, (ι g).2)) 𝔇.IwG.one_mem hw
  rw [one_mul] at i1
  rw [eg, k1, i1]
  unfold classIndicator₂ kernelTimesClassIndicator
  split_ifs <;> simp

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

variable {𝔇 t} in
theorem kernelTimesClassIndicator_biinvariant (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG')
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (κ : GL (Fin m) K → A)
    (hκ : ∀ a ∈ iwahoriSubgroup L m, ∀ b ∈ iwahoriSubgroup L m, ∀ x, κ (a * x * b) = κ x) (a b g : 𝔇.Gp) (ha : a ∈ 𝔇.IwG)
    (hb : b ∈ 𝔇.IwG) : kernelTimesClassIndicator 𝔇 m ι t κ (a * g * b) = kernelTimesClassIndicator 𝔇 m ι t κ g := by
  have ha' := (memIw 𝔇 L m IwG' ι hI a).1 ha
  have hb' := (memIw 𝔇 L m IwG' ι hI b).1 hb
  have e : ι.symm (1, (ι (a * g * b)).2) =
      ι.symm (1, (ι a).2) * ι.symm (1, (ι g).2) * ι.symm (1, (ι b).2) := by
    apply ι.injective; simp
  have hu := symm_mem_iwahori_of_mem_prod L m IwG' ι hI (iwahoriSubgroup L m).one_mem ha'.2
  have hw := symm_mem_iwahori_of_mem_prod L m IwG' ι hI (iwahoriSubgroup L m).one_mem hb'.2
  have hf : (ι (a * g * b)).1 = (ι a).1 * (ι g).1 * (ι b).1 := by simp
  unfold kernelTimesClassIndicator
  rw [e, hf, hκ _ ha'.1 _ hb'.1]
  by_cases h : InCls 𝔇 t (ι.symm (1, (ι g).2))
  · rw [if_pos h, if_pos (inClass_mul_iwahori hCls h hu hw)]
  · rw [if_neg h, if_neg fun h' => h (inClass_of_mul_iwahori hCls h' hu hw)]

variable {𝔇 t} in
theorem kernelTimesClassIndicator_finite_support (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ)
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | kernelTimesClassIndicator 𝔇 m ι t κ x.out ≠ 0}.Finite := by
  refine (((fin_supp 𝔇 L m IwG' ι hI hD κ hκ).prod hfin).image
    (fun p : (𝔇.Gp ⧸ 𝔇.IwG) × (𝔇.Gp ⧸ 𝔇.IwG) =>
      (QuotientGroup.mk (ι.symm (1, (ι p.2.out).2) * p.1.out) : 𝔇.Gp ⧸ 𝔇.IwG))).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  unfold kernelTimesClassIndicator at hx
  split_ifs at hx with hC
  swap
  · exact absurd rfl hx
  obtain ⟨δ, hδ, eδ⟩ := hC
  obtain ⟨w1, hw1, e1⟩ := out_mk (ι.symm ((ι x.out).1, 1))
  obtain ⟨w2, hw2, e2⟩ := out_mk (𝔇.emb δ)
  refine ⟨(QuotientGroup.mk (ι.symm ((ι x.out).1, 1)), QuotientGroup.mk (𝔇.emb δ)), ⟨?_, δ, hδ, rfl⟩, ?_⟩
  · show extendedKernel 𝔇 m IwG' ι κ _ ≠ 0
    rw [e1]
    have := extendedKernel_mul_symm_fst_mul L m IwG' ι hI κ hκ ((ι x.out).1) w1 1 𝔇.IwG.one_mem hw1
    rw [one_mul] at this
    rw [this]; exact hx
  · show QuotientGroup.mk _ = x
    rw [e1, e2, eδ]
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rw [QuotientGroup.eq, memIw 𝔇 L m IwG' ι hI]
    have h1 := (memIw 𝔇 L m IwG' ι hI w1).1 hw1
    have h2 := (memIw 𝔇 L m IwG' ι hI w2).1 hw2
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul,
      Prod.snd_inv, one_mul]
    refine ⟨?_, ?_⟩
    · simpa [mul_assoc] using h1.1
    · simpa [mul_assoc] using IwG'.mul_mem (IwG'.inv_mem h1.2) (IwG'.inv_mem h2.2)

theorem okK_kernel_central_shift (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ')
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (zk : 𝔇.Gp) (hz : ∀ g, zk * g = g * zk)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) :
    IwahoriHeckeAction.OkK 𝔇 (MulEquiv.refl _) V Mo ρ hW (kernelTimesClassIndicator 𝔇 m ι t κ) zk := by
  refine ⟨fun k k' g hk hk' => ?_, (kernelTimesClassIndicator_finite_support L m IwG' ι hI hD κ hκ hfin).subset fun x hx h0 => hx ?_⟩
  · have e1 : 𝔇.emb k ∈ Mo := (hρ k).1
    have e2 : 𝔇.emb k' ∈ Mo := (hρ k').1
    have hzy : zk * (𝔇.emb k * g * 𝔇.emb k') = 𝔇.emb k * (zk * g) * 𝔇.emb k' := by
      rw [← mul_assoc, ← mul_assoc, hz (𝔇.emb k), mul_assoc (𝔇.emb k) zk g]
    have hkap : kernelTimesClassIndicator 𝔇 m ι t κ (𝔇.emb k * g * 𝔇.emb k') = kernelTimesClassIndicator 𝔇 m ι t κ g :=
      kernelTimesClassIndicator_biinvariant L m IwG' ι hI hCls κ hκ.1 _ _ g (𝔇.iwahori_emb_mem k hk) (𝔇.iwahori_emb_mem k' hk')
    rw [shiftedActionKernel_refl_apply, shiftedActionKernel_refl_apply]
    by_cases hm : zk * g ∈ Mo
    · have hm' : zk * (𝔇.emb k * g * 𝔇.emb k') ∈ Mo := by
        rw [hzy]; exact Mo.mul_mem (Mo.mul_mem e1 hm) e2
      rw [dif_pos hm', dif_pos hm, hkap]
      have e : (⟨_, hm'⟩ : Mo) = ⟨_, e1⟩ * ⟨_, hm⟩ * ⟨_, e2⟩ := Subtype.ext hzy
      rw [e, quotientActionEnd_mul, quotientActionEnd_mul, quotientActionEnd_emb 𝔇 V Mo ρ nv hρ hnv hW k hk, quotientActionEnd_emb 𝔇 V Mo ρ nv hρ hnv hW k' hk']
      ext v
      simp
    · have hm' : zk * (𝔇.emb k * g * 𝔇.emb k') ∉ Mo := by
        intro h
        apply hm
        obtain ⟨k₂, -, e₂⟩ := 𝔇.iwahori_surjective _ (𝔇.IwG.inv_mem (𝔇.iwahori_emb_mem k hk))
        obtain ⟨k₃, -, e₃⟩ := 𝔇.iwahori_surjective _ (𝔇.IwG.inv_mem (𝔇.iwahori_emb_mem k' hk'))
        have : zk * g = 𝔇.emb k₂ * (zk * (𝔇.emb k * g * 𝔇.emb k')) * 𝔇.emb k₃ := by
          rw [hzy, e₂, e₃]; group
        rw [this]
        exact Mo.mul_mem (Mo.mul_mem (hρ k₂).1 h) (hρ k₃).1
      rw [dif_neg hm', dif_neg hm]
      simp
  · rw [shiftedActionKernel_refl_apply]
    split_ifs
    · rw [h0, zero_smul]
    · rfl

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

theorem shiftedActionKernel_comp_classIndicator_term (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (κ : GL (Fin m) K → A) (k : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (a g : 𝔇.Gp) :
    (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) a).comp (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) (1) (a⁻¹ * g)) =
      (extendedKernel 𝔇 m IwG' ι κ a * classIndicator₂ 𝔇 t (a⁻¹ * g)) • bQ 𝔇 L m ι V Mo ρ hW k g := by
  rw [shiftedActionKernel_refl_apply, shiftedActionKernel_refl_apply]
  by_cases h1 : extendedKernel 𝔇 m IwG' ι κ a = 0
  · split_ifs <;> simp [h1]
  by_cases h2 : classIndicator₂ 𝔇 t (a⁻¹ * g) = (0 : A)
  · split_ifs <;> simp [h2]
  have m1 := hv a h1
  have m2 : (1 : 𝔇.Gp) * (a⁻¹ * g) ∈ Mo := by
    have : InCls 𝔇 t (a⁻¹ * g) := by by_contra h; exact h2 (if_neg h)
    obtain ⟨δ, -, e⟩ := this
    rw [one_mul, ← e]; exact (hρ δ).1
  have he : centralUniformizerElement 𝔇 L m ι ^ k * g = (centralUniformizerElement 𝔇 L m ι ^ k * a) * (1 * (a⁻¹ * g)) := by group
  have m3 : centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo := by rw [he]; exact Mo.mul_mem m1 m2
  rw [dif_pos m1, dif_pos m2]
  unfold bQ
  rw [dif_pos m3]
  have e : (⟨_, m3⟩ : Mo) = ⟨_, m1⟩ * ⟨_, m2⟩ := Subtype.ext he
  rw [e, quotientActionEnd_mul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

theorem term2 (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (κ : GL (Fin m) K → A) (k : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (a g : 𝔇.Gp) :
    (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) (1) a).comp (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) (a⁻¹ * g)) =
      (classIndicator₂ 𝔇 t a * extendedKernel 𝔇 m IwG' ι κ (a⁻¹ * g)) • bQ 𝔇 L m ι V Mo ρ hW k g := by
  rw [shiftedActionKernel_refl_apply, shiftedActionKernel_refl_apply]
  by_cases h1 : classIndicator₂ 𝔇 t a = (0 : A)
  · split_ifs <;> simp [h1]
  by_cases h2 : extendedKernel 𝔇 m IwG' ι κ (a⁻¹ * g) = 0
  · split_ifs <;> simp [h2]
  have m2 := hv _ h2
  have m1 : (1 : 𝔇.Gp) * a ∈ Mo := by
    have : InCls 𝔇 t a := by by_contra h; exact h1 (if_neg h)
    obtain ⟨δ, -, e⟩ := this
    rw [one_mul, ← e]; exact (hρ δ).1
  have he : centralUniformizerElement 𝔇 L m ι ^ k * g = (1 * a) * (centralUniformizerElement 𝔇 L m ι ^ k * (a⁻¹ * g)) := by
    rw [one_mul, ← mul_assoc, ← zG_pow_mul_comm 𝔇 L m ι k a]; group
  have m3 : centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo := by rw [he]; exact Mo.mul_mem m1 m2
  rw [dif_pos m1, dif_pos m2]
  unfold bQ
  rw [dif_pos m3]
  have e : (⟨_, m3⟩ : Mo) = ⟨_, m1⟩ * ⟨_, m2⟩ := Subtype.ext he
  rw [e, quotientActionEnd_mul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

theorem shiftedActionKernel_kernelTimesClassIndicator (κ : GL (Fin m) K → A) (k : ℕ) {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (g : 𝔇.Gp) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (kernelTimesClassIndicator 𝔇 m ι t κ) (centralUniformizerElement 𝔇 L m ι ^ k) g = kernelTimesClassIndicator 𝔇 m ι t κ g • bQ 𝔇 L m ι V Mo ρ hW k g := by
  rw [shiftedActionKernel_refl_apply]; unfold bQ; split_ifs <;> simp

theorem convolution_extendedKernel_classIndicator (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (hIw : ∀ δ', 𝔇.cls δ' = t → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (k : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (g : 𝔇.Gp) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (kernelTimesClassIndicator 𝔇 m ι t κ) (centralUniformizerElement 𝔇 L m ι ^ k) g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG,
      (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) x.out).comp (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) (1) (x.out⁻¹ * g)) := by
  refine Eq.trans ?_ (finsum_congr fun (x : 𝔇.Gp ⧸ 𝔇.IwG) => shiftedActionKernel_comp_classIndicator_term 𝔇 L m IwG' ι V Mo ρ nv t hρ κ k hv hW x.out g).symm
  rw [finsum_eq_single _ (QuotientGroup.mk (ι.symm ((ι g).1, 1)))
    (fun x hx => by rw [t1_zero L m IwG' ι hI hIw κ g x hx, zero_smul]), t1_at L m IwG' ι hI hCls κ hκ g,
    shiftedActionKernel_kernelTimesClassIndicator]

theorem convolution_classIndicator_extendedKernel (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (hIw : ∀ δ', 𝔇.cls δ' = t → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (k : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo)
    {W : Pk.OpenStableSubmodule V} (hW : IwahoriHeckeAction.IsStableOpenSubmodule V Mo ρ W) (g : 𝔇.Gp) :
    IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (kernelTimesClassIndicator 𝔇 m ι t κ) (centralUniformizerElement 𝔇 L m ι ^ k) g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG,
      (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (classIndicator₂ 𝔇 t) (1) x.out).comp (IwahoriHeckeAction.quotientHeckeKernel 𝔇 (MulEquiv.refl _) V Mo ρ hW (extendedKernel 𝔇 m IwG' ι κ) (centralUniformizerElement 𝔇 L m ι ^ k) (x.out⁻¹ * g)) := by
  refine Eq.trans ?_ (finsum_congr fun (x : 𝔇.Gp ⧸ 𝔇.IwG) => term2 𝔇 L m IwG' ι V Mo ρ nv t hρ κ k hv hW x.out g).symm
  rw [finsum_eq_single _ (QuotientGroup.mk (ι.symm (1, (ι g).2)))
    (fun x hx => by rw [t2_zero L m IwG' ι hI hIw κ g x hx, zero_smul]), t2_at L m IwG' ι hI hCls κ hκ g,
    shiftedActionKernel_kernelTimesClassIndicator]

end
end ClassIndicatorHecke
end ChangeOfWeight
end
end
