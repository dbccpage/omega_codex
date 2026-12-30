import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicSide
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Reciprocity.RegularWeight.Families.ConeFunctor.Support
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.MultiplicityOneProduct
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriCosetAction

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U)

theorem smul_coe (g h : 𝔇.Gp) : g • (h : 𝔇.Gp ⧸ 𝔇.IwG) = ((g * h : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) := rfl

theorem cls_one (hinj : Function.Injective 𝔇.emb) : 𝔇.cls 1 = 1 := by
  obtain ⟨k, hk, he⟩ := 𝔇.iwahori_surjective 1 (one_mem _)
  have : k = 1 := hinj (by rw [he, map_one])
  rw [← this, hk]

theorem exists_iwahori_inverse (hinj : Function.Injective 𝔇.emb) (k : Δ) (hk : 𝔇.cls k = 1) :
    ∃ k', 𝔇.cls k' = 1 ∧ 𝔇.emb k' = (𝔇.emb k)⁻¹ ∧ k * k' = 1 ∧ k' * k = 1 := by
  obtain ⟨k', hk', he⟩ := 𝔇.iwahori_surjective _ (inv_mem (𝔇.iwahori_emb_mem k hk))
  refine ⟨k', hk', he, hinj ?_, hinj ?_⟩
  · rw [map_mul, he, mul_inv_cancel, map_one]
  · rw [map_mul, he, inv_mul_cancel, map_one]

theorem out_eq_mul (y : 𝔇.Gp) (x : 𝔇.Gp ⧸ 𝔇.IwG) (h : (y : 𝔇.Gp ⧸ 𝔇.IwG) = x) :
    ∃ k, 𝔇.cls k = 1 ∧ x.out = y * 𝔇.emb k := by
  have h2 : ((x.out : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = y := by rw [QuotientGroup.out_eq', h]
  have h3 := QuotientGroup.eq.mp h2.symm
  obtain ⟨k, hk, he⟩ := 𝔇.iwahori_surjective _ h3
  exact ⟨k, hk, by rw [he, mul_inv_cancel_left]⟩

def doubleCosetActionKernel₂ (t : Tp) {X : Type} [AddCommGroup X] [Module A X] (ρ : Δ →* Module.End A X) :
    𝔇.Gp → Module.End A X := fun g => by
  classical exact if h : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g then ρ h.choose else 0

variable (t : Tp) {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

theorem doubleCosetActionKernel_emb₂ (hinj : Function.Injective 𝔇.emb) (ρ : Δ →* Module.End A X) (δ : Δ) (hδ : 𝔇.cls δ = t) :
    doubleCosetActionKernel₂ 𝔇 t ρ (𝔇.emb δ) = ρ δ := by
  have h : ∃ δ', 𝔇.cls δ' = t ∧ 𝔇.emb δ' = 𝔇.emb δ := ⟨δ, hδ, rfl⟩
  unfold doubleCosetActionKernel₂
  rw [dif_pos h, hinj h.choose_spec.2]

theorem doubleCosetActionKernel_eq_zero (ρ : Δ →* Module.End A X) (g : 𝔇.Gp) (hg : ∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) :
    doubleCosetActionKernel₂ 𝔇 t ρ g = 0 := by
  unfold doubleCosetActionKernel₂
  rw [dif_neg]
  rintro ⟨δ, hδ, he⟩
  exact hg δ hδ he

theorem map_doubleCosetActionKernel (ρ : Δ →* Module.End A X) (ρ' : Δ →* Module.End A Y) (f : X →ₗ[A] Y)
    (hf : ∀ δ v, f (ρ δ v) = ρ' δ (f v)) (hinj : Function.Injective 𝔇.emb) (g : 𝔇.Gp) (v : X) :
    f (doubleCosetActionKernel₂ 𝔇 t ρ g v) = doubleCosetActionKernel₂ 𝔇 t ρ' g (f v) := by
  by_cases h : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
  · obtain ⟨δ, hδ, rfl⟩ := h
    rw [doubleCosetActionKernel_emb₂ 𝔇 t hinj ρ δ hδ, doubleCosetActionKernel_emb₂ 𝔇 t hinj ρ' δ hδ, hf]
  · have hg : ∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g := fun δ hδ he => h ⟨δ, hδ, he⟩
    rw [doubleCosetActionKernel_eq_zero 𝔇 t ρ g hg, doubleCosetActionKernel_eq_zero 𝔇 t ρ' g hg]
    simp

theorem doubleCosetActionKernel_biequivariant₂ (hinj : Function.Injective 𝔇.emb)
    (hcl : ∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ)
    (ρ : Δ →* Module.End A X) (k k' : Δ) (g : 𝔇.Gp) (hk : 𝔇.cls k = 1) (hk' : 𝔇.cls k' = 1) :
    doubleCosetActionKernel₂ 𝔇 t ρ (𝔇.emb k * g * 𝔇.emb k') = (ρ k).comp ((doubleCosetActionKernel₂ 𝔇 t ρ g).comp (ρ k')) := by
  by_cases h : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
  · obtain ⟨δ, hδ, rfl⟩ := h
    rw [← map_mul, ← map_mul, doubleCosetActionKernel_emb₂ 𝔇 t hinj ρ _ (by rw [hcl k δ k' hk hk', hδ]),
      doubleCosetActionKernel_emb₂ 𝔇 t hinj ρ δ hδ, map_mul, map_mul]
    rfl
  · have hg : ∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g := fun δ hδ he => h ⟨δ, hδ, he⟩
    rw [doubleCosetActionKernel_eq_zero 𝔇 t ρ g hg, doubleCosetActionKernel_eq_zero 𝔇 t ρ]
    · ext v; simp
    intro δ hδ he
    obtain ⟨k1, hk1, he1, -, -⟩ := exists_iwahori_inverse 𝔇 hinj k hk
    obtain ⟨k1', hk1', he1', -, -⟩ := exists_iwahori_inverse 𝔇 hinj k' hk'
    refine hg (k1 * δ * k1') (by rw [hcl k1 δ k1' hk1 hk1', hδ]) ?_
    rw [map_mul, map_mul, he1, he1', he]
    group

theorem doubleCosetActionKernel_finite_support (ρ : Δ →* Module.End A X)
    (hb : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | doubleCosetActionKernel₂ 𝔇 t ρ x.out ≠ 0}.Finite := by
  refine hb.subset fun x hx => ?_
  by_contra hc
  refine hx (doubleCosetActionKernel_eq_zero 𝔇 t ρ _ fun δ hδ he => hc ⟨δ, hδ, ?_⟩)
  rw [he, QuotientGroup.out_eq']
end


section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U)
variable {X Y Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]

def biInv (ρ : Δ →* Module.End A X) (ρ' : Δ →* Module.End A Y) (ψ : 𝔇.Gp → (X →ₗ[A] Y)) : Prop :=
  ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 → ψ (𝔇.emb k * g * 𝔇.emb k') = (ρ' k).comp ((ψ g).comp (ρ k'))

def conv (ψ₁ : 𝔇.Gp → (Y →ₗ[A] Z)) (ψ₂ : 𝔇.Gp → (X →ₗ[A] Y)) : 𝔇.Gp → (X →ₗ[A] Z) := fun g =>
  ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG, (ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * g))

theorem bi_right (hinj : Function.Injective 𝔇.emb) {ρ : Δ →* Module.End A X} {ρ' : Δ →* Module.End A Y}
    {ψ : 𝔇.Gp → (X →ₗ[A] Y)} (h : biInv 𝔇 ρ ρ' ψ) (g : 𝔇.Gp) (k : Δ) (hk : 𝔇.cls k = 1) :
    ψ (g * 𝔇.emb k) = (ψ g).comp (ρ k) := by
  have := h 1 k g (cls_one 𝔇 hinj) hk
  rw [map_one, one_mul, map_one] at this
  rw [this]
  rfl

theorem bi_zero_right (hinj : Function.Injective 𝔇.emb) {ρ : Δ →* Module.End A X} {ρ' : Δ →* Module.End A Y}
    {ψ : 𝔇.Gp → (X →ₗ[A] Y)} (h : biInv 𝔇 ρ ρ' ψ) (g : 𝔇.Gp) (k : Δ) (hk : 𝔇.cls k = 1)
    (h0 : ψ (g * 𝔇.emb k) = 0) : ψ g = 0 := by
  obtain ⟨k', hk', he, -, -⟩ := exists_iwahori_inverse 𝔇 hinj k hk
  have e : g = g * 𝔇.emb k * 𝔇.emb k' := by rw [he, mul_inv_cancel_right]
  rw [e, bi_right 𝔇 hinj h _ k' hk', h0, LinearMap.zero_comp]

theorem conv_fin (hinj : Function.Injective 𝔇.emb) {ρa : Δ →* Module.End A X} {ρb : Δ →* Module.End A Y}
    (ψ₁ : 𝔇.Gp → (Y →ₗ[A] Z)) (ψ₂ : 𝔇.Gp → (X →ₗ[A] Y)) (h₂ : biInv 𝔇 ρa ρb ψ₂)
    (f₁ : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ₁ x.out ≠ 0}.Finite) (f₂ : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ₂ x.out ≠ 0}.Finite) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | conv 𝔇 ψ₁ ψ₂ x.out ≠ 0}.Finite := by
  refine (f₁.image2 (fun y z => y.out • z) f₂).subset fun x hx => ?_
  have hx' : conv 𝔇 ψ₁ ψ₂ x.out ≠ 0 := hx
  obtain ⟨y, hy⟩ : ∃ y : 𝔇.Gp ⧸ 𝔇.IwG, (ψ₁ y.out).comp (ψ₂ (y.out⁻¹ * x.out)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx' (finsum_eq_zero_of_forall_eq_zero hc)
  have hy1 : ψ₁ y.out ≠ 0 := fun h0 => hy (by rw [h0, LinearMap.zero_comp])
  have hy2 : ψ₂ (y.out⁻¹ * x.out) ≠ 0 := fun h0 => hy (by rw [h0, LinearMap.comp_zero])
  refine ⟨y, hy1, ((y.out⁻¹ * x.out : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG), ?_, ?_⟩
  · obtain ⟨k, hk, he⟩ := out_eq_mul 𝔇 (y.out⁻¹ * x.out) _ rfl
    show ψ₂ _ ≠ 0
    rw [he]
    exact fun h0 => hy2 (bi_zero_right 𝔇 hinj h₂ _ k hk h0)
  · show y.out • ((y.out⁻¹ * x.out : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x
    rw [smul_coe, mul_inv_cancel_left, QuotientGroup.out_eq']

def compL (f : Y →ₗ[A] Z) : (X →ₗ[A] Y) →+ (X →ₗ[A] Z) :=
  AddMonoidHom.mk' (fun L => f.comp L) fun L L' => LinearMap.comp_add L L' f

def precompAddHom (f : X →ₗ[A] Y) : (Y →ₗ[A] Z) →+ (X →ₗ[A] Z) :=
  AddMonoidHom.mk' (fun L => L.comp f) fun L L' => LinearMap.add_comp f L' L

theorem conv_sup (ψ₁ : 𝔇.Gp → (Y →ₗ[A] Z)) (ψ₂ : 𝔇.Gp → (X →ₗ[A] Y)) (g : 𝔇.Gp)
    (f₁ : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ₁ x.out ≠ 0}.Finite) :
    Function.HasFiniteSupport fun x : 𝔇.Gp ⧸ 𝔇.IwG => (ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * g)) := by
  refine f₁.subset fun x hx h0 => hx ?_
  show (ψ₁ x.out).comp _ = 0
  rw [h0, LinearMap.zero_comp]

theorem conv_bi (hinj : Function.Injective 𝔇.emb) {ρa : Δ →* Module.End A X} {ρb : Δ →* Module.End A Y}
    {ρc : Δ →* Module.End A Z} (ψ₁ : 𝔇.Gp → (Y →ₗ[A] Z)) (ψ₂ : 𝔇.Gp → (X →ₗ[A] Y)) (h₁ : biInv 𝔇 ρb ρc ψ₁)
    (h₂ : biInv 𝔇 ρa ρb ψ₂) (f₁ : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ₁ x.out ≠ 0}.Finite) :
    biInv 𝔇 ρa ρc (conv 𝔇 ψ₁ ψ₂) := by
  intro k k' g hk hk'
  have eR : conv 𝔇 ψ₁ ψ₂ (𝔇.emb k * g * 𝔇.emb k') = (conv 𝔇 ψ₁ ψ₂ (𝔇.emb k * g)).comp (ρa k') := by
    unfold conv
    change _ = precompAddHom (ρa k') _
    rw [map_finsum _ (conv_sup 𝔇 ψ₁ ψ₂ (𝔇.emb k * g) f₁)]
    refine finsum_congr fun x => ?_
    show _ = ((ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * (𝔇.emb k * g)))).comp (ρa k')
    rw [show x.out⁻¹ * (𝔇.emb k * g * 𝔇.emb k') = x.out⁻¹ * (𝔇.emb k * g) * 𝔇.emb k' by group,
      bi_right 𝔇 hinj h₂ _ k' hk', LinearMap.comp_assoc]
  have eL : conv 𝔇 ψ₁ ψ₂ (𝔇.emb k * g) = (ρc k).comp (conv 𝔇 ψ₁ ψ₂ g) := by
    have e1 := finsum_comp_equiv (MulAction.toPerm (𝔇.emb k) : (𝔇.Gp ⧸ 𝔇.IwG) ≃ (𝔇.Gp ⧸ 𝔇.IwG))
      (f := fun y : 𝔇.Gp ⧸ 𝔇.IwG => (ψ₁ y.out).comp (ψ₂ (y.out⁻¹ * (𝔇.emb k * g))))
    unfold conv
    refine e1.symm.trans ?_
    change _ = compL (ρc k) _
    rw [map_finsum _ (conv_sup 𝔇 ψ₁ ψ₂ g f₁)]
    refine finsum_congr fun x => ?_
    show (ψ₁ (𝔇.emb k • x).out).comp (ψ₂ ((𝔇.emb k • x).out⁻¹ * (𝔇.emb k * g))) =
      (ρc k).comp ((ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * g)))
    obtain ⟨k₂, hk₂, he⟩ := out_eq_mul 𝔇 (𝔇.emb k * x.out) (𝔇.emb k • x)
      (by rw [← smul_coe, QuotientGroup.out_eq'])
    obtain ⟨k₃, hk₃, he₃, h23, -⟩ := exists_iwahori_inverse 𝔇 hinj k₂ hk₂
    have e2 : (𝔇.emb k * x.out * 𝔇.emb k₂)⁻¹ * (𝔇.emb k * g) = 𝔇.emb k₃ * (x.out⁻¹ * g) * 𝔇.emb 1 := by
      rw [map_one, he₃]; group
    rw [he, e2, h₁ k k₂ x.out hk hk₂, h₂ k₃ 1 _ hk₃ (cls_one 𝔇 hinj)]
    ext v
    simp only [LinearMap.comp_apply]
    rw [map_one, Module.End.one_apply, ← Module.End.mul_apply, ← map_mul, h23, map_one, Module.End.one_apply]
  rw [eR, eL, LinearMap.comp_assoc]
end


theorem eq_zero_of_pow_smul_eq_zero_of_torsionFree₂ {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] (ϖ : A)
    (h : ∀ x : X, ϖ • x = 0 → x = 0) : ∀ (n : ℕ) (x : X), ϖ ^ n • x = 0 → x = 0
  | 0, x, hx => by rwa [pow_zero, one_smul] at hx
  | n + 1, x, hx => h x (eq_zero_of_pow_smul_eq_zero_of_torsionFree₂ ϖ h n _ (by rw [← mul_smul, ← pow_succ, hx]))

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) {N F : ProfiniteCoefficientModule A Δ} (ι : ProfiniteCoefficientModule.Hom F N) (ψ : 𝔇.Gp → (F.X →ₗ[A] N.X))

def vSub (W : Pk.OpenStableSubmodule N) : Submodule A F.X :=
  W.1.comap ι.1 ⊓ ⨅ (δ : Δ) (g : 𝔇.Gp), W.1.comap ((ψ g).comp (F.act δ))

theorem mem_vSub_iff (W : Pk.OpenStableSubmodule N) (v : F.X) : v ∈ vSub 𝔇 ι ψ W ↔ ι.1 v ∈ W.1 ∧ ∀ δ g, ψ g (F.act δ v) ∈ W.1 := by
  simp [vSub, Submodule.mem_iInf]

def preimageOpenSubmodule (hF : ∀ i, ∃ k, ∀ g, ∀ x ∈ F.F k, ψ g x ∈ N.F i) (W : Pk.OpenStableSubmodule N) : Pk.OpenStableSubmodule F :=
  ⟨vSub 𝔇 ι ψ W, by
    obtain ⟨i, hi⟩ := W.2.1
    obtain ⟨k₁, hk₁⟩ := ι.2.2 i
    obtain ⟨k₂, hk₂⟩ := hF i
    refine ⟨max k₁ k₂, fun v hv => (mem_vSub_iff 𝔇 ι ψ W v).2 ⟨hi (hk₁ v (F.anti (le_max_left _ _) hv)),
      fun δ g => hi (hk₂ g _ (F.anti (le_max_right _ _) (F.stab _ δ v hv)))⟩⟩,
   fun δ v hv => by
    rw [mem_vSub_iff] at hv ⊢
    refine ⟨?_, fun δ' g => ?_⟩
    · rw [ι.2.1]; exact W.2.2 δ _ hv.1
    · rw [← Module.End.mul_apply, ← map_mul]; exact hv.2 _ g⟩

variable (hF : ∀ i, ∃ k, ∀ g, ∀ x ∈ F.F k, ψ g x ∈ N.F i)

theorem preimageOpenSubmodule_mono {W W' : Pk.OpenStableSubmodule N} (h : W ≤ W') : preimageOpenSubmodule 𝔇 ι ψ hF W ≤ preimageOpenSubmodule 𝔇 ι ψ hF W' := by
  intro v hv
  have hv' := (mem_vSub_iff 𝔇 ι ψ W v).1 hv
  exact (mem_vSub_iff 𝔇 ι ψ W' v).2 ⟨h hv'.1, fun δ g => h (hv'.2 δ g)⟩

theorem preimageOpenSubmodule_le_pull (W : Pk.OpenStableSubmodule N) : preimageOpenSubmodule 𝔇 ι ψ hF W ≤ Pk.pull ι W := fun v hv => ((mem_vSub_iff 𝔇 ι ψ W v).1 hv).1

theorem apply_mem_of_mem_preimageOpenSubmodule (W : Pk.OpenStableSubmodule N) (g : 𝔇.Gp) (v : F.X) (hv : v ∈ (preimageOpenSubmodule 𝔇 ι ψ hF W).1) : ψ g v ∈ W.1 := by
  have := ((mem_vSub_iff 𝔇 ι ψ W v).1 hv).2 1 g
  rwa [map_one, Module.End.one_apply] at this

def qKer (W : Pk.OpenStableSubmodule N) (g : 𝔇.Gp) : (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)).X →ₗ[A] (Pk.finiteQuotientModule N W).X :=
  Submodule.mapQ _ _ (ψ g) fun v hv => apply_mem_of_mem_preimageOpenSubmodule 𝔇 ι ψ hF W g v hv

def qInc (W : Pk.OpenStableSubmodule N) : FiniteCoefficientModule.Hom (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)) (Pk.finiteQuotientModule N W) :=
  (Pk.fW ι W).comp (Pk.qHom F (preimageOpenSubmodule_le_pull 𝔇 ι ψ hF W))

theorem qKer_mk (W : Pk.OpenStableSubmodule N) (g : 𝔇.Gp) (v : F.X) :
    qKer 𝔇 ι ψ hF W g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ψ g v) := rfl

theorem qInc_mk (W : Pk.OpenStableSubmodule N) (v : F.X) :
    (qInc 𝔇 ι ψ hF W).1 (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ι.1 v) := rfl

theorem biInv_qKer (hbi : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      ψ (𝔇.emb k * g * 𝔇.emb k') = (N.act k).comp ((ψ g).comp (F.act k'))) (W : Pk.OpenStableSubmodule N) :
    biInv 𝔇 (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)).act (Pk.finiteQuotientModule N W).act (qKer 𝔇 ι ψ hF W) := by
  intro k k' g hk hk'
  refine LinearMap.ext fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    show Submodule.Quotient.mk (ψ (𝔇.emb k * g * 𝔇.emb k') z) =
      (Submodule.Quotient.mk (N.act k (ψ g (F.act k' z))) : N.X ⧸ W.1)
    rw [hbi k k' g hk hk']
    rfl

theorem qKer_eq_zero (W : Pk.OpenStableSubmodule N) (g : 𝔇.Gp) (h : ψ g = 0) : qKer 𝔇 ι ψ hF W g = 0 :=
  LinearMap.ext fun z => by
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      show Submodule.Quotient.mk (ψ g z) = 0
      rw [h]; rfl

theorem qKer_finite_support (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite) (W : Pk.OpenStableSubmodule N) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | qKer 𝔇 ι ψ hF W x.out ≠ 0}.Finite :=
  hfin.subset fun x hx h0 => hx (qKer_eq_zero 𝔇 ι ψ hF W _ h0)
end
end IwahoriCosetAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriCosetAction

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) {N F : ProfiniteCoefficientModule A Δ} (ι : ProfiniteCoefficientModule.Hom F N) (ψ : 𝔇.Gp → (F.X →ₗ[A] N.X))
variable (hF : ∀ i, ∃ k, ∀ g, ∀ x ∈ F.F k, ψ g x ∈ N.F i)

def evAdd {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (z : X) :
    (X →ₗ[A] Y) →+ Y := AddMonoidHom.mk' (fun L => L z) fun _ _ => rfl

theorem pow_smul_eq_doubleCosetActionKernel (hinj : Function.Injective 𝔇.emb) (ϖ : A) (a : ℕ)
    (hoff : ∀ g, (∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) → ψ g = 0)
    (hact : ∀ δ, 𝔇.cls δ = t → (N.act δ).comp ι.1 = ϖ ^ a • ψ (𝔇.emb δ)) (y : 𝔇.Gp) (v : F.X) :
    ϖ ^ a • ψ y v = doubleCosetActionKernel₂ 𝔇 t N.act y (ι.1 v) := by
  by_cases h : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y
  · obtain ⟨δ, hδ, rfl⟩ := h
    rw [doubleCosetActionKernel_emb₂ 𝔇 t hinj _ δ hδ]
    exact (LinearMap.congr_fun (hact δ hδ) v).symm
  · have hg : ∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ y := fun δ hδ he => h ⟨δ, hδ, he⟩
    rw [hoff y hg, doubleCosetActionKernel_eq_zero 𝔇 t _ y hg]
    simp

theorem doubleCosetActionKernel_comp_qInc (hinj : Function.Injective 𝔇.emb) (ϖ : A) (a : ℕ)
    (hoff : ∀ g, (∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) → ψ g = 0)
    (hact : ∀ δ, 𝔇.cls δ = t → (N.act δ).comp ι.1 = ϖ ^ a • ψ (𝔇.emb δ)) (W : Pk.OpenStableSubmodule N) (y : 𝔇.Gp) :
    (doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule N W).act y).comp (qInc 𝔇 ι ψ hF W).1 = ϖ ^ a • qKer 𝔇 ι ψ hF W y := by
  refine LinearMap.ext fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    show doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule N W).act y (Submodule.Quotient.mk (ι.1 v)) =
      ϖ ^ a • (Submodule.Quotient.mk (ψ y v) : N.X ⧸ W.1)
    rw [← Submodule.Quotient.mk_smul, pow_smul_eq_doubleCosetActionKernel 𝔇 t ι ψ hinj ϖ a hoff hact]
    exact (map_doubleCosetActionKernel 𝔇 t N.act (Pk.finiteQuotientModule N W).act W.1.mkQ (fun δ v => rfl) hinj y (ι.1 v)).symm

theorem conv_eq (hinj : Function.Injective 𝔇.emb)
    (hb : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (ϖ : A) (a : ℕ) (htf : ∀ x : N.X, ϖ • x = 0 → x = 0)
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite)
    (hoff : ∀ g, (∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) → ψ g = 0)
    (hact : ∀ δ, 𝔇.cls δ = t → (N.act δ).comp ι.1 = ϖ ^ a • ψ (𝔇.emb δ)) (W : Pk.OpenStableSubmodule N) (g : 𝔇.Gp) :
    conv 𝔇 (qKer 𝔇 ι ψ hF W) (doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)).act) g =
      conv 𝔇 (doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule N W).act) (qKer 𝔇 ι ψ hF W) g := by
  have fN := doubleCosetActionKernel_finite_support 𝔇 t N.act hb
  refine LinearMap.ext fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    unfold conv
    change evAdd _ _ = evAdd _ _
    rw [map_finsum _ (conv_sup 𝔇 _ _ g (qKer_finite_support 𝔇 ι ψ hF hfin W)),
      map_finsum _ (conv_sup 𝔇 _ _ g (doubleCosetActionKernel_finite_support 𝔇 t _ hb))]
    have e1 : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, evAdd (Submodule.Quotient.mk v)
        ((qKer 𝔇 ι ψ hF W x.out).comp (doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)).act (x.out⁻¹ * g))) =
        W.1.mkQ (ψ x.out (doubleCosetActionKernel₂ 𝔇 t F.act (x.out⁻¹ * g) v)) := by
      intro x
      have h1 := map_doubleCosetActionKernel 𝔇 t F.act (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)).act (preimageOpenSubmodule 𝔇 ι ψ hF W).1.mkQ (fun δ v => rfl)
        hinj (x.out⁻¹ * g) v
      exact (congrArg (qKer 𝔇 ι ψ hF W x.out) h1).symm
    have e2 : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, evAdd (Submodule.Quotient.mk v)
        ((doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule N W).act x.out).comp (qKer 𝔇 ι ψ hF W (x.out⁻¹ * g))) =
        W.1.mkQ (doubleCosetActionKernel₂ 𝔇 t N.act x.out (ψ (x.out⁻¹ * g) v)) := by
      intro x
      exact (map_doubleCosetActionKernel 𝔇 t N.act (Pk.finiteQuotientModule N W).act W.1.mkQ (fun δ v => rfl) hinj _ _).symm
    have sP : Function.HasFiniteSupport fun x : 𝔇.Gp ⧸ 𝔇.IwG => ψ x.out (doubleCosetActionKernel₂ 𝔇 t F.act (x.out⁻¹ * g) v) :=
      hfin.subset fun x hx h0 => hx (by simp only [h0, LinearMap.zero_apply])
    have sQ : Function.HasFiniteSupport fun x : 𝔇.Gp ⧸ 𝔇.IwG => doubleCosetActionKernel₂ 𝔇 t N.act x.out (ψ (x.out⁻¹ * g) v) :=
      fN.subset fun x hx h0 => hx (by simp only [h0, LinearMap.zero_apply])
    refine ((finsum_congr e1).trans ?_).trans (finsum_congr e2).symm
    refine ((map_finsum W.1.mkQ sP).symm.trans ?_).trans (map_finsum W.1.mkQ sQ)
    congr 1
    refine sub_eq_zero.mp (eq_zero_of_pow_smul_eq_zero_of_torsionFree₂ ϖ htf a _ ?_)
    rw [smul_sub, sub_eq_zero]
    change DistribSMul.toAddMonoidHom N.X (ϖ ^ a) _ = DistribSMul.toAddMonoidHom N.X (ϖ ^ a) _
    rw [map_finsum _ sP, map_finsum _ sQ]
    refine finsum_congr fun x => ?_
    simp only [DistribSMul.toAddMonoidHom_apply]
    rw [pow_smul_eq_doubleCosetActionKernel 𝔇 t ι ψ hinj ϖ a hoff hact, ← LinearMap.map_smul, pow_smul_eq_doubleCosetActionKernel 𝔇 t ι ψ hinj ϖ a hoff hact]
    exact congrArg _ (map_doubleCosetActionKernel 𝔇 t F.act N.act ι.1 (fun δ v => ι.2.1 δ v) hinj _ v)
end


section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp)

theorem bi_smul {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    {ρ : Δ →* Module.End A X} {ρ' : Δ →* Module.End A Y} {ψ : 𝔇.Gp → (X →ₗ[A] Y)} (h : biInv 𝔇 ρ ρ' ψ)
    (c : A) : biInv 𝔇 ρ ρ' (c • ψ) := by
  intro k k' g hk hk'
  simp only [Pi.smul_apply, h k k' g hk hk', LinearMap.smul_comp, LinearMap.comp_smul]

theorem fin_smul {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    {ψ : 𝔇.Gp → (X →ₗ[A] Y)} (f : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite) (c : A) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | (c • ψ) x.out ≠ 0}.Finite :=
  f.subset fun x hx h0 => hx (by rw [Pi.smul_apply, h0, smul_zero])

theorem heckeOperator_eq_doubleCosetKernel (hinj : Function.Injective 𝔇.emb)
    (hcl : ∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ)
    (hb : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (a : FiniteCoefficientModule A Δ) (n j : ℕ) (v : (𝔇.D n a).X j) :
    𝔇.ut n t • v = 𝔇.hk n a a (doubleCosetActionKernel₂ 𝔇 t a.act) (doubleCosetActionKernel_biequivariant₂ 𝔇 t hinj hcl a.act) (doubleCosetActionKernel_finite_support 𝔇 t a.act hb) j v :=
  (𝔇.patchedHeckeKernelAction n a t _ _ _ (fun δ hδ => doubleCosetActionKernel_emb₂ 𝔇 t hinj a.act δ hδ) (fun g hg => doubleCosetActionKernel_eq_zero 𝔇 t a.act g hg) j v).symm

variable {N F : ProfiniteCoefficientModule A Δ} (ι : ProfiniteCoefficientModule.Hom F N) (ψ : 𝔇.Gp → (F.X →ₗ[A] N.X))
variable (hF : ∀ i, ∃ k, ∀ g, ∀ x ∈ F.F k, ψ g x ∈ N.F i)

theorem heckeKernel_comm (hinj : Function.Injective 𝔇.emb)
    (hcl : ∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ)
    (hb : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (ϖ : A) (a : ℕ) (htf : ∀ x : N.X, ϖ • x = 0 → x = 0)
    (hbi : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      ψ (𝔇.emb k * g * 𝔇.emb k') = (N.act k).comp ((ψ g).comp (F.act k')))
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite)
    (hoff : ∀ g, (∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) → ψ g = 0)
    (hact : ∀ δ, 𝔇.cls δ = t → (N.act δ).comp ι.1 = ϖ ^ a • ψ (𝔇.emb δ)) (W : Pk.OpenStableSubmodule N) (n j : ℕ)
    (v : (𝔇.D n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W))).X j) :
    𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j (𝔇.ut n t • v) =
      𝔇.ut n t • 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j v := by
  have hΨ := biInv_qKer 𝔇 ι ψ hF hbi W
  have fΨ := qKer_finite_support 𝔇 ι ψ hF hfin W
  have ha := doubleCosetActionKernel_biequivariant₂ 𝔇 t hinj hcl (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)).act
  have fa := doubleCosetActionKernel_finite_support 𝔇 t (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)).act hb
  have h₃ := conv_bi 𝔇 hinj (qKer 𝔇 ι ψ hF W) _ hΨ ha fΨ
  have f₃ := conv_fin 𝔇 hinj (qKer 𝔇 ι ψ hF W) _ ha fΨ fa
  rw [heckeOperator_eq_doubleCosetKernel 𝔇 t hinj hcl hb _ n j v, heckeOperator_eq_doubleCosetKernel 𝔇 t hinj hcl hb (Pk.finiteQuotientModule N W) n j]
  rw [← 𝔇.hk_conv n _ _ _ (qKer 𝔇 ι ψ hF W) _ _ hΨ fΨ ha fa h₃ f₃ (fun g => rfl) j v]
  exact 𝔇.hk_conv n _ _ _ _ (qKer 𝔇 ι ψ hF W) _ (doubleCosetActionKernel_biequivariant₂ 𝔇 t hinj hcl (Pk.finiteQuotientModule N W).act)
    (doubleCosetActionKernel_finite_support 𝔇 t (Pk.finiteQuotientModule N W).act hb) hΨ fΨ h₃ f₃
    (fun g => conv_eq 𝔇 t ι ψ hF hinj hb ϖ a htf hfin hoff hact W g) j v

theorem ut_smul_qInc (hinj : Function.Injective 𝔇.emb)
    (hcl : ∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ)
    (hb : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (ϖ : A) (a : ℕ)
    (hbi : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      ψ (𝔇.emb k * g * 𝔇.emb k') = (N.act k).comp ((ψ g).comp (F.act k')))
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite)
    (hoff : ∀ g, (∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) → ψ g = 0)
    (hact : ∀ δ, 𝔇.cls δ = t → (N.act δ).comp ι.1 = ϖ ^ a • ψ (𝔇.emb δ)) (W : Pk.OpenStableSubmodule N) (n j : ℕ)
    (v : (𝔇.D n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W))).X j) :
    𝔇.ut n t • (𝔇.map n (qInc 𝔇 ι ψ hF W)).f j v =
      𝔇.s n (ϖ ^ a) • 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j v := by
  have hΨ := biInv_qKer 𝔇 ι ψ hF hbi W
  have fΨ := qKer_finite_support 𝔇 ι ψ hF hfin W
  have e : (fun g => (doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule N W).act g).comp (qInc 𝔇 ι ψ hF W).1) = ϖ ^ a • qKer 𝔇 ι ψ hF W :=
    funext fun g => doubleCosetActionKernel_comp_qInc 𝔇 t ι ψ hF hinj ϖ a hoff hact W g
  have hS := bi_smul 𝔇 hΨ (ϖ ^ a)
  have fS := fin_smul 𝔇 fΨ (ϖ ^ a)
  have h' : biInv 𝔇 (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)).act (Pk.finiteQuotientModule N W).act
      (fun g => (doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule N W).act g).comp (qInc 𝔇 ι ψ hF W).1) := by rw [e]; exact hS
  have f' : {x : 𝔇.Gp ⧸ 𝔇.IwG | (fun g => (doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule N W).act g).comp (qInc 𝔇 ι ψ hF W).1) x.out ≠ 0}.Finite := by
    rw [e]; exact fS
  rw [heckeOperator_eq_doubleCosetKernel 𝔇 t hinj hcl hb (Pk.finiteQuotientModule N W) n j, ← 𝔇.hecke_naturality_source n _ _ _ (qInc 𝔇 ι ψ hF W) _ _ _ h' f' j v,
    Pk.heckeOperator_congr₂ 𝔇 n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)) (Pk.finiteQuotientModule N W)
      (fun g => (doubleCosetActionKernel₂ 𝔇 t (Pk.finiteQuotientModule N W).act g).comp (qInc 𝔇 ι ψ hF W).1) (ϖ ^ a • qKer 𝔇 ι ψ hF W) h' f' hS fS e]
  exact 𝔇.hk_smul n _ _ (qKer 𝔇 ι ψ hF W) hΨ fΨ (ϖ ^ a) hS fS j v
end
end IwahoriCosetAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriCosetAction

section
variable {R : Type} [CommRing R] {C C' : NonnegCochainComplex R}

def shAdd (T : ∀ j, C.X j →+ C'.X j) : ∀ j, C.shX j →+ C'.shX j
  | 0 => 0
  | j + 1 => T j

def coneAddMap {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (T : ∀ j, C.X j →+ C'.X j) (j : ℕ) :
    (C.cone φ).X j →+ (C'.cone φ').X j :=
  AddMonoidHom.prodMap (T j) (shAdd T j)

theorem coneAddMap_d {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (T : ∀ j, C.X j →+ C'.X j)
    (hd : ∀ j v, T (j + 1) (C.d j v) = C'.d j (T j v)) (hφ : ∀ j v, T j (φ.f j v) = φ'.f j (T j v))
    (j : ℕ) (w : (C.cone φ).X j) :
    coneAddMap (φ := φ) (φ' := φ') T (j + 1) ((C.cone φ).d j w) = (C'.cone φ').d j (coneAddMap T j w) := by
  obtain ⟨a, b⟩ := w
  refine Prod.ext (hd j a) ?_
  cases j with
  | zero =>
    have h0 : C.shD 0 b = 0 := rfl
    have h1 : C'.shD 0 (shAdd T 0 b) = 0 := rfl
    show shAdd T 1 (C.shPhi φ 0 a + C.shD 0 b) = C'.shPhi φ' 0 (T 0 a) + C'.shD 0 (shAdd T 0 b)
    rw [h0, h1, add_zero, add_zero]
    exact hφ 0 a
  | succ k =>
    show T (k + 1) (φ.f (k + 1) a + -(C.d k (CochainCone.toX C k b))) =
      φ'.f (k + 1) (T (k + 1) a) + -(C'.d k (T k (CochainCone.toX C k b)))
    rw [map_add, map_neg, hφ, hd]

def zAdd (C C' : NonnegCochainComplex R) (T : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, T (j + 1) (C.d j v) = C'.d j (T j v)) (j : ℕ) :
    LinearMap.ker (C.d j) →+ LinearMap.ker (C'.d j) where
  toFun v := ⟨T j v.1, by rw [LinearMap.mem_ker, ← hd, LinearMap.mem_ker.mp v.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (T j))
  map_add' v w := Subtype.ext (map_add (T j) v.1 w.1)

def hAdd (C C' : NonnegCochainComplex R) (T : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, T (j + 1) (C.d j v) = C'.d j (T j v)) (j : ℕ) :
    C.H j →+ C'.H j :=
  QuotientAddGroup.map ((C.B j).submoduleOf (LinearMap.ker (C.d j))).toAddSubgroup
    ((C'.B j).submoduleOf (LinearMap.ker (C'.d j))).toAddSubgroup (zAdd C C' T hd j) (by
      intro x hx
      show (T j x.1) ∈ C'.B j
      have hx' : x.1 ∈ C.B j := hx
      cases j with
      | zero =>
        have : x.1 = 0 := hx'
        show T 0 x.1 ∈ (⊥ : Submodule R (C'.X 0))
        rw [this, map_zero]; exact Submodule.zero_mem _
      | succ k =>
        obtain ⟨y, hy⟩ := hx'
        exact ⟨T k y, by rw [← hd, hy]⟩)

theorem hAdd_hcls (T : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, T (j + 1) (C.d j v) = C'.d j (T j v)) (j : ℕ)
    (v : C.X j) (hv : C.d j v = 0) :
    hAdd C C' T hd j (CochainCone.cocycleClass C j v hv) = CochainCone.cocycleClass C' j (T j v) (by rw [← hd, hv, map_zero]) := rfl
end

section
variable {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)]

def upAdd (U : Ultrafilter ℕ) (g : ∀ n, X n →+ Y n) : UPr U H X →+ UPr U H Y :=
  QuotientAddGroup.map (UPz U H X).toAddSubgroup (UPz U H Y).toAddSubgroup
    (AddMonoidHom.mk' (fun x n => g n (x n)) fun x y => funext fun n => map_add (g n) (x n) (y n)) (by
      intro x hx
      show ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0
      have hx' : ∀ᶠ n in (U : Filter ℕ), x n = 0 := hx
      filter_upwards [hx'] with n h
      rw [h, map_zero])

theorem upAdd_mk (g : ∀ n, X n →+ Y n) (x : ∀ n, X n) :
    upAdd U g (Submodule.Quotient.mk x : UPr U H X) = Submodule.Quotient.mk (fun n => g n (x n)) := rfl
end


section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {N F : ProfiniteCoefficientModule A Δ} (ι : ProfiniteCoefficientModule.Hom F N)
  (ψ : 𝔇.Gp → (F.X →ₗ[A] N.X)) (hF : ∀ i, ∃ k, ∀ g, ∀ x ∈ F.F k, ψ g x ∈ N.F i)
  (hbi : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      ψ (𝔇.emb k * g * 𝔇.emb k') = (N.act k).comp ((ψ g).comp (F.act k')))
  (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite)

def hkT (W : Pk.OpenStableSubmodule N) (n j : ℕ) : (𝔇.D n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W))).X j →+ (𝔇.D n (Pk.finiteQuotientModule N W)).X j :=
  𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j

theorem hT_phi
    (hc : ∀ W n j v, 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j
      (𝔇.ut n t • v) =
    𝔇.ut n t • 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j v)
    (W : Pk.OpenStableSubmodule N) (n j : ℕ) (v : (𝔇.D n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W))).X j) :
    hkT 𝔇 ι ψ hF hbi hfin W n j ((𝔇.phi n t u _).f j v) = (𝔇.phi n t u _).f j (hkT 𝔇 ι ψ hF hbi hfin W n j v) := by
  show hkT 𝔇 ι ψ hF hbi hfin W n j ((𝔇.ut n t - 𝔇.s n u) • v) = (𝔇.ut n t - 𝔇.s n u) • hkT 𝔇 ι ψ hF hbi hfin W n j v
  have hl := 𝔇.hk_lin n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j
    ⟨𝔇.s n u, 𝔇.s0 n u⟩ v
  rw [sub_smul, map_sub, sub_smul]
  exact congrArg₂ (· - ·) (hc W n j v) hl

def hkL
    (hc : ∀ W n j v, 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j
      (𝔇.ut n t • v) =
    𝔇.ut n t • 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j v)
    (W : Pk.OpenStableSubmodule N) (n j : ℕ) : 𝔇.FiniteSlopeCohomology n t u (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)) j →+ 𝔇.FiniteSlopeCohomology n t u (Pk.finiteQuotientModule N W) j :=
  hAdd _ _ (coneAddMap (hkT 𝔇 ι ψ hF hbi hfin W n))
    (coneAddMap_d _ (fun j v => 𝔇.hecke_comm_differential n _ _ _ _ _ j v) (hT_phi 𝔇 t u ι ψ hF hbi hfin hc W n)) j
end


section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {N F : ProfiniteCoefficientModule A Δ} (ι : ProfiniteCoefficientModule.Hom F N)
  (ψ : 𝔇.Gp → (F.X →ₗ[A] N.X)) (hF : ∀ i, ∃ k, ∀ g, ∀ x ∈ F.F k, ψ g x ∈ N.F i)
  (hbi : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      ψ (𝔇.emb k * g * 𝔇.emb k') = (N.act k).comp ((ψ g).comp (F.act k')))
  (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite)

theorem map_qHom_hkT {W₁ W₂ : Pk.OpenStableSubmodule N} (h : W₁ ≤ W₂) (n j : ℕ) (v : (𝔇.D n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W₁))).X j) :
    (𝔇.map n (Pk.qHom N h)).f j (hkT 𝔇 ι ψ hF hbi hfin W₁ n j v) =
      hkT 𝔇 ι ψ hF hbi hfin W₂ n j ((𝔇.map n (Pk.qHom F (preimageOpenSubmodule_mono 𝔇 ι ψ hF h))).f j v) := by
  have e : (fun g => (Pk.qHom N h).1.comp (qKer 𝔇 ι ψ hF W₁ g)) =
      (fun g => (qKer 𝔇 ι ψ hF W₂ g).comp (Pk.qHom F (preimageOpenSubmodule_mono 𝔇 ι ψ hF h)).1) :=
    funext fun g => LinearMap.ext fun z => by
      induction z using Submodule.Quotient.induction_on with
      | H z => rfl
  have hB : biInv 𝔇 (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W₁)).act (Pk.finiteQuotientModule N W₂).act
      (fun g => (Pk.qHom N h).1.comp (qKer 𝔇 ι ψ hF W₁ g)) := by
    intro k k' g hk hk'
    show (Pk.qHom N h).1.comp (qKer 𝔇 ι ψ hF W₁ (𝔇.emb k * g * 𝔇.emb k')) = _
    rw [biInv_qKer 𝔇 ι ψ hF hbi W₁ k k' g hk hk']
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply]
    exact (Pk.qHom N h).2 k _
  have hf : {x : 𝔇.Gp ⧸ 𝔇.IwG | (fun g => (Pk.qHom N h).1.comp (qKer 𝔇 ι ψ hF W₁ g)) x.out ≠ 0}.Finite :=
    (qKer_finite_support 𝔇 ι ψ hF hfin W₁).subset fun x hx h0 => hx (by simp only [h0, LinearMap.comp_zero])
  have hB' : biInv 𝔇 (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W₁)).act (Pk.finiteQuotientModule N W₂).act
      (fun g => (qKer 𝔇 ι ψ hF W₂ g).comp (Pk.qHom F (preimageOpenSubmodule_mono 𝔇 ι ψ hF h)).1) := by rw [← e]; exact hB
  have hf' : {x : 𝔇.Gp ⧸ 𝔇.IwG |
      (fun g => (qKer 𝔇 ι ψ hF W₂ g).comp (Pk.qHom F (preimageOpenSubmodule_mono 𝔇 ι ψ hF h)).1) x.out ≠ 0}.Finite := by
    rw [← e]; exact hf
  unfold hkT
  exact (𝔇.hecke_natural n _ _ _ (Pk.qHom N h) (qKer 𝔇 ι ψ hF W₁) _ _ hB hf j v).symm.trans
    ((Pk.heckeOperator_congr₂ 𝔇 n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W₁)) (Pk.finiteQuotientModule N W₂)
      (fun g => (Pk.qHom N h).1.comp (qKer 𝔇 ι ψ hF W₁ g))
      (fun g => (qKer 𝔇 ι ψ hF W₂ g).comp (Pk.qHom F (preimageOpenSubmodule_mono 𝔇 ι ψ hF h)).1) hB hf hB' hf' e j v).trans
    (𝔇.hecke_naturality_source n _ _ _ (Pk.qHom F (preimageOpenSubmodule_mono 𝔇 ι ψ hF h)) (qKer 𝔇 ι ψ hF W₂) _ _ hB' hf' j v))

theorem smul_finiteSlopeLevelMap_qInc
    (hc : ∀ W n j v, 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j
      (𝔇.ut n t • v) =
    𝔇.ut n t • 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j v)
    (ϖ : A) (a : ℕ) (hq : ∀ W n j v, 𝔇.ut n t • (𝔇.map n (qInc 𝔇 ι ψ hF W)).f j v =
      𝔇.s n (ϖ ^ a) • hkT 𝔇 ι ψ hF hbi hfin W n j v)
    (W : Pk.OpenStableSubmodule N) (n j : ℕ) (y : 𝔇.FiniteSlopeCohomology n t u (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W)) j) :
    𝔇.s n u • Pk.finiteSlopeLevelMap 𝔇 n t u (qInc 𝔇 ι ψ hF W) j y = 𝔇.s n (ϖ ^ a) • hkL 𝔇 t u ι ψ hF hbi hfin hc W n j y := by
  have hk0 := Pk.cone_kill (𝔇.D n (Pk.finiteQuotientModule N W)) (𝔇.phi n t u _) (Pk.sc _ 1) (𝔇.ut n t - 𝔇.s n u)
    (fun j v => by simp [Pk.sc, PatchedFunctor.phi]) (fun j v => by simp [Pk.sc, PatchedFunctor.phi]) j
    (Pk.finiteSlopeLevelMap 𝔇 n t u (qInc 𝔇 ι ψ hF W) j y)
  rw [sub_smul, sub_eq_zero] at hk0
  rw [← hk0]
  obtain ⟨w, hw, rfl⟩ := CochainCone.exists_eq_hcls _ j y
  have key : ∀ j (w : ((𝔇.D n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W))).cone (𝔇.phi n t u _)).X j),
      𝔇.ut n t • (Pk.coneMapAtLevel 𝔇 t u n (qInc 𝔇 ι ψ hF W)).f j w =
        𝔇.s n (ϖ ^ a) • coneAddMap (φ := 𝔇.phi n t u _) (φ' := 𝔇.phi n t u _) (hkT 𝔇 ι ψ hF hbi hfin W n) j w := by
    intro j w
    obtain ⟨w1, w2⟩ := w
    refine Prod.ext (hq W n j w1) ?_
    cases j with
    | zero =>
      have : Subsingleton ((𝔇.D n (Pk.finiteQuotientModule N W)).shX 0) := inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
    | succ k => exact hq W n k w2
  exact Pk.cohomologyClass_congr₃ j _ _ (key j w)

theorem finiteSlopeLevelMap_qHom_hkL
    (hc : ∀ W n j v, 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j
      (𝔇.ut n t • v) =
    𝔇.ut n t • 𝔇.hk n _ _ (qKer 𝔇 ι ψ hF W) (biInv_qKer 𝔇 ι ψ hF hbi W) (qKer_finite_support 𝔇 ι ψ hF hfin W) j v)
    {W₁ W₂ : Pk.OpenStableSubmodule N} (h : W₁ ≤ W₂) (n j : ℕ) (y : 𝔇.FiniteSlopeCohomology n t u (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W₁)) j) :
    Pk.finiteSlopeLevelMap 𝔇 n t u (Pk.qHom N h) j (hkL 𝔇 t u ι ψ hF hbi hfin hc W₁ n j y) =
      hkL 𝔇 t u ι ψ hF hbi hfin hc W₂ n j (Pk.finiteSlopeLevelMap 𝔇 n t u (Pk.qHom F (preimageOpenSubmodule_mono 𝔇 ι ψ hF h)) j y) := by
  obtain ⟨w, hw, rfl⟩ := CochainCone.exists_eq_hcls _ j y
  have key : ∀ j (w : ((𝔇.D n (Pk.finiteQuotientModule F (preimageOpenSubmodule 𝔇 ι ψ hF W₁))).cone (𝔇.phi n t u _)).X j),
      (Pk.coneMapAtLevel 𝔇 t u n (Pk.qHom N h)).f j
        (coneAddMap (φ := 𝔇.phi n t u _) (φ' := 𝔇.phi n t u _) (hkT 𝔇 ι ψ hF hbi hfin W₁ n) j w) =
      coneAddMap (φ := 𝔇.phi n t u _) (φ' := 𝔇.phi n t u _) (hkT 𝔇 ι ψ hF hbi hfin W₂ n) j
        ((Pk.coneMapAtLevel 𝔇 t u n (Pk.qHom F (preimageOpenSubmodule_mono 𝔇 ι ψ hF h))).f j w) := by
    intro j w
    obtain ⟨w1, w2⟩ := w
    refine Prod.ext (map_qHom_hkT 𝔇 ι ψ hF hbi hfin h n j w1) ?_
    cases j with
    | zero =>
      have : Subsingleton ((𝔇.D n (Pk.finiteQuotientModule N W₂)).shX 0) := inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
    | succ k => exact map_qHom_hkT 𝔇 ι ψ hF hbi hfin h n k w2
  exact Pk.cohomologyClass_congr₃ j _ _ (key j w)
end
end IwahoriCosetAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem heckeDivisibility_of_snake (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) : FiniteSpanClosure.T.HeckeDivisibility := by
  intro A _ Δ _ Tp _ U 𝔇 t u hinj hcl hb hC' N F Q ι π hs ϖ a ψ htf hbi hfin hoff hact hF j x
  have hc := fun W n j v => IwahoriCosetAction.heckeKernel_comm 𝔇 t ι ψ hF hinj hcl hb ϖ a htf hbi hfin hoff hact W n j v
  have hq := fun W n j v => IwahoriCosetAction.ut_smul_qInc 𝔇 t ι ψ hF hinj hcl hb ϖ a hbi hfin hoff hact W n j v
  let zW : ∀ W : Pk.OpenStableSubmodule N, 𝔇.FiniteSlopeUltraproduct t u (Pk.finiteQuotientModule N W) j := fun W =>
    IwahoriCosetAction.upAdd U (fun n => IwahoriCosetAction.hkL 𝔇 t u ι ψ hF hbi hfin hc W n j) (x.1 (IwahoriCosetAction.preimageOpenSubmodule 𝔇 ι ψ hF W))
  have hz : zW ∈ Pk.klSub 𝔇 t u N j := by
    intro W₁ W₂ h
    show Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom N h) j
        (IwahoriCosetAction.upAdd U (fun n => IwahoriCosetAction.hkL 𝔇 t u ι ψ hF hbi hfin hc W₁ n j) (x.1 (IwahoriCosetAction.preimageOpenSubmodule 𝔇 ι ψ hF W₁))) =
      IwahoriCosetAction.upAdd U (fun n => IwahoriCosetAction.hkL 𝔇 t u ι ψ hF hbi hfin hc W₂ n j) (x.1 (IwahoriCosetAction.preimageOpenSubmodule 𝔇 ι ψ hF W₂))
    rw [← x.2 _ _ (IwahoriCosetAction.preimageOpenSubmodule_mono 𝔇 ι ψ hF h)]
    generalize x.1 (IwahoriCosetAction.preimageOpenSubmodule 𝔇 ι ψ hF W₁) = y
    induction y using Submodule.Quotient.induction_on with
    | H r =>
      unfold Pk.finiteSlopeUltraproductMap
      rw [Pk.upMap_mk, IwahoriCosetAction.upAdd_mk, IwahoriCosetAction.upAdd_mk, Pk.upMap_mk]
      congr 1
      funext n
      exact IwahoriCosetAction.finiteSlopeLevelMap_qHom_hkL 𝔇 t u ι ψ hF hbi hfin hc h n j (r n)
  refine ⟨⟨zW, hz⟩, Subtype.ext (funext fun W => ?_)⟩
  have e1 : (Pk.a1 𝔇 t u hC' ι π hs j x).1 W = Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.fW ι W) j (x.1 (Pk.pull ι W)) := rfl
  show (Pi.ringHom fun n => 𝔇.s n) u • (Pk.a1 𝔇 t u hC' ι π hs j x).1 W =
    (Pi.ringHom fun n => 𝔇.s n) (ϖ ^ a) • zW W
  rw [e1, ← x.2 _ _ (IwahoriCosetAction.preimageOpenSubmodule_le_pull 𝔇 ι ψ hF W), ← Pk.finiteSlopeUltraproductMap_comp]
  show _ • Pk.finiteSlopeUltraproductMap 𝔇 t u (IwahoriCosetAction.qInc 𝔇 ι ψ hF W) j (x.1 (IwahoriCosetAction.preimageOpenSubmodule 𝔇 ι ψ hF W)) =
    _ • IwahoriCosetAction.upAdd U (fun n => IwahoriCosetAction.hkL 𝔇 t u ι ψ hF hbi hfin hc W n j) (x.1 (IwahoriCosetAction.preimageOpenSubmodule 𝔇 ι ψ hF W))
  generalize x.1 (IwahoriCosetAction.preimageOpenSubmodule 𝔇 ι ψ hF W) = y
  induction y using Submodule.Quotient.induction_on with
  | H r =>
    unfold Pk.finiteSlopeUltraproductMap
    rw [Pk.upMap_mk, IwahoriCosetAction.upAdd_mk]
    show (Pi.ringHom fun n => 𝔇.s n) u • (Submodule.Quotient.mk
        (fun n => Pk.finiteSlopeLevelMap 𝔇 n t u (IwahoriCosetAction.qInc 𝔇 ι ψ hF W) j (r n)) : 𝔇.FiniteSlopeUltraproduct t u (Pk.finiteQuotientModule N W) j) =
      (Pi.ringHom fun n => 𝔇.s n) (ϖ ^ a) • (Submodule.Quotient.mk
        (fun n => IwahoriCosetAction.hkL 𝔇 t u ι ψ hF hbi hfin hc W n j (r n)) : 𝔇.FiniteSlopeUltraproduct t u (Pk.finiteQuotientModule N W) j)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
    congr 1
    funext n
    exact IwahoriCosetAction.smul_finiteSlopeLevelMap_qInc 𝔇 t u ι ψ hF hbi hfin hc ϖ a hq W n j (r n)

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem finCritHolds (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) (hQ : FiniteSpanClosure.T.FcQ) : T.FinCrit :=
  FiniteSpanClosure.assemble hQ FiniteSpanClosure.finiteSpanClosed_holds (heckeDivisibility_of_snake hS hE hC) hS hE hC

end ChangeOfWeight
end
end
section

namespace ChangeOfWeight
theorem finiteSlopeLimitFinite_holds : ChangeOfWeight.FiniteSpanClosure.T.FcQ := finiteSlopeLimitFinite_of_snake snake_lemma_holds limit_exact_holds limit_cofinal_holds
theorem finitenessCriterion_holds : ChangeOfWeight.T.FinCrit := finCritHolds snake_lemma_holds limit_exact_holds limit_cofinal_holds finiteSlopeLimitFinite_holds
end ChangeOfWeight
end
