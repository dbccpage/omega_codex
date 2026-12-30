import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AdicSums
section

namespace PhiModuleTheory.D
open ChangeOfWeight.TateRestrictedSeries

namespace LimitSumMembership

theorem limSum_mem {B : Type} [CommRing B] {I : Ideal B} {J : Type} {g : J → B} {L : B} {m : ℕ}
    (h : IsLimSum I g L) (hg : ∀ j, g j ∈ I ^ m) : L ∈ I ^ m := by
  obtain ⟨S, -, hS⟩ := h m
  have hs : ∑ j ∈ S, g j ∈ I ^ m := Submodule.sum_mem _ fun j _ => hg j
  have := (I ^ m).sub_mem hs hS
  rwa [sub_sub_cancel] at this

end LimitSumMembership

theorem cosK : DoubleCosetContraction₂ := by
  intro A _ Δ _ ϖ 𝔪 B _ _ J deg K t₀ k k' hK ht j l
  have e : ∀ n, Ideal.span {algebraMap A B ϖ ^ n} = Ideal.span {algebraMap A B ϖ} ^ n :=
    fun n => (Ideal.span_singleton_pow _ n).symm
  simp only [e] at ht ⊢
  have h1 : ∀ j b, K (k * t₀) j b ∈ Ideal.span {algebraMap A B ϖ} ^ deg b := fun j b =>
    LimitSumMembership.limSum_mem (hK.mul k t₀ j b) fun a => Ideal.mul_mem_left _ _ (ht a b)
  refine LimitSumMembership.limSum_mem (hK.mul (k * t₀) k' j l) fun b => ?_
  have h2 := hK.wt k' b l
  rw [e] at h2
  have h3 := Ideal.mul_mem_mul (h1 j b) h2
  rw [← pow_add] at h3
  exact Ideal.pow_le_pow_right (by omega) h3

end PhiModuleTheory.D
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight.TateRestrictedSeries

namespace AdicSumDivision

theorem adicSum_mem_of_pow_le {R : Type} [CommRing R] {I T : Ideal R} {J : Type} {g : J → R} {m : ℕ}
    (hm : I ^ m ≤ T) (hg : ∀ j, g j ∈ T) : adicSum₂ I g ∈ T := by
  unfold adicSum₂
  split_ifs with h
  · obtain ⟨S, -, hS⟩ := h.choose_spec m
    have hs : ∑ j ∈ S, g j ∈ T := Submodule.sum_mem _ fun j _ => hg j
    have := T.sub_mem hs (hm hS)
    rwa [sub_sub_cancel] at this
  · exact T.zero_mem

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

open Classical in
def dv (ϖ : A) (a : ℕ) (y : B) : B :=
  if h : ∃ b, algebraMap A B ϖ ^ a * b = y then h.choose else 0

theorem pow_mul_div_eq_of_mem_span (ϖ : A) (a : ℕ) {y : B} (hy : y ∈ Ideal.span {algebraMap A B ϖ ^ a}) :
    algebraMap A B ϖ ^ a * dv ϖ a y = y := by
  have h : ∃ b, algebraMap A B ϖ ^ a * b = y := by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hy
    exact ⟨b, by rw [mul_comm, hb]⟩
  unfold dv
  rw [dif_pos h]
  exact h.choose_spec

theorem pow_cancel {ϖ : A} (hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) (a : ℕ) {x y : B}
    (h : algebraMap A B ϖ ^ a * x = algebraMap A B ϖ ^ a * y) : x = y := by
  have hr : IsLeftRegular (algebraMap A B ϖ) := by
    intro x y hxy
    have := hB (x - y) (by rw [mul_sub, sub_eq_zero]; exact hxy)
    exact sub_eq_zero.1 this
  exact (hr.pow a) h

variable {J N : Type} [AddCommGroup N] [Module A N]

theorem e_smul (e : N ≃ₗ[A] (J → B)) (r : A) (x : N) (j : J) :
    e (r • x) j = algebraMap A B r * e x j := by
  rw [map_smul, Pi.smul_apply, Algebra.smul_def]

theorem cancelN (e : N ≃ₗ[A] (J → B)) {ϖ : A} (hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0)
    (a : ℕ) {x y : N} (h : ϖ ^ a • x = ϖ ^ a • y) : x = y := by
  apply e.injective; funext j
  have := congrFun (congrArg e h) j
  rw [e_smul, e_smul, map_pow] at this
  exact pow_cancel hB a this

theorem tors (e : N ≃ₗ[A] (J → B)) {ϖ : A} (hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0)
    (x : N) (h : ϖ • x = 0) : x = 0 := by
  apply e.injective; funext j
  have := congrFun (congrArg e h) j
  rw [e_smul] at this
  simp only [map_zero, Pi.zero_apply] at this ⊢
  exact hB _ this

def coordinatewiseQuotientPow (e : N ≃ₗ[A] (J → B)) (ϖ : A) (a : ℕ) (y : N) : N := e.symm fun j => dv ϖ a (e y j)

theorem pow_smul_qv_eq (e : N ≃ₗ[A] (J → B)) (ϖ : A) (a : ℕ) {y : N}
    (hy : ∀ j, e y j ∈ Ideal.span {algebraMap A B ϖ ^ a}) : ϖ ^ a • coordinatewiseQuotientPow e ϖ a y = y := by
  apply e.injective; funext j
  rw [e_smul, map_pow]
  simp only [coordinatewiseQuotientPow, LinearEquiv.apply_symm_apply]
  exact pow_mul_div_eq_of_mem_span ϖ a (hy j)

def dvL {X : Type} [AddCommGroup X] [Module A X] (e : N ≃ₗ[A] (J → B)) (ϖ : A) (a : ℕ)
    (hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) (f : X →ₗ[A] N)
    (hf : ∀ x j, e (f x) j ∈ Ideal.span {algebraMap A B ϖ ^ a}) : X →ₗ[A] N where
  toFun x := coordinatewiseQuotientPow e ϖ a (f x)
  map_add' x y := by
    apply cancelN e hB a
    rw [smul_add, pow_smul_qv_eq e ϖ a (hf _), pow_smul_qv_eq e ϖ a (hf _), pow_smul_qv_eq e ϖ a (hf _), map_add]
  map_smul' r x := by
    apply cancelN e hB a
    rw [RingHom.id_apply, smul_comm, pow_smul_qv_eq e ϖ a (hf _), pow_smul_qv_eq e ϖ a (hf _), map_smul]

theorem pow_smul_divLinear_eq {X : Type} [AddCommGroup X] [Module A X] (e : N ≃ₗ[A] (J → B)) (ϖ : A) (a : ℕ)
    (hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) (f : X →ₗ[A] N)
    (hf : ∀ x j, e (f x) j ∈ Ideal.span {algebraMap A B ϖ ^ a}) (x : X) :
    ϖ ^ a • dvL e ϖ a hB f hf x = f x :=
  pow_smul_qv_eq e ϖ a (hf x)

end
end AdicSumDivision
end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight.TateRestrictedSeries

namespace ArtinReesFiniteQuotient
open AdicSumDivision

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {J N : Type} [AddCommGroup N] [Module A N]

def fil (e : N ≃ₗ[A] (J → B)) (ϖ : A) (deg : J → ℕ) (a : ℕ) : Submodule A N where
  carrier := {x | ∀ j, e x j ∈ Ideal.span {algebraMap A B ϖ ^ (a - deg j)}}
  add_mem' {x y} hx hy j := by
    rw [map_add, Pi.add_apply]; exact Ideal.add_mem _ (hx j) (hy j)
  zero_mem' j := by rw [map_zero, Pi.zero_apply]; exact Ideal.zero_mem _
  smul_mem' r x hx j := by rw [e_smul]; exact Ideal.mul_mem_left _ _ (hx j)

theorem mem_fil (e : N ≃ₗ[A] (J → B)) (ϖ : A) (deg : J → ℕ) (a : ℕ) (x : N) :
    x ∈ fil e ϖ deg a ↔ ∀ j, e x j ∈ Ideal.span {algebraMap A B ϖ ^ (a - deg j)} := Iff.rfl

theorem finite_quo [Module.Finite A B] (e : N ≃ₗ[A] (J → B)) (ϖ : A) (deg : J → ℕ) (a : ℕ)
    (hlev : {j | deg j ≤ a}.Finite) : Module.Finite A (N ⧸ fil e ϖ deg a) := by
  classical
  have hs : ({j | deg j < a} : Set J).Finite := hlev.subset fun j (hj : deg j < a) => hj.le
  have : Finite ({j | deg j < a} : Set J) := hs.to_subtype
  let ext : (({j | deg j < a} : Set J) → B) →ₗ[A] (J → B) :=
    LinearMap.pi fun j => if h : deg j < a then LinearMap.proj (R := A) (φ := fun _ => B) ⟨j, h⟩ else 0
  refine Module.Finite.of_surjective ((fil e ϖ deg a).mkQ ∘ₗ e.symm.toLinearMap ∘ₗ ext) fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨fun i => e x i.1, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  intro j
  rw [map_sub, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Pi.sub_apply]
  by_cases h : deg j < a
  · simp [ext, h]
  · have h0 : a - deg j = 0 := by omega
    rw [h0, pow_zero, Ideal.span_singleton_one]; trivial

theorem ar [IsNoetherianRing A] [Module.Finite A B] (ϖ : A) (𝔪 : Ideal A) (a : ℕ)
    (hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) :
    ∃ c, ∀ n (y : B), algebraMap A B ϖ ^ a * y ∈ (𝔪 ^ (n + c)).map (algebraMap A B) →
      y ∈ (𝔪 ^ n).map (algebraMap A B) := by
  let f : B →ₗ[A] B := LinearMap.mulLeft A (algebraMap A B ϖ ^ a)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 (LinearMap.range f)
  refine ⟨c, fun n y hy => ?_⟩
  have h1 : algebraMap A B ϖ ^ a * y ∈ 𝔪 ^ (n + c) • (⊤ : Submodule A B) ⊓ LinearMap.range f := by
    refine ⟨?_, ⟨y, rfl⟩⟩
    rw [Ideal.smul_top_eq_map]; exact hy
  rw [hc (n + c) (by omega), Nat.add_sub_cancel] at h1
  have h2 := SetLike.le_def.1 (smul_mono_right (𝔪 ^ n) inf_le_right) h1
  rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at h2
  obtain ⟨z, hz, hzy⟩ := h2
  have := pow_cancel hB a hzy
  rw [← this]
  rw [Ideal.smul_top_eq_map] at hz
  exact hz

end ArtinReesFiniteQuotient
end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

namespace FilteredModuleShortExact
open AdicSumDivision ArtinReesFiniteQuotient

theorem pmul {R : Type} [CommRing R] (r : R) {x y : R} {m n k : ℕ} (hx : x ∈ Ideal.span {r ^ m})
    (hy : y ∈ Ideal.span {r ^ n}) (hk : k ≤ m + n) : x * y ∈ Ideal.span {r ^ k} := by
  rw [Ideal.mem_span_singleton] at *
  exact (pow_dvd_pow r hk).trans (by rw [pow_add]; exact mul_dvd_mul hx hy)

variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J : Type} {deg : J → ℕ} {K : Δ → J → J → B} {M : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)}

theorem isStableSubmodule_filtration (hK : Ker A Δ ϖ 𝔪 B J deg K) (hD : IsDistributionModule ϖ 𝔪 deg K M ε) (a : ℕ) :
    IsStableSubmodule₅ M (fil ε ϖ deg a) := by
  intro δ v hv j
  show ε (M.act δ v) j ∈ _
  rw [hD.act]
  unfold pair
  refine adicSum_mem_of_pow_le (m := a - deg j) (le_of_eq (Ideal.span_singleton_pow _ _)) fun l => ?_
  exact pmul _ (hK.wt δ j l) (hv l) (by omega)

theorem dvd_act (hD : IsDistributionModule ϖ 𝔪 deg K M ε) (δ : Δ)
    (hδ : ∀ j l, K δ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l}) (a : ℕ) (x : M.X)
    (hx : x ∈ fil ε ϖ deg a) (j : J) : ε (M.act δ x) j ∈ Ideal.span {algebraMap A B ϖ ^ a} := by
  rw [hD.act]
  unfold pair
  refine adicSum_mem_of_pow_le (m := a) (le_of_eq (Ideal.span_singleton_pow _ _)) fun l => ?_
  exact pmul _ (hδ j l) (hx l) (by omega)

theorem act_mem (hmem : ϖ ∈ 𝔪) (hD : IsDistributionModule ϖ 𝔪 deg K M ε) (δ : Δ)
    (hδ : ∀ j l, K δ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l}) (k : ℕ) (x : M.X)
    (hx : ∀ l, ε x l ∈ Ideal.span {algebraMap A B ϖ ^ (k - deg l)} ⊔ (𝔪 ^ k).map (algebraMap A B))
    (j : J) : ε (M.act δ x) j ∈ (𝔪 ^ k).map (algebraMap A B) := by
  have hT : Ideal.span {algebraMap A B ϖ ^ k} ≤ (𝔪 ^ k).map (algebraMap A B) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, ← map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hmem k)
  rw [hD.act]
  unfold pair
  refine adicSum_mem_of_pow_le (m := k) ((le_of_eq (Ideal.span_singleton_pow _ _)).trans hT) fun l => ?_
  obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.1 (hx l)
  rw [← hut, mul_add]
  exact Ideal.add_mem _ (hT (pmul _ (hδ j l) hu (by omega))) (Ideal.mul_mem_left _ _ ht)

end FilteredModuleShortExact

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

def FilteredModuleShortExact.inc (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : IsStableSubmodule₅ M S) : ProfiniteCoefficientModule.Hom (stableSubmoduleFiltered M S h) M :=
  ⟨S.subtype, fun _ _ => rfl, fun i => ⟨i, fun _ hv => hv⟩⟩

def FilteredModuleShortExact.prj (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : IsStableSubmodule₅ M S) : ProfiniteCoefficientModule.Hom M (stableQuotientFiltered M S h) :=
  ⟨S.mkQ, fun _ _ => rfl, fun i => ⟨i, fun v hv => ⟨v, hv, rfl⟩⟩⟩

theorem FilteredModuleShortExact.shortExact_inc_prj_of_stable (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : IsStableSubmodule₅ M S) :
    ProfiniteCoefficientModule.Ses (FilteredModuleShortExact.inc M S h) (FilteredModuleShortExact.prj M S h) := by
  refine ⟨Subtype.val_injective, Submodule.mkQ_surjective S, ?_, fun i => ⟨i, fun _ hv => hv⟩,
    fun i => ⟨i, fun w hw => ?_⟩⟩
  · show LinearMap.range S.subtype = LinearMap.ker S.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  · obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, hv, rfl⟩

end
end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

namespace DoubleCosetContraction
open AdicSumDivision

variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

theorem cls_mul (hinj : Function.Injective 𝔇.emb) {k k₁ : Δ} (hk : 𝔇.cls k = 1)
    (hk₁ : 𝔇.cls k₁ = 1) : 𝔇.cls (k * k₁) = 1 := by
  obtain ⟨k₂, h₂, he⟩ := 𝔇.iwahori_surjective (𝔇.emb (k * k₁))
    (by rw [map_mul]; exact mul_mem (𝔇.iwahori_emb_mem k hk) (𝔇.iwahori_emb_mem k₁ hk₁))
  rw [← hinj he]; exact h₂

theorem cls_mid {t : Tp} {t₀ : Δ} (hD : DcH 𝔇 t t₀) {k δ k' : Δ} (hk : 𝔇.cls k = 1)
    (hδ : 𝔇.cls δ = t) (hk' : 𝔇.cls k' = 1) : 𝔇.cls (k * δ * k') = t := by
  obtain ⟨k₁, k₁', h₁, h₁', rfl⟩ := (hD.2.1 δ).1 hδ
  exact (hD.2.1 _).2 ⟨k * k₁, k₁' * k', cls_mul 𝔇 hD.1 hk h₁, cls_mul 𝔇 hD.1 h₁' hk',
    by simp only [mul_assoc]⟩

theorem exists_class_eq_one_emb_eq_inv {k : Δ} (hk : 𝔇.cls k = 1) : ∃ k₁, 𝔇.cls k₁ = 1 ∧ 𝔇.emb k₁ = (𝔇.emb k)⁻¹ :=
  𝔇.iwahori_surjective _ (inv_mem (𝔇.iwahori_emb_mem k hk))

variable {B : Type} [CommRing B] [Algebra A B] {J : Type} {M : ProfiniteCoefficientModule A Δ}

open Classical in
def psi (t : Tp) (S : Submodule A M.X) (ε : M.X ≃ₗ[A] (J → B)) (ϖ : A) (a : ℕ)
    (hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0)
    (hdiv : ∀ δ, 𝔇.cls δ = t → ∀ (x : S) j, ε (M.act δ x) j ∈ Ideal.span {algebraMap A B ϖ ^ a})
    (g : 𝔇.Gp) : S →ₗ[A] M.X :=
  if h : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g then
    dvL ε ϖ a hB (M.act h.choose ∘ₗ S.subtype) (hdiv _ h.choose_spec.1) else 0

variable {t : Tp} {S : Submodule A M.X} {ε : M.X ≃ₗ[A] (J → B)} {ϖ : A} {a : ℕ}
  {hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0}
  {hdiv : ∀ δ, 𝔇.cls δ = t → ∀ (x : S) j, ε (M.act δ x) j ∈ Ideal.span {algebraMap A B ϖ ^ a}}

theorem psi_spec (hinj : Function.Injective 𝔇.emb) (δ : Δ) (hδ : 𝔇.cls δ = t) (x : S) :
    ϖ ^ a • psi 𝔇 t S ε ϖ a hB hdiv (𝔇.emb δ) x = M.act δ x := by
  have h : ∃ δ', 𝔇.cls δ' = t ∧ 𝔇.emb δ' = 𝔇.emb δ := ⟨δ, hδ, rfl⟩
  have hc : h.choose = δ := hinj h.choose_spec.2
  unfold psi
  rw [dif_pos h]
  refine (pow_smul_divLinear_eq ε ϖ a hB _ _ x).trans ?_
  show M.act h.choose x = M.act δ x
  rw [hc]

theorem psi_zero (g : 𝔇.Gp) (h : ∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) :
    psi 𝔇 t S ε ϖ a hB hdiv g = 0 := by
  unfold psi
  rw [dif_neg]
  rintro ⟨δ, hδ, he⟩
  exact h δ hδ he

theorem psi_bi {t₀ : Δ} (hD : DcH 𝔇 t t₀) (hS : IsStableSubmodule₅ M S) (k k' : Δ) (g : 𝔇.Gp) (hk : 𝔇.cls k = 1)
    (hk' : 𝔇.cls k' = 1) : psi 𝔇 t S ε ϖ a hB hdiv (𝔇.emb k * g * 𝔇.emb k') =
      (M.act k).comp ((psi 𝔇 t S ε ϖ a hB hdiv g).comp ((stableSubmoduleFiltered M S hS).act k')) := by
  by_cases hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
  · obtain ⟨δ, hδ, rfl⟩ := hg
    have he : 𝔇.emb k * 𝔇.emb δ * 𝔇.emb k' = 𝔇.emb (k * δ * k') := by simp only [map_mul]
    rw [he]
    ext x
    apply cancelN ε hB a
    rw [psi_spec 𝔇 hD.1 _ (cls_mid 𝔇 hD hk hδ hk') x]
    have h3 := psi_spec (hB := hB) (hdiv := hdiv) 𝔇 hD.1 δ hδ ((stableSubmoduleFiltered M S hS).act k' x)
    change _ = ϖ ^ a • M.act k (psi 𝔇 t S ε ϖ a hB hdiv (𝔇.emb δ) ((stableSubmoduleFiltered M S hS).act k' x))
    rw [← LinearMap.map_smul, h3, map_mul, map_mul]
    rfl
  · have h2 : ∀ δ', 𝔇.cls δ' = t → 𝔇.emb δ' ≠ 𝔇.emb k * g * 𝔇.emb k' := by
      intro δ' hδ' he
      obtain ⟨k₁, hk₁, e₁⟩ := exists_class_eq_one_emb_eq_inv 𝔇 hk
      obtain ⟨k₁', hk₁', e₁'⟩ := exists_class_eq_one_emb_eq_inv 𝔇 hk'
      apply hg
      refine ⟨k₁ * δ' * k₁', cls_mid 𝔇 hD hk₁ hδ' hk₁', ?_⟩
      rw [map_mul, map_mul, e₁, e₁', he]
      group
    rw [psi_zero 𝔇 _ h2, psi_zero 𝔇 _ (fun δ hδ he => hg ⟨δ, hδ, he⟩)]
    ext x
    exact (map_zero (M.act k)).symm

theorem psi_fin {t₀ : Δ} (hD : DcH 𝔇 t t₀) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | psi 𝔇 t S ε ϖ a hB hdiv x.out ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := hD.2.2
  refine (s.finite_toSet.image fun d => (QuotientGroup.mk (𝔇.emb d) : 𝔇.Gp ⧸ 𝔇.IwG)).subset ?_
  intro x hx
  by_cases hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = x.out
  · obtain ⟨δ, hδ, he⟩ := hg
    obtain ⟨d, hd, k, hk, rfl⟩ := hs δ hδ
    refine ⟨d, hd, ?_⟩
    have hx' : (QuotientGroup.mk x.out : 𝔇.Gp ⧸ 𝔇.IwG) = x := Quotient.out_eq x
    rw [← hx', ← he, map_mul, QuotientGroup.mk_mul_of_mem _ (𝔇.iwahori_emb_mem k hk)]
  · exact absurd (psi_zero 𝔇 _ fun δ hδ he => hg ⟨δ, hδ, he⟩) hx

end DoubleCosetContraction
end PhiModuleTheory.D
end
end
section

namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

theorem finK : KernelFinitenessDatum := by
  intro A _ Δ _ Tp _ U 𝔇 t u p h e ϖ 𝔪 B _ _ J deg K M ε hK hD hA hBf hB hu he hp t₀ hDc ht
  have hS : IsStableSubmodule₅ M (ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)) := FilteredModuleShortExact.isStableSubmodule_filtration hK hD (h + 1)
  have hcos : ∀ δ, 𝔇.cls δ = t → ∀ j l, K δ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l} := by
    intro δ hδ j l
    obtain ⟨k, k', -, -, rfl⟩ := (hDc.2.1 δ).1 hδ
    exact cosK A Δ ϖ 𝔪 B J deg K t₀ k k' hK ht j l
  have hdiv : ∀ δ, 𝔇.cls δ = t → ∀ (x : ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)) j,
      ε (M.act δ x) j ∈ Ideal.span {algebraMap A B ϖ ^ (h + 1)} :=
    fun δ hδ x j => FilteredModuleShortExact.dvd_act hD δ (hcos δ hδ) (h + 1) x x.2 j
  obtain ⟨c, hc⟩ := ArtinReesFiniteQuotient.ar (B := B) ϖ 𝔪 (h + 1) hB
  refine ⟨stableSubmoduleFiltered M _ hS, stableQuotientFiltered M _ hS, FilteredModuleShortExact.inc M _ hS, FilteredModuleShortExact.prj M _ hS, ϖ, h + 1, h, e,
    DoubleCosetContraction.psi 𝔇 t _ ε ϖ (h + 1) hB hdiv, FilteredModuleShortExact.shortExact_inc_prj_of_stable M _ hS, ?_, by omega, he, hu,
    fun x hx => AdicSumDivision.tors ε hB x hx, hp, fun k k' g hk hk' => DoubleCosetContraction.psi_bi 𝔇 hDc hS k k' g hk hk',
    DoubleCosetContraction.psi_fin 𝔇 hDc, fun g hg => DoubleCosetContraction.psi_zero 𝔇 g hg,
    fun δ hδ => LinearMap.ext fun x => (DoubleCosetContraction.psi_spec 𝔇 hDc.1 δ hδ x).symm, ?_⟩
  · exact ArtinReesFiniteQuotient.finite_quo ε ϖ deg (h + 1) (hK.lev (h + 1))
  · intro i
    refine ⟨i + c, fun g x hx => ?_⟩
    by_cases hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
    · obtain ⟨δ, hδ, rfl⟩ := hg
      refine (hD.fil i _).2 fun j => Submodule.mem_sup_right (hc i _ ?_)
      have hx' : (show ↥(ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)) from x).1 ∈ M.F (i + c) := hx
      have h1 := FilteredModuleShortExact.act_mem hK.mem hD δ (hcos δ hδ) (i + c) _ ((hD.fil (i + c) _).1 hx') j
      have h2 : ϖ ^ (h + 1) • DoubleCosetContraction.psi 𝔇 t _ ε ϖ (h + 1) hB hdiv (𝔇.emb δ) x =
          M.act δ (show ↥(ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)) from x).1 :=
        DoubleCosetContraction.psi_spec 𝔇 hDc.1 δ hδ x
      rw [← h2, AdicSumDivision.e_smul, map_pow] at h1
      exact h1
    · rw [DoubleCosetContraction.psi_zero 𝔇 g fun δ hδ he => hg ⟨δ, hδ, he⟩]
      exact (M.F i).zero_mem

end PhiModuleTheory.D
end
section

noncomputable section
namespace PhiModuleTheory.D.NullFamilyRows
open ChangeOfWeight.TateRestrictedSeries

section
variable {B : Type} [CommRing B] {I : Ideal B} {X : Type}

theorem null_mul {T : X → B} (hT : IsNull I T) (μ : X → B) : IsNull I (fun l => T l * μ l) :=
  hT.mono fun _ _ h => Ideal.mul_mem_right _ _ h

theorem null_sub {g h : X → B} (hg : IsNull I g) (hh : IsNull I h) : IsNull I (fun j => g j - h j) := by
  have := hg.add (hh.mul_left (-1))
  convert this using 1
  ext j; simp only [Pi.add_apply]; ring

theorem lim_sub {g h : X → B} {L M : B} (hg : IsLimSum I g L) (hh : IsLimSum I h M) :
    IsLimSum I (fun j => g j - h j) (L - M) := by
  have := hg.add (hh.mul_left (-1))
  convert this using 1
  · ext j; simp only [Pi.add_apply]; ring
  · ring

theorem lim_zero : IsLimSum I (fun _ : X => (0 : B)) 0 := by
  have := isLimSum_of_support (I := I) (g := fun _ : X => (0 : B)) ∅ fun _ _ => rfl
  simpa using this

theorem null_zero : IsNull I (fun _ : X => (0 : B)) :=
  IsNull.of_support ∅ fun _ _ => rfl
end

variable {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B]
  {J P β : Type} (ev : J → P → B)

section
variable [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {X : Type}

theorem pair_add_right {T : X → B} (hT : IsNull (Ideal.span {algebraMap A B ϖ}) T) (μ ν : X → B) :
    pair ϖ T (μ + ν) = pair ϖ T μ + pair ϖ T ν := by
  unfold pair
  rw [← nsum_add_of_isNull (null_mul hT μ) (null_mul hT ν)]
  congr 1; ext l; simp only [Pi.add_apply]; ring

theorem pair_smul_right {T : X → B} (hT : IsNull (Ideal.span {algebraMap A B ϖ}) T) (c : B) (μ : X → B) :
    pair ϖ T (c • μ) = c * pair ϖ T μ := by
  unfold pair
  rw [← nsum_mul_left_of_isNull (null_mul hT μ)]
  congr 1; ext l; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem pair_smul_right_algebraMap {T : X → B} (hT : IsNull (Ideal.span {algebraMap A B ϖ}) T) (a : A) (μ : X → B) :
    pair ϖ T (a • μ) = algebraMap A B a * pair ϖ T μ := by
  rw [← pair_smul_right ϖ hT]
  congr 1; ext l; simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]

theorem pair_zero_right (T : X → B) : pair ϖ T 0 = 0 := by
  unfold pair
  rw [nsum_eq_sum_of_support_subset ∅ fun l _ => by simp]
  simp

theorem pair_zero_left (μ : X → B) : pair ϖ 0 μ = 0 := by
  unfold pair
  rw [nsum_eq_sum_of_support_subset ∅ fun l _ => by simp]
  simp

theorem pair_add_left {T T' : X → B} (hT : IsNull (Ideal.span {algebraMap A B ϖ}) T)
    (hT' : IsNull (Ideal.span {algebraMap A B ϖ}) T') (μ : X → B) :
    pair ϖ (T + T') μ = pair ϖ T μ + pair ϖ T' μ := by
  unfold pair
  rw [← nsum_add_of_isNull (null_mul hT μ) (null_mul hT' μ)]
  congr 1; ext l; simp only [Pi.add_apply]; ring

theorem pair_smul_left {T : X → B} (hT : IsNull (Ideal.span {algebraMap A B ϖ}) T) (c : B) (μ : X → B) :
    pair ϖ (c • T) μ = c * pair ϖ T μ := by
  unfold pair
  rw [← nsum_mul_left_of_isNull (null_mul hT μ)]
  congr 1; ext l; simp only [Pi.smul_apply, smul_eq_mul]; ring
end

theorem rows_zero : Rows ϖ ev (0 : P → β → B) 0 :=
  ⟨null_zero, fun p b => by simpa using (lim_zero (I := Ideal.span {algebraMap A B ϖ}) (X := J))⟩

theorem rows_add {f g : P → β → B} {T T' : J × β → B} (hf : Rows ϖ ev f T) (hg : Rows ϖ ev g T') :
    Rows ϖ ev (f + g) (T + T') := by
  refine ⟨hf.1.add hg.1, fun p b => ?_⟩
  have := (hf.2 p b).add (hg.2 p b)
  convert this using 1
  · ext l; simp only [Pi.add_apply]; ring

theorem rows_smul {f : P → β → B} {T : J × β → B} (hf : Rows ϖ ev f T) (c : B) :
    Rows ϖ ev (c • f) (c • T) := by
  refine ⟨hf.1.mul_left c, fun p b => ?_⟩
  have := (hf.2 p b).mul_left c
  convert this using 1
  · ext l; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem rows_unique
    (hid : ∀ c : J → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * ev l p) 0) → c = 0)
    {f : P → β → B} {T T' : J × β → B} (hT : Rows ϖ ev f T) (hT' : Rows ϖ ev f T') : T = T' := by
  ext ⟨l, b⟩
  have h := hid (fun l => T (l, b) - T' (l, b))
    (null_sub (AdicSumInterchange.null_slice hT.1 b) (AdicSumInterchange.null_slice hT'.1 b)) fun p => by
      have := lim_sub (hT.2 p b) (hT'.2 p b)
      rw [sub_self] at this
      convert this using 1
      ext l; ring
  exact sub_eq_zero.mp (congrFun h l)

end PhiModuleTheory.D.NullFamilyRows
end
end
section

noncomputable section
namespace PhiModuleTheory.D.AdicPairingComposition
open ChangeOfWeight.TateRestrictedSeries

section
variable {B : Type} [CommRing B] {I : Ideal B} {X Y : Type}

theorem isNull_mul_kernel_mul {T : X → B} {K : X → Y → B} (hT : IsNull I T) (hK : ∀ x, IsNull I (K x)) (c : Y → B) :
    IsNull I (fun q : X × Y => T q.1 * (K q.1 q.2 * c q.2)) :=
  (AdicSumInterchange.prod_null hT hK).mono fun _ _ h => by rw [← mul_assoc]; exact Ideal.mul_mem_right _ _ h

theorem adicSum_mul_adicSum_assoc [IsAdicComplete I B] {T : X → B} {K : X → Y → B} (hT : IsNull I T)
    (hK : ∀ x, IsNull I (K x)) (μ : Y → B) :
    adicSum₂ I (fun x => T x * adicSum₂ I (fun y => K x y * μ y)) =
      adicSum₂ I (fun y => adicSum₂ I (fun x => T x * K x y) * μ y) := by
  have e1 : (fun x => T x * adicSum₂ I (fun y => K x y * μ y)) =
      fun x => adicSum₂ I (fun y => T x * (K x y * μ y)) :=
    funext fun x => (nsum_mul_left_of_isNull (NullFamilyRows.null_mul (hK x) μ) (T x)).symm
  have e2 : (fun y => adicSum₂ I (fun x => T x * K x y) * μ y) =
      fun y => adicSum₂ I (fun x => T x * (K x y * μ y)) := funext fun y => by
    rw [mul_comm, ← nsum_mul_left_of_isNull (NullFamilyRows.null_mul hT fun x => K x y)]
    congr 1; ext x; ring
  rw [e1, e2]
  exact AdicSumInterchange.adicSum_comm₂ (F := fun x y => T x * (K x y * μ y)) (isNull_mul_kernel_mul hT hK μ)
end

variable {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B]
  {J P β : Type} (ev : J → P → B) [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem pair_comp {X Y : Type} {T : X → B} {K : X → Y → B}
    (hT : IsNull (Ideal.span {algebraMap A B ϖ}) T)
    (hK : ∀ x, IsNull (Ideal.span {algebraMap A B ϖ}) (K x)) (μ : Y → B) :
    pair ϖ T (fun x => pair ϖ (K x) μ) = pair ϖ (fun y => pair ϖ T (fun x => K x y)) μ := by
  unfold pair
  exact adicSum_mul_adicSum_assoc hT hK μ

theorem pair_eq_zero_of_smul_mem_span [IsDomain B]
    (hid : ∀ c : J → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * ev l p) 0) → c = 0)
    (μ : J × β → B) (𝒱 : Set (P → β → B))
    (h𝒱 : ∀ f ∈ 𝒱, ∃ T, Rows ϖ ev f T) (hμ : ∀ f ∈ 𝒱, ∀ T, Rows ϖ ev f T → pair ϖ T μ = 0)
    {f : P → β → B} {r : B} (hr : r ≠ 0) (hf : r • f ∈ Submodule.span B 𝒱) {T : J × β → B}
    (hT : Rows ϖ ev f T) : pair ϖ T μ = 0 := by
  let Z : Submodule B (P → β → B) :=
    { carrier := {g | ∃ T, Rows ϖ ev g T ∧ pair ϖ T μ = 0}
      zero_mem' := ⟨0, NullFamilyRows.rows_zero ϖ ev, NullFamilyRows.pair_zero_left ϖ μ⟩
      add_mem' := by
        rintro g g' ⟨T, hT, h0⟩ ⟨T', hT', h0'⟩
        exact ⟨T + T', NullFamilyRows.rows_add ϖ ev hT hT',
          by rw [NullFamilyRows.pair_add_left ϖ hT.1 hT'.1, h0, h0', add_zero]⟩
      smul_mem' := by
        rintro c g ⟨T, hT, h0⟩
        exact ⟨c • T, NullFamilyRows.rows_smul ϖ ev hT c, by rw [NullFamilyRows.pair_smul_left ϖ hT.1, h0, mul_zero]⟩ }
  have hle : Submodule.span B 𝒱 ≤ Z := Submodule.span_le.mpr fun g hg => by
    obtain ⟨T, hT⟩ := h𝒱 g hg
    exact ⟨T, hT, hμ g hg T hT⟩
  obtain ⟨T', hT', h0⟩ := hle hf
  rw [← NullFamilyRows.rows_unique ϖ ev hid (NullFamilyRows.rows_smul ϖ ev hT r) hT',
    NullFamilyRows.pair_smul_left ϖ hT.1] at h0
  exact (mul_eq_zero.mp h0).resolve_left hr

end PhiModuleTheory.D.AdicPairingComposition
end
end
