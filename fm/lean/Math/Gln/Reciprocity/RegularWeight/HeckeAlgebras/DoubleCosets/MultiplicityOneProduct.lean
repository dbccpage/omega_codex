import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Mathlib.Algebra.MvPolynomial.Basic
import Gln.Reciprocity.RegularWeight.Families.Patching.AdicCompletenessLocalBase
import Gln.Reciprocity.RegularWeight.Families.Patching.ChainMapCohomology
section

noncomputable section
namespace ChangeOfWeight
namespace DoubleCosetKernelConvolution
section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (a : FiniteCoefficientModule A Δ)

open Classical in
def doubleCosetActionKernel (s : Tp) (g : 𝔇.Gp) : Module.End A a.X :=
  if h : g ∈ 𝔇.dc s then a.act (Classical.choose h) else 0

variable {𝔇 a}

theorem doubleCosetActionKernel_emb (hinj : Function.Injective 𝔇.emb) {s : Tp} {δ : Δ} (hδ : 𝔇.cls δ = s) :
    doubleCosetActionKernel 𝔇 a s (𝔇.emb δ) = a.act δ := by
  have h : 𝔇.emb δ ∈ 𝔇.dc s := ⟨δ, hδ, rfl⟩
  have e : Classical.choose h = δ := hinj (Classical.choose_spec h).2
  unfold doubleCosetActionKernel
  rw [dif_pos h, e]

theorem doubleCosetActionKernel_of_not_mem {s : Tp} {g : 𝔇.Gp} (h : g ∉ 𝔇.dc s) : doubleCosetActionKernel 𝔇 a s g = 0 := by
  unfold doubleCosetActionKernel
  rw [dif_neg h]

theorem doubleCosetActionKernel_biequivariant (hinj : Function.Injective 𝔇.emb)
    (hcls : ∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ) (s : Tp) :
    ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      doubleCosetActionKernel 𝔇 a s (𝔇.emb k * g * 𝔇.emb k') = (a.act k).comp ((doubleCosetActionKernel 𝔇 a s g).comp (a.act k')) := by
  intro k k' g hk hk'
  by_cases h : g ∈ 𝔇.dc s
  · obtain ⟨δ, hδ, rfl⟩ := h
    rw [← map_mul, ← map_mul, doubleCosetActionKernel_emb hinj (by rw [hcls k δ k' hk hk', hδ]), doubleCosetActionKernel_emb hinj hδ,
      map_mul, map_mul]
    rfl
  · have h' : 𝔇.emb k * g * 𝔇.emb k' ∉ 𝔇.dc s := by
      rintro ⟨δ', hδ', he⟩
      obtain ⟨m, hm, hme⟩ := 𝔇.iwahori_surjective (𝔇.emb k)⁻¹ (inv_mem (𝔇.iwahori_emb_mem k hk))
      obtain ⟨m', hm', hme'⟩ := 𝔇.iwahori_surjective (𝔇.emb k')⁻¹ (inv_mem (𝔇.iwahori_emb_mem k' hk'))
      apply h
      refine ⟨m * δ' * m', by rw [hcls m δ' m' hm hm', hδ'], ?_⟩
      rw [map_mul, map_mul, hme, hme', he]
      group
    rw [doubleCosetActionKernel_of_not_mem h', doubleCosetActionKernel_of_not_mem h, LinearMap.zero_comp, LinearMap.comp_zero]

theorem doubleCosetActionKernel_finite_support₂ {s : Tp} (hf : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ g ∈ 𝔇.dc s, (g : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | doubleCosetActionKernel 𝔇 a s x.out ≠ 0}.Finite := by
  refine hf.subset fun x hx => ⟨x.out, ?_, QuotientGroup.out_eq' x⟩
  by_contra h
  exact hx (doubleCosetActionKernel_of_not_mem h)
end
end DoubleCosetKernelConvolution
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace DoubleCosetKernelConvolution
section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  {𝔇 : PatchedFunctor A Δ Tp U} {a : FiniteCoefficientModule A Δ}

theorem doubleCosetActionKernel_convolution (hinj : Function.Injective 𝔇.emb) {t t' t'' : Tp}
    (hmul : ∀ g ∈ 𝔇.dc t, ∀ g' ∈ 𝔇.dc t', g * g' ∈ 𝔇.dc t'')
    (huniq : ∀ g ∈ 𝔇.dc t'', ∃! x : 𝔇.Gp ⧸ 𝔇.IwG, x.out ∈ 𝔇.dc t ∧ x.out⁻¹ * g ∈ 𝔇.dc t') (g : 𝔇.Gp) :
    doubleCosetActionKernel 𝔇 a t'' g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG, (doubleCosetActionKernel 𝔇 a t x.out).comp (doubleCosetActionKernel 𝔇 a t' (x.out⁻¹ * g)) := by
  by_cases hg : g ∈ 𝔇.dc t''
  · obtain ⟨x₀, ⟨hx1, hx2⟩, huq⟩ := huniq g hg
    rw [finsum_eq_single _ x₀ ?_]
    · obtain ⟨δ, hδ, he⟩ := hx1
      obtain ⟨δ', hδ', he'⟩ := hx2
      obtain ⟨ε, hε, hge⟩ := hg
      have hgd : g = 𝔇.emb (δ * δ') := by rw [map_mul, he, he', mul_inv_cancel_left]
      have hεe : ε = δ * δ' := hinj (hge.trans hgd)
      have h1 : doubleCosetActionKernel 𝔇 a t x₀.out = a.act δ := by rw [← he]; exact doubleCosetActionKernel_emb hinj hδ
      have h2 : doubleCosetActionKernel 𝔇 a t' (x₀.out⁻¹ * g) = a.act δ' := by rw [← he']; exact doubleCosetActionKernel_emb hinj hδ'
      have h3 : doubleCosetActionKernel 𝔇 a t'' g = a.act (δ * δ') := by
        rw [hgd]; exact doubleCosetActionKernel_emb hinj (hεe ▸ hε)
      rw [h1, h2, h3, map_mul]
      rfl
    · intro x hx
      by_cases h1 : x.out ∈ 𝔇.dc t
      · by_cases h2 : x.out⁻¹ * g ∈ 𝔇.dc t'
        · exact absurd (huq x ⟨h1, h2⟩) hx
        · rw [doubleCosetActionKernel_of_not_mem h2, LinearMap.comp_zero]
      · rw [doubleCosetActionKernel_of_not_mem h1, LinearMap.zero_comp]
  · rw [doubleCosetActionKernel_of_not_mem hg]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    by_cases h1 : x.out ∈ 𝔇.dc t
    · by_cases h2 : x.out⁻¹ * g ∈ 𝔇.dc t'
      · exfalso
        apply hg
        have := hmul _ h1 _ h2
        rwa [mul_inv_cancel_left] at this
      · rw [doubleCosetActionKernel_of_not_mem h2, LinearMap.comp_zero]
    · rw [doubleCosetActionKernel_of_not_mem h1, LinearMap.zero_comp]
end
end DoubleCosetKernelConvolution

theorem heckeOperator_mul_holds : ChangeOfWeight.T.HeckeOperatorMul := by
  intro A _ Δ _ Tp _ U 𝔇 p _ t t' t'' hinj hcls hfin hmul huniq n a j v
  have f1 := DoubleCosetKernelConvolution.doubleCosetActionKernel_finite_support₂ (a := a) (hfin t (by simp))
  have f2 := DoubleCosetKernelConvolution.doubleCosetActionKernel_finite_support₂ (a := a) (hfin t' (by simp))
  have f3 := DoubleCosetKernelConvolution.doubleCosetActionKernel_finite_support₂ (a := a) (hfin t'' (by simp))
  have b1 := DoubleCosetKernelConvolution.doubleCosetActionKernel_biequivariant (a := a) hinj hcls t
  have b2 := DoubleCosetKernelConvolution.doubleCosetActionKernel_biequivariant (a := a) hinj hcls t'
  have b3 := DoubleCosetKernelConvolution.doubleCosetActionKernel_biequivariant (a := a) hinj hcls t''
  have act : ∀ s (b : _) (f : _) w, 𝔇.hk n a a (DoubleCosetKernelConvolution.doubleCosetActionKernel 𝔇 a s) b f j w = 𝔇.ut n s • w :=
    fun s b f w => 𝔇.patchedHeckeKernelAction n a s _ b f (fun δ hδ => DoubleCosetKernelConvolution.doubleCosetActionKernel_emb hinj hδ)
      (fun g hg => DoubleCosetKernelConvolution.doubleCosetActionKernel_of_not_mem fun ⟨δ, hδ, he⟩ => hg δ hδ he) j w
  have conv := 𝔇.hk_conv n a a a (DoubleCosetKernelConvolution.doubleCosetActionKernel 𝔇 a t) (DoubleCosetKernelConvolution.doubleCosetActionKernel 𝔇 a t') (DoubleCosetKernelConvolution.doubleCosetActionKernel 𝔇 a t'')
    b1 f1 b2 f2 b3 f3 (DoubleCosetKernelConvolution.doubleCosetActionKernel_convolution hinj hmul huniq) j v
  rw [mul_smul, ← act t'' b3 f3, conv, act t' b2 f2, act t b1 f1]
end ChangeOfWeight

end
end
section

open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace NullIdealFibreSum

def ultrafilterNullIdeal₂ (U : Ultrafilter ℕ) (H : ℕ → Type) [∀ n, CommRing (H n)] : Ideal (∀ n, H n) where
  carrier := {h | ∀ᶠ n in (U : Filter ℕ), h n = 0}
  add_mem' := fun {a b} ha hb => by
    filter_upwards [ha, hb] with n h1 h2
    simp [h1, h2]
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    filter_upwards [hx] with n h
    simp [h]

theorem mem_ultrafilterNullIdeal {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] (h : ∀ n, H n) :
    h ∈ ultrafilterNullIdeal₂ U H ↔ ∀ᶠ n in (U : Filter ℕ), h n = 0 := Iff.rfl

theorem null_smul_up {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] {X : ℕ → Type}
    [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)] (h : ∀ n, H n) (hh : h ∈ ultrafilterNullIdeal₂ U H)
    (x : UPr U H X) : h • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show ∀ᶠ n in (U : Filter ℕ), (h • y) n = 0
    have hh' : ∀ᶠ n in (U : Filter ℕ), h n = 0 := hh
    filter_upwards [hh'] with n hn
    simp [Pi.smul_apply', hn]

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem null_smul_kl (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (h : ∀ n, 𝔇.H n)
    (hh : h ∈ ultrafilterNullIdeal₂ U 𝔇.H) (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j) : h • x = 0 := by
  apply Subtype.ext
  funext W
  show h • (x.1 W) = 0
  exact null_smul_up h hh _

def limitCohomologyAnnihilator (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (P : ProfiniteCoefficientModule A Δ → Prop) : Ideal (∀ n, 𝔇.H n) where
  carrier := {h | ∀ M, P M → ∀ j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j), h • x = 0}
  add_mem' := fun {a b} ha hb M hM j x => by rw [add_smul, ha M hM j x, hb M hM j x, add_zero]
  zero_mem' := fun M _ j x => zero_smul _ x
  smul_mem' := fun c h hh M hM j x => by rw [smul_eq_mul, mul_smul, hh M hM j x, smul_zero]

theorem mem_limitCohomologyAnnihilator (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (P : ProfiniteCoefficientModule A Δ → Prop) (h : ∀ n, 𝔇.H n) :
    h ∈ limitCohomologyAnnihilator 𝔇 t u P ↔ ∀ M, P M → ∀ j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j), h • x = 0 := Iff.rfl

theorem ultrafilterNullIdeal_le_limitCohomologyAnnihilator (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (P : ProfiniteCoefficientModule A Δ → Prop) :
    ultrafilterNullIdeal₂ U 𝔇.H ≤ limitCohomologyAnnihilator 𝔇 t u P := fun h hh M _ j x => null_smul_kl 𝔇 t u M j h hh x

def deltaFunctorAnnihilator (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (P : ProfiniteCoefficientModule A Δ → Prop) :
    Ideal (𝔇.Tr p) where
  carrier := {h | ∀ M, P M → ∀ j (v : 𝒦.K j M), h • v = 0}
  add_mem' := fun {a b} ha hb M hM j x => by rw [add_smul, ha M hM j x, hb M hM j x, add_zero]
  zero_mem' := fun M _ j x => zero_smul (𝔇.Tr p) x
  smul_mem' := fun c h hh M hM j x => by rw [smul_eq_mul, mul_smul, hh M hM j x, smul_zero]

theorem mem_deltaFunctorAnnihilator (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (P : ProfiniteCoefficientModule A Δ → Prop)
    (h : 𝔇.Tr p) : h ∈ deltaFunctorAnnihilator 𝔇 p 𝒦 P ↔ ∀ M, P M → ∀ j (v : 𝒦.K j M), h • v = 0 := Iff.rfl

theorem algebraMap_mem_annT_of_mem_annB (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ))
    (hA : IsAnchoredToCones 𝔇 t u p 𝒦) (P : ProfiniteCoefficientModule A Δ → Prop) (h : ∀ n, 𝔇.H n) (hh : h ∈ limitCohomologyAnnihilator 𝔇 t u P) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) h ∈ deltaFunctorAnnihilator 𝔇 p 𝒦 P := by
  intro M hM j v
  obtain ⟨e⟩ := hA M j
  apply e.injective
  rw [map_smul, map_zero]
  refine LocalizedModule.induction_on (fun x s => ?_) (e v)
  rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, hh M hM j x,
    LocalizedModule.zero_mk]

theorem mem_deltaFunctorAnnihilator_of_pow_mul_mem (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (P : ProfiniteCoefficientModule A Δ → Prop)
    (c : ℕ) (h : 𝔇.Tr p) (hh : ((p : ℕ) : 𝔇.Tr p) ^ c * h ∈ deltaFunctorAnnihilator 𝔇 p 𝒦 P) : h ∈ deltaFunctorAnnihilator 𝔇 p 𝒦 P := by
  have hu : IsUnit (((p : ℕ) : 𝔇.Tr p) ^ c) := by
    apply IsUnit.pow
    have := IsLocalization.Away.algebraMap_isUnit (S := 𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n)
    simpa using this
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  have := Ideal.mul_mem_left _ w hh
  rwa [← mul_assoc, hw, one_mul] at this
end

theorem ultra_kind {ι : Type} [Finite ι] (R : ℕ → ι → Prop) (hR : ∀ n, ∃ i, R n i) (U : Ultrafilter ℕ) :
    ∃ i, {n | R n i} ∈ U := by
  have h : (⋃ i ∈ (Set.univ : Set ι), {n | R n i}) ∈ U := by
    apply Filter.univ_mem'
    intro n
    simpa using hR n
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h
  exact ⟨i, hi⟩

end NullIdealFibreSum
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight.SpanAnnihilation

theorem span_up {A B L : Type} [CommRing A] [CommRing B] (σ : A →+* B) [AddCommGroup L] [Module B L]
    (p : ℕ) (T : Finset L) (c c0 : ℕ) (hc : c ≤ c0)
    (h : ∀ x : L, ∃ coef : L → A, (((p : ℕ) : B) ^ c) • x = ∑ y ∈ T, σ (coef y) • y) :
    ∀ x : L, ∃ coef : L → A, (((p : ℕ) : B) ^ c0) • x = ∑ y ∈ T, σ (coef y) • y := by
  intro x
  obtain ⟨coef, hx⟩ := h x
  refine ⟨fun y => ((p : ℕ) : A) ^ (c0 - c) * coef y, ?_⟩
  have e : ((p : ℕ) : B) ^ c0 = σ (((p : ℕ) : A) ^ (c0 - c)) * ((p : ℕ) : B) ^ c := by
    rw [map_pow, map_natCast, ← pow_add, Nat.sub_add_cancel hc]
  rw [e, mul_smul, hx, Finset.smul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [← mul_smul, ← map_mul]

variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem kill_all (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} (M : ι → ProfiniteCoefficientModule A Δ)
    (D : ℕ) (hD : 𝔇.TopDegree + 2 ≤ D) (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (hspan : ∀ i j, j < D → ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j → A,
      π • x = ∑ y ∈ sq i j, (RingHom.pi 𝔇.s) (coef y) • y)
    (h : ∀ n, 𝔇.H n) (hh : ∀ i j, j < D → ∀ y ∈ sq i j, (π * h) • y = 0) :
    ∀ i j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j), (π * π * h) • x = 0 := by
  intro i j x
  by_cases hj : j < D
  · obtain ⟨coef, hx⟩ := hspan i j hj x
    rw [mul_comm π π, mul_assoc, mul_smul, mul_comm, mul_smul]
    change π • (h • (π • x)) = 0
    rw [hx, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [smul_comm h, smul_comm π, ← mul_smul π h, hh i j hj y hy, smul_zero]
  · refine Subtype.ext (funext fun W => ?_)
    haveI : Subsingleton (𝔇.FiniteSlopeUltraproduct t u (Pk.finiteQuotientModule (M i) W) j) := Pk.subsingleton_finiteSlopeUltraproduct_of_topDegree 𝔇 t u _ j (by omega)
    exact Subsingleton.elim _ _

end ChangeOfWeight.SpanAnnihilation
end
section

namespace ChangeOfWeight.ScalarAnnihilationEvaluation

section
variable {R : Type} [CommRing R]

theorem cone_act (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (r r' : R) (h : ∀ j (v : C.X j), r • v = r' • v) (j : ℕ)
    (x : (C.cone φ).H j) : r • x = r' • x := by
  obtain ⟨w, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  have hs : ∀ c : R, c • CochainCone.cocycleClass (C.cone φ) j w hv = CochainCone.cocycleClass (C.cone φ) j (c • w)
      (by rw [LinearMap.map_smul, hv, smul_zero]) := fun c => rfl
  rw [hs, hs]
  congr 1
  obtain ⟨a, b⟩ := w
  refine Prod.ext (h j a) ?_
  cases j with
  | zero => exact @Subsingleton.elim PUnit _ _ _
  | succ k => exact h k b
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem coneCohomology_smul_eq_of_cochain_smul_eq (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) (h h' : 𝔇.H n)
    (hv : ∀ j (v : (𝔇.D n a).X j), h • v = h' • v) (j : ℕ) (z : 𝔇.FiniteSlopeCohomology n t u a j) : h • z = h' • z :=
  cone_act _ _ h h' hv j z

theorem ultraproductCone_smul_eq_zero_of_smul_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) (r : A) (hr : ∀ v : a.X, r • v = 0)
    (j : ℕ) (z : 𝔇.FiniteSlopeUltraproduct t u a j) : (RingHom.pi 𝔇.s) r • z = 0 := by
  refine Pk.up_kill (U := U) (H := 𝔇.H) _ ?_ z
  filter_upwards [Pk.eventually_kil 𝔇 a] with n hn
  intro x
  exact Pk.smul_cone_cohomology_eq_zero_of_smul_eq_zero (𝔇.D n _) (𝔇.phi n t u _) (𝔇.s n r) (fun j v => Pk.d_kill 𝔇 n _ hn r hr j v) j x
end

theorem ev_comp {A V : Type} [CommRing A] {H : ℕ → Type} [∀ n, CommRing (H n)] (s : ∀ n, A →+* H n)
    (val : V → ∀ n, H n) (g : MvPolynomial V A) (n : ℕ) :
    MvPolynomial.eval₂Hom (RingHom.pi s) val g n = MvPolynomial.eval₂Hom (s n) (fun v => val v n) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
  | mul_X p v hp => simp only [map_mul, Pi.mul_apply, hp, MvPolynomial.eval₂Hom_X']

end ChangeOfWeight.ScalarAnnihilationEvaluation
end
section

namespace ChangeOfWeight.AnnihilationInductionStep
open StableSubringClosure QuotientRepresentativeCover InversePowerLevel ScalarAnnihilationEvaluation

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ}

theorem exists_mvPolynomial_sub_smul_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (S : ∀ n, Set (𝔇.H n)) (hS : ∀ n, (S n).Nonempty)
    (hA : Finite (A ⧸ IsLocalRing.maximalIdeal A))
    (hgen : ∀ n (h : 𝔇.H n), ∃ h' ∈ Subring.closure (Set.range (𝔇.s n) ∪ S n ∪ {y | ∃ x ∈ S n, x * y = 1}), ∀ (a : FiniteCoefficientModule A Δ),
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ j (v : (𝔇.D n a).X j), h • v = h' • v)
    {Q : Type} [Fintype Q] (a : Q → FiniteCoefficientModule A Δ) (jj : Q → ℕ) (f : ∀ n, 𝔇.H n) :
    ∃ g : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A, ∀ q (z : 𝔇.FiniteSlopeUltraproduct t u (a q) (jj q)),
      (f - MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val g) • z = 0 := by
  classical
  choose cq hcq using fun q => Pk.eventually_finite_card_finiteSlopeLevel_le 𝔇 t u (a q)
  set C1 := ∑ q, cq q (jj q)
  have hle : ∀ q, cq q (jj q) ≤ C1 := fun q => Finset.single_le_sum (f := fun q => cq q (jj q))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  let good : ℕ → Prop := fun n => ∀ q, (Finite (𝔇.FiniteSlopeCohomology n t u (a q) (jj q)) ∧
    Nat.card (𝔇.FiniteSlopeCohomology n t u (a q) (jj q)) ≤ cq q (jj q)) ∧ Pk.killedAtLevel 𝔇 (a q) n
  have hev : ∀ᶠ n in (U : Filter ℕ), good n :=
    Filter.eventually_all.2 fun q => ((hcq q).mono fun n hn => hn (jj q)).and (Pk.eventually_kil 𝔇 (a q))
  choose kq hkq using fun q => by
    haveI := (a q).fin
    exact FiniteSpanClosure.kill_ideal (A := A) (a q).X (IsLocalRing.maximalIdeal A) le_rfl
  set K := ∑ q, kq q
  let m : Ideal A := IsLocalRing.maximalIdeal A ^ K
  have hm : ∀ r ∈ m, ∀ q (v : (a q).X), r • v = 0 := fun r hr q v =>
    hkq q r (Ideal.pow_le_pow_right (Finset.single_le_sum (f := kq) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ q)) hr) v
  set C := ∏ q : Q, (C1 + 1) ^ (C1 + 1)
  have hlev : ∀ n, ∃ (y : (Fin C → Fin C) → A ⧸ m) (τ : Fin C → S n), good n →
      ∀ q (v : 𝔇.FiniteSlopeCohomology n t u (a q) (jj q)), (f n - shp (𝔇.s n) m y (fun k => (τ k : 𝔇.H n))) • v = 0 := by
    intro n
    by_cases hn : good n
    · haveI : ∀ q, Finite (𝔇.FiniteSlopeCohomology n t u (a q) (jj q)) := fun q => (hn q).1.1
      obtain ⟨h', hh', hact⟩ := hgen n (f n)
      obtain ⟨y, τ, hyτ⟩ := level (𝔇.s n) (fun q => 𝔇.FiniteSlopeCohomology n t u (a q) (jj q)) C1
        (fun q => (hn q).1.2.trans (hle q)) m
        (fun r hr q v => Pk.smul_cone_cohomology_eq_zero_of_smul_eq_zero (𝔇.D n _) (𝔇.phi n t u _) (𝔇.s n r)
          (fun j w => Pk.d_kill 𝔇 n _ (hn q).2 r (hm r hr q) j w) (jj q) v)
        (S n) (hS n) (f n) h' hh' (fun q v => coneCohomology_smul_eq_of_cochain_smul_eq 𝔇 n t u (a q) (f n) h' (hact (a q) (hn q).2) (jj q) v)
      exact ⟨y, τ, fun _ => hyτ⟩
    · exact ⟨fun _ => 0, fun _ => ⟨(hS n).some, (hS n).some_mem⟩, fun h => absurd h hn⟩
  choose y τ hyτ using hlev
  haveI : Finite (A ⧸ m) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) K
  obtain ⟨ξ, hξ⟩ := KilledUltraproductFinite.ulim (U := U) y
  let σk : Fin C → {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} := fun k => ⟨fun n => (τ n k : 𝔇.H n), fun n => (τ n k).2⟩
  let g : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A :=
    ∑ e : Fin C → Fin C, MvPolynomial.C (rep m (ξ e)) * ∏ k, MvPolynomial.X (σk k) ^ (e k : ℕ)
  have hg : ∀ n, MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val g n =
      shp (𝔇.s n) m ξ (fun k => (τ n k : 𝔇.H n)) := by
    intro n
    rw [ev_comp]
    simp only [g, shp, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    rfl
  refine ⟨g, fun q z => ?_⟩
  refine Pk.up_kill (U := U) (H := 𝔇.H) _ ?_ z
  filter_upwards [hev, hξ] with n hn hy
  intro v
  show (f n - MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val g n) • v = 0
  rw [hg, ← hy]
  exact hyτ n hn q v

end ChangeOfWeight.AnnihilationInductionStep
end
section

namespace ChangeOfWeight.FiltrationAnnihilation

variable {A : Type} [CommRing A] [IsLocalRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

def AdicOpenSubmodule (M : ProfiniteCoefficientModule A Δ) (l : ℕ) : Pk.OpenStableSubmodule M :=
  ⟨M.F l ⊔ (IsLocalRing.maximalIdeal A ^ l • ⊤ : Submodule A M.X), ⟨l, le_sup_left⟩, fun δ v hv => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine Submodule.add_mem_sup (M.stab l δ x hx) ?_
    have hle : (IsLocalRing.maximalIdeal A ^ l • ⊤ : Submodule A M.X) ≤
        (IsLocalRing.maximalIdeal A ^ l • ⊤ : Submodule A M.X).comap (M.act δ) := by
      refine Submodule.smul_le.2 fun r hr w _ => ?_
      rw [Submodule.mem_comap, LinearMap.map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    exact hle hy⟩

theorem wl_succ_le (M : ProfiniteCoefficientModule A Δ) (l : ℕ) : AdicOpenSubmodule M (l + 1) ≤ AdicOpenSubmodule M l := by
  show M.F (l + 1) ⊔ _ ≤ M.F l ⊔ _
  refine sup_le_sup (M.anti (Nat.le_succ l)) (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ l)))

theorem wl_antitone (M : ProfiniteCoefficientModule A Δ) {l l' : ℕ} (h : l ≤ l') : AdicOpenSubmodule M l' ≤ AdicOpenSubmodule M l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (wl_succ_le M _).trans ih

theorem exists_wl_le (M : ProfiniteCoefficientModule A Δ) (W : Pk.OpenStableSubmodule M) : ∃ l, AdicOpenSubmodule M l ≤ W := by
  obtain ⟨i, hi⟩ := W.2.1
  have := (Pk.finiteQuotientModule M W).fin
  obtain ⟨k, hk⟩ := FiniteSpanClosure.kill_ideal (A := A) (Pk.finiteQuotientModule M W).X (IsLocalRing.maximalIdeal A) le_rfl
  refine ⟨max i k, ?_⟩
  show M.F (max i k) ⊔ _ ≤ W.1
  refine sup_le ((M.anti (le_max_left i k)).trans hi) ?_
  refine Submodule.smul_le.2 fun r hr w _ => ?_
  have hr' : r ∈ IsLocalRing.maximalIdeal A ^ k := Ideal.pow_le_pow_right (le_max_right i k) hr
  have h2 : (Submodule.Quotient.mk (r • w) : M.X ⧸ W.1) = 0 := hk r hr' (Submodule.Quotient.mk w)
  exact (Submodule.Quotient.mk_eq_zero _).1 h2

theorem smul_eq_zero_of_mem_maximalIdeal_pow (M : ProfiniteCoefficientModule A Δ) (l : ℕ) : ∀ r ∈ IsLocalRing.maximalIdeal A ^ l, ∀ v : (Pk.finiteQuotientModule M (AdicOpenSubmodule M l)).X,
    r • v = 0 := by
  intro r hr v
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    show (Submodule.Quotient.mk (r • w) : M.X ⧸ (AdicOpenSubmodule M l).1) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul hr Submodule.mem_top)

theorem kl_ext (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (x x' : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j)
    (h : ∀ l, x.1 (AdicOpenSubmodule M l) = x'.1 (AdicOpenSubmodule M l)) : x = x' := by
  refine Subtype.ext (funext fun W => ?_)
  obtain ⟨l, hl⟩ := exists_wl_le M W
  rw [← x.2 _ _ hl, ← x'.2 _ _ hl, h l]

end ChangeOfWeight.FiltrationAnnihilation
end
section

noncomputable section
namespace ChangeOfWeight
namespace DeltaFunctorRestrictScalars

def Rsc {T T' : Type} [CommRing T] [CommRing T'] (_f : T' →+* T) (M : Type) : Type := M

section
variable {T T' : Type} [CommRing T] [CommRing T'] (f : T' →+* T)

instance restrictScalarsAddCommGroup (M : Type) [AddCommGroup M] : AddCommGroup (Rsc f M) := inferInstanceAs (AddCommGroup M)

instance restrictScalarsModule (M : Type) [AddCommGroup M] [Module T M] : Module T' (Rsc f M) :=
  Module.compHom M f

def toOrig (M : Type) (v : Rsc f M) : M := v
def ofOrig (M : Type) (v : M) : Rsc f M := v

theorem smulEq (M : Type) [AddCommGroup M] [Module T M] (t : T') (v : Rsc f M) :
    toOrig f M (t • v) = f t • toOrig f M v := rfl

theorem addEq (M : Type) [AddCommGroup M] (v w : Rsc f M) :
    toOrig f M (v + w) = toOrig f M v + toOrig f M w := rfl

def restrictScalarsLinearMap {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] (g : M →ₗ[T] N) :
    Rsc f M →ₗ[T'] Rsc f N where
  toFun v := ofOrig f N (g (toOrig f M v))
  map_add' _ _ := g.map_add _ _
  map_smul' t _ := g.map_smul (f t) _

theorem linRApp {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (g : M →ₗ[T] N) (v : Rsc f M) : toOrig f N (restrictScalarsLinearMap f g v) = g (toOrig f M v) := rfl

def restrictScalarsLinearEquiv {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] (g : M ≃ₗ[T] N) :
    Rsc f M ≃ₗ[T'] Rsc f N where
  toFun v := ofOrig f N (g (toOrig f M v))
  invFun v := ofOrig f M (g.symm (toOrig f N v))
  left_inv v := g.symm_apply_apply (toOrig f M v)
  right_inv v := g.apply_symm_apply (toOrig f N v)
  map_add' _ _ := g.map_add _ _
  map_smul' t _ := g.map_smul (f t) _

theorem eqvRApp {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (g : M ≃ₗ[T] N) (v : Rsc f M) : toOrig f N (restrictScalarsLinearEquiv f g v) = g (toOrig f M v) := rfl

def longExactRestrictScalars (L : LongExactSequence₂ T) : LongExactSequence₂ T' where
  X k := Rsc f (L.X k)
  f k := restrictScalarsLinearMap f (L.f k)
  N := L.N
  inj := L.inj
  ex k := by
    ext y
    have h := SetLike.ext_iff.mp (L.ex k) (toOrig f _ y)
    simp only [LinearMap.mem_range, LinearMap.mem_ker] at h ⊢
    exact h
  zero k hk := (L.zero k hk : Subsingleton (L.X k))

end
end DeltaFunctorRestrictScalars
end ChangeOfWeight
end
end
