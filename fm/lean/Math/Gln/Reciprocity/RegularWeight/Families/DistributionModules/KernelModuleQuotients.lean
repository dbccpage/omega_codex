import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

def FinitenessPassesToQuotient : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p h e : ℕ) (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B]
  [Algebra A B] (J : Type) (deg : J → ℕ) (K : Δ → J → J → B) (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B))
  (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N),
  Ker A Δ ϖ 𝔪 B J deg K → IsDistributionModule ϖ 𝔪 deg K M ε → IsNoetherianRing A → Module.Finite A B →
  (∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) → (∃ v : Aˣ, u = ϖ ^ h * v) → 0 < e →
  (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) →
  ∀ t₀ : Δ, DcH 𝔇 t t₀ → (∀ j l, K t₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l}) →
  (∀ x, ϖ • x ∈ N → x ∈ N) → FinDat 𝔇 t u p (stableQuotientFiltered M N hN)
def QuotientFiber : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B B' : Type) [CommRing B]
  [Algebra A B] [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') (x : A) (J : Type) (deg : J → ℕ)
  (K : Δ → J → J → B) (M M' : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (ε' : M'.X ≃ₗ[A] (J → B'))
  (N : Submodule A M.X) (N' : Submodule A M'.X) (hN : IsStableSubmodule₅ M N) (hN' : IsStableSubmodule₅ M' N'),
  Ker A Δ ϖ 𝔪 B J deg K → IsNoetherianRing B → Function.Surjective φ →
  (∀ b, φ b = 0 ↔ algebraMap A B x ∣ b) → (∀ b : B, algebraMap A B x * b = 0 → b = 0) →
  IsAdicComplete (Ideal.span {algebraMap A B' ϖ}) B' →
  IsDistributionModule ϖ 𝔪 deg K M ε → IsDistributionModule ϖ 𝔪 deg (fun δ j l => φ (K δ j l)) M' ε' →
  (∀ y ∈ N, ε'.symm (fun j => φ (ε y j)) ∈ N') → (∀ y' ∈ N', ∃ y ∈ N, ε'.symm (fun j => φ (ε y j)) = y') →
  (∀ y, x • y ∈ N → y ∈ N) → (∀ i, ∃ k, ∀ y, x • y ∈ N ⊔ M.F k → y ∈ N ⊔ M.F i) →
  ProfiniteCoefficientModule.IsCokernelOfSmul x (stableQuotientFiltered M N hN) (stableQuotientFiltered M' N' hN')

end PhiModuleTheory.D
end
end
section

namespace PhiModuleTheory.D.NullSectionSums
open ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {α β : Type*}

theorem isNull_sec {g : α × β → A} (hg : IsNull I g) (a : α) : IsNull I (fun b => g (a, b)) :=
  fun k => (hg k).preimage (Prod.mk_right_injective a).injOn

theorem isNull_section_fst {g : α × β → A} (hg : IsNull I g) (b : β) : IsNull I (fun a => g (a, b)) :=
  fun k => (hg k).preimage (Prod.mk_left_injective b).injOn

variable [IsAdicComplete I A]

theorem isNull_adicSum {g : α × β → A} (hg : IsNull I g) : IsNull I (fun a => adicSum₂ I (fun b => g (a, b))) :=
  fun k => ((hg k).image Prod.fst).subset fun a ha => by
    by_contra hn
    apply ha
    refine nsum_mem_pow (isNull_sec hg a) fun b => ?_
    by_contra hb
    exact hn ⟨(a, b), hb, rfl⟩

theorem adicSum_adicSum_eq_prod {g : α × β → A} (hg : IsNull I g) :
    adicSum₂ I (fun a => adicSum₂ I (fun b => g (a, b))) = adicSum₂ I g := by
  classical
  refine nsum_eq_of_isNull_of_isLimSum (isNull_adicSum hg) fun k => ?_
  set T := (hg k).toFinset with hT
  have hT' : ∀ x, x ∉ T → g x ∈ I ^ k := fun x hx => by
    by_contra h; exact hx ((hg k).mem_toFinset.2 h)
  refine ⟨T.image Prod.fst, fun a ha => nsum_mem_pow (isNull_sec hg a) fun b => ?_, ?_⟩
  · exact hT' _ fun h => ha (Finset.mem_image.2 ⟨(a, b), h, rfl⟩)
  · have h1 : ∀ a, (∑ b ∈ T.image Prod.snd, g (a, b)) - adicSum₂ I (fun b => g (a, b)) ∈ I ^ k := fun a =>
      (isLimSum_nsum (isNull_sec hg a)).sub_mem fun b hb =>
        hT' _ fun h => hb (Finset.mem_image.2 ⟨(a, b), h, rfl⟩)
    have h2 := (isLimSum_nsum hg).sub_mem (S := T.image Prod.fst ×ˢ T.image Prod.snd) (k := k) fun x hx =>
      hT' x fun h => hx (Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ h, Finset.mem_image_of_mem _ h⟩)
    rw [Finset.sum_product] at h2
    have h3 : (∑ a ∈ T.image Prod.fst, adicSum₂ I (fun b => g (a, b))) - adicSum₂ I g =
        (∑ a ∈ T.image Prod.fst, ∑ b ∈ T.image Prod.snd, g (a, b)) - adicSum₂ I g -
          ∑ a ∈ T.image Prod.fst, ((∑ b ∈ T.image Prod.snd, g (a, b)) - adicSum₂ I (fun b => g (a, b))) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [h3]
    exact (I ^ k).sub_mem h2 (Submodule.sum_mem _ fun a _ => h1 a)

theorem isNull_equiv {γ : Type*} (e : γ ≃ α) {g : α → A} (hg : IsNull I g) : IsNull I (fun c => g (e c)) :=
  fun k => (hg k).preimage e.injective.injOn

theorem adicSum_comp_equiv {γ : Type*} (e : γ ≃ α) {g : α → A} (hg : IsNull I g) : adicSum₂ I (fun c => g (e c)) = adicSum₂ I g := by
  classical
  refine nsum_eq_of_isNull_of_isLimSum (isNull_equiv e hg) fun k => ?_
  obtain ⟨S, hS, hSL⟩ := isLimSum_nsum hg k
  refine ⟨S.map e.symm.toEmbedding, fun c hc => hS _ fun h' => hc (Finset.mem_map.2 ⟨e c, h', by simp⟩), ?_⟩
  rw [Finset.sum_map]
  simpa using hSL

theorem adicSum_adicSum_swap_eq_prod {g : α × β → A} (hg : IsNull I g) :
    adicSum₂ I (fun b => adicSum₂ I (fun a => g (a, b))) = adicSum₂ I g := by
  have hs : IsNull I (fun x : β × α => g (Equiv.prodComm β α x)) := isNull_equiv _ hg
  exact (adicSum_adicSum_eq_prod hs).trans (adicSum_comp_equiv _ hg)

end PhiModuleTheory.D.NullSectionSums
end
section

noncomputable section
namespace PhiModuleTheory.D.NullProductSums
open ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.NullSectionSums

section
variable {A : Type*} [CommRing A] {I : Ideal A} {α β : Type*}

theorem isNull_prod_of {g : α × β → A}
    (h : ∀ k, ∃ (Sa : Set α) (Sb : Set β), Sa.Finite ∧ Sb.Finite ∧ ∀ a b, g (a, b) ∉ I ^ k → a ∈ Sa ∧ b ∈ Sb) :
    IsNull I g := fun k => by
  obtain ⟨Sa, Sb, ha, hb, hab⟩ := h k
  exact (ha.prod hb).subset fun x hx => hab x.1 x.2 hx

theorem isLimSum_equiv {γ : Type*} (e : γ ≃ α) {g : α → A} {L : A} (h : IsLimSum I g L) :
    IsLimSum I (fun c => g (e c)) L := fun k => by
  classical
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.map e.symm.toEmbedding, fun c hc => hS _ fun h' => hc (Finset.mem_map.2 ⟨e c, h', by simp⟩), ?_⟩
  rw [Finset.sum_map]
  simpa using hSL

theorem IsNull.mul_right' {g : α → A} (hg : IsNull I g) (h : α → A) : IsNull I (fun j => g j * h j) :=
  hg.mono fun _ _ hj => Ideal.mul_mem_right _ _ hj

theorem IsNull.mul_left' {g : α → A} (hg : IsNull I g) (h : α → A) : IsNull I (fun j => h j * g j) :=
  hg.mono fun _ _ hj => Ideal.mul_mem_left _ _ hj

theorem isNull_finset_sum {ι : Type*} (s : Finset ι) {g : ι → α → A} (hg : ∀ i ∈ s, IsNull I (g i)) :
    IsNull I (fun a => ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsNull.of_support ∅ fun a _ => by simp
  | insert i s hi ih =>
    have := (hg i (Finset.mem_insert_self i s)).add (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
    convert this using 1
    funext a
    rw [Finset.sum_insert hi]
    rfl

variable [IsAdicComplete I A]

theorem adicSum_finset_sum {ι : Type*} (s : Finset ι) {g : ι → α → A} (hg : ∀ i ∈ s, IsNull I (g i)) :
    adicSum₂ I (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, adicSum₂ I (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nsum_eq_sum_of_support_subset (I := I) (g := fun _ : α => (0 : A)) ∅ fun _ _ => rfl
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := isNull_finset_sum s fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, ← ih fun j hj => hg j (Finset.mem_insert_of_mem hj), ← nsum_add_of_isNull h1 h2]
    congr 1
    funext a
    rw [Finset.sum_insert hi]
    rfl

theorem adicSum_mul_right {g : α → A} (hg : IsNull I g) (r : A) : adicSum₂ I (fun j => g j * r) = adicSum₂ I g * r := by
  rw [mul_comm, ← nsum_mul_left_of_isNull hg r]
  congr 1; funext j; ring

end

theorem rowNull {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
    [Algebra A B] {J : Type} {deg : J → ℕ} {K : Δ → J → J → B} (hK : PhiModuleTheory.D.Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (j : J) :
    IsNull (Ideal.span {algebraMap A B ϖ}) (K δ j) := fun k =>
  (hK.lev (deg j + k)).subset fun l hl => by
    by_contra h
    apply hl
    have := hK.wt δ j l
    rw [← Ideal.span_singleton_pow] at this
    exact Ideal.pow_le_pow_right (by simp at h; omega) this

end PhiModuleTheory.D.NullProductSums
end
end
