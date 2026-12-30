import Mathlib

noncomputable section
namespace RamanujanBound.Bundles
open TensorProduct Function Module LinearMap
variable {A M N P Q ι κ : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
  [AddCommGroup Q] [Module A Q] {f : M →ₗ[A] N} {g : N →ₗ[A] P} [Fintype ι] {T T' : Submonoid A} {a : κ → ι → A}

theorem flat_kernel [Flat A N] [Flat A P] (i : Injective f) (e : Exact f g) (s : Surjective g) : Flat A M :=
  Flat.iff_rTensor_injective'.2 fun I => .of_comp (f := f.lTensor A) <| by
    rw [← coe_comp, lTensor_comp_rTensor, ← rTensor_comp_lTensor]
    exact (Flat.iff_rTensor_injective'.1 ‹Flat A N› I).comp (lTensor_injective_of_exact_of_flat g s f i e I)

theorem flat_extension [Flat A M] [Flat A P] (i : Injective f) (e : Exact f g) (s : Surjective g) : Flat A N := by
  refine Flat.iff_rTensor_injective'.2 fun I => (injective_iff_map_eq_zero _).2 fun z h => ?_
  have c {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (z) :
      I.subtype.rTensor N (f.lTensor I z) = f.lTensor A (I.subtype.rTensor M z) := by simp [← LinearMap.comp_apply]
  obtain ⟨w, rfl⟩ := (lTensor_exact I e s z).1 (Flat.iff_rTensor_injective'.1 ‹Flat A P› I (by simp [c, h]))
  rw [show w = 0 from Flat.iff_rTensor_injective'.1 ‹Flat A M› I (lTensor_injective_of_exact_of_flat g s f i e A (by simp [← c, h])), map_zero]

variable (M a) in
def trivialRel : Submodule A (ι → M) := .span A {v | ∃ (b : ι → A) (y : M), (∀ r, ∑ i, a r i * b i = 0) ∧ (fun i => b i • y) = v}

theorem smul_mem_trivialRel {b : ι → A} (h : ∀ r, ∑ i, a r i * b i = 0) (y : M) : (fun i => b i • y) ∈ trivialRel M a :=
  Submodule.subset_span ⟨b, y, h, rfl⟩

@[elab_as_elim] theorem trivialRel_induction {C : (ι → M) → Prop} {v : ι → M} (h : v ∈ trivialRel M a)
    (mem : ∀ (b : ι → A) (y : M), (∀ r, ∑ i, a r i * b i = 0) → C fun i => b i • y) (add : ∀ v w, C v → C w → C (v + w)) : C v := by
  induction h using Submodule.closure_induction with
  | zero => simpa [Pi.zero_def] using mem 0 0 (by simp)
  | add v w _ _ p q => exact add v w p q
  | smul_mem c v h =>
    obtain ⟨b, y, h, rfl⟩ := h
    simpa [Pi.smul_def, smul_comm c] using mem b (c • y) h

theorem map_trivialRel (f : M →ₗ[A] N) {v : ι → M} (h : v ∈ trivialRel M a) : (fun i => f (v i)) ∈ trivialRel N a :=
  trivialRel_induction h (fun b y h => by simpa using smul_mem_trivialRel h (f y)) fun _ _ p q => by simpa [Pi.add_def] using add_mem p q

theorem mem_trivialRel [Flat A M] [Finite κ] {m : ι → M} (h : ∀ r, ∑ i, a r i • m i = 0) : m ∈ trivialRel M a := by
  classical
  obtain ⟨n, u, y, e, z⟩ := Flat.exists_factorization_of_comp_eq_zero_of_free (f := Finsupp.linearCombination A a)
    (x := Fintype.linearCombination A m) (by ext r; simpa [Fintype.linearCombination_apply] using h r)
  convert sum_mem (t := .univ) fun j _ => smul_mem_trivialRel (a := a) (b := fun i => u (Pi.single i 1) j) (fun r => ?_) (y (.single j 1))
  · ext i
    simpa [← map_smul, ← map_sum] using congr($e (Pi.single i 1))
  · have : u (∑ i, a r i • Pi.single i 1) = 0 := by
      simpa [← Pi.single_smul, Finset.univ_sum_single] using congr($z (.single r 1))
    simpa using congr($this j)

variable (T M) in
abbrev FlatAt : Prop := Flat A (LocalizedModule T M)

theorem flatAt_iff : FlatAt M T ↔ Flat (Localization T) (LocalizedModule T M) := (flat_iff_of_isLocalization _ T _).symm

theorem flatAt_iff_tensor : FlatAt M T ↔ Flat (Localization T) (Localization T ⊗[A] M) :=
  flatAt_iff.trans (Flat.equiv_iff (LocalizedModule.equivTensorProduct T M))

theorem FlatAt.rel [Finite κ] (h : FlatAt M T) {m : ι → M} (e : ∀ r, ∑ i, a r i • m i = 0) : ∃ t ∈ T, t • m ∈ trivialRel M a := by
  let l := LocalizedModule.mkLinearMap T M
  let L : (ι → M) →ₗ[A] ι → LocalizedModule T M := .pi fun i => l ∘ₗ .proj i
  have : ∃ t : T, ∃ w ∈ trivialRel M a, t.1 • L m = L w := by
    refine trivialRel_induction (mem_trivialRel (a := a) (m := L m) fun r => by simpa [L] using congr(l $(e r))) (fun b y h => ?_) ?_
    · obtain ⟨⟨n, t⟩, e⟩ := IsLocalizedModule.surj T l y
      exact ⟨t, _, smul_mem_trivialRel h n, funext fun i => by simpa [L, ← e, Submonoid.smul_def] using smul_comm ..⟩
    · rintro _ _ ⟨s, v, hv, p⟩ ⟨t, w, hw, q⟩
      refine ⟨s * t, t.1 • v + s.1 • w, add_mem (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hw), ?_⟩
      simp only [map_add, map_smul, ← p, ← q, Submonoid.coe_mul]; module
  obtain ⟨t, w, hw, e⟩ := this
  obtain ⟨s, e⟩ := IsLocalizedModule.exists_of_eq (S := T) (f := L) ((map_smul ..).trans e)
  exact ⟨_, mul_mem s.2 t.2, by rw [mul_smul, ← Submonoid.smul_def s, e]; exact Submodule.smul_mem _ s.1 hw⟩

theorem flatAt_of_rel (h : ∀ (n : ℕ) (a : Fin n → A) (m : Fin n → M), ∑ i, a i • m i = 0 → ∃ t ∈ T, t • m ∈ trivialRel M fun _ : Unit => a) :
    FlatAt M T := by
  refine Flat.of_forall_isTrivialRelation fun {n a x} e => ?_
  let l := LocalizedModule.mkLinearMap T M
  obtain ⟨s, hs⟩ := IsLocalizedModule.exist_integer_multiples_of_finite T l x
  choose m hm using hs
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff T l (m := ∑ i, a i • m i)).1 <| by simp [hm, smul_comm _ s.1, ← Finset.smul_sum, e]
  obtain ⟨t, ht, r⟩ := h n a (u.1 • m) (by simpa [Finset.smul_sum, smul_comm u.1, Submonoid.smul_def] using hu)
  obtain ⟨w, hw⟩ := (IsLocalizedModule.map_units l (s * (u * ⟨t, ht⟩))).exists_left_inv
  have : x ∈ trivialRel _ fun _ : Unit => a := by
    convert map_trivialRel (w ∘ₗ l) r with i
    simpa [hm, mul_smul] using congr($hw.symm (x i))
  refine trivialRel_induction this (fun b y h => ⟨1, fun i _ => b i, fun _ => y, by simp, fun _ => h ()⟩) ?_
  rintro v w ⟨p, b, y, hv, hb⟩ ⟨q, c, z, hw, hc⟩
  exact ⟨p + q, fun i => Fin.append (b i) (c i), Fin.append y z, by simp [Fin.sum_univ_add, hv, hw], Fin.addCases (by simpa) (by simpa)⟩

namespace FlatAt

theorem of_le (h : FlatAt M T) (l : T ≤ T') : FlatAt M T' := flatAt_of_rel fun _ _ _ e => (h.rel fun _ => e).imp fun _ e => ⟨l e.1, e.2⟩

theorem of_retract (h : FlatAt N T) (f : M →ₗ[A] N) (r : N →ₗ[A] M) {s : A} (hs : s ∈ T) (e : ∀ m, r (f m) = s • m) : FlatAt M T :=
  flatAt_of_rel fun _ a m z => by
    obtain ⟨t, ht, p⟩ := h.rel (a := fun _ : Unit => a) (m := fun i => f (m i)) fun _ => by simpa using congr(f $z)
    exact ⟨_, mul_mem ht hs, by simpa [e, Pi.smul_def, mul_smul] using map_trivialRel r p⟩

theorem baseChange {B : Type} [CommRing B] [Algebra A B] {U : Submonoid B} (h : FlatAt M T) (l : T ≤ U.comap (algebraMap A B)) :
    FlatAt (B ⊗[A] M) U := by
  let _ := (IsLocalization.map (S := Localization T) (Localization U) _ l).toAlgebra
  have : IsScalarTower A (Localization T) (Localization U) := .of_algebraMap_eq fun a => (IsLocalization.map_eq l a).symm
  have := flatAt_iff_tensor.1 h
  exact flatAt_iff_tensor.2 <| .of_linearEquiv <| AlgebraTensorModule.cancelBaseChange A B (Localization U) _ M ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A (Localization T) (Localization U) _ M).symm

theorem pure {K : Submodule A N} (h : FlatAt (N ⧸ K) T) {z : Q ⊗[A] K} (e : K.subtype.lTensor Q z = 0) : ∃ t ∈ T, t • z = 0 := by
  let l := LocalizedModule.mkLinearMap T K
  have : l.lTensor Q z = 0 := lTensor_injective_of_exact_of_flat _ (IsLocalizedModule.map_surjective T _ _ _ K.mkQ_surjective) _
    (IsLocalizedModule.map_injective T _ _ _ K.injective_subtype) (LocalizedModule.map_exact T _ _ (exact_subtype_mkQ K)) Q <| by
      rw [← lTensor_comp_apply, IsLocalizedModule.map_comp, lTensor_comp_apply, e, map_zero, map_zero]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff T (AlgebraTensorModule.rTensor A Q l) (m := TensorProduct.comm A Q K z)).1 <|
    (l.rTensor_comm z).trans (by rw [this, map_zero])
  exact ⟨t, t.2, (TensorProduct.comm A Q K).injective (by simpa [Submonoid.smul_def] using ht)⟩

theorem exists_dual [FinitePresentation A M] (h : FlatAt M T) :
    ∃ t ∈ T, ∃ (n : ℕ) (v : Fin n → M) (c : Fin n → Dual A M), ∀ m, ∑ i, c i m • v i = t • m := by
  let l := LocalizedModule.mkLinearMap T M
  obtain ⟨n, c, y, e⟩ := Flat.exists_factorization_of_finitePresentation l
  obtain ⟨v, s, hv⟩ := FinitePresentation.exists_lift_of_isLocalizedModule T l y
  obtain ⟨t, ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule T l (v ∘ₗ c) (s • .id) <| by
    rw [← LinearMap.comp_assoc, hv, smul_comp, ← e, comp_smul, LinearMap.comp_id]
  refine ⟨_, mul_mem t.2 s.2, n, fun i => v (.single i 1), fun i => Finsupp.lapply i ∘ₗ (t.1 • c), fun m => ?_⟩
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, ← map_smul v, ← map_sum, Finsupp.smul_single_one, Finsupp.univ_sum_single]
  simpa [Submonoid.smul_def, mul_smul] using congr($ht m)

end FlatAt
end RamanujanBound.Bundles
