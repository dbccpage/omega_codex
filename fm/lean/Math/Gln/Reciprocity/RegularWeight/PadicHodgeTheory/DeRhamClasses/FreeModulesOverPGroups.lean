import Mathlib.GroupTheory.PGroup
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RepresentationTheory.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.Complex
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
section

namespace PhiModuleTheory.X.FreeModPRepresentation
open Finsupp

section gen
variable {R Q ι X : Type} [CommRing R] [Group Q] [AddCommGroup X] [Module R X]

variable (R Q ι) in
noncomputable def auxiliaryTransform : Representation R Q (ι × Q →₀ R) where
  toFun g := Finsupp.lmapDomain R R fun x => (x.1, g * x.2)
  map_one' := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp
  map_mul' a b := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp [mul_assoc]

theorem shf_single_eq_single_mul (g : Q) (i : ι) (h : Q) (c : R) :
    auxiliaryTransform R Q ι g (single (i, h) c) = single (i, g * h) c := by
  simp [auxiliaryTransform]

theorem freeTranslationRep_apply (g : Q) (c : ι × Q →₀ R) (i : ι) (h : Q) :
    auxiliaryTransform R Q ι g c (i, h) = c (i, g⁻¹ * h) := by
  have hinj : Function.Injective fun x : ι × Q => (x.1, g * x.2) := fun a b hab => by
    have h1 := congrArg Prod.fst hab
    have h2 := mul_left_cancel (congrArg Prod.snd hab)
    exact Prod.ext h1 h2
  have := Finsupp.mapDomain_apply_of_injective hinj c (i, g⁻¹ * h)
  simpa [auxiliaryTransform] using this

def orb (ρ : Representation R Q X) (y : ι → X) : ι × Q → X := fun x => ρ x.2 (y x.1)

theorem linearCombination_shf (ρ : Representation R Q X) (y : ι → X) (g : Q) (c : ι × Q →₀ R) :
    linearCombination R (orb ρ y) (auxiliaryTransform R Q ι g c) = ρ g (linearCombination R (orb ρ y) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x c =>
    obtain ⟨i, h⟩ := x
    simp [shf_single_eq_single_mul, orb, map_mul]

noncomputable def nmv [Finite ι] [Finite Q] (c : ι → R) : ι × Q →₀ R :=
  Finsupp.equivFunOnFinite.symm fun x => c x.1

theorem normVector_apply [Finite ι] [Finite Q] (c : ι → R) (x : ι × Q) : nmv c x = c x.1 := rfl

theorem linearCombination_orbit_normVector [Fintype ι] [Fintype Q] (ρ : Representation R Q X) (y : ι → X) (c : ι → R) :
    linearCombination R (orb ρ y) (nmv c) = ∑ i, c i • ∑ g, ρ g (y i) := by
  rw [linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  simp [normVector_apply, orb, Finset.smul_sum]

theorem eq_normVector_of_invariant [Finite ι] [Finite Q] (c : ι × Q →₀ R) (hc : ∀ g, auxiliaryTransform R Q ι g c = c) :
    c = nmv fun i => c (i, 1) := by
  ext ⟨i, g⟩
  have := freeTranslationRep_apply g c i g
  rw [hc g] at this
  simpa [normVector_apply] using this
end gen

section fld
variable {p : ℕ} [Fact p.Prime] {k Q X : Type} [Field k] [Group Q] [AddCommGroup X] [Module k X]

theorem fixed_ne (hQ : IsPGroup p Q) (hp : (p : k) = 0) (σ : Representation k Q X)
    (W : Submodule k X) [Finite W] (hW : ∀ g, ∀ w ∈ W, σ g w ∈ W) (hne : W ≠ ⊥) :
    ∃ w ∈ W, w ≠ 0 ∧ ∀ g, σ g w = w := by
  classical
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hne
  let _ : MulAction Q W :=
    { smul := fun g w => ⟨σ g w, hW g w w.2⟩
      one_smul := fun w => Subtype.ext (by show σ 1 (w : X) = w; simp)
      mul_smul := fun a b w => Subtype.ext (by show σ (a * b) (w : X) = σ a (σ b w); simp) }
  have hsm : ∀ (g : Q) (w : W), ((g • w : W) : X) = σ g w := fun _ _ => rfl
  have hdvd : p ∣ Nat.card W := by
    have h1 : addOrderOf (⟨w, hw⟩ : W) = p := by
      refine addOrderOf_eq_prime (Subtype.ext ?_) fun h => hw0 (congrArg Subtype.val h)
      show p • w = 0
      rw [← Nat.cast_smul_eq_nsmul k, hp, zero_smul]
    rw [← h1]
    exact addOrderOf_dvd_natCard _
  obtain ⟨b, hb, hne⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hdvd
    (a := 0) fun g => Subtype.ext (by rw [hsm]; simp)
  refine ⟨b, b.2, fun h => hne (Subtype.ext (by simpa using h.symm)), fun g => ?_⟩
  rw [← hsm, hb g]

theorem free_modp [Finite k] [Finite X] [Fintype Q] (hQ : IsPGroup p Q) (hp : (p : k) = 0)
    (ρ : Representation k Q X)
    (hN : ∀ v, (∀ g, ρ g v = v) → ∃ y, v = ∑ g, ρ g y) :
    ∃ (b : ℕ) (y : Fin b → X), Function.Bijective (linearCombination k (orb ρ y)) := by
  classical
  let Inv : Submodule k X :=
    { carrier := {v | ∀ g, ρ g v = v}
      zero_mem' := fun g => by simp
      add_mem' := fun ha hb g => by simp [ha g, hb g]
      smul_mem' := fun c v hv g => by simp [hv g] }
  have : Module.Finite k Inv := Module.Finite.of_finite
  let Bs := Module.finBasis k Inv
  choose y hy using fun i => hN (Bs i) (Bs i).2
  have hΦ : ∀ c : Fin (Module.finrank k Inv) → k,
      linearCombination k (orb ρ y) (nmv c) = ((∑ i, c i • Bs i : Inv) : X) := fun c => by
    rw [linearCombination_orbit_normVector]
    simp [← hy]
  have hinv : ∀ w, (∀ g, ρ g w = w) → ∃ c, w = linearCombination k (orb ρ y) (nmv c) := fun w hw =>
    ⟨Bs.repr ⟨w, hw⟩, by rw [hΦ, Bs.sum_repr]⟩
  have : Finite (Fin (Module.finrank k Inv) × Q →₀ k) :=
    Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  have hinj : Function.Injective (linearCombination k (orb ρ y)) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨c, hc, hc0, hfix⟩ := fixed_ne hQ hp (auxiliaryTransform k Q _) _ (fun g w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [linearCombination_shf, hw, map_zero]) hne
    rw [LinearMap.mem_ker, eq_normVector_of_invariant c hfix, hΦ] at hc
    have h0 : (∑ i, c (i, 1) • Bs i : Inv) = 0 := Subtype.ext hc
    have h1 := Fintype.linearIndependent_iff.1 Bs.linearIndependent _ h0
    refine hc0 ?_
    rw [eq_normVector_of_invariant c hfix]
    ext x
    simp [normVector_apply, h1]
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hinj)
  have hr' : ∀ c, r (linearCombination k (orb ρ y) c) = c := fun c => LinearMap.congr_fun hr c
  let W : Submodule k X :=
    { carrier := {v | ∀ x : Fin (Module.finrank k Inv) × Q, r (ρ x.2⁻¹ v) (x.1, 1) = 0}
      zero_mem' := fun x => by simp
      add_mem' := fun ha hb x => by simp [ha x, hb x]
      smul_mem' := fun c v hv x => by simp [hv x] }
  have hW : W = ⊥ := by
    by_contra hne
    obtain ⟨w, hw, hw0, hfix⟩ := fixed_ne hQ hp ρ W (fun g w hw x => by
      have := hw (x.1, g⁻¹ * x.2)
      simpa [mul_inv_rev, map_mul] using this) hne
    obtain ⟨c, rfl⟩ := hinv w hfix
    refine hw0 ?_
    have hc : c = 0 := by
      ext i
      have := hw (i, 1)
      simpa [hr', normVector_apply] using this
    have h0 : (nmv c : Fin (Module.finrank k Inv) × Q →₀ k) = 0 := by
      ext x
      simp [normVector_apply, hc]
    rw [h0, map_zero]
  refine ⟨_, y, hinj, fun v => ?_⟩
  let c : Fin (Module.finrank k Inv) × Q →₀ k :=
    Finsupp.equivFunOnFinite.symm fun x => r (ρ x.2⁻¹ v) (x.1, 1)
  refine ⟨c, ?_⟩
  have hmem : v - linearCombination k (orb ρ y) c ∈ W := fun x => by
    rw [map_sub, map_sub, ← linearCombination_shf, hr', Finsupp.sub_apply, freeTranslationRep_apply]
    simp [c]
  rw [hW, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem.symm
end fld
end PhiModuleTheory.X.FreeModPRepresentation
end
section

namespace PhiModuleTheory.X.FreeLiftKernel
open Finsupp PhiModuleTheory.X.FreeModPRepresentation TensorProduct

section gen
variable {R Q X : Type} [CommRing R] [Group Q] [AddCommGroup X] [Module R X]

noncomputable def nm [Fintype Q] (ρ : Representation R Q X) : X →ₗ[R] X := ∑ g, ρ g

theorem representationNorm_apply [Fintype Q] (ρ : Representation R Q X) (x : X) : nm ρ x = ∑ g, ρ g x := by
  simp [nm, LinearMap.sum_apply]

theorem apply_representationNorm [Fintype Q] (ρ : Representation R Q X) (h : Q) (x : X) : ρ h (nm ρ x) = nm ρ x := by
  rw [representationNorm_apply, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [map_mul]

theorem representationNorm_apply_action [Fintype Q] (ρ : Representation R Q X) (h : Q) (x : X) : nm ρ (ρ h x) = nm ρ x := by
  rw [representationNorm_apply, representationNorm_apply]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => by simp [map_mul]

def resRep (σ : Representation R Q X) (P : Submodule R X) (h : ∀ g, ∀ x ∈ P, σ g x ∈ P) :
    Representation R Q P where
  toFun g := (σ g).restrict (h g)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [map_mul]

theorem resRep_val (σ : Representation R Q X) (P : Submodule R X) (h : ∀ g, ∀ x ∈ P, σ g x ∈ P)
    (g : Q) (x : P) : (resRep σ P h g x : X) = σ g x := rfl

variable (k : Type) [CommRing k] [Algebra R k] in
noncomputable def baseChangeRepresentation (σ : Representation R Q X) : Representation k Q (k ⊗[R] X) where
  toFun g := (σ g).baseChange k
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp [map_mul]

theorem baseChangeRepresentation_tmul (k : Type) [CommRing k] [Algebra R k] (σ : Representation R Q X) (g : Q)
    (a : k) (x : X) : baseChangeRepresentation k σ g (a ⊗ₜ[R] x) = a ⊗ₜ[R] σ g x := by
  simp [baseChangeRepresentation]
end gen

section pad
variable {p : ℕ} [Fact p.Prime] {Q ι S : Type} [Group Q] [Fintype Q] [Fintype ι]
  [AddCommGroup S] [Module ℤ_[p] S]

theorem finsupp_prime_smul_cancel {u v : ι × Q →₀ ℤ_[p]} (h : (p : ℤ_[p]) • u = (p : ℤ_[p]) • v) : u = v := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  ext x
  have := DFunLike.congr_fun h x
  simpa [hp] using this

theorem lc_self (c : ι × Q →₀ ℤ_[p]) :
    linearCombination ℤ_[p] (orb (auxiliaryTransform ℤ_[p] Q ι) fun i => single (i, 1) 1) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x c =>
    obtain ⟨i, h⟩ := x
    simp [orb, shf_single_eq_single_mul]

theorem free_h0 (r : ι × Q →₀ ℤ_[p]) (h : ∀ g, ∃ w, auxiliaryTransform ℤ_[p] Q ι g r - r = (p : ℤ_[p]) • w) :
    ∃ φ b, r = nm (auxiliaryTransform ℤ_[p] Q ι) φ + (p : ℤ_[p]) • b := by
  choose w hw using h
  let b : ι × Q →₀ ℤ_[p] := Finsupp.equivFunOnFinite.symm fun x => - w x.2 x
  let φ : ι × Q →₀ ℤ_[p] := ∑ i, r (i, 1) • single (i, 1) 1
  have hφ : nm (auxiliaryTransform ℤ_[p] Q ι) φ = nmv fun i => r (i, 1) := by
    rw [← lc_self (nmv fun i => r (i, 1)), linearCombination_orbit_normVector]
    simp only [φ, map_sum, map_smul, representationNorm_apply]
  refine ⟨φ, b, ?_⟩
  rw [hφ]
  ext ⟨i, g⟩
  have h1 := DFunLike.congr_fun (hw g) (i, g)
  simp only [Finsupp.sub_apply, freeTranslationRep_apply, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel] at h1
  simp only [Finsupp.add_apply, normVector_apply, Finsupp.smul_apply, smul_eq_mul, b,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  linear_combination -h1

theorem linearCombination_orbit_representationNorm (ρ : Representation ℤ_[p] Q S) (s : ι → S) (c : ι × Q →₀ ℤ_[p]) :
    linearCombination ℤ_[p] (orb ρ s) (nm (auxiliaryTransform ℤ_[p] Q ι) c) =
      nm ρ (linearCombination ℤ_[p] (orb ρ s) c) := by
  simp only [representationNorm_apply, map_sum, linearCombination_shf]

theorem ker_h0 (ρ : Representation ℤ_[p] Q S) (s : ι → S)
    (hs : Function.Surjective (linearCombination ℤ_[p] (orb ρ s)))
    (h1 : ∀ x, (∀ g, ρ g x = x) → ∃ y, x = ∑ g, ρ g y)
    (h2 : ∀ x, ∑ g, ρ g x = 0 → x ∈ AddSubgroup.closure {z | ∃ g y, z = ρ g y - y})
    (r : ι × Q →₀ ℤ_[p]) (hr : linearCombination ℤ_[p] (orb ρ s) r = 0)
    (hz : ∀ g, ∃ z, linearCombination ℤ_[p] (orb ρ s) z = 0 ∧
      auxiliaryTransform ℤ_[p] Q ι g r - r = (p : ℤ_[p]) • z) :
    ∃ y z, linearCombination ℤ_[p] (orb ρ s) y = 0 ∧ linearCombination ℤ_[p] (orb ρ s) z = 0 ∧
      r = nm (auxiliaryTransform ℤ_[p] Q ι) y + (p : ℤ_[p]) • z := by
  obtain ⟨φ, b, hrb⟩ := free_h0 r fun g => let ⟨z, _, h⟩ := hz g; ⟨z, h⟩
  have hb : ∀ g, ρ g (linearCombination ℤ_[p] (orb ρ s) b) =
      linearCombination ℤ_[p] (orb ρ s) b := fun g => by
    obtain ⟨z, hz0, hz⟩ := hz g
    have h3 : z = auxiliaryTransform ℤ_[p] Q ι g b - b := finsupp_prime_smul_cancel (by
      rw [← hz, smul_sub]
      conv_lhs => rw [hrb]
      rw [map_add, apply_representationNorm, map_smul]
      abel)
    rw [h3, map_sub, linearCombination_shf, sub_eq_zero] at hz0
    exact hz0
  obtain ⟨s', hs'⟩ := h1 _ hb
  obtain ⟨b', rfl⟩ := hs s'
  have hz0 : linearCombination ℤ_[p] (orb ρ s) (b - nm (auxiliaryTransform ℤ_[p] Q ι) b') = 0 := by
    rw [map_sub, linearCombination_orbit_representationNorm, hs', representationNorm_apply, sub_self]
  have hrr : r = nm (auxiliaryTransform ℤ_[p] Q ι) (φ + (p : ℤ_[p]) • b') +
      (p : ℤ_[p]) • (b - nm (auxiliaryTransform ℤ_[p] Q ι) b') := by
    rw [map_add, map_smul, smul_sub]
    nth_rw 1 [hrb]
    abel
  have hnm0 : ∑ g, ρ g (linearCombination ℤ_[p] (orb ρ s) (φ + (p : ℤ_[p]) • b')) = 0 := by
    have h3 := congrArg (linearCombination ℤ_[p] (orb ρ s)) hrr
    rw [hr, map_add, map_smul, hz0, smul_zero, add_zero, linearCombination_orbit_representationNorm, representationNorm_apply] at h3
    exact h3.symm
  have hcl : ∀ x ∈ AddSubgroup.closure {z | ∃ g y, z = ρ g y - y},
      ∃ u, linearCombination ℤ_[p] (orb ρ s) u = x ∧ nm (auxiliaryTransform ℤ_[p] Q ι) u = 0 := fun x hx => by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, y, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hs y
      exact ⟨auxiliaryTransform ℤ_[p] Q ι g y - y, by rw [map_sub, linearCombination_shf], by rw [map_sub, representationNorm_apply_action, sub_self]⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, rfl, hu⟩ := ha
      obtain ⟨v, rfl, hv⟩ := hb
      exact ⟨u + v, by simp, by simp [hu, hv]⟩
    | neg a _ ha =>
      obtain ⟨u, rfl, hu⟩ := ha
      exact ⟨-u, by simp, by simp [hu]⟩
  obtain ⟨u, hu, hu0⟩ := hcl _ (h2 _ hnm0)
  refine ⟨φ + (p : ℤ_[p]) • b' - u, _, ?_, hz0, ?_⟩
  · rw [map_sub, hu, sub_self]
  · rw [map_sub, hu0, sub_zero]
    exact hrr

theorem exists_eq_prime_smul_of_one_tmul_eq_zero {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (x : M)
    (h : (1 : IsLocalRing.ResidueField ℤ_[p]) ⊗ₜ[ℤ_[p]] x = 0) : ∃ z, x = (p : ℤ_[p]) • z := by
  have h1 := congrArg (TensorProduct.quotTensorEquivQuotSMul M (IsLocalRing.maximalIdeal ℤ_[p]))
    (show (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p]) 1) ⊗ₜ[ℤ_[p]] x = 0 from h)
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, map_zero, one_smul,
    Submodule.Quotient.mk_eq_zero, PadicInt.maximalIdeal_eq_span_p,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨z, _, hz⟩ := h1
  exact ⟨z, hz.symm⟩

theorem exists_eq_one_tmul_residueField {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    (v : IsLocalRing.ResidueField ℤ_[p] ⊗[ℤ_[p]] M) : ∃ x : M, v = 1 ⊗ₜ[ℤ_[p]] x := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a x =>
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective a
    refine ⟨c • x, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rfl
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, by rw [TensorProduct.tmul_add]⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem free_lift {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [Module.Flat ℤ_[p] M] (hQ : IsPGroup p Q) (σ : Representation ℤ_[p] Q M)
    (hM : ∀ r : M, (∀ g, ∃ z, σ g r - r = (p : ℤ_[p]) • z) →
      ∃ y z, r = ∑ g, σ g y + (p : ℤ_[p]) • z) :
    ∃ (b : ℕ) (e : Fin b → M), Function.Bijective (linearCombination ℤ_[p] (orb σ e)) := by
  classical
  let k := IsLocalRing.ResidueField ℤ_[p]
  have hk : Finite k := Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
  have hV : Finite (k ⊗[ℤ_[p]] M) := Module.finite_of_finite k
  have hpk : (p : k) = 0 := by
    have : IsLocalRing.residue ℤ_[p] (p : ℤ_[p]) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2
        ((IsLocalRing.mem_maximalIdeal _).2 PadicInt.prime_p.not_unit)
    simpa using this
  obtain ⟨b, y, hy⟩ := FreeModPRepresentation.free_modp (k := k) (X := k ⊗[ℤ_[p]] M) hQ hpk (baseChangeRepresentation k σ) fun v hv => by
    obtain ⟨r, rfl⟩ := exists_eq_one_tmul_residueField v
    obtain ⟨u, z, hr⟩ := hM r fun g => by
      have h3 := hv g
      rw [baseChangeRepresentation_tmul, ← sub_eq_zero, ← TensorProduct.tmul_sub] at h3
      exact (exists_eq_prime_smul_of_one_tmul_eq_zero _ h3)
    refine ⟨1 ⊗ₜ[ℤ_[p]] u, ?_⟩
    have h5 : (1 : k) ⊗ₜ[ℤ_[p]] ((p : ℤ_[p]) • z) = 0 := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def]
      have : algebraMap ℤ_[p] k (p : ℤ_[p]) = 0 := by simpa using hpk
      rw [this]
      simp
    rw [hr, TensorProduct.tmul_add, h5, add_zero, TensorProduct.tmul_sum]
    simp only [baseChangeRepresentation_tmul]
  choose e he using fun i => exists_eq_one_tmul_residueField (y i)
  refine ⟨b, e, ?_⟩
  refine Module.IsLocalRing.linearCombination_bijective_of_flat _ ?_
  have hcomp : ⇑(TensorProduct.mk ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) M 1) ∘ orb σ e =
      orb (baseChangeRepresentation k σ) y := by
    funext x
    simp [orb, he, baseChangeRepresentation_tmul]
  rw [hcomp]
  exact hy

theorem ker_free (hQ : IsPGroup p Q) (ρ : Representation ℤ_[p] Q S) (s : ι → S)
    (hs : Function.Surjective (linearCombination ℤ_[p] (orb ρ s)))
    (h1 : ∀ x, (∀ g, ρ g x = x) → ∃ y, x = ∑ g, ρ g y)
    (h2 : ∀ x, ∑ g, ρ g x = 0 → x ∈ AddSubgroup.closure {z | ∃ g y, z = ρ g y - y})
    (hst : ∀ g, ∀ x ∈ LinearMap.ker (linearCombination ℤ_[p] (orb ρ s)),
      auxiliaryTransform ℤ_[p] Q ι g x ∈ LinearMap.ker (linearCombination ℤ_[p] (orb ρ s))) :
    ∃ (b : ℕ) (e : Fin b → LinearMap.ker (linearCombination ℤ_[p] (orb ρ s))),
      Function.Bijective (linearCombination ℤ_[p]
        (orb (resRep (auxiliaryTransform ℤ_[p] Q ι) _ hst) e)) := by
  have hfree : Module.Free ℤ_[p] (LinearMap.ker (linearCombination ℤ_[p] (orb ρ s))) :=
    Module.Free.of_basis (Submodule.basisOfPid (Finsupp.basisSingleOne) _).2
  refine free_lift hQ _ fun r hr => ?_
  have hz : ∀ g, ∃ z, linearCombination ℤ_[p] (orb ρ s) z = 0 ∧
      auxiliaryTransform ℤ_[p] Q ι g r.1 - r.1 = (p : ℤ_[p]) • z := fun g => by
    obtain ⟨z, hz⟩ := hr g
    exact ⟨z.1, z.2, congrArg Subtype.val hz⟩
  obtain ⟨u, z, hu, hz0, hr'⟩ := ker_h0 ρ s hs h1 h2 r.1 r.2 hz
  refine ⟨⟨u, hu⟩, ⟨z, hz0⟩, Subtype.ext ?_⟩
  rw [hr', representationNorm_apply]
  simp [resRep_val]
end pad
end PhiModuleTheory.X.FreeLiftKernel
end
section

namespace PhiModuleTheory.X.TorsionCardinalityBound
variable {p : ℕ} [Fact p.Prime]

theorem pow_ne (m : ℕ) : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem exists_kill (A : Type) [AddCommGroup A] [Module ℤ_[p] A] [Finite A] :
    ∃ m : ℕ, ∀ a : A, (p : ℤ_[p]) ^ m • a = 0 := by
  have hN : (Nat.card A : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨(Nat.card A : ℤ_[p]).valuation, fun a => ?_⟩
  have h := PadicInt.unitCoeff_spec hN
  have h0 : (Nat.card A : ℤ_[p]) • a = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact card_nsmul_eq_zero'
  rw [h, mul_smul] at h0
  have h1 : (((PadicInt.unitCoeff hN)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((PadicInt.unitCoeff hN : ℤ_[p]) •
      ((p : ℤ_[p]) ^ (Nat.card A : ℤ_[p]).valuation • a)) = 0 := by
    rw [h0, smul_zero]
  rwa [← mul_smul, Units.inv_mul, one_smul] at h1

theorem exists_div (m : ℕ) (a : ℤ_[p]) : ∃ b : ℤ_[p],
    a = (((PadicInt.toZModPow m a).val : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ m * b := by
  have := pow_ne (p := p) m
  have h : a - (((PadicInt.toZModPow m a).val : ℕ) : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow (p := p) m) := by
    simp [RingHom.mem_ker]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by rw [← hb]; ring⟩

theorem smul_eq_toZModPow_val_smul {X : Type} [AddCommGroup X] [Module ℤ_[p] X] (m : ℕ) {x : X}
    (hx : (p : ℤ_[p]) ^ m • x = 0) (a : ℤ_[p]) : a • x = (PadicInt.toZModPow m a).val • x := by
  obtain ⟨b, hb⟩ := exists_div m a
  conv_lhs => rw [hb]
  rw [add_smul, mul_comm, mul_smul, hx, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]

theorem add_lin {X Y : Type} [AddCommGroup X] [Module ℤ_[p] X] [AddCommGroup Y] [Module ℤ_[p] Y]
    (f : X →+ Y) (m : ℕ) (hx : ∀ x : X, (p : ℤ_[p]) ^ m • x = 0) (a : ℤ_[p]) (x : X) :
    f (a • x) = a • f x := by
  have hy : (p : ℤ_[p]) ^ m • f x = 0 := by
    have h := hx x
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h ⊢
    rw [← map_nsmul, h, map_zero]
  rw [smul_eq_toZModPow_val_smul m (hx x) a, map_nsmul, smul_eq_toZModPow_val_smul m hy a]

theorem character_smul_eq_toZModPow_mul {X : Type} [AddCommGroup X] [Module ℤ_[p] X] (m : ℕ) (χ : X →+ ZMod (p ^ m))
    {x : X} (hx : (p : ℤ_[p]) ^ m • x = 0) (a : ℤ_[p]) :
    χ (a • x) = PadicInt.toZModPow m a * χ x := by
  have := pow_ne (p := p) m
  rw [smul_eq_toZModPow_val_smul m hx a, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem fin_tors (S : Type) [AddCommGroup S] [Module ℤ_[p] S] [Module.Finite ℤ_[p] S] (m : ℕ) :
    Finite {s : S // (p : ℤ_[p]) ^ m • s = 0} := by
  have := pow_ne (p := p) m
  let T : Submodule ℤ_[p] S :=
    { carrier := {s | (p : ℤ_[p]) ^ m • s = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb => by simp_all
      smul_mem' := fun c x hx => by
        show (p : ℤ_[p]) ^ m • c • x = 0
        rw [smul_comm, hx, smul_zero] }
  have hT : Module.Finite ℤ_[p] T := inferInstance
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ_[p] T
  have hfin : Finite T := by
    refine Finite.of_surjective (fun d : Fin n → ZMod (p ^ m) => f fun i => ((d i).val : ℤ_[p])) ?_
    intro t
    obtain ⟨a, rfl⟩ := hf t
    refine ⟨fun i => PadicInt.toZModPow m (a i), ?_⟩
    choose b hb using fun i => exists_div (p := p) m (a i)
    have h1 : a = (fun i => (((PadicInt.toZModPow m (a i)).val : ℕ) : ℤ_[p])) +
        (p : ℤ_[p]) ^ m • b := by
      ext i
      simpa using hb i
    conv_rhs => rw [h1]
    rw [map_add, map_smul]
    have h2 : (p : ℤ_[p]) ^ m • f b = 0 := Subtype.ext (f b).2
    rw [h2, add_zero]
  exact hfin

theorem card_le_hom (C : Type) [AddCommGroup C] [Finite C] (n : ℕ) [NeZero n]
    (hC : ∀ c : C, n • c = 0) : Nat.card C ≤ Nat.card (C →+ ZMod n) := by
  classical
  have := Fintype.ofFinite C
  have hfin : Finite (C →+ ZMod n) :=
    Finite.of_injective (fun f : C →+ ZMod n => (f : C → ZMod n)) DFunLike.coe_injective
  have hroot : ∀ (ψ : AddChar C ℂ) (c : C), ∃ k : ZMod n, ZMod.stdAddChar k = ψ c := fun ψ c => by
    have h1 : ψ c ^ n = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, hC, AddChar.map_zero_eq_one]
    obtain ⟨i, _, hi⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one h1
    refine ⟨(i : ℤ), ?_⟩
    rw [ZMod.stdAddChar_coe, ← hi, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  choose κ hκ using hroot
  have hadd : ∀ (ψ : AddChar C ℂ) (a b : C), κ ψ (a + b) = κ ψ a + κ ψ b := fun ψ a b =>
    ZMod.injective_stdAddChar (by rw [AddChar.map_add_eq_mul, hκ, hκ, hκ, AddChar.map_add_eq_mul])
  have hinj : Function.Injective fun ψ : AddChar C ℂ => AddMonoidHom.mk' (κ ψ) (hadd ψ) := by
    intro ψ ψ' h
    ext c
    have h1 := DFunLike.congr_fun h c
    have h2 : κ ψ c = κ ψ' c := h1
    rw [← hκ, h2, hκ]
  have h3 := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card (α := AddChar C ℂ), AddChar.card_eq, ← Nat.card_eq_fintype_card] at h3
end PhiModuleTheory.X.TorsionCardinalityBound
end
section

namespace PhiModuleTheory.X.CharacterInjectivity
open Finsupp PhiModuleTheory.X.FreeModPRepresentation PhiModuleTheory.X.TorsionCardinalityBound

variable {p : ℕ} [Fact p.Prime] {Q ι κ S A : Type} [Group Q] [Fintype Q] [Fintype ι] [Fintype κ]
  [DecidableEq κ] [AddCommGroup S] [Module ℤ_[p] S] [AddCommGroup A] [Module ℤ_[p] A]

noncomputable def phi (eL : κ → ι × Q →₀ ℤ_[p]) : (κ × Q →₀ ℤ_[p]) →ₗ[ℤ_[p]] (ι × Q →₀ ℤ_[p]) :=
  linearCombination ℤ_[p] (orb (auxiliaryTransform ℤ_[p] Q ι) eL)

noncomputable def TransposeOrbitCombination (τ : Representation ℤ_[p] Q A) (eL : κ → ι × Q →₀ ℤ_[p]) :
    (ι → A) →+ (κ → A) where
  toFun y i := linearCombination ℤ_[p] (orb τ y) (eL i)
  map_zero' := by
    funext i
    have : orb τ (0 : ι → A) = 0 := by
      funext x
      simp [orb]
    simp [this]
  map_add' a b := by
    funext i
    have : orb τ (a + b) = orb τ a + orb τ b := by
      funext x
      simp [orb]
    rw [this]
    simp [linearCombination_apply, Finsupp.sum_add]

theorem phi_apply (eL : κ → ι × Q →₀ ℤ_[p]) (c : κ × Q →₀ ℤ_[p]) (j : ι) (h : Q) :
    phi eL c (j, h) = ∑ i, ∑ g, c (i, g) * eL i (j, g⁻¹ * h) := by
  rw [phi, linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [orb, freeTranslationRep_apply]

theorem lc_A (τ : Representation ℤ_[p] Q A) (y : ι → A) (u : ι × Q →₀ ℤ_[p]) :
    linearCombination ℤ_[p] (orb τ y) u = ∑ j, ∑ k, u (j, k) • τ k (y j) := by
  rw [linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  rfl

def chi {n : ℕ} (χ : (κ → A) →+ ZMod n) (i : κ) : A →+ ZMod n :=
  χ.comp (AddMonoidHom.single (fun _ => A) i)

theorem key (τ : Representation ℤ_[p] Q A) (eL : κ → ι × Q →₀ ℤ_[p]) (m : ℕ)
    (hA : ∀ a : A, (p : ℤ_[p]) ^ m • a = 0) (χ : (κ → A) →+ ZMod (p ^ m))
    (hχ : ∀ y, χ (TransposeOrbitCombination τ eL y) = 0) (x : A) (c : κ × Q →₀ ℤ_[p])
    (hc : ∀ t, PadicInt.toZModPow m (c t) = chi χ t.1 (τ t.2⁻¹ x)) (t : ι × Q) :
    PadicInt.toZModPow m (phi eL c t) = 0 := by
  classical
  obtain ⟨j, h⟩ := t
  have h1 := hχ (Pi.single j (τ h⁻¹ x))
  have h2 : ∀ v : κ → A, χ v = ∑ i, chi χ i (v i) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    rfl
  have h3 : ∀ i, TransposeOrbitCombination τ eL (Pi.single j (τ h⁻¹ x)) i =
      ∑ k, eL i (j, k) • τ k (τ h⁻¹ x) := fun i => by
    show linearCombination ℤ_[p] (orb τ _) (eL i) = _
    rw [lc_A, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  rw [h2] at h1
  rw [phi_apply, map_sum, ← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h3, map_sum, map_sum]
  refine Fintype.sum_equiv ((Equiv.inv Q).trans (Equiv.mulRight h)) _ _ fun g => ?_
  rw [map_mul, hc, character_smul_eq_toZModPow_mul m _ (hA _)]
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
  rw [mul_comm, ← Module.End.mul_apply, ← map_mul]
  simp

theorem div_of {J : Type} [Finite J] (m : ℕ) (u : J →₀ ℤ_[p])
    (hu : ∀ t, PadicInt.toZModPow m (u t) = 0) : ∃ w : J →₀ ℤ_[p], u = (p : ℤ_[p]) ^ m • w := by
  have h : ∀ t, ∃ b, u t = (p : ℤ_[p]) ^ m * b := fun t => by
    have h1 : u t ∈ RingHom.ker (PadicInt.toZModPow (p := p) m) := hu t
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
    exact h1
  choose b hb using h
  refine ⟨Finsupp.equivFunOnFinite.symm b, ?_⟩
  ext t
  simp [hb t]

theorem cong {J : Type} [Finite J] (m : ℕ) (c c' : J →₀ ℤ_[p])
    (h : ∀ t, PadicInt.toZModPow m (c t) = PadicInt.toZModPow m (c' t)) :
    ∃ d : J →₀ ℤ_[p], c = c' + (p : ℤ_[p]) ^ m • d := by
  obtain ⟨d, hd⟩ := div_of m (c - c') fun t => by simp [h t]
  exact ⟨d, by rw [← hd]; abel⟩

theorem finsupp_prime_pow_smul_cancel {J : Type} (m : ℕ) {u v : J →₀ ℤ_[p]}
    (h : (p : ℤ_[p]) ^ m • u = (p : ℤ_[p]) ^ m • v) : u = v := by
  have hp : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  ext x
  have := DFunLike.congr_fun h x
  simpa [hp] using this

noncomputable def cf (τ : Representation ℤ_[p] Q A) {m : ℕ} (χ : (κ → A) →+ ZMod (p ^ m)) (x : A) :
    κ × Q →₀ ℤ_[p] :=
  Finsupp.equivFunOnFinite.symm fun t => (((chi χ t.1 (τ t.2⁻¹ x)).val : ℕ) : ℤ_[p])

theorem toZModPow_coeff_eq_chi (τ : Representation ℤ_[p] Q A) {m : ℕ} (χ : (κ → A) →+ ZMod (p ^ m)) (x : A)
    (t : κ × Q) : PadicInt.toZModPow m (cf τ χ x t) = chi χ t.1 (τ t.2⁻¹ x) := by
  have := pow_ne (p := p) m
  simp [cf]

section
variable (ρ : Representation ℤ_[p] Q S) (τ : Representation ℤ_[p] Q A) (s : ι → S)
  (eL : κ → ι × Q →₀ ℤ_[p])
  (h3 : ∀ c, linearCombination ℤ_[p] (orb ρ s) (phi eL c) = 0)
  (h4 : ∀ u, linearCombination ℤ_[p] (orb ρ s) u = 0 → ∃ c, phi eL c = u)

include h3 in
theorem uniq {m : ℕ} {c c' : κ × Q →₀ ℤ_[p]} {w w' : ι × Q →₀ ℤ_[p]}
    (hw : phi eL c = (p : ℤ_[p]) ^ m • w) (hw' : phi eL c' = (p : ℤ_[p]) ^ m • w')
    (h : ∃ d : κ × Q →₀ ℤ_[p], c = c' + (p : ℤ_[p]) ^ m • d) :
    linearCombination ℤ_[p] (orb ρ s) w = linearCombination ℤ_[p] (orb ρ s) w' := by
  obtain ⟨d, rfl⟩ := h
  have h1 : w = w' + phi eL d := finsupp_prime_pow_smul_cancel m (by
    rw [← hw, map_add, map_smul, hw', smul_add])
  rw [h1, map_add, h3, add_zero]

include h4 in
theorem conv {m : ℕ} (hinj : Function.Injective (phi eL)) {c c' : κ × Q →₀ ℤ_[p]}
    {w w' : ι × Q →₀ ℤ_[p]} (hw : phi eL c = (p : ℤ_[p]) ^ m • w)
    (hw' : phi eL c' = (p : ℤ_[p]) ^ m • w')
    (h : linearCombination ℤ_[p] (orb ρ s) w = linearCombination ℤ_[p] (orb ρ s) w') :
    ∃ d : κ × Q →₀ ℤ_[p], c = c' + (p : ℤ_[p]) ^ m • d := by
  obtain ⟨d, hd⟩ := h4 (w - w') (by rw [map_sub, h, sub_self])
  refine ⟨d, hinj ?_⟩
  rw [map_add, map_smul, hd, hw, hw', smul_sub]
  abel

include h3 in
theorem exists_G (m : ℕ) (hA : ∀ a : A, (p : ℤ_[p]) ^ m • a = 0) (χ : (κ → A) →+ ZMod (p ^ m))
    (hχ : ∀ y, χ (TransposeOrbitCombination τ eL y) = 0) :
    ∃ f : A →ₗ[ℤ_[p]] S, (∀ g x, f (τ g x) = ρ g (f x)) ∧
      ∀ x, ∃ w, phi eL (cf τ χ x) = (p : ℤ_[p]) ^ m • w ∧
        linearCombination ℤ_[p] (orb ρ s) w = f x := by
  have hw : ∀ x, ∃ w, phi eL (cf τ χ x) = (p : ℤ_[p]) ^ m • w := fun x =>
    div_of m _ (key τ eL m hA χ hχ x _ (toZModPow_coeff_eq_chi τ χ x))
  choose w hw using hw
  let f0 : A →+ S := AddMonoidHom.mk' (fun x => linearCombination ℤ_[p] (orb ρ s) (w x))
    fun a b => by
      have e1 := uniq ρ s eL h3 (hw (a + b))
        (show phi eL (cf τ χ a + cf τ χ b) = (p : ℤ_[p]) ^ m • (w a + w b) by
          rw [map_add, hw, hw, smul_add])
        (cong m _ _ fun t => by
          rw [toZModPow_coeff_eq_chi, Finsupp.add_apply, map_add, map_add, map_add, toZModPow_coeff_eq_chi, toZModPow_coeff_eq_chi])
      rw [e1, map_add]
  refine ⟨{ toFun := f0, map_add' := f0.map_add, map_smul' := fun a x => add_lin f0 m hA a x },
    fun h x => ?_, fun x => ⟨w x, hw x, rfl⟩⟩
  have e1 := uniq ρ s eL h3 (hw (τ h x))
    (show phi eL (auxiliaryTransform ℤ_[p] Q κ h (cf τ χ x)) = (p : ℤ_[p]) ^ m • auxiliaryTransform ℤ_[p] Q ι h (w x) by
      rw [phi, linearCombination_shf, ← phi, hw, map_smul])
    (cong m _ _ fun t => by
      obtain ⟨i, g⟩ := t
      rw [toZModPow_coeff_eq_chi, freeTranslationRep_apply, toZModPow_coeff_eq_chi, ← Module.End.mul_apply, ← map_mul]
      simp)
  show linearCombination ℤ_[p] (orb ρ s) (w (τ h x)) = ρ h (linearCombination ℤ_[p] (orb ρ s) (w x))
  rw [e1, linearCombination_shf]

include h4 in
theorem chi_inj (hinj : Function.Injective (phi eL)) (m : ℕ) (χ χ' : (κ → A) →+ ZMod (p ^ m))
    (f : A → S)
    (h : ∀ x, ∃ w, phi eL (cf τ χ x) = (p : ℤ_[p]) ^ m • w ∧
      linearCombination ℤ_[p] (orb ρ s) w = f x)
    (h' : ∀ x, ∃ w, phi eL (cf τ χ' x) = (p : ℤ_[p]) ^ m • w ∧
      linearCombination ℤ_[p] (orb ρ s) w = f x) : χ = χ' := by
  have hi : ∀ i x, chi χ i x = chi χ' i x := fun i x => by
    obtain ⟨w, hw, hf⟩ := h x
    obtain ⟨w', hw', hf'⟩ := h' x
    obtain ⟨d, hd⟩ := conv ρ s eL h4 hinj hw hw' (hf.trans hf'.symm)
    have h1 := toZModPow_coeff_eq_chi τ χ x (i, 1)
    have h2 := toZModPow_coeff_eq_chi τ χ' x (i, 1)
    have h3 : PadicInt.toZModPow m ((p : ℤ_[p]) ^ m) = 0 := by
      have := pow_ne (p := p) m
      rw [← Nat.cast_pow, map_natCast, ZMod.natCast_self]
    rw [hd] at h1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, map_add, map_mul, h3, zero_mul,
      add_zero, h2] at h1
    simpa using h1.symm
  refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
  exact hi i x
end
end PhiModuleTheory.X.CharacterInjectivity
end
section

namespace PhiModuleTheory.X
namespace KernelCountInequality
open Finsupp PhiModuleTheory.X.FreeModPRepresentation PhiModuleTheory.X.FreeLiftKernel PhiModuleTheory.X.TorsionCardinalityBound PhiModuleTheory.X.CharacterInjectivity

theorem count_ker {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y] (R : X →+ Y) :
    Nat.card R.ker * Nat.card R.range = Nat.card X ∧
      Nat.card R.range * Nat.card (Y ⧸ R.range) = Nat.card Y := by
  refine ⟨?_, AddSubgroup.card_mul_index R.range⟩
  rw [← AddSubgroup.index_ker]
  exact AddSubgroup.card_mul_index R.ker

theorem arith {h k r c d α a b N : ℕ} (hα : 0 < α) (hh : h ≤ k) (hk : k * r = α ^ a)
    (hr : r * c = α ^ b) (hc : c ≤ d) (ha : a = N + b) : h ≤ α ^ N * d := by
  have h1 : k * α ^ b = α ^ N * c * α ^ b := by
    rw [← hr, ← mul_assoc, hk, ha, pow_add]
    rw [← hr]
    ring
  have h2 : k = α ^ N * c := Nat.eq_of_mul_eq_mul_right (pow_pos hα b) h1
  calc h ≤ k := hh
    _ = α ^ N * c := h2
    _ ≤ α ^ N * d := Nat.mul_le_mul_left _ hc

variable {p : ℕ} [Fact p.Prime] {Q S A : Type} [Group Q] [Fintype Q] [AddCommGroup S]
  [Module ℤ_[p] S] [Module.Finite ℤ_[p] S] [AddCommGroup A] [Module ℤ_[p] A] [Finite A]

theorem core {a b N : ℕ} (ρ : Representation ℤ_[p] Q S) (τ : Representation ℤ_[p] Q A)
    (s : Fin a → S) (eL : Fin b → Fin a × Q →₀ ℤ_[p])
    (hs : Function.Surjective (linearCombination ℤ_[p] (orb ρ s)))
    (h3 : ∀ c, linearCombination ℤ_[p] (orb ρ s) (phi eL c) = 0)
    (h4 : ∀ u, linearCombination ℤ_[p] (orb ρ s) u = 0 → ∃ c, phi eL c = u)
    (hinj : Function.Injective (phi eL)) (ha : a = N + b) :
    Nat.card (EquivariantLinearMap ρ τ) ≤ Nat.card A ^ N * Nat.card (EquivariantLinearMap τ ρ) := by
  classical
  obtain ⟨m, hA⟩ := exists_kill (p := p) A
  have := pow_ne (p := p) m
  obtain ⟨hk, hr⟩ := count_ker (TransposeOrbitCombination τ eL)
  have hcomp : ∀ (f : EquivariantLinearMap ρ τ) (u : Fin a × Q →₀ ℤ_[p]),
      linearCombination ℤ_[p] (orb τ fun i => f.1 (s i)) u =
        f.1 (linearCombination ℤ_[p] (orb ρ s) u) := fun f u => by
    rw [Finsupp.apply_linearCombination]
    congr 2
    funext x
    simp [orb, f.2]
  let F1 : EquivariantLinearMap ρ τ → (TransposeOrbitCombination τ eL).ker := fun f => ⟨fun i => f.1 (s i), by
    rw [AddMonoidHom.mem_ker]
    funext i
    show linearCombination ℤ_[p] (orb τ fun i => f.1 (s i)) (eL i) = 0
    have h5 : linearCombination ℤ_[p] (orb ρ s) (eL i) = 0 := by
      have h7 : phi eL (single (i, 1) 1) = eL i := by simp [phi, orb]
      rw [← h7]
      exact h3 _
    rw [hcomp, h5, map_zero]⟩
  have hF1 : Function.Injective F1 := fun f f' h => by
    have h1 : ∀ i, f.1 (s i) = f'.1 (s i) := fun i => congrFun (congrArg Subtype.val h) i
    have h2 : (fun i => f.1 (s i)) = fun i => f'.1 (s i) := funext h1
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    obtain ⟨u, rfl⟩ := hs x
    rw [← hcomp, ← hcomp, h2]
  have hfin1 : Finite (EquivariantLinearMap ρ τ) := Finite.of_injective F1 hF1
  have hle1 := Nat.card_le_card_of_injective F1 hF1
  have hft := fin_tors (p := p) S m
  let F2 : EquivariantLinearMap τ ρ → (A → {s : S // (p : ℤ_[p]) ^ m • s = 0}) := fun f x =>
    ⟨f.1 x, by rw [← map_smul, hA, map_zero]⟩
  have hF2 : Function.Injective F2 := fun f f' h => Subtype.ext (LinearMap.ext fun x =>
    congrArg Subtype.val (congrFun h x))
  have hfin2 : Finite (EquivariantLinearMap τ ρ) := Finite.of_injective F2 hF2
  have hC : ∀ c : (Fin b → A) ⧸ (TransposeOrbitCombination τ eL).range, (p ^ m) • c = 0 := fun c => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [← QuotientAddGroup.mk_nsmul]
    have : (p ^ m) • y = 0 := by
      funext i
      have h1 := hA (y i)
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h1
      simpa using h1
    rw [this]
    rfl
  have hle2 := card_le_hom _ (p ^ m) hC
  have hχ : ∀ (χ : (Fin b → A) ⧸ (TransposeOrbitCombination τ eL).range →+ ZMod (p ^ m)) y,
      (χ.comp (QuotientAddGroup.mk' _)) (TransposeOrbitCombination τ eL y) = 0 := fun χ y => by
    have : QuotientAddGroup.mk' (TransposeOrbitCombination τ eL).range (TransposeOrbitCombination τ eL y) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩
    simp only [AddMonoidHom.comp_apply, this, map_zero]
  choose G hG hG' using fun χ => exists_G ρ τ s eL h3 m hA _ (hχ χ)
  let F3 : ((Fin b → A) ⧸ (TransposeOrbitCombination τ eL).range →+ ZMod (p ^ m)) → EquivariantLinearMap τ ρ := fun χ => ⟨G χ, hG χ⟩
  have hF3 : Function.Injective F3 := fun χ χ' h => by
    have h1 : G χ = G χ' := congrArg Subtype.val h
    have h2 := chi_inj ρ τ s eL h4 hinj m _ _ (G χ) (hG' χ) (by rw [h1]; exact hG' χ')
    exact QuotientAddGroup.addMonoidHom_ext _ h2
  have hle3 := Nat.card_le_card_of_injective F3 hF3
  refine arith (r := Nat.card (TransposeOrbitCombination τ eL).range) (c := Nat.card ((Fin b → A) ⧸ (TransposeOrbitCombination τ eL).range))
    (a := a) (b := b) Nat.card_pos hle1 ?_ ?_ (hle2.trans hle3) ha
  · rw [hk, Nat.card_fun, Nat.card_fin]
  · rw [hr, Nat.card_fun, Nat.card_fin]
end KernelCountInequality

open Finsupp PhiModuleTheory.X.FreeModPRepresentation PhiModuleTheory.X.FreeLiftKernel PhiModuleTheory.X.CharacterInjectivity in
theorem countingLemmaPadicGroupRing_holds (p : ℕ) [Fact p.Prime] : CountingLemmaPadicGroupRing p := by
  intro Q S A _ _ _ _ _ _ _ _ ρ τ N hQ hB hrk
  classical
  obtain ⟨a, s, hspan⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := S)
  have hs : Function.Surjective (linearCombination ℤ_[p] (orb ρ s)) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(i, 1), by simp [orb]⟩
  have hst : ∀ g, ∀ x ∈ LinearMap.ker (linearCombination ℤ_[p] (orb ρ s)),
      auxiliaryTransform ℤ_[p] Q (Fin a) g x ∈ LinearMap.ker (linearCombination ℤ_[p] (orb ρ s)) := fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [linearCombination_shf, hx, map_zero]
  obtain ⟨b, e, he⟩ := ker_free hQ ρ s hs hB.1 hB.2 hst
  have hphi : ∀ c, phi (fun i => (e i : Fin a × Q →₀ ℤ_[p])) c =
      (linearCombination ℤ_[p] (orb (resRep (auxiliaryTransform ℤ_[p] Q (Fin a)) _ hst) e) c : _) := fun c => by
    have h1 := Finsupp.apply_linearCombination ℤ_[p]
      (LinearMap.ker (linearCombination ℤ_[p] (orb ρ s))).subtype
      (orb (resRep (auxiliaryTransform ℤ_[p] Q (Fin a)) _ hst) e) c
    exact h1.symm
  have hN : a = N + b := by
    let E := LinearEquiv.ofBijective _ he
    have h1 := Submodule.finrank_quotient_add_finrank
      (LinearMap.ker (linearCombination ℤ_[p] (orb ρ s)))
    rw [(LinearMap.quotKerEquivOfSurjective _ hs).finrank_eq, hrk, ← E.finrank_eq] at h1
    simp only [Module.finrank_finsupp_self, Fintype.card_prod, Fintype.card_fin] at h1
    have hQ0 : 0 < Fintype.card Q := Fintype.card_pos
    have h2 : (N + b) * Fintype.card Q = a * Fintype.card Q := by rw [add_mul]; exact h1
    exact (Nat.eq_of_mul_eq_mul_right hQ0 h2).symm
  refine KernelCountInequality.core ρ τ s (fun i => (e i : Fin a × Q →₀ ℤ_[p])) hs (fun c => ?_) (fun u hu => ?_)
    (fun c c' h => ?_) hN
  · rw [hphi]
    exact LinearMap.mem_ker.1 (SetLike.coe_mem _)
  · obtain ⟨c, hc⟩ := he.2 ⟨u, hu⟩
    exact ⟨c, by rw [hphi, hc]⟩
  · rw [hphi, hphi] at h
    exact he.1 (Subtype.ext h)
end PhiModuleTheory.X
end
