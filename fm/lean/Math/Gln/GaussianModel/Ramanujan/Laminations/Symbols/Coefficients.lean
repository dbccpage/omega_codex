import Gln.GaussianModel.Ramanujan.Laminations.Germs.Poles

noncomputable section

namespace RamanujanBound.Symbols

open TensorProduct Variety Covering

variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

section
variable {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {J : Ideal A}

theorem smul_mem_top {a : A} (h : a ∈ J) (m : M) : a • m ∈ (J • ⊤ : Submodule A M) := Submodule.smul_mem_smul h trivial

theorem map_mem_top (f : M →ₗ[A] N) {m : M} (h : m ∈ (J • ⊤ : Submodule A M)) : f m ∈ (J • ⊤ : Submodule A N) :=
  Submodule.smul_top_le_comap_smul_top J f h

end

section
variable {A O : Type} [CommRing A] [CommRing O] [Algebra k A] [Algebra A O] [Algebra k O] [IsScalarTower k A O] (χ : O →ₗ[k] k) (l : V →ₗ[k] k)
  (z : O ⊗[A] (A ⊗[k] V))

omit [Algebra k O] [IsScalarTower k A O] in
@[elab_as_elim] theorem pure_induction {P : O ⊗[A] (A ⊗[k] V) → Prop} (z) (pure : ∀ o v, P (o ⊗ₜ (1 ⊗ₜ v))) (add : ∀ z w, P z → P w → P (z + w)) :
    P z := by
  induction z with
  | add _ _ a b => exact add _ _ a b
  | tmul o m =>
    induction m with
    | add _ _ a b => rw [tmul_add]; exact add _ _ a b
    | tmul a v => simpa only [smul_tmul, smul_tmul' a (1 : A) v, smul_eq_mul, mul_one] using pure (a • o) v

def contract : O ⊗[A] (A ⊗[k] V) →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ χ.rTensor V ∘ₗ (AlgebraTensorModule.cancelBaseChange k A A O V).toLinearMap.restrictScalars k

@[simp] theorem contract_tmul (o : O) (a : A) (v : V) : contract χ (o ⊗ₜ[A] (a ⊗ₜ[k] v)) = χ (a • o) • v := by simp [contract]

def scalar : O ⊗[A] (A ⊗[k] V) →ₗ[A] O := (TensorProduct.rid A O).toLinearMap ∘ₗ ((Algebra.linearMap k A ∘ₗ l).liftBaseChange A).lTensor O

@[simp] theorem scalar_tmul (o : O) (a : A) (v : V) : scalar l (o ⊗ₜ[A] (a ⊗ₜ[k] v)) = l v • a • o := by simp [scalar, mul_smul, smul_comm a]

theorem apply_scalar : χ (scalar l z) = l (contract χ z) := by
  induction z using pure_induction with
  | pure o v => simp [mul_comm]
  | add _ _ a b => simp [a, b]

theorem contract_map (f : V →ₗ[k] V') : contract χ ((f.baseChange A).lTensor O z) = f (contract χ z) := by
  induction z using pure_induction with
  | pure o v => simp
  | add _ _ a b => simp [a, b]

theorem mem_of_scalar {S : AddSubmonoid (O ⊗[A] (A ⊗[k] V))} (h : ∀ (l : V →ₗ[k] k) v, scalar l z ⊗ₜ (1 ⊗ₜ v) ∈ S) : z ∈ S := by
  classical
  let b := Module.Free.chooseBasis k V
  obtain ⟨w, rfl⟩ := (AlgebraTensorModule.cancelBaseChange k A A O V).symm.surjective z
  obtain ⟨f, rfl⟩ := eq_repr_basis_right b w
  simp only [Finsupp.sum, map_sum, AlgebraTensorModule.cancelBaseChange_symm_tmul] at h ⊢
  exact sum_mem fun i m => by simpa [Finsupp.single_apply, Finsupp.mem_support_iff.1 m] using h (b.coord i) (b i)

theorem mem_of_contract {J : Ideal A} (h : ∀ χ : O →ₗ[k] k, (∀ a ∈ J, ∀ o, χ (a • o) = 0) → contract χ z = 0) : z ∈ (J • ⊤ : Submodule A _) := by
  refine mem_of_scalar z (S := (J • ⊤ : Submodule A _).toAddSubmonoid) fun l v => ?_
  have : scalar l z ∈ (J • ⊤ : Submodule A O).restrictScalars k := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun χ m => ?_
    rw [apply_scalar, h χ fun a ha o => (Submodule.mem_dualAnnihilator χ).1 m (a • o) (smul_mem_top ha o), map_zero]
  exact map_mem_top ((TensorProduct.mk A O (A ⊗[k] V)).flip (1 ⊗ₜ[k] v)) (m := scalar l z) this

theorem eq_of_contract {z w : O ⊗[A] (A ⊗[k] V)} (h : ∀ χ : O →ₗ[k] k, contract χ z = contract χ w) : z = w := by
  simpa [sub_eq_zero] using mem_of_contract (z - w) (J := ⊥) fun χ _ => by simp [h]

theorem contract_eq_zero {J : Ideal A} {χ : O →ₗ[k] k} (h : ∀ a ∈ J, ∀ o, χ (a • o) = 0) {z : O ⊗[A] (A ⊗[k] V)} (m : z ∈ (J • ⊤ : Submodule A _)) :
    contract χ z = 0 := by
  refine Submodule.smul_induction_on m ?_ fun _ _ a b => by simp [a, b]
  rintro a ha w -
  induction w using pure_induction with
  | pure o v => simp [smul_tmul', h a ha]
  | add _ _ a b => simp [a, b]

theorem contract_mul {Λ : Type} [Ring Λ] [Algebra k Λ] (z : O ⊗[A] (A ⊗[k] Λ)) (a : Λ) : contract χ (z * 1 ⊗ₜ (1 ⊗ₜ a)) = contract χ z * a := by
  induction z using pure_induction with
  | pure o v => simp
  | add _ _ a b => simp [add_mul, a, b]

end

variable {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ}

section
variable {B : Type} [Ring B] [Algebra X.A B]

scoped instance : Ring (C.Germs B) := inferInstance

scoped instance : Algebra X.A (C.Germs B) := inferInstance

scoped instance : IsScalarTower X.A (C.Germs B) (C.Germs B) := IsScalarTower.right

scoped instance : SMulCommClass X.A (C.Germs B) (C.Germs B) := Algebra.to_smulCommClass

end

variable (C) in
def change (f : V →ₗ[k] V') : C.Germs (X.A ⊗[k] V) →ₗ[X.A] C.Germs (X.A ⊗[k] V') := C.mapGerms (f.baseChange X.A)

@[simp] theorem contract_change (f : V →ₗ[k] V') (φ x n γ) (χ : _ →ₗ[k] k) : contract χ (change C f φ x n γ) = f (contract χ (φ x n γ)) := contract_map ..

theorem germs_eq {φ ψ : C.Germs (X.A ⊗[k] V)} (h : ∀ x n γ (χ : _ →ₗ[k] k), contract χ (φ x n γ) = contract χ (ψ x n γ)) : φ = ψ :=
  funext₃ fun x n γ => eq_of_contract (h x n γ)

theorem change_change {V'' : Type} [AddCommGroup V''] [Module k V''] (f : V →ₗ[k] V') (g : V' →ₗ[k] V'') (φ) :
    change C g (change C f φ) = change C (g ∘ₗ f) φ := germs_eq (by simp)

@[simp] theorem change_toGerms (f : V →ₗ[k] V') (a : X.A) (v : V) : change C f (C.toGerms (a ⊗ₜ v)) = C.toGerms (a ⊗ₜ f v) := rfl

theorem shift_change (f : V →ₗ[k] V') (γ φ) : C.shift γ (change C f φ) = change C f (C.shift γ φ) := rfl

theorem change_mem (f : V →ₗ[k] V') {g φ} (h : φ ∈ C.formal (X.const V) g) : change C f φ ∈ C.formal (X.const V') g := mapGerms_const_mem f h

section
variable {Λ Λ' : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra k Λ']

variable (C) in
def constant : Λ →ₐ[k] C.Germs (X.A ⊗[k] Λ) :=
  .ofLinearMap (C.toGerms.restrictScalars k ∘ₗ TensorProduct.mk k X.A Λ 1) toGerms_one fun _ _ => by simp [← toGerms_mul]

theorem constant_apply (a : Λ) : constant C a = C.toGerms (1 ⊗ₜ a) := rfl

theorem constant_mem (a : Λ) : constant C a ∈ C.formal (X.const Λ) 0 := toGerms_mem (tmul_mem_constDeg X.one_mem a)

@[simp] theorem shift_constant (γ) (a : Λ) : C.shift γ (constant C a) = constant C a := rfl

theorem toGerms_tmul (x : X.A) (a : Λ) : C.toGerms (x ⊗ₜ[k] a) = x • constant C a := by
  rw [constant_apply, ← map_smul, smul_tmul', smul_eq_mul, mul_one]

theorem constant_mul (a : Λ) (φ) : constant C a * φ = change C (.mulLeft k a) φ := by
  rw [constant_apply, toGerms_mul_left, change]; congr 2; ext; simp

theorem mul_constant (a : Λ) (φ) : φ * constant C a = change C (.mulRight k a) φ := by
  rw [constant_apply, toGerms_mul_right, change]; congr 2; ext; simp

theorem change_mul (f : Λ →ₐ[k] Λ') (φ ψ) : change C f.toLinearMap (φ * ψ) = change C f.toLinearMap φ * change C f.toLinearMap ψ :=
  mapGerms_mul (map_mul (Algebra.TensorProduct.map (.id X.A X.A) f)) φ ψ

theorem change_constant (f : Λ →ₗ[k] Λ') (a) : change C f (constant C a) = constant C (f a) := rfl

theorem change_one (f : Λ →ₐ[k] Λ') : change C f.toLinearMap 1 = 1 := by simpa using change_constant (C := C) f.toLinearMap 1

end

variable {ι : Type} (f : ι → V →ₗ[k] V') (inj : Function.Injective fun v i => f i v)

include inj in
theorem eq_of_change {φ ψ : C.Germs (X.A ⊗[k] V)} (h : ∀ i, change C (f i) φ = change C (f i) ψ) : φ = ψ :=
  germs_eq fun x n γ χ => inj (funext fun i => by simpa using congrArg (fun φ => contract χ (φ x n γ)) (h i))

include inj in
theorem exists_of_change [X.Projective] [C.Small] (onto : Function.Surjective fun v i => f i v) {g} {φ : ι → C.Germs (X.A ⊗[k] V')}
    (h : ∀ i, φ i ∈ C.formal (X.const V') g) : ∃ ψ ∈ C.formal (X.const V) g, ∀ i, change C (f i) ψ = φ i := by
  have (y : X.Point) n γ : ∃ s : X.Form, s.val ∉ y.ideal ∧ ∃ m ∈ X.constDeg V (g + s.deg),
      ∀ i, C.Agree y n γ (s.val • φ i) (change C (f i) (C.toGerms m)) := by
    classical
    obtain ⟨s, hs, H⟩ := C.exists_denominator y n g
    choose m hm e using fun i => H γ V' _ (h i)
    have : Module.Finite k (X.deg (g + s.deg)) := inferInstanceAs (Module.Finite k (X.O.deg _))
    let b := Module.finBasis k (X.deg (g + s.deg))
    have (i : ι) : ∃ v : _ → V', m i = ∑ j, (b j).1 ⊗ₜ v j := constDeg_induction (hm i)
      (fun a ha v => ⟨fun j => b.repr ⟨a, ha⟩ j • v, by
        simp only [← smul_tmul, ← sum_tmul, ← Submodule.coe_smul, ← Submodule.coe_sum, b.sum_repr]⟩)
      fun _ _ ⟨v, a⟩ ⟨w, c⟩ => ⟨v + w, by simp [a, c, tmul_add, Finset.sum_add_distrib]⟩
    choose v hv using this
    choose w hw using fun j => onto (v · j)
    refine ⟨s, hs, ∑ j, (b j).1 ⊗ₜ w j, sum_mem fun j _ => tmul_mem_constDeg (b j).2 _, fun i => ?_⟩
    have (j : Fin _) : f i (w j) = v i j := congrFun (hw j) i
    simpa only [hv, map_sum, change_toGerms, this] using e i
  choose s hs m hm e using this
  choose ψ hψ using fun y n γ => ((Point.isUnit_germ (J := C.I ^ n) (hs y n γ)).smul_bijective).2 (C.toGerms (m y n γ) y n γ)
  simp only [algebraMap_smul] at hψ
  have H i : change C (f i) ψ = φ i := funext₃ fun y n γ => (Point.germ_cancel (hs y n γ)).1 <|
    ((map_smul ..).symm.trans (congrArg (((f i).baseChange X.A).lTensor _) (hψ y n γ))).trans (e y n γ i).apply.symm
  refine ⟨ψ, fun y n γ => ⟨_, hs y n γ, _, hm y n γ, fun x z l j o δ d => eq_of_contract fun χ => inj (funext fun i => ?_)⟩, H⟩
  simp only [← contract_change, map_smul, H, e y n γ i x z l j o δ d]

end RamanujanBound.Symbols
