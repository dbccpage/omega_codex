import Mathlib

noncomputable section
namespace RamanujanBound.Excess
open Function ExteriorAlgebra TensorProduct
variable {R S M N P : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [AddCommGroup P] {σ : R →+* S} {n : ℕ}

@[elab_as_elim] theorem left_induction {C : ExteriorAlgebra R M → Prop} (one : ∀ a : R, C (a • 1)) (add : ∀ x y, C x → C y → C (x + y))
    (mul : ∀ m x, C x → C (ι R m * x)) (x) : C x :=
  CliffordAlgebra.left_induction _ (fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact one a) add (fun x m => mul m x) x

@[elab_as_elim] theorem pow_induction {C : ⋀[R]^n M → Prop} (of : ∀ v, C (exteriorPower.ιMulti R n v)) (zero : C 0)
    (add : ∀ x y, C x → C y → C (x + y)) (smul : ∀ (a : R) x, C x → C (a • x)) (x) : C x :=
  Submodule.span_induction (p := fun x _ => C x) (by rintro _ ⟨v, rfl⟩; exact of v) zero (fun x y _ _ => add x y) (fun a x _ => smul a x)
    ((exteriorPower.ιMulti_span R n M).ge (Submodule.mem_top (x := x)))

section
variable [Module R N] (φ ψ : M →ₗ[R] R) (f : M →ₗ[R] N) (m : M) (x : ExteriorAlgebra R M)

def ct : (M →ₗ[R] R) →ₗ[R] ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M := CliffordAlgebra.contractLeft

@[simp] theorem contraction_one : ct φ 1 = 0 := CliffordAlgebra.contractLeft_one ..
@[simp] theorem contraction_iota_mul : ct φ (ι R m * x) = φ m • x - ι R m * ct φ x := CliffordAlgebra.contractLeft_ι_mul ..
@[simp] theorem contraction_iota : ct φ (ι R m) = φ m • 1 := by simpa using contraction_iota_mul φ m 1
@[simp] theorem contraction_contraction_self : ct φ (ct φ x) = 0 := CliffordAlgebra.contractLeft_contractLeft ..
theorem contraction_anticomm₂ : ct φ (ct ψ x) = -ct ψ (ct φ x) := CliffordAlgebra.contractLeft_comm ..

theorem contraction_map (φ : N →ₗ[R] R) : ct φ (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (ct (φ ∘ₗ f) x) := by
  induction x using left_induction <;> simp [*]

theorem map_add_smulRight (e : N) :
    ExteriorAlgebra.map (f + φ.smulRight e) x = ExteriorAlgebra.map f x + ι R e * ExteriorAlgebra.map f (ct φ x) := by
  induction x using left_induction with
  | one a => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]; abel
  | mul m x h =>
    simp [h, mul_add, add_mul, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := R) e (f m))]
    abel

theorem map_zero_apply : ∃ a : R, ExteriorAlgebra.map (0 : M →ₗ[R] N) x = a • 1 := by
  induction x using left_induction with
  | one a => exact ⟨a, by simp⟩
  | add x y hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by simp [ha, hb, add_smul]⟩
  | mul m x h => exact ⟨0, by simp⟩

theorem contraction_mem_range_smul_top : ct φ x ∈ φ.range • (⊤ : Submodule R (ExteriorAlgebra R M)) := by
  induction x using left_induction with
  | one a => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | mul m x h =>
    rw [contraction_iota_mul]
    exact sub_mem (Submodule.smul_mem_smul ⟨m, rfl⟩ trivial) (Submodule.smul_top_le_comap_smul_top _ (LinearMap.mulLeft R (ι R m)) h)

def pr (n : ℕ) : ExteriorAlgebra R M →ₗ[R] ⋀[R]^n M :=
  DirectSum.component R ℕ (fun i => ⋀[R]^i M) n ∘ₗ (DirectSum.decomposeLinearEquiv fun i : ℕ => ⋀[R]^i M).toLinearMap

@[simp] theorem exteriorProj_coe (x : ⋀[R]^n M) : pr n x.1 = x := Subtype.ext (DirectSum.decompose_of_mem_same (fun i : ℕ => ⋀[R]^i M) x.2)
theorem exteriorProj_of_ne {i : ℕ} (x : ⋀[R]^i M) (h : i ≠ n) : pr n x.1 = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[R]^i M) x.2 h)
@[simp] theorem exteriorProj_succ_one : pr (n + 1) (1 : ExteriorAlgebra R M) = 0 := by simpa using exteriorProj_of_ne (exteriorPower.ιMulti R 0 (M := M) 0) n.succ_ne_zero.symm

@[elab_as_elim] theorem deg_induction {C : ExteriorAlgebra R M → Prop} (of : ∀ i (x : ⋀[R]^i M), C x) (add : ∀ x y, C x → C y → C (x + y)) (x) : C x :=
  DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[R]^i M) (of 0 0) (of _) add x

def up (n : ℕ) : ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M := (LinearMap.mulLeft R (ι R m)).restrict fun x h => by
  rw [ExteriorAlgebra.exteriorPower, pow_succ']; exact Submodule.mul_mem_mul ⟨m, rfl⟩ h

@[simp] theorem coe_up (x : ⋀[R]^n M) : (up m n x).1 = ι R m * x := rfl

theorem ιMulti_succ (v : Fin (n + 1) → M) : exteriorPower.ιMulti R (n + 1) v = up (v 0) n (exteriorPower.ιMulti R n fun j => v j.succ) :=
  Subtype.ext (ιMulti_succ_apply v)

theorem contraction_of_degree_zero (x : ⋀[R]^0 M) : ct φ x = 0 := by induction x using pow_induction <;> simp [*]

theorem contraction_mem_exteriorPower (x : ⋀[R]^(n + 1) M) : ct φ x ∈ ⋀[R]^n M := by
  induction n using Nat.strong_induction_on with | _ n ih
  induction x using pow_induction with
  | zero => simp
  | add x y a b => simpa using add_mem a b
  | smul a x h => simpa using Submodule.smul_mem _ a h
  | of v =>
    rw [ιMulti_succ, coe_up, contraction_iota_mul]
    refine sub_mem (Submodule.smul_mem _ _ (Subtype.prop _)) ?_
    cases n with
    | zero => simp
    | succ n => exact (up (v 0) n ⟨_, ih n n.lt_succ_self _⟩).2

def down (n : ℕ) : ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M := (ct φ).restrict fun x h => contraction_mem_exteriorPower φ ⟨x, h⟩

@[simp] theorem coe_down (x : ⋀[R]^(n + 1) M) : (down φ n x).1 = ct φ x := rfl
@[simp] theorem down_down (x : ⋀[R]^(n + 1 + 1) M) : down φ n (down φ (n + 1) x) = 0 := Subtype.ext (contraction_contraction_self ..)

theorem pr_contraction : pr n (ct φ x) = down φ n (pr (n + 1) x) := by
  induction x using deg_induction with
  | add x y a b => simp only [map_add, a, b]
  | of i x =>
    cases i with
    | zero => simp [contraction_of_degree_zero, exteriorProj_of_ne]
    | succ i =>
      rw [← coe_down]
      obtain rfl | h := eq_or_ne i n
      · simp only [exteriorProj_coe]
      · rw [exteriorProj_of_ne _ h, exteriorProj_of_ne _ (by omega), map_zero]

theorem exteriorProj_map : pr n (ExteriorAlgebra.map f x) = exteriorPower.map n f (pr n x) := by
  induction x using deg_induction with
  | add x y a b => simp only [map_add, a, b]
  | of i x =>
    rw [← exteriorPower.coe_map]
    obtain rfl | h := eq_or_ne i n
    · simp only [exteriorProj_coe]
    · rw [exteriorProj_of_ne _ h, exteriorProj_of_ne _ h, map_zero]

theorem down_map (φ : N →ₗ[R] R) (x : ⋀[R]^(n + 1) M) : down φ n (exteriorPower.map _ f x) = exteriorPower.map n f (down (φ ∘ₗ f) n x) :=
  Subtype.ext (by simp [exteriorPower.coe_map, contraction_map])

theorem map_map [Module R P] (g : N →ₗ[R] P) (h : M →ₗ[R] P) {a : R} (e : ∀ m, g (f m) = a • h m) (x : ⋀[R]^n M) :
    exteriorPower.map n g (exteriorPower.map n f x) = a ^ n • exteriorPower.map n h x := by
  induction x using pow_induction with
  | of v => simp [comp_def, e, AlternatingMap.map_smul_univ]
  | zero => simp
  | add x y a b => simp only [map_add, a, b, smul_add]
  | smul b x h => simp only [map_smul, h, smul_comm b]

theorem map_retract (g : N →ₗ[R] M) {a : R} (e : ∀ m, g (f m) = a • m) (x : ⋀[R]^n M) :
    exteriorPower.map n g (exteriorPower.map n f x) = a ^ n • x := by simpa using map_map f g .id e x

end

variable [Module S N] [Module S P]

theorem exists_lift {C : Type} [Ring C] [Algebra S C] (f : M →ₛₗ[σ] C) (h : ∀ m, f m * f m = 0) :
    ∃ F : ExteriorAlgebra R M →ₛₗ[σ] C, F 1 = 1 ∧ ∀ m x, F (ι R m * x) = f m * F x := by
  let _ : Algebra R C := Algebra.compHom C σ
  let F := ExteriorAlgebra.lift R ⟨(⟨f.toAddHom, f.map_smulₛₗ⟩ : M →ₗ[R] C), h⟩
  exact ⟨⟨F.toLinearMap.toAddHom, F.toLinearMap.map_smul⟩, map_one F, fun m x => (map_mul F _ _).trans (congrArg (· * _) (lift_ι_apply ..))⟩

variable (u : M →ₛₗ[σ] N)

def smap : ExteriorAlgebra R M →ₛₗ[σ] ExteriorAlgebra S N := (exists_lift ((ι S).comp u) fun _ => ι_sq_zero _).choose

@[simp] theorem exteriorSemilinearMap_one : smap u 1 = 1 := (exists_lift ((ι S).comp u) fun _ => ι_sq_zero _).choose_spec.1
@[simp] theorem smap_iota_mul (m x) : smap u (ι R m * x) = ι S (u m) * smap u x := (exists_lift ((ι S).comp u) fun _ => ι_sq_zero _).choose_spec.2 m x

@[simp] theorem exteriorSemilinearMap_iotaMulti (v : Fin n → M) : smap u (ιMulti R n v) = ιMulti S n (u ∘ v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ιMulti_succ_apply, smap_iota_mul, ih, ιMulti_succ_apply]; rfl

theorem contraction_exteriorSemilinearMap {φ : M →ₗ[R] R} {ψ : N →ₗ[S] S} (e : ∀ m, ψ (u m) = σ (φ m)) (x) : ct ψ (smap u x) = smap u (ct φ x) := by
  induction x using left_induction <;> simp [*]

def exteriorPowerSemilinearMap (n : ℕ) : ⋀[R]^n M →ₛₗ[σ] ⋀[S]^n N := ((smap u).domRestrict _).codRestrict _ fun x => by
  induction x using pow_induction with
  | zero => simp
  | add x y a b => simpa using add_mem a b
  | smul a x h => simpa using Submodule.smul_mem _ (σ a) h
  | of v => simpa using (exteriorPower.ιMulti S n (u ∘ v)).2

@[simp] theorem coe_powerSemilinearMap (x : ⋀[R]^n M) : (exteriorPowerSemilinearMap u n x).1 = smap u x := rfl
@[simp] theorem powerSemilinearMap_iotaMulti (v : Fin n → M) : exteriorPowerSemilinearMap u n (exteriorPower.ιMulti R n v) = exteriorPower.ιMulti S n (u ∘ v) := Subtype.ext (exteriorSemilinearMap_iotaMulti u v)

theorem down_powerSemilinearMap {φ : M →ₗ[R] R} {ψ : N →ₗ[S] S} (e : ∀ m, ψ (u m) = σ (φ m)) (x) : down ψ n (exteriorPowerSemilinearMap u _ x) = exteriorPowerSemilinearMap u n (down φ n x) :=
  Subtype.ext (contraction_exteriorSemilinearMap u e _)

theorem up_powerSemilinearMap (m : M) (x) : up (u m) n (exteriorPowerSemilinearMap u n x) = exteriorPowerSemilinearMap u _ (up m n x) := Subtype.ext (smap_iota_mul ..).symm

structure Univ : Prop where
  span : Submodule.span S (.range u) = ⊤
  lift {P : Type} [AddCommGroup P] [Module S P] (v : M →ₛₗ[σ] P) : ∃ w : N →ₗ[S] P, ∀ m, w (u m) = v m

namespace Univ
variable {u} (h : Univ u)
include h

@[elab_as_elim] theorem induction {C : N → Prop} (of : ∀ m, C (u m)) (add : ∀ x y, C x → C y → C (x + y)) (smul : ∀ (b : S) x, C x → C (b • x))
    (x) : C x :=
  Submodule.span_induction (p := fun x _ => C x) (by rintro _ ⟨v, rfl⟩; exact of v) (by simpa using of 0) (fun x y _ _ => add x y)
    (fun a x _ => smul a x) (h.span.ge (Submodule.mem_top (x := x)))

theorem exists_equiv {v : M →ₛₗ[σ] P} (h' : Univ v) : ∃ e : N ≃ₗ[S] P, ∀ m, e (u m) = v m := by
  obtain ⟨a, ha⟩ := h.lift v
  obtain ⟨b, hb⟩ := h'.lift u
  exact ⟨.ofLinearMap a b (LinearMap.ext_on_range h'.span (by simp [ha, hb])) (LinearMap.ext_on_range h.span (by simp [ha, hb])), ha⟩

theorem exists_lift_exteriorSemilinearMap (v : ExteriorAlgebra R M →ₛₗ[σ] P) : ∃ w : ExteriorAlgebra S N →ₗ[S] P, ∀ x, w (smap u x) = v x := by
  let _ := σ.toAlgebra
  let _ := Module.compHom P σ
  have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ => rfl
  have sm (a : R) (x : ExteriorAlgebra R M) : (1 : S) ⊗ₜ[R] (a • x) = σ a • (1 : S) ⊗ₜ[R] x := (tmul_smul ..).trans (algebraMap_smul S a _).symm
  obtain ⟨j, hj⟩ := h.lift (P := S ⊗[R] ExteriorAlgebra R M) ⟨⟨fun m => 1 ⊗ₜ ι R m, by simp [tmul_add]⟩, fun a m => by simp only [map_smul, sm]⟩
  replace hj (m) : j (u m) = 1 ⊗ₜ ι R m := hj m
  have swap (x y) : j x * j y + j y * j x = 0 := by
    let b := (LinearMap.mul S (S ⊗[R] ExteriorAlgebra R M)).compl₁₂ j j
    have : b + b.flip = 0 := LinearMap.ext_on_range h.span fun x => LinearMap.ext_on_range h.span fun y => by simp [b, hj, ← tmul_add]
    exact congr($this x y)
  have sq (x) : j x * j x = 0 := by
    induction x using h.induction with
    | of m => simp [hj]
    | add x y a b => rw [map_add, mul_add, add_mul, add_mul, a, b, zero_add, add_zero, swap]
    | smul b x e => simp [e]
  let F := ExteriorAlgebra.lift S ⟨j, sq⟩
  have e (x) : F (smap u x) = 1 ⊗ₜ x := by
    induction x using left_induction with
    | one a => rw [sm]; simp [Algebra.TensorProduct.one_def]
    | add x y a b => simp [a, b, tmul_add]
    | mul m x e => rw [smap_iota_mul, map_mul, e, lift_ι_apply, hj]; simp
  exact ⟨LinearMap.liftBaseChange S (⟨v.toAddHom, v.map_smulₛₗ⟩ : _ →ₗ[R] P) ∘ₗ F.toLinearMap, fun x => by simp [e]⟩

theorem univ_exteriorPower (n : ℕ) : Univ (exteriorPowerSemilinearMap u n) where
  span := top_unique <| (exteriorPower.ιMulti_span_of_span S n N h.span).ge.trans <| Submodule.span_mono <| by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 hv
    exact ⟨_, powerSemilinearMap_iotaMulti u w⟩
  lift v := by
    obtain ⟨w, e⟩ := h.exists_lift_exteriorSemilinearMap (v.comp (pr n))
    exact ⟨w.domRestrict _, by simp [e]⟩

end Univ

variable (T : Submonoid R)

variable (M) in
def loc : M →ₛₗ[algebraMap R (Localization T)] LocalizedModule T M :=
  ⟨(LocalizedModule.mkLinearMap T M).toAddHom, fun a m => ((LocalizedModule.mkLinearMap T M).map_smul a m).trans (algebraMap_smul _ a _).symm⟩

theorem loc_apply (m : M) : loc M T m = .mk m 1 := rfl

variable (M) in
theorem univ_loc : Univ (loc M T) where
  span := by
    rw [← Set.image_univ]
    exact span_eq_top_of_isLocalizedModule (Localization T) T (LocalizedModule.mkLinearMap T M) Submodule.span_univ
  lift {P} _ _ v := by
    let _ := Module.compHom P (algebraMap R (Localization T))
    have : IsScalarTower R (Localization T) P := .of_algebraMap_smul fun _ _ => rfl
    have h := IsLocalizedModule.isBaseChange T (Localization T) (LocalizedModule.mkLinearMap T M)
    exact ⟨h.lift (⟨v.toAddHom, v.map_smulₛₗ⟩ : M →ₗ[R] P), h.lift_eq _⟩

theorem loc_eq_zero {m : M} : loc M T m = 0 ↔ ∃ a ∈ T, a • m = 0 := IsLocalizedModule.mem_ker_iff T (g := LocalizedModule.mkLinearMap T M)

theorem exists_loc (x : LocalizedModule T M) : ∃ a ∈ T, ∃ m, algebraMap R (Localization T) a • x = loc M T m := by
  obtain ⟨⟨m, a⟩, e⟩ := IsLocalizedModule.surj T (LocalizedModule.mkLinearMap T M) x
  exact ⟨a, a.2, m, (algebraMap_smul ..).trans e⟩

variable (M) in
def locPow (n : ℕ) : LocalizedModule T (⋀[R]^n M) ≃ₗ[Localization T] ⋀[Localization T]^n (LocalizedModule T M) :=
  ((univ_loc _ T).exists_equiv ((univ_loc M T).univ_exteriorPower n)).choose

@[simp] theorem locPow_loc (x : ⋀[R]^n M) : locPow M T n (loc _ T x) = exteriorPowerSemilinearMap (loc M T) n x :=
  ((univ_loc _ T).exists_equiv ((univ_loc M T).univ_exteriorPower n)).choose_spec x

variable {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

@[simp] theorem map_loc (m : M) : LocalizedModule.map T f (loc M T m) = loc N T (f m) := LocalizedModule.map_mk ..

theorem locPow_map (x) :
    locPow N T n (LocalizedModule.map T (exteriorPower.map n f) x) = exteriorPower.map n (LocalizedModule.map T f) (locPow M T n x) := by
  induction x using (univ_loc (⋀[R]^n M) T).induction with
  | add x y a b => simp only [map_add, a, b]
  | smul b x h => simp only [map_smul, h]
  | of x =>
    simp only [map_loc, locPow_loc]
    induction x using pow_induction with
    | of v => simp [comp_def]
    | _ => simp only [map_add, map_zero, LinearMap.map_smulₛₗ, RingHom.id_apply, *]

end RamanujanBound.Excess
