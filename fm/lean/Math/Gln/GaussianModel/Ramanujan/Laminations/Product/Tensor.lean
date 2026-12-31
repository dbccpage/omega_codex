import Gln.GaussianModel.Ramanujan.Laminations.Germs.Basic

noncomputable section

namespace RamanujanBound.Variety.Covering

open TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ}

section
variable {M N P M' N' P' B : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] [AddCommGroup M']
  [Module X.A M'] [AddCommGroup N'] [Module X.A N'] [AddCommGroup P'] [Module X.A P'] [Ring B] [Algebra X.A B]
  {β : M →ₗ[X.A] N →ₗ[X.A] P} {β' : M' →ₗ[X.A] N' →ₗ[X.A] P'}

theorem bind_mulGerms {σ : M →ₗ[X.A] C.Germs M'} {σ' : N →ₗ[X.A] C.Germs N'} {τ : P →ₗ[X.A] C.Germs P'}
    (h : ∀ m n, τ (β m n) = C.mulGerms β' (σ m) (σ' n)) (φ ψ) : C.bind τ (C.mulGerms β φ ψ) = C.mulGerms β' (C.bind σ φ) (C.bind σ' ψ) := by
  funext x n γ; simp only [mulGerms_apply, bind_apply]
  induction φ x n γ using germ_induction with
  | smul s z h e => exact (Point.germ_cancel h).1 (by simpa only [LinearMap.map_smul_of_tower, LinearMap.smul_apply] using e)
  | one m => induction ψ x n γ using germ_induction with
    | smul s z h e => exact (Point.germ_cancel h).1 (by simpa only [LinearMap.map_smul_of_tower] using e)
    | one m' => simp [h, mulGerms_apply]

theorem mapGerms_mulGerms {u : M →ₗ[X.A] M'} {v : N →ₗ[X.A] N'} {w : P →ₗ[X.A] P'} (h : ∀ m n, w (β m n) = β' (u m) (v n)) (φ ψ) :
    C.mapGerms w (C.mulGerms β φ ψ) = C.mulGerms β' (C.mapGerms u φ) (C.mapGerms v ψ) := by
  simp only [mapGerms_eq_bind]; exact bind_mulGerms (by simp [mulGerms_toGerms, h]) φ ψ

theorem commute_mapGerms {u : M →ₗ[X.A] B} {v : N →ₗ[X.A] B} (h : ∀ m n, Commute (u m) (v n)) (φ ψ) : Commute (C.mapGerms u φ) (C.mapGerms v ψ) := by
  refine .pi fun x => .pi fun n => .pi fun γ => ?_
  simp only [mapGerms_apply]
  induction φ x n γ with
  | add _ _ a b => rw [map_add]; exact a.add_left b
  | tmul => induction ψ x n γ with
    | add _ _ a b => rw [map_add]; exact a.add_right b
    | tmul => exact .tmul (.all ..) (h ..)

end

variable {V W V' W' : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

variable (X V W) in
def constPairing : X.A ⊗[k] V →ₗ[X.A] X.A ⊗[k] W →ₗ[X.A] X.A ⊗[k] (V ⊗[k] W) := curry (AlgebraTensorModule.distribBaseChange k X.A V W).symm

@[simp] theorem constPairing_tmul (a b : X.A) (v : V) (w : W) : constPairing X V W (a ⊗ₜ v) (b ⊗ₜ w) = (a * b) ⊗ₜ (v ⊗ₜ w) := by
  simp [constPairing]

variable (C) in
def tmulGerms : C.Germs (X.A ⊗[k] V) →ₗ[X.A] C.Germs (X.A ⊗[k] W) →ₗ[X.A] C.Germs (X.A ⊗[k] (V ⊗[k] W)) := C.mulGerms (constPairing X V W)

variable (φ : C.Germs (X.A ⊗[k] V)) (ψ : C.Germs (X.A ⊗[k] W))

theorem tmulGerms_toGerms (a b : X.A) (v : V) (w : W) : C.tmulGerms (C.toGerms (a ⊗ₜ v)) (C.toGerms (b ⊗ₜ w)) = C.toGerms ((a * b) ⊗ₜ (v ⊗ₜ w)) := by
  rw [tmulGerms, mulGerms_toGerms, mapGerms_toGerms, constPairing_tmul]

variable {φ ψ} in
theorem tmulGerms_mem {g h} (a : φ ∈ C.formal (X.const V) g) (b : ψ ∈ C.formal (X.const W) h) : C.tmulGerms φ ψ ∈ C.formal (X.const (V ⊗[k] W)) (g + h) := by
  refine mulGerms_mem (M := X.const V) (N := X.const W) (P := X.const (V ⊗[k] W)) (fun _ _ _ hm _ hn => ?_) a b
  refine constDeg_induction hm (fun _ ha _ => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  refine constDeg_induction hn (fun _ hb _ => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  rw [constPairing_tmul]; exact tmul_mem_constDeg (X.mul_mem ha hb) _

theorem add_tmulGerms (χ) : C.tmulGerms (φ + χ) ψ = C.tmulGerms φ ψ + C.tmulGerms χ ψ := LinearMap.map_add₂ ..

theorem tmulGerms_add (χ) : C.tmulGerms φ (ψ + χ) = C.tmulGerms φ ψ + C.tmulGerms φ χ := LinearMap.map_add ..

variable {φ ψ} in
theorem tmulGerms_congr {φ' ψ'} (a : φ = φ') (b : ψ = ψ') : C.tmulGerms φ ψ = C.tmulGerms φ' ψ' := by subst a b; rfl

theorem shift_tmulGerms (γ) : C.shift γ (C.tmulGerms φ ψ) = C.tmulGerms (C.shift γ φ) (C.shift γ ψ) := rfl

theorem mapGerms_tmulGerms (u : V →ₗ[k] V') (v : W →ₗ[k] W') : C.mapGerms ((TensorProduct.map u v).baseChange X.A) (C.tmulGerms φ ψ) =
    C.tmulGerms (C.mapGerms (u.baseChange X.A) φ) (C.mapGerms (v.baseChange X.A) ψ) := by
  refine mapGerms_mulGerms (fun m n => ?_) φ ψ
  induction m with
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
  | tmul => induction n with
    | add _ _ a b => simp only [map_add, a, b]
    | tmul => simp

def tmulMaps (σ : V →ₗ[k] C.Germs (X.A ⊗[k] V')) (τ : W →ₗ[k] C.Germs (X.A ⊗[k] W')) : V ⊗[k] W →ₗ[k] C.Germs (X.A ⊗[k] (V' ⊗[k] W')) :=
  TensorProduct.lift ((C.tmulGerms.restrictScalars₁₂ k k).compl₁₂ σ τ)

variable (σ : V →ₗ[k] C.Germs (X.A ⊗[k] V')) (τ : W →ₗ[k] C.Germs (X.A ⊗[k] W'))

theorem tmulMaps_tmul (v w) : tmulMaps σ τ (v ⊗ₜ w) = C.tmulGerms (σ v) (τ w) := rfl

variable {σ τ} in
theorem tmulMaps_mem {g h} (a : ∀ v, σ v ∈ C.formal (X.const V') g) (b : ∀ w, τ w ∈ C.formal (X.const W') h) (u) :
    tmulMaps σ τ u ∈ C.formal (X.const (V' ⊗[k] W')) (g + h) := by
  induction u with
  | add u v a b => exact Set.mem_of_eq_of_mem ((tmulMaps σ τ).map_add u v) (Submodule.add_mem _ a b)
  | tmul v w => exact Set.mem_of_eq_of_mem (tmulMaps_tmul σ τ v w) (tmulGerms_mem (a v) (b w))

variable {σ τ} in
theorem shift_tmulMaps {γ} {l : V' →ₗ[k] V'} {m : W' →ₗ[k] W'} (a : ∀ v, C.shift γ (σ v) = C.mapGerms (l.baseChange X.A) (σ v))
    (b : ∀ w, C.shift γ (τ w) = C.mapGerms (m.baseChange X.A) (τ w)) (u) :
    C.shift γ (tmulMaps σ τ u) = C.mapGerms ((TensorProduct.map l m).baseChange X.A) (tmulMaps σ τ u) := by
  change _ ∈ (C.shift γ).eqLocus (C.mapGerms _)
  induction u with
  | add u v a b => exact Set.mem_of_eq_of_mem ((tmulMaps σ τ).map_add u v) (Submodule.add_mem _ a b)
  | tmul v w =>
    exact Set.mem_of_eq_of_mem (tmulMaps_tmul σ τ v w) (LinearMap.mem_eqLocus.2 <|
      (shift_tmulGerms _ _ γ).trans ((tmulGerms_congr (a v) (b w)).trans (mapGerms_tmulGerms _ _ l m).symm))

theorem bind_add_eq {σ : X.A ⊗[k] V →ₗ[X.A] C.Germs (X.A ⊗[k] W)} {φ ψ c r r'} (a : C.bind σ φ = C.toGerms (c ⊗ₜ r)) (b : C.bind σ ψ = C.toGerms (c ⊗ₜ r')) :
    C.bind σ (φ + ψ) = C.toGerms (c ⊗ₜ (r + r')) :=
  ((C.bind σ).map_add φ ψ).trans ((congrArg₂ (· + ·) a b).trans ((C.toGerms.map_add ..).symm.trans (congrArg _ (tmul_add ..).symm)))

theorem bind_tmulGerms : C.bind ((tmulMaps σ τ).liftBaseChange X.A) (C.tmulGerms φ ψ) =
    C.tmulGerms (C.bind (σ.liftBaseChange X.A) φ) (C.bind (τ.liftBaseChange X.A) ψ) := by
  refine bind_mulGerms (fun m n => ?_) φ ψ
  induction m with
  | add _ _ a b => simp only [LinearMap.map_add, LinearMap.add_apply, a, b]
  | tmul a v => induction n with
    | add _ _ a b => simp only [LinearMap.map_add, a, b]
    | tmul b w =>
      simp only [constPairing_tmul, LinearMap.liftBaseChange_tmul]
      rw [LinearMap.map_smul₂, LinearMap.map_smul]
      exact mul_smul a b _

end RamanujanBound.Variety.Covering
