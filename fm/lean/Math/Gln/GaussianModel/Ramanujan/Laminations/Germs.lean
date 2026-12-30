import Gln.GaussianModel.Ramanujan.Laminations.SmallCoverings
import Gln.GaussianModel.Ramanujan.Variety.GradedModules

noncomputable section

namespace RamanujanBound.Variety

open TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} {Γ : Type} [Group Γ] {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N]
  [Module X.A N] [AddCommGroup P] [Module X.A P]

section
variable (X) (V : Type) [AddCommGroup V] [Module k V]

def constDeg (g : X.G) : Submodule k (X.A ⊗[k] V) := .map₂ (TensorProduct.mk k _ _) (X.deg g) ⊤

variable {X V} {g h : X.G}

theorem tmul_mem_constDeg {a : X.A} (ha : a ∈ X.deg g) (v : V) : a ⊗ₜ v ∈ X.constDeg V g := Submodule.apply_mem_map₂ _ ha trivial

@[elab_as_elim] theorem constDeg_induction {Q : X.A ⊗[k] V → Prop} {m} (hm : m ∈ X.constDeg V g) (tmul : ∀ a ∈ X.deg g, ∀ v, Q (a ⊗ₜ v))
    (add : ∀ m n, Q m → Q n → Q (m + n)) : Q m := by
  rw [constDeg, ← range_mapIncl] at hm
  obtain ⟨m, rfl⟩ := hm
  induction m with
  | tmul a v => exact tmul a a.2 v
  | add m n a b => rw [map_add]; exact add _ _ a b

theorem rTensor_proj {m} (hm : m ∈ X.constDeg V h) (g : X.G) : (X.O.proj g).rTensor V m = if h = g then m else 0 := by
  refine constDeg_induction hm (fun a ha v => ?_) fun m n a b => ?_
  · rw [LinearMap.rTensor_tmul, X.O.proj_eq_ite ha, ite_tmul]
  · rw [map_add, a, b, ite_add_ite, add_zero]

variable (X V) in
abbrev const : X.Mod where
  carrier := X.A ⊗[k] V
  deg := X.constDeg V
  internal := by
    refine isInternal_of_proj (Submodule.eq_top_iff'.2 fun m => ?_) fun g => ⟨((X.O.proj g).rTensor V).toAddMonoidHom, fun _ _ h => rTensor_proj h g⟩
    induction m with
    | add m n a b => exact add_mem a b
    | tmul a v =>
      induction a using X.O.induction with
      | mem g a ha => exact Submodule.mem_iSup_of_mem g (tmul_mem_constDeg ha v)
      | add m n a b => rw [add_tmul]; exact add_mem a b
  smul_mem ha hm := constDeg_induction hm (fun _ hb v => tmul_mem_constDeg (X.mul_mem ha hb) v) fun _ _ a b => by rw [smul_add]; exact add_mem a b

theorem baseChange_mem {V' : Type} [AddCommGroup V'] [Module k V'] (l : V →ₗ[k] V') {m} (hm : m ∈ X.constDeg V g) :
    l.baseChange X.A m ∈ X.constDeg V' g :=
  constDeg_induction hm (fun _ ha _ => tmul_mem_constDeg ha _) fun _ _ a b => by rw [map_add]; exact add_mem a b

instance (R : Type) [Ring R] [Algebra k R] : SetLike.GradedMonoid (X.constDeg R) where
  one_mem := tmul_mem_constDeg X.one_mem 1
  mul_mem _ _ _ _ hm hn := constDeg_induction hm
    (fun _ ha _ => constDeg_induction hn (fun _ hb _ => by rw [Algebra.TensorProduct.tmul_mul_tmul]; exact tmul_mem_constDeg (X.mul_mem ha hb) _)
      fun _ _ a b => by rw [mul_add]; exact add_mem a b)
    fun _ _ a b => by rw [add_mul]; exact add_mem a b

end

namespace Point

variable (x : X.Point) (J : Ideal X.A)

def forms : Submonoid X.A where
  carrier := {a | ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val = a}
  one_mem' := ⟨1, x.ideal.one_notMem, rfl⟩
  mul_mem' := by rintro _ _ ⟨s, a, rfl⟩ ⟨t, b, rfl⟩; exact ⟨s * t, x.isPrime.mul_notMem a b, rfl⟩

def Germ : Type := Localization x.forms ⧸ J.map (algebraMap X.A (Localization x.forms))

instance : CommRing (x.Germ J) := inferInstanceAs (CommRing (_ ⧸ _))

instance : Algebra X.A (x.Germ J) := inferInstanceAs (Algebra X.A (_ ⧸ _))

instance : Algebra k (x.Germ J) := inferInstanceAs (Algebra k (_ ⧸ _))

instance : IsScalarTower k X.A (x.Germ J) := .of_algebraMap_eq fun _ => rfl

end Point

namespace Covering

variable (C : X.Covering Γ)

abbrev Germs (M : Type) [AddCommGroup M] [Module X.A M] : Type := ∀ (x : X.Point) (n : ℕ), Γ → x.Germ (C.I ^ n) ⊗[X.A] M

def toGerms : M →ₗ[X.A] C.Germs M := .pi fun _ => .pi fun _ => .pi fun _ => TensorProduct.mk X.A _ M 1

@[simp] theorem toGerms_apply (m : M) (x n γ) : C.toGerms m x n γ = 1 ⊗ₜ m := rfl

def shift (δ : Γ) : C.Germs M →ₗ[X.A] C.Germs M := ⟨⟨fun φ x n γ => φ x n (δ * γ), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem shift_apply (δ : Γ) (φ : C.Germs M) (x n γ) : C.shift δ φ x n γ = φ x n (δ * γ) := rfl

@[simp] theorem shift_toGerms (δ : Γ) (m : M) : C.shift δ (C.toGerms m) = C.toGerms m := rfl

def germ (x : X.Point) (n : ℕ) (γ : Γ) : C.Germs M →ₗ[X.A] x.Germ (C.I ^ n) ⊗[X.A] M := ⟨⟨fun φ => φ x n γ, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem germ_apply (φ : C.Germs M) (x n γ) : C.germ x n γ φ = φ x n γ := rfl

def bind (σ : M →ₗ[X.A] C.Germs N) : C.Germs M →ₗ[X.A] C.Germs N :=
  .pi fun x => .pi fun n => .pi fun γ => ((C.germ x n γ ∘ₗ σ).liftBaseChange (x.Germ (C.I ^ n))).restrictScalars X.A ∘ₗ C.germ x n γ

theorem bind_apply (σ : M →ₗ[X.A] C.Germs N) (φ x n γ) : C.bind σ φ x n γ = (C.germ x n γ ∘ₗ σ).liftBaseChange (x.Germ (C.I ^ n)) (φ x n γ) := rfl

@[simp] theorem bind_toGerms (σ : M →ₗ[X.A] C.Germs N) (m : M) : C.bind σ (C.toGerms m) = σ m := by funext x n γ; simp [bind_apply]

def mapGerms (l : M →ₗ[X.A] N) : C.Germs M →ₗ[X.A] C.Germs N := .pi fun x => .pi fun n => .pi fun γ => l.lTensor _ ∘ₗ C.germ x n γ

theorem mapGerms_apply (l : M →ₗ[X.A] N) (φ x n γ) : C.mapGerms l φ x n γ = l.lTensor _ (φ x n γ) := rfl

@[simp] theorem mapGerms_toGerms (l : M →ₗ[X.A] N) (m : M) : C.mapGerms l (C.toGerms m) = C.toGerms (l m) := rfl

def Agree (y : X.Point) (n : ℕ) (γ : Γ) (φ ψ : C.Germs M) : Prop :=
  ∀ x ∈ C.Z, x ≤ y → ∀ m ≤ n, ∀ δ, δ * C.move x y = γ → φ x m δ = ψ x m δ

def formal (M : X.Mod) (g : X.G) : Submodule k (C.Germs M) where
  carrier := {φ | ∀ y n γ, ∃ s : X.Form, s.val ∉ y.ideal ∧ ∃ m ∈ M.deg (g + s.deg), C.Agree y n γ (s.val • φ) (C.toGerms m)}
  zero_mem' y _ _ := ⟨1, y.ideal.one_notMem, 0, zero_mem _, by simp [Agree]⟩
  add_mem' a b y n γ := by
    obtain ⟨s, hs, m, hm, e⟩ := a y n γ
    obtain ⟨t, ht, m', hm', e'⟩ := b y n γ
    refine ⟨s * t, y.isPrime.mul_notMem hs ht, t.val • m + s.val • m',
      add_mem (M.smul_mem' t.mem hm (by simp; abel)) (M.smul_mem' s.mem hm' (by simp; abel)), fun x z l i h δ d => ?_⟩
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, ← e x z l i h δ d, ← e' x z l i h δ d, Form.val_mul]
    module
  smul_mem' c φ a y n γ := by
    obtain ⟨s, hs, m, hm, e⟩ := a y n γ
    refine ⟨s, hs, c • m, Submodule.smul_mem _ c hm, fun x z l i h δ d => ?_⟩
    simp only [LinearMap.map_smul_of_tower, Pi.smul_apply, ← e x z l i h δ d]
    exact smul_comm ..

variable (M) in
def vanish (T : C.Piece) (J : Ideal X.A) : Submodule X.A (C.Germs M) :=
  ⨅ (x) (γ) (_ : (x, γ) ∈ T.pts) (n), (J • ⊤ : Submodule X.A _).comap (C.germ x n γ)

variable {C}

theorem mem_vanish {T : C.Piece} {J : Ideal X.A} {φ : C.Germs M} :
    φ ∈ C.vanish M T J ↔ ∀ x γ, (x, γ) ∈ T.pts → ∀ n, φ x n γ ∈ (J • ⊤ : Submodule X.A _) := by simp [vanish]

theorem toGerms_mem {M : X.Mod} {g : X.G} {m : M} (h : m ∈ M.deg g) : C.toGerms m ∈ C.formal M g :=
  fun y _ _ => ⟨1, y.ideal.one_notMem, m, by simpa, by simp [Agree]⟩

theorem bind_mem {M N : X.Mod} {g h : X.G} {σ : M →ₗ[X.A] C.Germs N} {φ} (hσ : ∀ l, ∀ m ∈ M.deg l, σ m ∈ C.formal N (l + h))
    (hφ : φ ∈ C.formal M g) : C.bind σ φ ∈ C.formal N (g + h) := fun y n γ => by
  obtain ⟨s, hs, m, hm, e⟩ := hφ y n γ
  obtain ⟨t, ht, m', hm', e'⟩ := hσ _ m hm y n γ
  refine ⟨t * s, y.isPrime.mul_notMem ht hs, m', by convert hm' using 2; simp; abel, fun x z l i h δ d => ?_⟩
  have := e x z l i h δ d
  simp only [← e' x z l i h δ d, Pi.smul_apply, Form.val_mul, mul_smul] at this ⊢
  rw [bind_apply, ← LinearMap.map_smul_of_tower, this]; simp

end Covering

end RamanujanBound.Variety
