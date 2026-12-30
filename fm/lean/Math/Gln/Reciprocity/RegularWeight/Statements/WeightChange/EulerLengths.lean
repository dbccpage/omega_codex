import Mathlib
section

noncomputable section
namespace ChangeOfWeight

def lgP {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M] : ℕ∞ :=
  Module.length (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl M)

structure LongExactSequence₂ (T : Type) [CommRing T] : Type 1 where
  X : ℕ → Type
  [ag : ∀ k, AddCommGroup (X k)]
  [md : ∀ k, Module T (X k)]
  f : ∀ k, X k →ₗ[T] X (k + 1)
  N : ℕ
  inj : Function.Injective (f 0)
  ex : ∀ k, LinearMap.range (f k) = LinearMap.ker (f (k + 1))
  zero : ∀ k, N ≤ k → Subsingleton (X k)
attribute [instance] LongExactSequence₂.ag LongExactSequence₂.md

abbrev Quo {T : Type} [CommRing T] (x : T) (M : Type) [AddCommGroup M] [Module T M] : Type :=
  M ⧸ (Ideal.span {x} • ⊤ : Submodule T M)
abbrev Tor {T : Type} [CommRing T] (x : T) (M : Type) [AddCommGroup M] [Module T M] : Type :=
  LinearMap.ker (LinearMap.lsmul T M x)

def alternatingLength {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (n : ℕ) (X : ℕ → Type) [∀ k, AddCommGroup (X k)]
    [∀ k, Module T (X k)] : ℤ :=
  ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * ((lgP 𝔭 (X k)).toNat : ℤ)

namespace T
def LongExactEulerVanishing : Prop := ∀ (T : Type) [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T),
  (∀ k, lgP 𝔭 (L.X k) < ⊤) → ∀ n, L.N ≤ n → alternatingLength 𝔭 n L.X = 0
def LongExactTwoOutOfThree : Prop := ∀ (T : Type) [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T) (r : ℕ), r < 3 →
  (∀ k, k % 3 ≠ r → lgP 𝔭 (L.X k) < ⊤) → ∀ k, lgP 𝔭 (L.X k) < ⊤
def HerbrandQuotientDimOne : Prop := ∀ (T : Type) [CommRing T] (I : Ideal T) (x : T) (𝔵 : Ideal T) [𝔵.IsPrime] (D : ℕ)
  (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)], IsNoetherianRing (T ⧸ I) → I ≤ 𝔵 → x ∈ 𝔵 →
  (∀ j, Module.Finite T (M j) ∧ ∀ a ∈ I, ∀ v : M j, a • v = 0) →
  (∀ j, lgP 𝔵 (Quo x (M j)) < ⊤ ∧ lgP 𝔵 (Tor x (M j)) < ⊤) →
  let q : ℤ := ∑ j ∈ Finset.range (D + 1), (-1 : ℤ) ^ j *
    (((lgP 𝔵 (Quo x (M j))).toNat : ℤ) - ((lgP 𝔵 (Tor x (M j))).toNat : ℤ))
  let Adm : Ideal T → Prop := fun P => P.IsPrime ∧ I ≤ P ∧ P ≤ 𝔵 ∧ x ∉ P ∧
    ∀ Q : Ideal T, Q.IsPrime → P ⊔ Ideal.span {x} ≤ Q → Q ≤ 𝔵 → Q = 𝔵
  (q ≠ 0 → ∃ (P : Ideal T) (hP : P.IsPrime), Adm P ∧ (∀ j, lgP P (M j) < ⊤) ∧
    alternatingLength P (D + 1) M ≠ 0) ∧
  ∀ (Z : Ideal T) (hZ : Z.IsPrime), Adm Z → (∀ j, lgP Z (M j) < ⊤) → alternatingLength Z (D + 1) M ≠ 0 →
    (∀ (P : Ideal T) (hP : P.IsPrime), Adm P → (∀ j, lgP P (M j) < ⊤) → alternatingLength P (D + 1) M ≠ 0 → P = Z) →
    q ≠ 0
end T

structure DeltaFunctor (T : Type) [CommRing T] (Ob : Type 1) : Type 1 where
  K : ℕ → Ob → Type
  [ag : ∀ j a, AddCommGroup (K j a)]
  [md : ∀ j a, Module T (K j a)]
  D : ℕ
  top : ∀ j a, D < j → Subsingleton (K j a)
  Ses : Ob → Ob → Ob → Prop
  existsLongExactSequence : ∀ a b c, Ses a b c → ∃ L : LongExactSequence₂ T, ∀ j, Nonempty (L.X (3 * j) ≃ₗ[T] K j a) ∧
    Nonempty (L.X (3 * j + 1) ≃ₗ[T] K j b) ∧ Nonempty (L.X (3 * j + 2) ≃ₗ[T] K j c)
  SesX : T → Ob → Ob → Prop
  longExact_of_sesMul : ∀ x a c, SesX x a c → ∃ L : LongExactSequence₂ T, ∀ j, ∃ (u : L.X (3 * j) ≃ₗ[T] K j a)
    (u' : L.X (3 * j + 1) ≃ₗ[T] K j a) (u'' : L.X (3 * j + 2) ≃ₗ[T] K j c),
      ∀ v, u' (L.f (3 * j) v) = x • u v
attribute [instance] DeltaFunctor.ag DeltaFunctor.md

section
variable {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob)
def DeltaFunctor.Fin (𝔭 : Ideal T) [𝔭.IsPrime] (a : Ob) : Prop := ∀ j, lgP 𝔭 (𝒦.K j a) < ⊤
def DeltaFunctor.chi (𝔭 : Ideal T) [𝔭.IsPrime] (a : Ob) : ℤ := alternatingLength 𝔭 (𝒦.D + 1) fun j => 𝒦.K j a
def DeltaFunctor.Van (𝔭 : Ideal T) [𝔭.IsPrime] (a : Ob) : Prop := ∀ j, lgP 𝔭 (𝒦.K j a) = 0
end

namespace T
def EulerLengthAdditivity : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (𝔭 : Ideal T) [𝔭.IsPrime] (a b c : Ob),
  𝒦.Ses a b c → ((𝒦.Fin 𝔭 a → 𝒦.Fin 𝔭 c → 𝒦.Fin 𝔭 b) ∧ (𝒦.Fin 𝔭 a → 𝒦.Fin 𝔭 b → 𝒦.Fin 𝔭 c) ∧
    (𝒦.Fin 𝔭 b → 𝒦.Fin 𝔭 c → 𝒦.Fin 𝔭 a)) ∧
  (𝒦.Fin 𝔭 a → 𝒦.Fin 𝔭 b → 𝒦.Fin 𝔭 c → 𝒦.chi 𝔭 b = 𝒦.chi 𝔭 a + 𝒦.chi 𝔭 c)
def DeltaFunctorVanishing : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (𝔭 : Ideal T) [𝔭.IsPrime] (a b c : Ob),
  (𝒦.Van 𝔭 a → 𝒦.Fin 𝔭 a ∧ 𝒦.chi 𝔭 a = 0) ∧
  (𝒦.Ses a b c → (𝒦.Van 𝔭 a → 𝒦.Van 𝔭 c → 𝒦.Van 𝔭 b) ∧ (𝒦.Van 𝔭 a → 𝒦.Van 𝔭 b → 𝒦.Van 𝔭 c) ∧
    (𝒦.Van 𝔭 b → 𝒦.Van 𝔭 c → 𝒦.Van 𝔭 a))
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

structure NonnegCochainComplex (R : Type) [CommRing R] : Type 1 where
  X : ℕ → Type
  [ag : ∀ j, AddCommGroup (X j)]
  [md : ∀ j, Module R (X j)]
  d : ∀ j, X j →ₗ[R] X (j + 1)
  dd : ∀ j v, d (j + 1) (d j v) = 0
attribute [instance] NonnegCochainComplex.ag NonnegCochainComplex.md

section
variable {R : Type} [CommRing R]
def NonnegCochainComplex.B (C : NonnegCochainComplex R) : ∀ j, Submodule R (C.X j)
  | 0 => ⊥
  | j + 1 => LinearMap.range (C.d j)
abbrev NonnegCochainComplex.H (C : NonnegCochainComplex R) (j : ℕ) : Type :=
  LinearMap.ker (C.d j) ⧸ (C.B j).submoduleOf (LinearMap.ker (C.d j))
structure NonnegCochainMap (C C' : NonnegCochainComplex R) : Type where
  f : ∀ j, C.X j →ₗ[R] C'.X j
  comm : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)
def NonnegCochainComplex.shX (C : NonnegCochainComplex R) : ℕ → Type
  | 0 => PUnit
  | j + 1 => C.X j
instance NonnegCochainComplex.shiftAddCommGroup (C : NonnegCochainComplex R) : ∀ j, AddCommGroup (C.shX j)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | j + 1 => inferInstanceAs (AddCommGroup (C.X j))
instance NonnegCochainComplex.shiftModule (C : NonnegCochainComplex R) : ∀ j, Module R (C.shX j)
  | 0 => inferInstanceAs (Module R PUnit)
  | j + 1 => inferInstanceAs (Module R (C.X j))
def NonnegCochainComplex.shD (C : NonnegCochainComplex R) : ∀ j, C.shX j →ₗ[R] C.shX (j + 1)
  | 0 => 0
  | j + 1 => -(C.d j)
def NonnegCochainComplex.shPhi (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (j : ℕ) : C.X j →ₗ[R] C.shX (j + 1) := φ.f j
def NonnegCochainComplex.cone (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) : NonnegCochainComplex R where
  X j := C.X j × C.shX j
  md j := by exact Prod.instModule
  d j := LinearMap.prod ((C.d j).comp (LinearMap.fst R _ _))
    ((C.shPhi φ j).comp (LinearMap.fst R _ _) + (C.shD j).comp (LinearMap.snd R _ _))
  dd := by
    intro j v
    obtain ⟨a, b⟩ := v
    refine Prod.ext ?_ ?_
    · exact C.dd j a
    · cases j with
      | zero =>
        have h0 : C.shD 0 b = 0 := rfl
        show φ.f 1 (C.d 0 a) + -(C.d 0) (C.shPhi φ 0 a + C.shD 0 b) = 0
        rw [h0, add_zero]
        show φ.f 1 (C.d 0 a) + -(C.d 0 (φ.f 0 a)) = 0
        simp [φ.comm]
      | succ k =>
        show φ.f (k + 2) (C.d (k + 1) a) + -(C.d (k + 1)) (φ.f (k + 1) a + -(C.d k) b) = 0
        simp [φ.comm]
        exact C.dd k b

def NonnegCochainMap.cocycleMap₃ {C C' : NonnegCochainComplex R} (f : NonnegCochainMap C C') (j : ℕ) :
    LinearMap.ker (C.d j) →ₗ[R] LinearMap.ker (C'.d j) :=
  (f.f j).restrict (fun v hv => by
    simp only [LinearMap.mem_ker] at hv ⊢
    rw [← f.comm, hv, map_zero])
def NonnegCochainMap.hmap {C C' : NonnegCochainComplex R} (f : NonnegCochainMap C C') (j : ℕ) : C.H j →ₗ[R] C'.H j :=
  Submodule.mapQ _ _ (f.cocycleMap₃ j) (by
    intro x hx
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    cases j with
    | zero =>
      simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx ⊢
      simp [NonnegCochainMap.cocycleMap₃, hx]
    | succ j =>
      simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hx ⊢
      obtain ⟨y, hy⟩ := hx
      exact ⟨f.f j y, by simp [NonnegCochainMap.cocycleMap₃, ← hy, f.comm]⟩)
def NonnegCochainMap.comp {C C' C'' : NonnegCochainComplex R} (g : NonnegCochainMap C' C'') (f : NonnegCochainMap C C') : NonnegCochainMap C C'' where
  f j := (g.f j).comp (f.f j)
  comm j v := by simp [f.comm, g.comm]
def NonnegCochainMap.shF {C C' : NonnegCochainComplex R} (f : NonnegCochainMap C C') : ∀ j, C.shX j →ₗ[R] C'.shX j
  | 0 => 0
  | j + 1 => f.f j
def NonnegCochainMap.coneMap {C C' : NonnegCochainComplex R} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (f : NonnegCochainMap C C')
    (h : ∀ j v, f.f j (φ.f j v) = φ'.f j (f.f j v)) : NonnegCochainMap (C.cone φ) (C'.cone φ') where
  f j := LinearMap.prodMap (f.f j) (f.shF j)
  comm := by
    intro j v
    obtain ⟨a, b⟩ := v
    refine Prod.ext ?_ ?_
    · exact f.comm j a
    · cases j with
      | zero =>
        have h0 : C.shD 0 b = 0 := rfl
        have h1 : C'.shD 0 (f.shF 0 b) = 0 := rfl
        show f.shF 1 (C.shPhi φ 0 a + C.shD 0 b) = C'.shPhi φ' 0 (f.f 0 a) + C'.shD 0 (f.shF 0 b)
        rw [h0, h1, add_zero, add_zero]
        exact h 0 a
      | succ k =>
        show f.f (k + 1) (φ.f (k + 1) a + -(C.d k) b) = φ'.f (k + 1) (f.f (k + 1) a) + -(C'.d k) (f.f k b)
        simp only [map_add, map_neg, h]
        rw [f.comm k b]
end

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

structure FiniteCoefficientModule (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] : Type 1 where
  X : Type
  [ag : AddCommGroup X]
  [md : Module A X]
  fin : Finite X
  act : Δ →* Module.End A X
attribute [instance] FiniteCoefficientModule.ag FiniteCoefficientModule.md

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]
def FiniteCoefficientModule.Hom (a b : FiniteCoefficientModule A Δ) : Type := {f : a.X →ₗ[A] b.X // ∀ δ v, f (a.act δ v) = b.act δ (f v)}
def FiniteCoefficientModule.Hom.comp {a b c : FiniteCoefficientModule A Δ} (g : FiniteCoefficientModule.Hom b c) (f : FiniteCoefficientModule.Hom a b) : FiniteCoefficientModule.Hom a c :=
  ⟨g.1.comp f.1, fun δ v => by simp [f.2, g.2]⟩
def FiniteCoefficientModule.Hom.add {a b : FiniteCoefficientModule A Δ} (f g : FiniteCoefficientModule.Hom a b) : FiniteCoefficientModule.Hom a b :=
  ⟨f.1 + g.1, fun δ v => by rw [LinearMap.add_apply, LinearMap.add_apply, f.2, g.2, map_add]⟩
def FiniteCoefficientModule.smulHom₂ (a : FiniteCoefficientModule A Δ) (x : A) : FiniteCoefficientModule.Hom a a :=
  ⟨x • LinearMap.id, fun δ v => by rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.id_apply, LinearMap.map_smul]⟩
def FiniteCoefficientModule.IsShortExact₂ {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) : Prop :=
  Function.Injective f.1 ∧ Function.Surjective g.1 ∧ LinearMap.range f.1 = LinearMap.ker g.1
end

structure PatchedFunctor (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ) :
    Type 2 where
  H : ℕ → Type
  [cr : ∀ n, CommRing (H n)]
  s : ∀ n, A →+* H n
  H0 : ∀ n, Subring (H n)
  s0 : ∀ n x, s n x ∈ H0 n
  ut : ∀ n, Tp → H n
  cls : Δ → Tp
  I : Ideal A
  κ : ℕ → ℕ
  lim : Filter.Tendsto κ (U : Filter ℕ) Filter.atTop
  nil : ∀ a : FiniteCoefficientModule A Δ, ∃ k, (I ^ k • ⊤ : Submodule A a.X) = ⊥
  D : ∀ n, FiniteCoefficientModule A Δ → NonnegCochainComplex (H n)
  map : ∀ n {a b : FiniteCoefficientModule A Δ}, FiniteCoefficientModule.Hom a b → NonnegCochainMap (D n a) (D n b)
  map_comp : ∀ n {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) j v, (I ^ κ n • ⊤ : Submodule A a.X) = ⊥ → (I ^ κ n • ⊤ : Submodule A b.X) = ⊥ → (I ^ κ n • ⊤ : Submodule A c.X) = ⊥ → 
    (map n (g.comp f)).f j v = (map n g).f j ((map n f).f j v)
  map_add : ∀ n {a b : FiniteCoefficientModule A Δ} (f g : FiniteCoefficientModule.Hom a b) j v, (I ^ κ n • ⊤ : Submodule A a.X) = ⊥ → (I ^ κ n • ⊤ : Submodule A b.X) = ⊥ → 
    (map n (f.add g)).f j v = (map n f).f j v + (map n g).f j v
  map_smul : ∀ n (a : FiniteCoefficientModule A Δ) (x : A) j v, (I ^ κ n • ⊤ : Submodule A a.X) = ⊥ → 
    (map n (FiniteCoefficientModule.smulHom₂ a x)).f j v = s n x • v
  exact : ∀ n {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c), (I ^ κ n • ⊤ : Submodule A a.X) = ⊥ → (I ^ κ n • ⊤ : Submodule A b.X) = ⊥ → (I ^ κ n • ⊤ : Submodule A c.X) = ⊥ → FiniteCoefficientModule.IsShortExact₂ f g → ∀ j,
    Function.Injective ((map n f).f j) ∧ Function.Surjective ((map n g).f j) ∧
    LinearMap.range ((map n f).f j) = LinearMap.ker ((map n g).f j)
  Gp : Type
  [gp : Group Gp]
  emb : Δ →* Gp
  IwG : Subgroup Gp
  iwahori_emb_mem : ∀ k, cls k = 1 → emb k ∈ IwG
  iwahori_surjective : ∀ g ∈ IwG, ∃ k, cls k = 1 ∧ emb k = g
  hk : ∀ n (a b : FiniteCoefficientModule A Δ) (ψ : Gp → (a.X →ₗ[A] b.X)), (∀ k k' g, cls k = 1 → cls k' = 1 →
    ψ (emb k * g * emb k') = (b.act k).comp ((ψ g).comp (a.act k'))) →
    {x : Gp ⧸ IwG | ψ x.out ≠ 0}.Finite → ∀ j, (D n a).X j →+ (D n b).X j
  hecke_comm_differential : ∀ n a b ψ h hf j v, hk n a b ψ h hf (j + 1) ((D n a).d j v) = (D n b).d j (hk n a b ψ h hf j v)
  hk_lin : ∀ n a b ψ h hf j (x : H0 n) v, hk n a b ψ h hf j ((x : H n) • v) = (x : H n) • hk n a b ψ h hf j v
  patchedHeckeKernelAction : ∀ n a t (ψ : Gp → Module.End A a.X) h hf, (∀ δ, cls δ = t → ψ (emb δ) = a.act δ) →
    (∀ g, (∀ δ, cls δ = t → emb δ ≠ g) → ψ g = 0) → ∀ j v, hk n a a ψ h hf j v = ut n t • v
  hk_add : ∀ n a b (ψ ψ' : Gp → (a.X →ₗ[A] b.X)) h hf h' hf' h'' hf'' j v,
    hk n a b (ψ + ψ') h'' hf'' j v = hk n a b ψ h hf j v + hk n a b ψ' h' hf' j v
  hk_smul : ∀ n a b (ψ : Gp → (a.X →ₗ[A] b.X)) h hf (c : A) h' hf' j v,
    hk n a b (c • ψ) h' hf' j v = s n c • hk n a b ψ h hf j v
  hecke_natural : ∀ n a b c (f : FiniteCoefficientModule.Hom b c) (ψ : Gp → (a.X →ₗ[A] b.X)) h hf h' hf' j v,
    hk n a c (fun g => f.1.comp (ψ g)) h' hf' j v = (map n f).f j (hk n a b ψ h hf j v)
  hecke_naturality_source : ∀ n a b c (f : FiniteCoefficientModule.Hom a b) (ψ : Gp → (b.X →ₗ[A] c.X)) h hf h' hf' j v,
    hk n a c (fun g => (ψ g).comp f.1) h' hf' j v = hk n b c ψ h hf j ((map n f).f j v)
  hk_conv : ∀ n (a b c : FiniteCoefficientModule A Δ) (ψ₁ : Gp → (b.X →ₗ[A] c.X)) (ψ₂ : Gp → (a.X →ₗ[A] b.X))
    (χ : Gp → (a.X →ₗ[A] c.X)) h₁ f₁ h₂ f₂ h₃ f₃,
    (∀ g, χ g = ∑ᶠ x : Gp ⧸ IwG, (ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * g))) → ∀ j v,
    hk n a c χ h₃ f₃ j v = hk n b c ψ₁ h₁ f₁ j (hk n a b ψ₂ h₂ f₂ j v)
  gen : ∀ n, Algebra.adjoin (H0 n) (Set.range (ut n)) = ⊤
  TopDegree : ℕ
  top : ∀ n (a : FiniteCoefficientModule A Δ) j, (I ^ κ n • ⊤ : Submodule A a.X) = ⊥ → TopDegree < j → Subsingleton ((D n a).H j)
  bnd : ∀ a : FiniteCoefficientModule A Δ, ∃ c : ℕ → ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ j, Finite ((D n a).H j) ∧
    Nat.card ((D n a).H j) ≤ c j
attribute [instance] PatchedFunctor.cr PatchedFunctor.gp

def UPz (U : Ultrafilter ℕ) (H : ℕ → Type) [∀ n, CommRing (H n)] (X : ℕ → Type) [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] : Submodule (∀ n, H n) (∀ n, X n) where
  carrier := {x | ∀ᶠ n in (U : Filter ℕ), x n = 0}
  add_mem' := fun ha hb => by filter_upwards [ha, hb] with n h1 h2; simp [h1, h2]
  zero_mem' := by simp
  smul_mem' := fun c x hx => by filter_upwards [hx] with n h; simp [h]
abbrev UPr (U : Ultrafilter ℕ) (H : ℕ → Type) [∀ n, CommRing (H n)] (X : ℕ → Type) [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] : Type := (∀ n, X n) ⧸ UPz U H X

structure ProfiniteCoefficientModule (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] : Type 1 where
  X : Type
  [ag : AddCommGroup X]
  [md : Module A X]
  act : Δ →* Module.End A X
  F : ℕ → Submodule A X
  anti : Antitone F
  stab : ∀ i δ, ∀ v ∈ F i, act δ v ∈ F i
  fin : ∀ i, Finite (X ⧸ F i)
attribute [instance] ProfiniteCoefficientModule.ag ProfiniteCoefficientModule.md

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]
def ProfiniteCoefficientModule.quotientAction₄ (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : Δ →* Module.End A (M.X ⧸ M.F i) where
  toFun δ := Submodule.mapQ _ _ (M.act δ) fun v hv => M.stab i δ v hv
  map_one' := by ext v; simp
  map_mul' δ δ' := by ext v; simp
def ProfiniteCoefficientModule.q (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : FiniteCoefficientModule A Δ where
  X := M.X ⧸ M.F i
  fin := M.fin i
  act := M.quotientAction₄ i
def ProfiniteCoefficientModule.tr (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : FiniteCoefficientModule.Hom (M.q (i + 1)) (M.q i) :=
  ⟨Submodule.factor (M.anti (Nat.le_succ i)), fun δ v => by
    induction v using Submodule.Quotient.induction_on; rfl⟩
def ProfiniteCoefficientModule.Hom (M N : ProfiniteCoefficientModule A Δ) : Type :=
  {f : M.X →ₗ[A] N.X // (∀ δ v, f (M.act δ v) = N.act δ (f v)) ∧ ∀ i, ∃ k, ∀ v ∈ M.F k, f v ∈ N.F i}
def ProfiniteCoefficientModule.Ses {M N P : ProfiniteCoefficientModule A Δ} (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) : Prop :=
  Function.Injective f.1 ∧ Function.Surjective g.1 ∧ LinearMap.range f.1 = LinearMap.ker g.1 ∧
  (∀ i, ∃ k, ∀ v, f.1 v ∈ N.F k → v ∈ M.F i) ∧ ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} {U : Ultrafilter ℕ}


def piMap {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)] (g : ∀ n, X n →ₗ[H n] Y n) :
    (∀ n, X n) →ₗ[∀ n, H n] (∀ n, Y n) where
  toFun x n := g n (x n)
  map_add' x y := funext fun n => (g n).map_add (x n) (y n)
  map_smul' c x := funext fun n => (g n).map_smul (c n) (x n)
def upMap (U : Ultrafilter ℕ) {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)] (g : ∀ n, X n →ₗ[H n] Y n) :
    UPr U H X →ₗ[∀ n, H n] UPr U H Y :=
  Submodule.mapQ _ _ (piMap g) fun x hx => by
    change ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0
    have hx' : ∀ᶠ n in (U : Filter ℕ), x n = 0 := hx
    filter_upwards [hx'] with n h
    simp [h]

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
def PatchedFunctor.phi (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) : NonnegCochainMap (𝔇.D n a) (𝔇.D n a) where
  f j := (𝔇.ut n t - 𝔇.s n u) • LinearMap.id
  comm j v := by simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul]
abbrev PatchedFunctor.FiniteSlopeCohomology (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) (j : ℕ) : Type :=
  ((𝔇.D n a).cone (𝔇.phi n t u a)).H j
abbrev PatchedFunctor.FiniteSlopeUltraproduct (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) (j : ℕ) : Type :=
  UPr U 𝔇.H fun n => 𝔇.FiniteSlopeCohomology n t u a j
def PatchedFunctor.inducedConeMap (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) :
    NonnegCochainMap ((𝔇.D n a).cone (𝔇.phi n t u a)) ((𝔇.D n b).cone (𝔇.phi n t u b)) :=
  NonnegCochainMap.coneMap (𝔇.map n f) fun j v => by
    show (𝔇.map n f).f j ((𝔇.ut n t - 𝔇.s n u) • v) = (𝔇.ut n t - 𝔇.s n u) • (𝔇.map n f).f j v
    exact LinearMap.map_smul _ _ _
def PatchedFunctor.UltraproductFiniteSlopeMap (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) :
    𝔇.FiniteSlopeUltraproduct t u a j →ₗ[∀ n, 𝔇.H n] 𝔇.FiniteSlopeUltraproduct t u b j :=
  upMap U fun n => (𝔇.inducedConeMap n t u f).hmap j
def PatchedFunctor.FiniteQuotientLimit (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) :
    Submodule (∀ n, 𝔇.H n) (∀ i, 𝔇.FiniteSlopeUltraproduct t u (M.q i) j) where
  carrier := {x | ∀ i, 𝔇.UltraproductFiniteSlopeMap t u (M.tr i) j (x (i + 1)) = x i}
  add_mem' hx hy i := by simp [hx i, hy i]
  zero_mem' i := by simp
  smul_mem' c x hx i := by simp [hx i]
end
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
abbrev PatchedFunctor.Tr (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) : Type := Localization.Away ((p : ℕ) : ∀ n, 𝔇.H n)
def PatchedFunctor.alg (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) : A →+* 𝔇.Tr p :=
  (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (Pi.ringHom fun n => 𝔇.s n)
def PatchedFunctor.utT (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (t : Tp) : 𝔇.Tr p :=
  algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => 𝔇.ut n t
def IsFiniteAfterInvertingP {T : Type} [CommRing T] (α : A →+* T) (p : ℕ) (K : Type) [AddCommGroup K] [Module T K] : Prop :=
  ∃ s : Finset K, ∀ x : K, ∃ (N : ℕ) (c : K → A), ((p : T) ^ N) • x = ∑ y ∈ s, α (c y) • y
def SmallSl (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (N : ProfiniteCoefficientModule A Δ) : Prop :=
  (∃ (ϖ : A) (a h e : ℕ) (ψ : 𝔇.Gp → Module.End A N.X), h < a ∧
    (∀ k g k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → ψ (𝔇.emb k * g * 𝔇.emb k') = N.act k * ψ g * N.act k') ∧
    (∀ g, ψ g ≠ 0 → ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g) ∧ {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite ∧
    (∀ δ, 𝔇.cls δ = t → ∀ x, N.act δ x = ϖ ^ a • ψ (𝔇.emb δ) x) ∧ (∀ i g, ∀ x ∈ N.F i, ψ g x ∈ N.F i) ∧
    (∃ v : Aˣ, u = ϖ ^ h * v) ∧ (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) ∧
    (∀ i, ∃ m : ℕ, ∀ x, ((p : ℕ) : A) ^ m • x ∈ N.F i)) ∨
  (∃ (ϖ : A) (k h e : ℕ), (h = 0 ∨ 0 < e) ∧ (∃ v : Aˣ, u = ϖ ^ h * v) ∧ (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) ∧
    ∀ δ x, 𝔇.cls δ = t → ((p : ℕ) : A) ^ k • N.act δ x = 0)
def ProfiniteCoefficientModule.ShortExactExists (M N P : ProfiniteCoefficientModule A Δ) : Prop := ∃ (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P), ProfiniteCoefficientModule.Ses f g
def ProfiniteCoefficientModule.IsCokernelOfSmul (x : A) (M P : ProfiniteCoefficientModule A Δ) : Prop :=
  ∃ g : ProfiniteCoefficientModule.Hom M P, ProfiniteCoefficientModule.Ses ⟨x • LinearMap.id, fun δ v => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
      LinearMap.map_smul], fun i => ⟨i, fun v hv => Submodule.smul_mem _ x hv⟩⟩ g
end

namespace T
def PatchedFiniteSlopeDeltaFunctor : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ), p.Prime →
  ∃ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ), 𝒦.D = 𝔇.TopDegree + 1 ∧
    (∀ a b c, 𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) ∧
    (∀ (x : A) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → 𝒦.SesX (𝔇.alg p x) a c) ∧
    (∀ N, SmallSl 𝔇 t u p N → ∀ j, Subsingleton (𝒦.K j N)) ∧
    (∀ N N₀ N₁, ProfiniteCoefficientModule.ShortExactExists N₁ N N₀ → SmallSl 𝔇 t u p N₁ → (∃ i, N₀.F i = ⊥) → ∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j N)) ∧
    ∀ (M : ProfiniteCoefficientModule A Δ) (i : ℕ), M.F i = ⊥ → ∀ j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (𝔇.FiniteSlopeUltraproduct t u (M.q i) j))
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

structure ModuleInverseSystem (R : Type) [CommRing R] (J : Type) [Preorder J] : Type 1 where
  X : J → Type
  [ag : ∀ i, AddCommGroup (X i)]
  [md : ∀ i, Module R (X i)]
  m : ∀ i j, i ≤ j → X i →ₗ[R] X j
  m_id : ∀ i v, m i i le_rfl v = v
  m_comp : ∀ i j k (h1 : i ≤ j) (h2 : j ≤ k) v, m j k h2 (m i j h1 v) = m i k (h1.trans h2) v
attribute [instance] ModuleInverseSystem.ag ModuleInverseSystem.md

section
variable {R : Type} [CommRing R] {J : Type} [Preorder J]

def ModuleInverseSystem.lim (S : ModuleInverseSystem R J) : Submodule R (∀ i, S.X i) where
  carrier := {x | ∀ i j (h : i ≤ j), S.m i j h (x i) = x j}
  add_mem' := fun {x y} hx hy i j h => by
    simp only [Pi.add_apply, map_add, hx i j h, hy i j h]
  zero_mem' := fun i j h => by simp
  smul_mem' := fun c x hx i j h => by simp only [Pi.smul_apply, map_smul, hx i j h]

structure ModuleInverseSystem.Hom (S S' : ModuleInverseSystem R J) : Type where
  f : ∀ i, S.X i →ₗ[R] S'.X i
  comm : ∀ i j (h : i ≤ j) v, f j (S.m i j h v) = S'.m i j h (f i v)

def ModuleInverseSystem.Hom.lmap {S S' : ModuleInverseSystem R J} (φ : S.Hom S') : S.lim →ₗ[R] S'.lim where
  toFun x := ⟨fun i => φ.f i (x.1 i), fun i j h => by rw [← φ.comm, x.2 i j h]⟩
  map_add' x y := Subtype.ext (funext fun i => by simp)
  map_smul' c x := Subtype.ext (funext fun i => by simp)

def ModuleInverseSystem.comp {I : Type} [Preorder I] (S : ModuleInverseSystem R J) (σ : I → J) (hσ : Monotone σ) : ModuleInverseSystem R I where
  X i := S.X (σ i)
  m i j h := S.m (σ i) (σ j) (hσ h)
  m_id i v := S.m_id (σ i) v
  m_comp i j k h1 h2 v := S.m_comp _ _ _ _ _ v

def ModuleInverseSystem.restr {I : Type} [Preorder I] (S : ModuleInverseSystem R J) (σ : I → J) (hσ : Monotone σ) :
    S.lim →ₗ[R] (S.comp σ hσ).lim where
  toFun x := ⟨fun i => x.1 (σ i), fun i j h => x.2 (σ i) (σ j) (hσ h)⟩
  map_add' x y := rfl
  map_smul' c x := rfl

def ModuleInverseSystem.ev (S : ModuleInverseSystem R J) (j : J) : S.lim →ₗ[R] S.X j := (LinearMap.proj j).comp S.lim.subtype
end

def piL {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)]
    (g : ∀ n, X n →ₗ[H n] Y n) : (∀ n, X n) →ₗ[∀ n, H n] (∀ n, Y n) where
  toFun x n := g n (x n)
  map_add' x y := funext fun n => by simp
  map_smul' c x := funext fun n => by simp

def upMap (U : Ultrafilter ℕ) {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)]
    (g : ∀ n, X n →ₗ[H n] Y n) : UPr U H X →ₗ[∀ n, H n] UPr U H Y :=
  Submodule.mapQ _ _ (piL g) fun x hx => by
    show ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0
    filter_upwards [hx] with n h
    simp [h]

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

def finiteSlopeLevelMap (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) :
    𝔇.FiniteSlopeCohomology n t u a j →ₗ[𝔇.H n] 𝔇.FiniteSlopeCohomology n t u b j :=
  (NonnegCochainMap.coneMap (φ := 𝔇.phi n t u a) (φ' := 𝔇.phi n t u b) (𝔇.map n f) (fun j v => by
    simp only [PatchedFunctor.phi, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul])).hmap j

def finiteSlopeUltraproductMap (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) :
    𝔇.FiniteSlopeUltraproduct t u a j →ₗ[∀ n, 𝔇.H n] 𝔇.FiniteSlopeUltraproduct t u b j :=
  upMap U fun n => finiteSlopeLevelMap 𝔇 n t u f j

abbrev OpenStableSubmodule (M : ProfiniteCoefficientModule A Δ) : Type :=
  {W : Submodule A M.X // (∃ i, M.F i ≤ W) ∧ ∀ δ, ∀ v ∈ W, M.act δ v ∈ W}

def openQuotientAction (M : ProfiniteCoefficientModule A Δ) (W : OpenStableSubmodule M) : Δ →* Module.End A (M.X ⧸ W.1) where
  toFun δ := Submodule.mapQ _ _ (M.act δ) fun v hv => W.2.2 δ v hv
  map_one' := by ext v; simp
  map_mul' δ δ' := by ext v; simp

def finiteQuotientModule (M : ProfiniteCoefficientModule A Δ) (W : OpenStableSubmodule M) : FiniteCoefficientModule A Δ where
  X := M.X ⧸ W.1
  fin := by
    obtain ⟨i, hi⟩ := W.2.1
    haveI := M.fin i
    refine Finite.of_surjective (Submodule.factor hi) fun y => ?_
    induction y using Submodule.Quotient.induction_on with
    | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩
  act := openQuotientAction M W

def qHom (M : ProfiniteCoefficientModule A Δ) {W W' : OpenStableSubmodule M} (h : W ≤ W') : FiniteCoefficientModule.Hom (finiteQuotientModule M W) (finiteQuotientModule M W') :=
  ⟨Submodule.factor (show W.1 ≤ W'.1 from h), fun δ v => by
    induction v using Submodule.Quotient.induction_on; rfl⟩

def klSub (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) :
    Submodule (∀ n, 𝔇.H n) (∀ W : OpenStableSubmodule M, 𝔇.FiniteSlopeUltraproduct t u (finiteQuotientModule M W) j) where
  carrier := {x | ∀ W W' (h : W ≤ W'), finiteSlopeUltraproductMap 𝔇 t u (qHom M h) j (x W) = x W'}
  add_mem' := fun {x y} hx hy W W' h => by
    simp only [Pi.add_apply, map_add, hx W W' h, hy W W' h]
  zero_mem' := fun W W' h => by simp
  smul_mem' := fun c x hx W W' h => by simp only [Pi.smul_apply, map_smul, hx W W' h]

def plainUltraproductMap (𝔇 : PatchedFunctor A Δ Tp U) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) :
    UPr U 𝔇.H (fun n => (𝔇.D n a).H j) →ₗ[∀ n, 𝔇.H n] UPr U 𝔇.H (fun n => (𝔇.D n b).H j) :=
  upMap U fun n => (𝔇.map n f).hmap j

def klSub0 (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) :
    Submodule (∀ n, 𝔇.H n) (∀ W : OpenStableSubmodule M, UPr U 𝔇.H (fun n => (𝔇.D n (finiteQuotientModule M W)).H j)) where
  carrier := {x | ∀ W W' (h : W ≤ W'), plainUltraproductMap 𝔇 (qHom M h) j (x W) = x W'}
  add_mem' := fun {x y} hx hy W W' h => by
    simp only [Pi.add_apply, map_add, hx W W' h, hy W W' h]
  zero_mem' := fun W W' h => by simp
  smul_mem' := fun c x hx W W' h => by simp only [Pi.smul_apply, map_smul, hx W W' h]

abbrev PlainCohomologyLimit (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : Type := klSub0 𝔇 M j

abbrev FiniteSlopeCohomologyLimit (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : Type := klSub 𝔇 t u M j
end

namespace T
def Snake : Prop := ∀ (R : Type) [CommRing R], ∃ δ : ∀ {C₁ C₂ C₃ : NonnegCochainComplex R}, NonnegCochainMap C₁ C₂ → NonnegCochainMap C₂ C₃ →
    ∀ j, C₃.H j →ₗ[R] C₁.H (j + 1),
  (∀ (C₁ C₂ C₃ : NonnegCochainComplex R) (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃), (∀ j, Function.Injective (f.f j) ∧
      Function.Surjective (g.f j) ∧ LinearMap.range (f.f j) = LinearMap.ker (g.f j)) →
    Function.Injective (f.hmap 0) ∧ ∀ j, LinearMap.range (f.hmap j) = LinearMap.ker (g.hmap j) ∧
      LinearMap.range (g.hmap j) = LinearMap.ker (δ f g j) ∧
      LinearMap.range (δ f g j) = LinearMap.ker (f.hmap (j + 1))) ∧
  ∀ (C₁ C₂ C₃ C₁' C₂' C₃' : NonnegCochainComplex R) (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃) (f' : NonnegCochainMap C₁' C₂')
    (g' : NonnegCochainMap C₂' C₃') (h₁ : NonnegCochainMap C₁ C₁') (h₂ : NonnegCochainMap C₂ C₂') (h₃ : NonnegCochainMap C₃ C₃'),
    (∀ j, Function.Injective (f.f j) ∧ Function.Surjective (g.f j) ∧ LinearMap.range (f.f j) = LinearMap.ker (g.f j)) →
    (∀ j, Function.Injective (f'.f j) ∧ Function.Surjective (g'.f j) ∧
      LinearMap.range (f'.f j) = LinearMap.ker (g'.f j)) →
    (∀ j v, h₂.f j (f.f j v) = f'.f j (h₁.f j v)) → (∀ j v, h₃.f j (g.f j v) = g'.f j (h₂.f j v)) →
    ∀ j v, δ f' g' j (h₃.hmap j v) = h₁.hmap (j + 1) (δ f g j v)
def LimEx : Prop := ∀ (R : Type) [CommRing R] (J : Type) [Preorder J], Nonempty J →
  (∀ a b : J, ∃ c, c ≤ a ∧ c ≤ b) → ∀ (X Y Z : ModuleInverseSystem R J) (α : X.Hom Y) (β : Y.Hom Z), (∀ i, Finite (X.X i)) →
  (∀ i, LinearMap.range (α.f i) = LinearMap.ker (β.f i)) → LinearMap.range α.lmap = LinearMap.ker β.lmap
def LimCof : Prop := ∀ (R : Type) [CommRing R] (I J : Type) [Preorder I] [Preorder J] (X : ModuleInverseSystem R J)
  (σ : I → J) (hσ : Monotone σ), (∀ a b : I, ∃ c, c ≤ a ∧ c ≤ b) → (∀ j, ∃ i, σ i ≤ j) →
  Function.Bijective (X.restr σ hσ)
end T

end Pk
end ChangeOfWeight
end
end
