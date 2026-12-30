import Mathlib

namespace RamanujanBound.Formal
open TopologicalSpace

def IsPBasis (p : ℕ) {R : Type*} [CommRing R] {d : ℕ} (y : Fin d → R) : Prop :=
  Function.Bijective fun f : (Fin d → Fin p) → R => ∑ α, f α ^ p * ∏ i, y i ^ (α i : ℕ)

structure Rings (k : Type) [Field k] where
  Z : Type
  [topology : TopologicalSpace Z]
  O : Opens Z → Type
  [ring : ∀ U, CommRing (O U)]
  [algebra : ∀ U, Algebra k (O U)]
  deg (U : Opens Z) : ℤ → Submodule k (O U)
  [graded : ∀ U, GradedAlgebra (deg U)]
  res {U V : Opens Z} : V ≤ U → O U →ₐ[k] O V
  res_self {U : Opens Z} (f : O U) : res le_rfl f = f
  res_res {U V W : Opens Z} (h : V ≤ U) (h' : W ≤ V) (f : O U) : res h' (res h f) = res (h'.trans h) f
  res_mem {U V : Opens Z} (h : V ≤ U) {n : ℤ} {f : O U} : f ∈ deg U n → res h f ∈ deg V n
  locality {ι : Type} [Finite ι] {U : Opens Z} {V : ι → Opens Z} (h : ∀ i, V i ≤ U) {n : ℤ} {f : O U} :
    (∀ x ∈ U, ∃ i, x ∈ V i) → f ∈ deg U n → (∀ i, res (h i) f = 0) → f = 0
  glue {ι : Type} [Finite ι] {U : Opens Z} {V : ι → Opens Z} (h : ∀ i, V i ≤ U) {n : ℤ} {f : ∀ i, O (V i)} :
    (∀ x ∈ U, ∃ i, x ∈ V i) → (∀ i, f i ∈ deg (V i) n) →
      (∀ i j, res (inf_le_left : V i ⊓ V j ≤ _) (f i) = res inf_le_right (f j)) → ∃ g ∈ deg U n, ∀ i, res (h i) g = f i
  ev {U : Opens Z} {x : Z} : x ∈ U → O U →ₐ[k] k
  ev_res {U V : Opens Z} (h : V ≤ U) {x : Z} (hx : x ∈ V) (f : O U) : ev hx (res h f) = ev (h hx) f

attribute [instance] Rings.topology Rings.ring Rings.algebra Rings.graded
attribute [simp] Rings.res_self Rings.res_res Rings.ev_res

variable {k : Type} [Field k] {p : ℕ}

def Rings.Regular (𝔛 : Rings k) (n : ℕ) (b : 𝔛.Z → k) : Prop :=
  ∀ x, ∃ U : Opens 𝔛.Z, x ∈ U ∧ ∃ f ∈ 𝔛.deg U n, ∀ y (h : y ∈ U), 𝔛.ev h f = b y

def Rings.IsBasic (𝔛 : Rings k) {U : Opens 𝔛.Z} (f : 𝔛.O U) (V : Opens 𝔛.Z) : Prop := ∀ x, x ∈ V ↔ ∃ h : x ∈ U, 𝔛.ev h f ≠ 0

noncomputable def onCone {Z : Type} (n : ℕ) (b : Z → k) : Z → Polynomial k := fun x => Polynomial.monomial n (b x)

variable (k p) in
structure Space extends Rings k where
  (d r c : ℕ)
  d_eq : d = r + c
  two_le : 2 ≤ r
  [compact : CompactSpace Z]
  [connected : ConnectedSpace Z]
  [t0 : T0Space Z]
  IsChart : Opens Z → Prop
  weight : Fin c → ℕ
  weight_pos (j : Fin c) : 0 < weight j
  t (U : Opens Z) : Fin c → O U
  t_mem {U : Opens Z} (j : Fin c) : IsChart U → t U j ∈ deg U (weight j)
  t_res {U V : Opens Z} (h : V ≤ U) (j : Fin c) : IsChart U → IsChart V → res h (t U j) - t V j ∈ Ideal.span (t V '' Set.Iio j)
  exists_unit {U : Opens Z} : IsChart U → ∃ u ∈ deg U 1, IsUnit u
  noetherian {U : Opens Z} : IsChart U → IsNoetherianRing (deg U 0)
  complete {U : Opens Z} : IsChart U → IsAdicComplete ((Ideal.span (.range (t U))).comap (algebraMap (deg U 0) (O U))) (deg U 0)
  exists_basis {U : Opens Z} : IsChart U → ∃ y : Fin d → deg U 0, IsPBasis p y
  finiteType {U : Opens Z} : IsChart U →
    Algebra.FiniteType k (deg U 0 ⧸ (Ideal.span (.range (t U))).comap (algebraMap (deg U 0) (O U)))
  exists_point {U : Opens Z} (φ : deg U 0 →ₐ[k] k) : IsChart U → (∀ f : deg U 0, f.1 ∈ Ideal.span (.range (t U)) → φ f = 0) →
    ∃ x, ∃ h : x ∈ U, ∀ f : deg U 0, ev h f = φ f
  exists_basic {U : Opens Z} {f : O U} : IsChart U → f ∈ deg U 0 → ∃ V, IsChart V ∧ toRings.IsBasic f V
  exists_function {U V : Opens Z} {x : Z} (h : x ∈ U) : IsChart U → x ∈ V → ∃ f ∈ deg U 0, ev h f ≠ 0 ∧ ∀ y (h : y ∈ U), ev h f ≠ 0 → y ∈ V
  fraction {U V : Opens Z} (h : V ≤ U) {f : O U} {g : O V} (n : ℕ) : IsChart U → f ∈ deg U 0 → toRings.IsBasic f V → g ∈ deg V 0 →
    ∃ m : ℕ, ∃ a ∈ deg U 0, res h f ^ m * g - res h a ∈ Ideal.span (.range (t V)) ^ n
  kernel {U V : Opens Z} (h : V ≤ U) {f a : O U} (n : ℕ) : IsChart U → f ∈ deg U 0 → toRings.IsBasic f V → a ∈ deg U 0 →
    res h a ∈ Ideal.span (.range (t V)) ^ n → ∃ m : ℕ, f ^ m * a ∈ Ideal.span (.range (t U)) ^ n
  ample {U : Opens Z} {x : Z} : x ∈ U →
    ∃ n > 0, ∃ b, toRings.Regular n b ∧ ∃ V ≤ U, IsChart V ∧ x ∈ V ∧ ∀ y, y ∈ V ↔ b y ≠ 0
  finite : ∃ e > 0, ∃ x : Fin (r + 1) → Z → k, (∀ i, toRings.Regular e (x i)) ∧
    ∀ n > 0, ∀ b, toRings.Regular n b → IsIntegral (Algebra.adjoin k (.range fun i => onCone e (x i))) (onCone n b)
  proper {ι : Type} [Fintype ι] {e n : ℕ} {x : Z → k} {b : ι → Z → k} : 0 < e → 0 < n → toRings.Regular e x → (∀ a, toRings.Regular n (b a)) →
    (∀ z, ∃ a, b a z ≠ 0) → ∃ (m l : ℕ) (h : ι → Z → k), l + n = m * e ∧ (∀ a, toRings.Regular l (h a)) ∧ x ^ m = ∑ a, h a * b a

attribute [instance] Space.compact Space.connected Space.t0

namespace Space
variable (𝔛 : Space k p)

def ideal (U : Opens 𝔛.Z) : Ideal (𝔛.O U) := .span (.range (𝔛.t U))

structure Jacobian where
  weight : ℤ
  jac (U : Opens 𝔛.Z) : 𝔛.deg U 0 [⋀^Fin 𝔛.d]→ₗ[k] 𝔛.O U
  mem {U : Opens 𝔛.Z} (y : Fin 𝔛.d → 𝔛.deg U 0) : 𝔛.IsChart U → jac U y ∈ 𝔛.deg U weight
  leibniz {U : Opens 𝔛.Z} (y : Fin 𝔛.d → 𝔛.deg U 0) (i : Fin 𝔛.d) (f g : 𝔛.deg U 0) : 𝔛.IsChart U →
    jac U (Function.update y i (f * g)) = f * jac U (Function.update y i g) + g * jac U (Function.update y i f)
  res {U V : Opens 𝔛.Z} (h : V ≤ U) (y : Fin 𝔛.d → 𝔛.deg U 0) : 𝔛.IsChart U → 𝔛.IsChart V →
    𝔛.res h (jac U y) = jac V fun i => ⟨𝔛.res h (y i), 𝔛.res_mem h (y i).2⟩
  exists_ne {U : Opens 𝔛.Z} {x : 𝔛.Z} (h : x ∈ U) : 𝔛.IsChart U → ∃ y, 𝔛.ev h (jac U y) ≠ 0

end Space
end RamanujanBound.Formal
