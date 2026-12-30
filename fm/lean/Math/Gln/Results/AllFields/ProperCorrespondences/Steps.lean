import Gln.Results.AllFields.ProperCorrespondences.Defs
import Gln.Results.Clauses.Schemes.Modifications.ResolutionStatement
import Gln.AlgebraicGeometry.Resolution.Statement
import Gln.AlgebraicGeometry.Flattening.Defs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (bcMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal Dual)
open Proper (IsSmoothProper)
open Resolution (IsProjective)

def St_Ideal : Prop := ∀ (K : Type) [Field K] (X Y : Scheme.{0}) (f : X ⟶ Spec (.of K)) (π : Y ⟶ X), IsIntegral X → IsIntegral Y → IsProper f → IsProjective (π ≫ f) → IsModification π →
  ∃ I : X.IdealSheafData, (I.support : Set X) ≠ Set.univ ∧ ∀ (T : Scheme.{0}) (t : T ⟶ X), IsIntegral T → IsDominant t → FlatteningTheory.IsCartier (I.comap t) → ∃ s : T ⟶ Y, s ≫ π = t

def St_Top : Prop := ∀ (K : Type) [Field K] (X Y : Scheme.{0}) (f : X ⟶ Spec (.of K)) (π : Y ⟶ X), IsIntegral X → IsIntegral Y → IsProper f → IsProjective (π ≫ f) → IsModification π →
  ∀ s : Hironaka.BlowupSeq X, Nonempty s.top → (∃ t : s.top ⟶ Y, t ≫ π = s.topMap) → IsProjective (s.topMap ≫ f)

structure IsStep {K : Type} [Field K] (d : ℕ) {X X' : Scheme.{0}} (f : X ⟶ Spec (.of K)) (f' : X' ⟶ Spec (.of K)) (β : X' ⟶ X) {n : ℕ} {Z E : Fin n → Scheme.{0}} (e : Fin n → ℕ)
    (z : ∀ a, Z a ⟶ Spec (.of K)) (y : ∀ a, E a ⟶ Spec (.of K)) (i : ∀ a, Z a ⟶ X) (j : ∀ a, E a ⟶ X') (ρ : ∀ a, E a ⟶ Z a) : Prop where
  hβ : β ≫ f = f'
  hi (a) : i a ≫ f = z a
  hj (a) : j a ≫ f' = y a
  hρ (a) : ρ a ≫ z a = y a
  w (a) : j a ≫ β = ρ a ≫ i a
  base : IsSmoothProper d f
  top : IsSmoothProper d f'
  centre (a) : IsSmoothProper (e a) (z a) ∧ e a < d ∧ IsClosedImmersion (i a)
  divisor (a) : IsSmoothProper (d - 1) (y a) ∧ IsClosedImmersion (j a) ∧ Set.range (j a) = β ⁻¹' Set.range (i a)
  disjoint (a b) : a ≠ b → Disjoint (Set.range (i a)) (Set.range (i b))
  iso : ∃ W : X.Opens, (W : Set X) = (⋃ a, Set.range (i a))ᶜ ∧ Dense (W : Set X) ∧ Dense ((β ⁻¹ᵁ W : X'.Opens) : Set X') ∧ IsIso (β ∣_ W)

inductive Reach {K : Type} [Field K] (d : ℕ) : ∀ {X : Scheme.{0}}, (X ⟶ Spec (.of K)) → Prop
  | base {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) : IsVariety d f → Reach d f
  | step {X X' : Scheme.{0}} (f : X ⟶ Spec (.of K)) (f' : X' ⟶ Spec (.of K)) (β : X' ⟶ X) {n : ℕ} {Z E : Fin n → Scheme.{0}} (e z y)
      (i : ∀ a, Z a ⟶ X) (j : ∀ a, E a ⟶ X') (ρ : ∀ a, E a ⟶ Z a) : IsStep d f f' β e z y i j ρ → Reach d f' → Reach d f

def St_Integral : Prop := ∀ (K : Type) [Field K] [CharZero K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ), IsIntegral X → IsSmoothProper d f → Reach d f

def St_Tower : Prop := ∀ (K : Type) [Field K] [CharZero K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ), IsSmoothProper d f → Reach d f

structure St_Geo : Prop where
  cover (K : Type) [Field K] [CharZero K] {Z : Scheme.{0}} (z : Z ⟶ Spec (.of K)) (d) : IsPure d z → ∃ (Y : Scheme.{0}) (π : Y ⟶ Z), IsVariety d (π ≫ z) ∧ IsModification π
  id (X : Scheme.{0}) : IsModification (𝟙 X)
  comp {X Y Z : Scheme.{0}} (ρ : Z ⟶ Y) (π : Y ⟶ X) : IsModification ρ → IsModification π → IsModification (ρ ≫ π)
  surjective {X Y : Scheme.{0}} (π : Y ⟶ X) : IsProper π → IsModification π → Surjective π
  pure {K : Type} [Field K] {Z : Scheme.{0}} (z : Z ⟶ Spec (.of K)) (d) : (Chow.IsPure d z → IsPure d z) ∧ (IsSmoothProper d z → IsPure d z)
  bc {k : CharactersWithLocalConditions.Fld} {Z : Scheme.{0}} (z : Z ⟶ Spec (.of k)) (d) : (IsPure d z → IsPure d (pullback.snd z (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k Qb)))) ∧
    (IsSmoothProper d z → IsSmoothProper d (pullback.snd z (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k Qb))))
  baseChangeModification {k : CharactersWithLocalConditions.Fld} {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} (π : Y ⟶ X) (h : π ≫ f = g) : IsModification π → IsModification (bcMap (algebraMap k Qb) π h)
  bcStep {k : CharactersWithLocalConditions.Fld} {d} {X X' : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)} {β} {n : ℕ} {Z E : Fin n → Scheme.{0}} {e z y}
    {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ X'} {ρ : ∀ a, E a ⟶ Z a} (S : IsStep d f f' β e z y i j ρ) :
    IsStep (K := Qb) d (X := UnitarySimilitudeShimura.bc f (algebraMap k Qb)) (X' := UnitarySimilitudeShimura.bc f' (algebraMap k Qb)) (pullback.snd _ _) (pullback.snd _ _) (bcMap _ β S.hβ)
      (Z := fun a => UnitarySimilitudeShimura.bc (z a) (algebraMap k Qb)) (E := fun a => UnitarySimilitudeShimura.bc (y a) (algebraMap k Qb)) e (fun _ => pullback.snd _ _) (fun _ => pullback.snd _ _)
      (fun a => bcMap _ (i a) (S.hi a)) (fun a => bcMap _ (j a) (S.hj a)) fun a => bcMap _ (ρ a) (S.hρ a)
  subvariety {k : CharactersWithLocalConditions.Fld} {Z : Scheme.{0}} (z : Z ⟶ Spec (.of k)) (e : ℕ) : IsProper z → IsIntegral Z → topologicalKrullDim Z = e → IsPure e z

def St_Multi : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (T Y : Chow.Variety k) (B : Scheme.{0}) (g : B ⟶ Spec (.of k)) (t : T.X ⟶ B) (π : Y.X ⟶ B), IsProper g → t ≫ g = T.f → π ≫ g = Y.f → Surjective π →
  ∃ c : Chow.Roof Y T 0, c.a ≫ π = c.b ≫ t ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb),
    Function.Bijective (Chow.Roof.act (X := T) (Y := T) ⟨c.Z, c.g, c.b, c.b, c.hb, c.hb, c.e, c.pure, c.degree⟩ h)

def St_Trace : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (Z : Scheme.{0}) (z : Z ⟶ Spec (.of Qb)), IsPure d z → IsTrace z (trace ℓ d z)

def St_Perfect : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (X : Scheme.{0}) (f : X ⟶ Spec (.of Qb)), IsSmoothProper d f → EtaleCohomologyTheory.AllFin ℓ X ∧
  (∀ i, Module.Finite ℚ_[ℓ] (H ℓ X i)) ∧ (∀ i, 2 * d < i → Subsingleton (H ℓ X i)) ∧ ∀ i j (h : i + j = 2 * d) (x : H ℓ X i), (∀ y, trace ℓ d f (adicCupProduct _ h x y) = 0) → x = 0

def St_Diagonal : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (X : Scheme.{0}) (f : X ⟶ Spec (.of Qb)), IsSmoothProper d f →
  ∀ (t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d t) (T : Scheme.{0}) (a b : T ⟶ X) (w : a ≫ f = b ≫ f),
    Disjoint (Set.range (pullback.lift a b w)) (Set.range (pullback.diagonal f)) → D.diag a b = 0

def St_Square : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] {d} {X X' : Scheme.{0}} {f : X ⟶ Spec (.of Qb)} {f' : X' ⟶ Spec (.of Qb)} {β} {n : ℕ} {Z E : Fin n → Scheme.{0}} {e z y}
  {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ X'} {ρ : ∀ a, E a ⟶ Z a}, IsStep d f f' β e z y i j ρ →
    (∀ x' (u : ∀ a, Total ℓ (Z a)), (∀ a, pullTotal ℓ (j a) x' = pullTotal ℓ (ρ a) (u a)) → ∃ x, pullTotal ℓ β x = x' ∧ ∀ a, pullTotal ℓ (i a) x = u a) ∧
    (Function.Injective (pullTotal ℓ β) → ∀ v : ∀ a, Total ℓ (E a), ∃ (x' : _) (u : ∀ a, Total ℓ (Z a)), ∀ a, v a = pullTotal ℓ (j a) x' + pullTotal ℓ (ρ a) (u a))

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}}

def form (h : Hyper ℓ Qb) (d : ℕ) (f : X ⟶ Spec (.of Qb)) : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ X →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  toModule ℚ_[ℓ] ℕ _ fun i => (toModule ℚ_[ℓ] ℕ _ fun j => if e : i + j = 2 * d then ((adicCupProduct _ e).compr₂ (integral h d f)).flip else 0).flip

def mul {i : ℕ} (x : H ℓ X i) : Module.End ℚ_[ℓ] (Total ℓ X) := toModule ℚ_[ℓ] ℕ _ fun j => lof ℚ_[ℓ] ℕ (H ℓ X) (i + j) ∘ₗ adicCupProduct (i + j) rfl x

variable (ℓ X) in
def theta : Module.End ℚ_[ℓ] (Total ℓ X) := toModule ℚ_[ℓ] ℕ _ fun i => (2 : ℚ_[ℓ]) ^ i • lof ℚ_[ℓ] ℕ (H ℓ X) i

end

structure InverseDirectImageCalculus {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) : Prop where
  integral (d) {Z : Scheme.{0}} (z : Z ⟶ Spec (.of Qb)) (x) : trace ℓ d z x = integral h d z x • Chow.prod d fun _ => h.h d
  chow (d) {Z : Scheme.{0}} (z : Z ⟶ Spec (.of Qb)) : Chow.IsPure d z → trace ℓ d z = Chow.trace ℓ d z ∧ ProperChow.integral h d z = Chow.integral h d z
  isPush {d} {Y Z : Scheme.{0}} {y : Y ⟶ Spec (.of Qb)} (b : Z ⟶ Y) : IsSmoothProper d y → (∀ i, push h d d y b i i = gysin ℓ d y b i ∧ ∀ G, IsGysin d y b G ↔ G = gysin ℓ d y b i) ∧
    ∀ (e i i' : ℕ), i + 2 * d = i' + 2 * e → ∀ G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i', IsPush h e d y b G ↔ G = push h e d y b i i'
  roof {d e} {X Y Z : Scheme.{0}} {y : Y ⟶ Spec (.of Qb)} (a : Z ⟶ X) (b : Z ⟶ Y) : IsVariety d y → Chow.IsPure e (b ≫ y) →
    Chow.totalPushPull h e d y a b = pushTotal h e d y b ∘ₗ pullTotal ℓ a
  perfect {d} {X : Scheme.{0}} {f : X ⟶ Spec (.of Qb)} : IsSmoothProper d f → Module.Finite ℚ_[ℓ] (Total ℓ X) ∧
    (∀ x, (∀ w, form h d f x w = 0) → x = 0) ∧ ∀ w, (∀ x, form h d f x w = 0) → w = 0
  adjoint {d} (e) {Y Z : Scheme.{0}} {y : Y ⟶ Spec (.of Qb)} (b : Z ⟶ Y) : IsSmoothProper d y → ∀ x w,
    form h d y (pushTotal h e d y b x) w = form h e (b ≫ y) x (pullTotal ℓ b w) ∧ form h d y w (pushTotal h e d y b x) = form h e (b ≫ y) (pullTotal ℓ b w) x
  pull_id (X : Scheme.{0}) : pullTotal ℓ (𝟙 X) = .id
  pull_comp {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) : pullTotal ℓ (a ≫ b) = pullTotal ℓ a ∘ₗ pullTotal ℓ b
  push_comp {d d'} (e) {X Y Z : Scheme.{0}} {x : X ⟶ Spec (.of Qb)} (a : Z ⟶ Y) (b : Y ⟶ X) : IsSmoothProper d x → IsSmoothProper d' (b ≫ x) →
    pushTotal h e d x (a ≫ b) = pushTotal h d' d x b ∘ₗ pushTotal h e d' (b ≫ x) a
  modification {d e} {X Y Z : Scheme.{0}} {x : X ⟶ Spec (.of Qb)} (π : Y ⟶ Z) (b : Z ⟶ X) : IsSmoothProper d x → IsPure e (b ≫ x) → IsPure e (π ≫ b ≫ x) → IsModification π →
    pushTotal h e d x (π ≫ b) ∘ₗ pullTotal ℓ π = pushTotal h e d x b
  push_id {d} {X : Scheme.{0}} {x : X ⟶ Spec (.of Qb)} : IsSmoothProper d x → pushTotal h d d x (𝟙 X) = .id
  mul_pull {Y Z : Scheme.{0}} (b : Z ⟶ Y) {i} (w : H ℓ Y i) : pullTotal ℓ b ∘ₗ mul w = mul (pull b i w) ∘ₗ pullTotal ℓ b
  mul_push {d} (e) {Y Z : Scheme.{0}} {y : Y ⟶ Spec (.of Qb)} (b : Z ⟶ Y) {i} (w : H ℓ Y i) : IsSmoothProper d y →
    pushTotal h e d y b ∘ₗ mul (pull b i w) = mul w ∘ₗ pushTotal h e d y b
  mul_one {X : Scheme.{0}} {i} (w : H ℓ X i) : mul w (lof ℚ_[ℓ] ℕ (H ℓ X) 0 (Chow.one ℓ X)) = lof ℚ_[ℓ] ℕ (H ℓ X) i w
  theta_pull {Y Z : Scheme.{0}} (b : Z ⟶ Y) : theta ℓ Z ∘ₗ pullTotal ℓ b = pullTotal ℓ b ∘ₗ theta ℓ Y
  theta_push (d e) {Y Z : Scheme.{0}} (y : Y ⟶ Spec (.of Qb)) (b : Z ⟶ Y) : (4 : ℚ_[ℓ]) ^ e • theta ℓ Y ∘ₗ pushTotal h e d y b = (4 : ℚ_[ℓ]) ^ d • pushTotal h e d y b ∘ₗ theta ℓ Z

def St_Calc : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb), InverseDirectImageCalculus h

def St_Linear : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb) (d e : ℕ) (X E : Scheme.{0}) (f : X ⟶ Spec (.of Qb)) (j : E ⟶ X), IsSmoothProper d f → IsSmoothProper e (j ≫ f) →
  (IsClosedImmersion j → ∀ (i) (w : H ℓ E i), Commute (pullTotal ℓ j ∘ₗ pushTotal h e d f j : Module.End ℚ_[ℓ] _) (mul w)) ∧
  ∀ (E' : Scheme.{0}) (j' : E' ⟶ X), IsSmoothProper e (j' ≫ f) → Disjoint (Set.range j) (Set.range j') → pullTotal ℓ j' ∘ₗ pushTotal h e d f j = 0

def IsPerfect {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K) : Prop :=
  Module.Finite K V ∧ (∀ x, (∀ w, B x w = 0) → x = 0) ∧ ∀ w, (∀ x, B x w = 0) → w = 0

def St_Blow : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (A A' : Type) [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A']
  (Z E : Fin n → Type) [∀ a, AddCommGroup (Z a)] [∀ a, Module K (Z a)] [∀ a, AddCommGroup (E a)] [∀ a, Module K (E a)]
  (B : A →ₗ[K] A →ₗ[K] K) (B' : A' →ₗ[K] A' →ₗ[K] K) (BZ : ∀ a, Z a →ₗ[K] Z a →ₗ[K] K) (BE : ∀ a, E a →ₗ[K] E a →ₗ[K] K)
  (β : A →ₗ[K] A') (β' : A' →ₗ[K] A) (i : ∀ a, A →ₗ[K] Z a) (j : ∀ a, A' →ₗ[K] E a) (j' : ∀ a, E a →ₗ[K] A') (ρ : ∀ a, Z a →ₗ[K] E a) (ρ' : ∀ a, E a →ₗ[K] Z a)
  (c : Fin n → ℕ) (θ : ∀ a, Module.End K (Z a)) (Θ : ∀ a, Module.End K (E a)) (one : ∀ a, Z a),
  IsPerfect B → IsPerfect B' → (∀ a, IsPerfect (BZ a) ∧ IsPerfect (BE a)) → (∀ x w, B (β' x) w = B' x (β w)) → (∀ a x w, B' (j' a x) w = BE a x (j a w)) →
  (∀ a x w, BZ a (ρ' a x) w = BE a x (ρ a w)) → β' ∘ₗ β = .id → (∀ a, j a ∘ₗ β = ρ a ∘ₗ i a) →
  (∀ x' (u : ∀ a, Z a), (∀ a, j a x' = ρ a (u a)) → ∃ x, β x = x' ∧ ∀ a, i a x = u a) → (∀ v : ∀ a, E a, ∃ (x' : _) (u : ∀ a, Z a), ∀ a, v a = j a x' + ρ a (u a)) →
  (∀ a b, a ≠ b → j a ∘ₗ j' b = 0) →
  (∀ a, Θ a ∘ₗ ρ a = ρ a ∘ₗ θ a ∧ (4 : K) ^ c a • θ a ∘ₗ ρ' a = ρ' a ∘ₗ Θ a ∧ Θ a ∘ₗ j a ∘ₗ j' a = (4 : K) • (j a ∘ₗ j' a) ∘ₗ Θ a ∧ θ a (one a) = one a ∧
    (⨆ m : ℕ, (θ a).eigenspace (2 ^ m)) = ⊤ ∧ (⨆ m : ℕ, (Θ a).eigenspace (2 ^ m)) = ⊤ ∧
    Submodule.span K {u | ∃ (μ : Module.End K (Z a)) (ν : Module.End K (E a)), μ (one a) = u ∧ ρ a ∘ₗ μ = ν ∘ₗ ρ a ∧ ρ' a ∘ₗ ν = μ ∘ₗ ρ' a ∧ Commute (j a ∘ₗ j' a : Module.End K _) ν} = ⊤) →
  ∀ u : Module.End K A', u = ∑ a, ∑ m ∈ Finset.range (c a), j' a ∘ₗ ((j a ∘ₗ j' a : Module.End K _) ^ m) ∘ₗ ρ a ∘ₗ ρ' a ∘ₗ ((j a ∘ₗ j' a : Module.End K _) ^ (c a - 1 - m)) ∘ₗ j a →
    u ∘ₗ β = 0 ∧ β' ∘ₗ u = 0 ∧ ∀ x, β' x = 0 → u x = 0 → x = 0

structure Alg (k : CharactersWithLocalConditions.Fld) : Prop where
  roof {Y Y' : Chow.Variety k} {r} (c : Chow.Roof Y Y' r) : IsAlgebraic Y Y' r fun _ _ h => c.act h
  id (Y : Chow.Variety k) : IsAlgebraic Y Y 0 fun _ _ _ => .id
  zero (Y Y' : Chow.Variety k) (r) : IsAlgebraic Y Y' r fun _ _ _ => 0
  add {Y Y' : Chow.Variety k} {r u u'} (q : ℚ) : IsAlgebraic Y Y' r @u → IsAlgebraic Y Y' r @u' → IsAlgebraic Y Y' r fun ℓ _ h => (q : ℚ_[ℓ]) • u ℓ h + u' ℓ h
  comp {Y Y' Y'' : Chow.Variety k} {r s t u u'} : IsAlgebraic Y Y' r @u → IsAlgebraic Y' Y'' s @u' → t = r + s → IsAlgebraic Y Y'' t fun ℓ _ h => u' ℓ h ∘ₗ u ℓ h
  transpose {Y Y' : Chow.Variety k} {r s u} {u' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ Y'.bar →ₗ[ℚ_[ℓ]] Total ℓ Y.bar} : IsAlgebraic Y Y' r @u → s + Y'.d = r + Y.d →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] h x w, form (X := Y'.bar) h Y'.d (pullback.snd _ _) (u ℓ h x) w = form (X := Y.bar) h Y.d (pullback.snd _ _) x (u' ℓ h w)) → IsAlgebraic Y' Y s @u'
  drazin {Y : Chow.Variety k} {u} : IsAlgebraic Y Y 0 @u → ∃ v, IsAlgebraic Y Y 0 @v ∧ ∃ N : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), u ℓ h ∘ₗ v ℓ h = v ℓ h ∘ₗ u ℓ h ∧
    v ℓ h ∘ₗ u ℓ h ∘ₗ v ℓ h = v ℓ h ∧ (u ℓ h ^ (N + 1) : Module.End ℚ_[ℓ] _) ∘ₗ v ℓ h = (u ℓ h ^ N : Module.End ℚ_[ℓ] _)

def St_Alg : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Alg k

def St_Motive : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Variety k) (C : Chart X) (T : Chow.Variety k) (t : T.X ⟶ X.X) (w : t ≫ X.f = T.f),
  IsAlgebraic C.Y T 0 fun ℓ _ h => pullTotal (X := X.bar) (Z := T.bar) ℓ (bcMap _ t w) ∘ₗ C.down h

end MainClauses.ArithmeticGeometry.ProperChow
