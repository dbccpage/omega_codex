import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes
import Gln.GaussianModel.AllRanks.Toric.Chow
import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric QuaternionForms
open Grand.Chow (of)

variable {E ι : Type} [AddCommGroup E]

def hull (z : ι → E) (G : Val E) : ℝ := ⨆ i, G (z i)

theorem le_hull [Finite ι] (z : ι → E) (i) (G : Val E) : G (z i) ≤ hull z G := le_ciSup (f := fun i => G (z i)) (Set.finite_range _).bddAbove i
theorem exists_hull [Finite ι] [Nonempty ι] (z : ι → E) (G : Val E) : ∃ i, G (z i) = hull z G := exists_eq_ciSup_of_finite
@[fun_prop] theorem isPolytope_hull [Finite ι] [Nonempty ι] (z : ι → E) : IsPolytope (hull z) := isPolytope_of_finite z (le_hull z) (exists_hull z)

def push {𝔾 : Type} [Monoid 𝔾] [DistribMulAction 𝔾 E] (g : 𝔾) (D : Val E → ℝ) (G : Val E) : ℝ := D (G.comp (DistribSMul.toAddMonoidHom E g))

structure Total (R : Type) [Ring R] (S : Set (Val E)) (d : ℕ) where
  Λ : Type
  [ring : Ring Λ]
  G : Gauge Λ
  Amb : Type
  [group : AddCommGroup Amb]
  [left : Module R Amb]
  [right : Module Λ Amb]
  [comm : SMulCommClass R Λ Amb]
  x : AddChar E R
  commute (φ) (s : R) : Commute (x φ) s
  Γ : (Val E → ℝ) → Submodule Λ Amb
  closed (D) : G.Closed (Γ D)
  closed_bot : G.Closed (⊥ : Submodule Λ Amb)
  mono {D D'} : IsPolytope D → IsPolytope D' → (∀ G ∈ S, D G ≤ D' G) → Γ D ≤ Γ D'
  unit_mem (φ) {D ξ} : IsPolytope D → ξ ∈ Γ D → x φ • ξ ∈ Γ (lin φ + D)
  numbers : Numbers E (d + 2)
  vol {D} : IsPolytope D → G (Γ D) ⊥ = .ofReal (numbers.num (of D ^ (d + 2)) / (d + 2).factorial)
  inf (φ) {D} : IsPolytope D → Γ (D + seg φ) ⊓ Γ (D + seg (-φ)) ≤ Γ D
  sup (φ) {D} : IsPolytope D → Γ (D + seg φ + seg (-φ)) ≤ Γ (D + seg φ) ⊔ Γ (D + seg (-φ))
  generate {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → E) {a : ι → ℚ} {T : ℚ} {D} : IsPolytope D → 0 ≤ a → ∑ i, a i ≤ T →
    G (Γ (D + (T : ℝ) • hull z)) (⨆ i, Γ (D + ((T - a i : ℚ) : ℝ) • hull z + (a i : ℝ) • lin (z i))) = 0

attribute [instance] Total.ring Total.group Total.left Total.right Total.comm

namespace Total
variable {R : Type} [Ring R] {S : Set (Val E)} {d : ℕ} (X : Total R S d)

def act (σ : R) : X.Amb →ₗ[X.Λ] X.Amb := DistribSMul.toLinearMap X.Λ X.Amb σ
@[simp] theorem act_apply (σ : R) (ξ) : X.act σ ξ = σ • ξ := rfl

structure IsSection (σ : R) (W : Val E → ℝ) : Prop where
  polytope : IsPolytope W
  mem {D ξ} : IsPolytope D → ξ ∈ X.Γ D → σ • ξ ∈ X.Γ (W + D)

def Symmetric (𝔾 : Type) [Group 𝔾] [DistribMulAction 𝔾 E] [MulSemiringAction 𝔾 R] : Prop :=
  ∀ (g : 𝔾) (σ : R) ⦃D D'⦄, IsPolytope D → IsPolytope D' → X.G ((X.Γ (push g D)).map (X.act (g • σ))) (X.Γ (push g D')) ≤ X.G ((X.Γ D).map (X.act σ)) (X.Γ D')

end Total

structure Point (S : Set (Val E)) where
  ϖ : E
  ϖ' : E
  C : Type
  val : C → Val E
  neg (c) : val c ϖ ≤ 0 ∧ val c ϖ' ≤ 0
  all : ∀ G ∈ S, G ϖ < 0 → G ϖ' < 0 → ∃ c, val c = G

namespace Point
variable {S : Set (Val E)} (𝔅 : Point S)
instance : CoeFun (Point S) fun 𝔅 => 𝔅.C → Val E := ⟨val⟩

def B (G : Val E) : ℝ := max (G 𝔅.ϖ) (G 𝔅.ϖ')

def A (G : Val E) : ℝ := max (𝔅.B G) 0

def e (c : 𝔅.C) : ℝ := -(𝔅 c 𝔅.ϖ + 𝔅 c 𝔅.ϖ')

@[fun_prop] theorem isPolytope_B : IsPolytope 𝔅.B := by unfold B; fun_prop
@[fun_prop] theorem isPolytope_A : IsPolytope 𝔅.A := by unfold A; fun_prop
theorem B_nonpos (c) : 𝔅.B (𝔅 c) ≤ 0 := max_le (𝔅.neg c).1 (𝔅.neg c).2
@[simp] theorem A_val (c) : 𝔅.A (𝔅 c) = 0 := max_eq_right (𝔅.B_nonpos c)
theorem A_nonneg (G) : 0 ≤ 𝔅.A G := le_max_right ..
theorem B_le_A (G) : 𝔅.B G ≤ 𝔅.A G := le_max_left ..
theorem le_B (G : Val E) : G 𝔅.ϖ + G 𝔅.ϖ' ≤ 2 * 𝔅.B G := by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)
theorem e_nonneg (c) : 0 ≤ 𝔅.e c := by have := 𝔅.neg c; unfold e; linarith

theorem cases {G} (h : G ∈ S) : (∃ c, 𝔅 c = G) ∨ 𝔅.A G = 𝔅.B G :=
  (lt_or_ge (𝔅.B G) 0).imp (fun l => 𝔅.all G h (max_lt_iff.1 l).1 (max_lt_iff.1 l).2) max_eq_left

end Point
end FormsAsCovers.Blur.Periods
