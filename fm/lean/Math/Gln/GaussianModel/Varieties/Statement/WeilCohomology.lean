import Gln.GaussianModel.Varieties.Defs

noncomputable section
namespace GaussianVarieties
open Filter Topology MvPolynomial GaussianFoundations.Laurent
open scoped Classical ComplexOrder

def Factor.points (X : Factor) (K : Type) [Field K] : Set (Projectivization K (X.Var → K)) := {x | ∀ f ∈ X.eqs, aeval x.rep f = 0}

namespace Statement

@[ext] structure Morphism (X Y : Factor) where
  toFun : X.points Qbar → Y.points Qbar
  regular (x : X.points Qbar) : ∃ (n : ℕ) (f : Y.Var → MvPolynomial X.Var ℚ), (∀ j, (f j).IsHomogeneous n) ∧ (∃ j, aeval x.1.rep (f j) ≠ 0) ∧
    ∀ y, ∃ c, ∀ j, aeval y.1.rep (f j) = c * (toFun y).1.rep j

instance {X Y : Factor} : CoeFun (Morphism X Y) fun _ => X.points Qbar → Y.points Qbar := ⟨Morphism.toFun⟩

def IsProduct {X Y P : Factor} (p : Morphism P X) (q : Morphism P Y) : Prop :=
  ∀ T (f : Morphism T X) (g : Morphism T Y), ∃! h : Morphism T P, ∀ t, p (h t) = f t ∧ q (h t) = g t

def IsSegre {X Y P : Factor} (p : Morphism P X) (q : Morphism P Y) : Prop :=
  ∃ e : X.Var × Y.Var ≃ P.Var, ∀ t, ∃ c, ∀ i j, t.1.rep (e (i, j)) = c * ((p t).1.rep i * (q t).1.rep j)

structure Cohomology where
  H : Factor → Type 1
  [ring (X) : Ring (H X)]
  [algebra (X) : Algebra ℂ (H X)]
  [finite (X) : FiniteDimensional ℂ (H X)]
  deg (X) : ℕ → Submodule ℂ (H X)
  [graded (X) : GradedAlgebra (deg X)]
  pull {X Y} : Morphism X Y → H Y →ₐ[ℂ] H X
  integral {X} : H X →ₗ[ℂ] ℂ
  ω {X} : H X
  conj {X} : H X →ₗ⋆[ℂ] H X
  commute {X i j x y} : x ∈ deg X i → y ∈ deg X j → x * y = (-1 : ℂ) ^ (i * j) • (y * x)
  pull_mem {X Y j y} (f : Morphism X Y) : y ∈ deg Y j → pull f y ∈ deg X j
  pull_id {X} (f : Morphism X X) : (∀ x, f x = x) → pull f = .id ℂ _
  pull_comp {X Y T} (f : Morphism X Y) (g : Morphism Y T) (h : Morphism X T) : (∀ x, h x = g (f x)) → pull h = (pull f).comp (pull g)
  integral_eq_zero {X j x} : x ∈ deg X j → j ≠ 2 * X.d → integral x = 0
  poincare {X} (x : H X) : (∀ y, integral (x * y) = 0) → x = 0
  kunneth {X Y P} (p : Morphism P X) (q : Morphism P Y) : IsProduct p q →
    Function.Bijective (LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map (pull p).toLinearMap (pull q).toLinearMap) ∧
      ∀ x y, integral (pull p x * pull q y) = integral x * integral y
  ω_mem {X} : ω ∈ deg X 2
  lefschetz {X j k} : j + k = X.d → Set.BijOn (ω ^ k * ·) (deg X j : Set (H X)) (deg X (j + 2 * k))
  conj_ω {X} : conj (ω : H X) = ω
  conj_mul {X} (x y : H X) : conj (x * y) = conj x * conj y
  conj_pull {X Y} (f : Morphism X Y) (y) : conj (pull f y) = pull f (conj y)
  conj_conj {X j x} : x ∈ deg X j → conj x ∈ deg X j ∧ conj (conj x) = (-1 : ℂ) ^ j • x
  hodge {X j k x} : j + k = X.d → x ∈ deg X j → x ≠ 0 → ω ^ (k + 1) * x = 0 → 0 < (-1) ^ (j / 2) * integral (ω ^ k * x * conj x)

attribute [instance] Cohomology.ring Cohomology.algebra Cohomology.finite Cohomology.graded

variable {F R α β : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]

def vanishing {X : Factor} (s : Set (X.points Qbar)) (c : ℝ) : X.blocks.Mark := fun _ => [({f | (∃ n, f.IsHomogeneous n) ∧ ∀ x ∈ s, eval x.1.rep f = 0}, c)]

def AtPoints {X : Factor} (W : Problem X.blocks F α) : Prop := ∀ w ∈ W, w.1 = .zero ∨ ∃ x c, w.1 = vanishing {x} c

def tensor {X : Factor} (W : Problem X.blocks F α) (W' : Problem X.blocks F β) : Problem X.blocks F (α × β) :=
  .image2 (fun w b => (w.1, fun p => if p.2 = b then w.2 p.1 else 0)) W .univ ∪ .image2 (fun w a => (w.1, fun p => if p.1 = a then w.2 p.2 else 0)) W' .univ

def preimage {X P : Factor} (f : Morphism P X) (W : Problem X.blocks F α) : Problem P.blocks F α :=
  {(.zero, v) | (v) (_ : (.zero, v) ∈ W)} ∪ {(vanishing (f ⁻¹' {x}) c, v) | (x) (c) (v) (_ : (vanishing {x} c, v) ∈ W)}

variable (γ : Germs F R)

structure Cycle (X : Factor) where
  {α : Type}
  [fintype : Fintype α]
  problem : Problem X.blocks F α
  countable : problem.Countable
  isCycle : γ.IsCycle problem

attribute [instance] Cycle.fintype

structure OfCycles extends Cohomology where
  cl {X : Factor} {α : Type} [Fintype α] : Problem X.blocks F α → H X
  conj_cl {X} (W : Cycle γ X) : conj (cl W.problem) = cl W.problem
  cl_mem {X} (W : Cycle γ X) : cl W.problem ∈ ⨆ j, deg X (2 * j)
  riemann_roch {X} (W : Cycle γ X) : ∀ᶠ a : ℝ in atTop,
    γ.dim W.problem (fun _ => a) = ∑ k ∈ .range (X.d + 1), a ^ k / k.factorial * integral (cl W.problem * ω ^ k)
  span {X} (j) : deg X (2 * j) ≤ .span ℂ {cl B.problem | (B : Cycle γ X) (_ : AtPoints B.problem)
    (_ : ∀ W : Cycle γ X, (∀ b ∈ B.problem, ∀ w ∈ W.problem, b.2 ⫫ w.2) →
      γ.IsCycle (tensor B.problem W.problem) ∧ cl (tensor B.problem W.problem) = cl B.problem * cl W.problem)}
  relations {X n} (W : Fin n → Cycle γ X) (c : Fin n → ℝ) : ∑ i, (c i : ℂ) • cl (W i).problem = 0 ↔
    ∃ a, ∀ μ grid C, (∀ b ∈ grid, a ≤ b) → γ.IsTest μ grid C →
      ∑ i, c i * limUnder atTop (fun s : Finset (W i).problem => μ (Subtype.val '' (s : Set (W i).problem))) = 0
  pull_cl (X Y) :
    let Pulls {P T} (f : Morphism P T) := ∀ W : Cycle γ T, AtPoints W.problem →
      γ.IsCycle (preimage f W.problem) ∧ cl (preimage f W.problem) = pull f (cl W.problem)
    ∃ (P : Factor) (p : Morphism P X) (q : Morphism P Y), IsProduct p q ∧ IsSegre p q ∧ Pulls p ∧ Pulls q
  subvariety {X Y} (i : Morphism Y X) (e : Y.Var ≃ X.Var) : (∀ y, ∃ c, ∀ j, (i y).1.rep (e j) = c * y.1.rep j) →
    let I (c) : Problem X.blocks F Unit := {(vanishing (.range i) c, 1)}
    pull i ω = ω ∧ (∀ c, γ.IsCycle (I c)) ∧ ∀ x,
      Tendsto (fun c : ℝ => (X.d - Y.d).factorial / c ^ (X.d - Y.d) * integral ((1 - cl (I c)) * x)) (𝓝[>] 0) (𝓝 (integral (pull i x)))

variable {Z : Type} [Group Z] [TopologicalSpace Z] (modulus : Z → ℝ) (σ : Z → Qbar ≃+* Qbar) (φ : Z → F → F)

structure EquivariantWeilCohomology extends OfCycles γ where
  act {X} : Z →* H X →ₐ[ℂ] H X
  act_cl {X} (z) (W : Cycle γ X) : let W' := W.problem.move (σ z) (modulus z) (φ z); γ.IsCycle W' ∧ cl W' = act z (cl W.problem)
  act_pull {X Y} (z) (f : Morphism X Y) (y) : act z (pull f y) = pull f (act z y)
  act_mem (X j z) : ∀ x ∈ deg X j, act z x ∈ deg X j
  act_ω {X} (z) : act z (ω : H X) = (modulus z : ℂ) • ω
  act_conj {X} (z) (x : H X) : act z (conj x) = conj (act z x)
  integral_act {X} (z) (x : H X) : integral (act z x) = modulus z ^ X.d * integral x
  continuous {X} (x y : H X) : Continuous fun z => integral (act z x * y)
  unitary (X j) : ∃ (n : ℕ) (e : H X ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n)), ∀ z, ∀ x ∈ deg X j, ‖e (act z x)‖ ^ 2 = modulus z ^ j * ‖e x‖ ^ 2

namespace EquivariantWeilCohomology
variable {γ modulus σ φ} (T : EquivariantWeilCohomology γ modulus σ φ) (X : Factor)

def on (j : ℕ) (z : Z) : Module.End ℂ (T.deg X j) := (T.act z).toLinearMap.restrict (T.act_mem X j z)

def Counts (p : ℕ) (z : Z) : Prop := ∀ (K : Type) [Field K] [Finite K] (m : ℕ), Nat.card K = p ^ m →
  ((X.points K).ncard : ℂ) = ∑ j ∈ .range (2 * X.d + 1), (-1) ^ j * (T.on X j (z ^ m)).trace ℂ _

def fixed : Submodule ℂ (T.H X) := ⨅ (z) (_ : modulus z = 1), LinearMap.eqLocus (T.act z).toLinearMap .id

def Tate : Prop := T.fixed X ⊓ (⨆ j, T.deg X (2 * j)) =
  .span ℂ {T.cl W.problem | (W : Cycle γ X) (_ : AtPoints W.problem) (_ : ∀ z, modulus z = 1 → W.problem.move (σ z) 1 (φ z) = W.problem)}

end EquivariantWeilCohomology
end Statement
end GaussianVarieties
