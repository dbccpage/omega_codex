import Gln.GaussianModel.Foundations.Galois.Field

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Equiv
open scoped ComplexOrder

class TracialVonNeumannAlgebra (N : Type) extends CStarAlgebra N, PartialOrder N, StarOrderedRing N where
  τ : N →ₗ[ℂ] ℂ
  τ_comm (x y : N) : τ (x * y) = τ (y * x)
  τ_pos {x : N} : x ≠ 0 → 0 < τ (star x * x)
  ball_complete (x : ℕ → N) : (∀ n, ‖x n‖ ≤ 1) → Tendsto (fun p : ℕ × ℕ => τ (star (x p.1 - x p.2) * (x p.1 - x p.2))) atTop (𝓝 0) →
    ∃ y, Tendsto (fun n => τ (star (x n - y) * (x n - y))) atTop (𝓝 0)

export TracialVonNeumannAlgebra (τ τ_comm τ_pos)

variable {N : Type} {ι κ α β X : Type}

def tr [TracialVonNeumannAlgebra N] : N →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ τ.restrictScalars ℝ

def tracialL2Norm [TracialVonNeumannAlgebra N] (x : N) : ℝ := √(tr (star x * x))

scoped notation "‖" x "‖₂" => tracialL2Norm x

class Moves (N : Type) extends TracialVonNeumannAlgebra N where
  move : Perm Site →* N ≃⋆ₐ[ℂ] N

export Moves (move)

def alg [Moves N] (S : Set Site) : StarSubalgebra ℂ N where
  carrier := {x | ∃ T ⊆ S, T.Countable ∧ ∀ g : Perm Site, (∀ s ∈ T, g s = s) → move g x = x}
  mul_mem' := fun ⟨T, l, c, e⟩ ⟨T', l', c', e'⟩ => ⟨T ∪ T', Set.union_subset l l', c.union c', fun g h => by
    rw [map_mul, e g fun s m => h s (.inl m), e' g fun s m => h s (.inr m)]⟩
  add_mem' := fun ⟨T, l, c, e⟩ ⟨T', l', c', e'⟩ => ⟨T ∪ T', Set.union_subset l l', c.union c', fun g h => by
    rw [map_add, e g fun s m => h s (.inl m), e' g fun s m => h s (.inr m)]⟩
  algebraMap_mem' z := ⟨∅, by simp [AlgHomClass.commutes]⟩
  star_mem' := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [map_star, e g h]⟩

class Hermitian (N : Type) extends Moves N where
  τ_one : τ (1 : N) = 1
  τ_move (g) (x : N) : τ (move g x) = τ x
  mem_univ (x : N) : x ∈ alg .univ
  commute {S} {x y : N} : x ∈ alg S → y ∈ alg Sᶜ → x * y = y * x
  τ_mul {S} {x y : N} : x ∈ alg S → y ∈ alg Sᶜ → τ (x * y) = τ x * τ y
  symmetric {S : Set Site} (g : Perm Site) : S.Countable → (∀ s ∉ S, g s = s) → ∃ u ∈ unitary N, u ∈ alg S ∧ ∀ x, move g x = u * x * star u
  not_scalar : ∃ x : N, x ≠ τ x • 1

def blocks [Moves N] (p : Site → α) : Set N := {x | ∀ ε > 0, ∃ y ∈ ⨆ a, alg (p ⁻¹' {a}), ‖x - y‖₂ < ε}

def IsExpectation [Moves N] (p : Site → α) (x y : N) : Prop := y ∈ blocks p ∧ ∀ z ∈ blocks p, τ (star z * (x - y)) = 0

class Neumann (N : Type) [Hermitian N] : Prop where
  universal (A : Type) [TracialVonNeumannAlgebra A] : τ (1 : A) = 1 → (∃ d : ℕ → A, ∀ x, ∀ ε > 0, ∃ n, ‖x - d n‖₂ < ε) → ∃ f : A →⋆ₐ[ℂ] N, ∀ x, τ (f x) = τ x
  square {α β : Type} [Finite α] [Finite β] (p : Site → α) (q : Site → β) {x y z : N} :
    IsExpectation q x y → IsExpectation p y z → IsExpectation (fun s => (p s, q s)) x z

def _root_.GaussianFoundations.Mat.over (f : Mat ι κ) (N : Type) [Ring N] : Matrix κ ι N := .of fun k i => f.row k i

class Constants (N : Type) [Hermitian N] where
  k (N) : Lin
  [tensor : Tensor k]
  [complete : Complete k]
  proj {ι : Type} : k.Sub ι → Matrix ι ι N
  isProj {ι : Type} [Fintype ι] (A : k.Sub ι) : IsStarProjection (proj A)
  exists_proj {ι : Type} [Fintype ι] {p : Matrix ι ι N} : IsStarProjection p → ∃ A, proj A = p
  map_le_iff {ι κ : Type} [Fintype ι] [Fintype κ] {f : Mat ι κ} {A B} : A.map f ≤ B ↔ proj B * (f.over N * proj A) = f.over N * proj A
  rk_eq {ι : Type} [Fintype ι] (A : k.Sub ι) : rk A = ∑ i, tr (proj A i i)
  proj_perm {ι : Type} [Finite ι] (g) (A : k.Sub ι) : proj (perm g A) = (proj A).map (move g)

attribute [instance_reducible, instance] Constants.tensor
attribute [instance] Constants.complete
export Constants (k proj)

variable [Hermitian N] [Constants N]

def image [Fintype ι] (f : Matrix ι κ N) : (k N).Sub ι := Classical.epsilon (IsLeast {A | proj A * f = f})

def IsRational [Fintype ι] (𝓕 : Set (X → ℂ)) (A : X → (k N).Sub ι) : Prop :=
  ∀ ε > 0, ∃ (m n : ℕ) (φ : Fin n → X → ℂ) (a : Fin n → Matrix ι (Fin m) N),
    (∀ j, φ j ∈ 𝓕) ∧ ∀ᶠ x in cocountable, dist (A x) (image (∑ j, φ j x • a j)) ≤ ε

variable (N) in
structure FunctionField (𝓕 : Set (X → ℂ)) extends Lin where
  [tensor : Tensor toLin]
  [complete : Complete toLin]
  val {ι : Type} : toLin.Sub ι → X → (k N).Sub ι
  rational {ι : Type} [Fintype ι] (A : toLin.Sub ι) : IsRational 𝓕 (val A)
  exists_val {ι : Type} [Fintype ι] {B : X → (k N).Sub ι} : IsRational 𝓕 B → ∃ A, ∀ᶠ x in cocountable, val A x = B x
  map_le_iff {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {A B} : A.map f ≤ B ↔ ∀ᶠ x in cocountable, (val A x).map f ≤ val B x
  rk_val {ι : Type} [Finite ι] (A : toLin.Sub ι) : ∀ᶠ x in cocountable, rk (val A x) = rk A
  val_perm {ι : Type} [Finite ι] (g) (A : toLin.Sub ι) : ∀ᶠ x in cocountable, val (perm g A) x = perm g (val A x)

attribute [instance] FunctionField.tensor FunctionField.complete

instance {𝓕 : Set (X → ℂ)} : CoeOut (FunctionField N 𝓕) Lin := ⟨FunctionField.toLin⟩

def polynomials : Set (ℂ → ℂ) := {φ | ∃ p : Polynomial ℂ, ∀ t, φ t = p.eval t}

variable (N) in
abbrev Line := FunctionField N polynomials

end GaussianFoundations.Existence
