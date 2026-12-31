import Gln.GaussianModel.Foundations.Slopes.Height
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology
open scoped Pointwise
variable (k : Type) [Field k] {ι κ μ : Type} {V : Type} [AddCommGroup V] {L : Lin}

class Ground extends IsAlgClosed k where
  i : k
  i_sq : i ^ 2 = -1
  two_ne : (2 : k) ≠ 0

def IsGraph (G : L.Sub (Unit ⊕ Unit)) (f : L.M → L.M) : Prop := ∀ x, x ∈ G ↔ x (.inr ()) = f (x (.inl ()))

class Scalars (L : Lin) [World L] [Module k L.M] : Prop where
  graph (a : k) : ∃ G : L.Sub (Unit ⊕ Unit), IsGraph G (a • ·) ∧ Neutral G ∧ On ∅ G

def curve : WeierstrassCurve.Affine k := ⟨0, 0, 0, -1, 0⟩

def M : Type := (curve k).Point

open Classical in
instance : AddCommGroup (M k) := inferInstanceAs (AddCommGroup (curve k).Point)

variable {k}

def coord : M k → Fin 4 → k
  | .zero => ![0, 0, 1, 0]
  | .some x y _ => ![1, x, x ^ 2, y]

def line (p : M k) : Submodule k (Fin 4 → k) := k ∙ coord p

def act [Module k V] (f : Matrix κ ι k) (x : ι → V) (a : κ) : V := ∑ᶠ i, f a i • x i

structure IsBundle (E : M k → Submodule k (ι → k)) : Prop where
  rank_eq (p q) : Module.finrank k (E p) = Module.finrank k (E q)
  algebraic : ∃ (d n : ℕ) (A : Matrix (Fin n) ι (MvPolynomial (Fin 4) k)), (∀ a i, (A a i).IsHomogeneous d) ∧
    ∀ p v, v ∈ E p ↔ act (A.map (MvPolynomial.eval (coord p))) v = 0

variable (k) in
structure Point (L : Lin) [Module k L.M] where
  pull {ι : Type} [Finite ι] (E : M k → Submodule k (ι → k)) : L.Sub ι
  junk {ι : Type} [Finite ι] {E : M k → Submodule k (ι → k)} : ¬IsBundle E → pull E = ⊥
  top : pull (ι := Unit) (fun _ => ⊤) = ⊤
  prod {ι κ : Type} [Finite ι] [Finite κ] {E F} {G : M k → Submodule k (ι ⊕ κ → k)} : IsBundle E → IsBundle F →
    (∀ p v, v ∈ G p ↔ v ∘ .inl ∈ E p ∧ v ∘ .inr ∈ F p) → pull G = (pull E).prod (pull F)
  image {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : M k → Submodule k (ι → k)} {F : M k → Submodule k (κ → k)} :
    IsBundle E → IsBundle F → (∀ p, act f '' (E p : Set (ι → k)) = F p) → act f '' (pull E : Set (ι → L.M)) = pull F
  kernel {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E F} : IsBundle E → IsBundle F →
    (∀ p (v : ι → k), v ∈ F p ↔ v ∈ E p ∧ act f v = 0) → ∀ x : ι → L.M, x ∈ pull F ↔ x ∈ pull E ∧ act f x = 0

def mixed (X : Set (ι → V)) (Y : Set (κ → V)) : Set (ι × κ → V) :=
  {x : ι × κ → V | ∀ b, (fun a => x (a, b)) ∈ X} + {y : ι × κ → V | ∀ a, (fun b => y (a, b)) ∈ Y}

structure Presentation (E : M k → Submodule k (μ → k)) where
  (ι κ : Type)
  [finite₁ : Finite ι]
  [finite₂ : Finite κ]
  E₁ : M k → Submodule k (ι → k)
  E₂ : M k → Submodule k (κ → k)
  f : Matrix (ι × κ) μ k
  bundle : IsBundle E
  bundle₁ : IsBundle E₁
  bundle₂ : IsBundle E₂
  mem (p q v) : v ∈ E (p + q) ↔ act f v ∈ mixed (E₁ p) (E₂ q)

attribute [instance] Presentation.finite₁ Presentation.finite₂

namespace Point
variable [Module k L.M]

instance : CoeFun (Point k L) fun _ => ∀ {ι : Type} [Finite ι], (M k → Submodule k (ι → k)) → L.Sub ι := ⟨fun P => @pull _ _ _ _ P⟩

def HasCoords (P : Point k L) (x y : AddMonoid.End L.M) : Prop := ∀ v, v ∈ P line ↔ ∃ w, v = ![w, x w, x (x w), y w]

def IsTurn [Ground k] (P Q : Point k L) : Prop := ∀ v, v ∈ P line ↔ ![v 0, -v 1, v 2, (Ground.i : k) • v 3] ∈ Q line

structure IsSum [Sited L] (P Q R : Point k L) : Prop where
  indep : Indep (P line) (Q line)
  mem {μ : Type} [Finite μ] {E : M k → Submodule k (μ → k)} (e : Presentation E) (x) :
    x ∈ R E ↔ act e.f x ∈ mixed (P e.E₁) (Q e.E₂)

variable [Ranked L] [Degrees L] (P : Point k L)

structure Over (K : Class L) : Prop where
  mem {ι : Type} [Finite ι] (E : M k → Submodule k (ι → k)) : K (P E)
  bdl : Bdl (P line)

def naive : ℝ := ht (P line) / 2

def tateHeightQuotient (r : ℕ) : ℝ := ht (P fun p => line (2 ^ r • p)) / 2 / 4 ^ r

def canonical : ℝ := limUnder atTop P.tateHeightQuotient

end Point
end GaussianFoundations.Points
