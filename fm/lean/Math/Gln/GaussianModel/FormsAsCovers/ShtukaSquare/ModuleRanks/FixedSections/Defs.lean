import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms
open Grand.Variety (ev od)
open scoped ENNReal NNReal
variable {R Λ : Type} [Sections R] [Ring Λ]

variable (R) in
structure Letter where
  (src tgt : ℚ)
  val : R

def Graded.letters (𝓡 : Graded ℚ R) : Set (Letter R) := {p | p.val ∈ 𝓡.sec (p.tgt - p.src)}

namespace SubquotientModule₂
variable (N N' : SubquotientModule₂ ℚ R Λ) (G : Gauge Λ)

def axis (t : ℚ) : Bool → Submodule Λ (N.V × N'.V)
  | true => (N.bot t).prod ⊤
  | false => (⊤ : Submodule Λ N.V).prod (N'.bot t)

def Alike (F : Set (Letter R)) (δ : ℝ≥0∞) : Prop := let U := N.prod N'
  ∃ (Rel : ℚ → Submodule Λ U.V) (T : Set Site), T.Countable ∧ U.bot ≤ Rel ∧
    (∀ t, ∀ c ∈ consts R, Lies Tᶜ c → (Rel t ⊓ U.part t).map (U.act t t c) ≤ Rel t) ∧
    ∀ p ∈ F, G ((Rel p.src ⊓ U.part p.src).map (U.act p.src p.tgt p.val)) (Rel p.tgt) ≤ δ ∧ ∀ i,
      G (U.part p.src) (Rel p.src ⊓ U.part p.src ⊔ N.axis N' p.src i) ≤ δ ∧ G (Rel p.tgt ⊓ U.part p.tgt ⊓ N.axis N' p.tgt i) (U.bot p.tgt) ≤ δ

end SubquotientModule₂

variable (R) in
structure BoundedRowFormula where
  (T src : ℚ)
  π : ℚ → ℚ → R → R
  θ : ℚ → R
  f : ℚ → Formula R

namespace BoundedRowFormula
variable (X : BoundedRowFormula R) (N : SubquotientModule₂ ℚ R Λ)

structure Over (𝓡 𝓡₁ : Graded ℚ R) (𝓓 : Set ℚ) : Prop where
  maps : 𝓡₁.Maps 𝓡 (fun _ => X.T) X.π
  const {c : R} : c ∈ consts R → c ∈ 𝓡.sec 0 ∧ c ∈ 𝓡₁.sec 0 ∧ ∀ t, X.π t t c = ev c * X.π t t 1
  mem (t : ℚ) : X.θ t ∈ 𝓡.sec (X.T - X.src)
  fix (t : ℚ) : X.π t t 1 * X.θ t = X.θ t
  formula {t : ℚ} : t ∈ 𝓓 → (X.f t).Over 𝓡 X.T

abbrev transferredModule (B : ℚ → Submodule Λ N.V) : SubquotientModule₂ ℚ R Λ :=
  ⟨N.V, fun a b s => N.act X.T X.T (X.π a b s), fun t => (N.top X.src).map (N.act X.src X.T (X.θ t)), B⟩

structure Gives (G : Gauge Λ) (𝓓 : Set ℚ) (δ : ℝ≥0∞) (B : ℚ → Submodule Λ N.V) : Prop where
  bot (t : ℚ) : N.bot X.T ≤ B t
  le {t : ℚ} : t ∈ 𝓓 → G ((X.transferredModule N B).top t ⊓ B t) ((X.f t).val N X.T) ≤ δ
  ge {t : ℚ} : t ∈ 𝓓 → G ((X.transferredModule N B).top t ⊓ (X.f t).val N X.T) (B t) ≤ δ

def letters (p : Letter R) : Set (Letter R) := let f := X.f p.tgt
  {⟨X.T, X.T, X.π p.src p.tgt p.val⟩, ⟨X.src, X.T, X.θ p.src⟩, ⟨X.T, f.tgt, f.L⟩, ⟨f.src, f.tgt, f.E⟩}

end BoundedRowFormula

variable (R) in
structure Stencil (k : ℕ) where
  (deg deg' : Fin k → ℚ)
  (q c : Fin k → Fin k → R)
  mem (r i : Fin k) : q r i ∈ sec R (deg r)
  mem' (r i : Fin k) : c r i ∈ sec R (deg' r)

namespace Stencil
variable {k : ℕ} (P : Stencil R k) (N : SubquotientModule₂ ℚ R Λ) (π : ℚ → ℚ → R → consts R) (T : ℚ)

def coeff (r i : Fin k) : R := ev (od (ev (P.c r i)))

def coeffs : Set (ℚ × R) := .range fun p : Fin k × Fin k => (P.deg' p.1, P.coeff p.1 p.2)

def needs (𝓡 : Graded ℚ R) : Set (ℚ × R) := Prod.map id ev '' 𝓡.all ∪ .range fun p : Fin k × Fin k => (P.deg p.1, od (P.q p.1 p.2))

abbrev sheaf : SubquotientModule₂ ℚ R Λ := (N.pull (fun _ => T) fun a b s => (π a b (ev s)).1).quot fun t =>
  ⨆ r, (N.top (T - P.deg' r)).map (N.act (T - P.deg' r) T (∑ i, (π (t - P.deg r) t (od (P.q r i))).1 * P.coeff r i))

def IsFixed (A : Set R) (ε : ℝ) : Prop := ∀ r, ∃ w : ℚ, 0 ≤ w ∧ w ≤ ε ∧ ∃ σ ∈ sec R w, IsUnit σ ∧ ∀ i, ∃ a ∈ A, ‖ev a * od σ - P.q r i‖ ≤ ε

end Stencil
end FormsAsCovers.Blur.ModuleRanks
