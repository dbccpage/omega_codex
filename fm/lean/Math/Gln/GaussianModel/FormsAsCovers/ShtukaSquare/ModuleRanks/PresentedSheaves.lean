import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.LabelledRing

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
variable {R R₂ Λ : Type} [Sections R] [Ring Λ]

variable (R Λ) in
structure Presentation (k : ℕ) where
  W : Type
  [group : AddCommGroup W]
  [module : Module Λ W]
  const : consts R →+* Module.End Λ W
  deg : Fin k → ℚ
  q : Fin k → Fin k → R
  mem (r i : Fin k) : q r i ∈ sec R (deg r)
  rel : Fin k → Submodule Λ (Fin k → W)

attribute [instance] Presentation.group Presentation.module

namespace Presentation
variable {k : ℕ} (P : Presentation R Λ k) (π : ℚ → ℚ → R → consts R)

def relations (t : ℚ) : Submodule Λ P.W := ⨆ (r) (c : consts R) (_ : Lies (Set.range fun s => even (odd (even s)))ᶜ c.1),
  (P.rel r).map (∑ i, P.const (π (t - P.deg r) t (od (P.q r i)) * c) ∘ₗ .proj i)

abbrev sheaf : SubquotientModule₂ ℚ R Λ := ⟨P.W, fun a b s => P.const (π a b (ev s)), ⊤, P.relations π⟩

def needs (𝓡 : Graded ℚ R) : Set (ℚ × R) := Prod.map id ev '' 𝓡.all ∪ .range fun p : Fin k × Fin k => (P.deg p.1, od (P.q p.1 p.2))

def IsFixed (A : Set R) (Θ : ℝ → R) (ε : ℝ) : Prop := ∀ r, ∃ w : ℚ, 0 ≤ w ∧ w ≤ ε ∧ ∃ σ ∈ sec R w, IsUnit σ ∧
  ∀ i, ∃ a ∈ A, ‖Θ (P.deg r - w) * ev a * od σ - P.q r i‖ ≤ ε

end Presentation

abbrev SubquotientModule₂.box (N : SubquotientModule₂ ℚ R Λ) (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → R) : SubquotientModule₂ (ℚ × ℚ) R₂ Λ := N.pull Prod.snd Φ

abbrev SubquotientModule₂.slice (B : SubquotientModule₂ (ℚ × ℚ) R₂ Λ) (y : R → R₂) (T : ℚ) : SubquotientModule₂ ℚ R Λ := B.along (·, T) y

abbrev SubquotientModule₂.blur (N : SubquotientModule₂ ℚ R Λ) (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → R) (y : R → R₂) (𝔞 : Set ((ℚ × ℚ) × R₂)) (T : ℚ) : SubquotientModule₂ ℚ R Λ := ((N.box Φ).cut 𝔞).slice y T

end FormsAsCovers.Blur.ModuleRanks

namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent ModuleRanks
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 ℒ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ]

def Square.graded (S : Square L n) : Graded (ℚ × ℚ) S.R where
  sec D := S.sec (D.1, D.2)
  one_mem := by simpa using! S.one_mem
  mul_mem h k := by simpa using S.mul_mem h k

def Square.eqs (S : Square L n) (𝓢 : Graded (ℚ × ℚ) S.R) (A : Set (Label n)) : Set ((ℚ × ℚ) × S.R) := {p ∈ 𝓢.all | S.Nearly A 1 0 p.2}

namespace Cells
variable (𝓒 : Cells n 𝔎 ℒ) (l : ℒ)

theorem exists_reps : ∃ c : Fin (𝓒.index l) → 𝓒.cell ⊥, ∀ g ∈ 𝓒.cell ⊥, ∃! i, (c i).1⁻¹ * g ∈ 𝓒.cell l := by
  obtain ⟨k, c, e, h⟩ := 𝓒.cosets (bot_le (a := l))
  rw [e, 𝓒.index_bot, one_mul]; exact ⟨c, h⟩

def rep : Fin (𝓒.index l) → 𝓒.cell ⊥ := (𝓒.exists_reps l).choose

def coset (i : Fin (𝓒.index l)) : Set (Label n) := 𝓒.box {h | (𝓒.rep l i).1⁻¹ * h ∈ 𝓒.cell l} .univ

end Cells
end FormsAsCovers.Blur.Diagonal
