import Gln.Reciprocity.LocalLanglands.Compatibility.Statement

set_option autoImplicit false

open Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Artin
open LocalLanglandsTheory WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal)

def invariants {G : Type} [Group G] {n : ℕ} (r : G →* LocalLanglandsTheory.Mat n) : Submodule ℂ (Fin n → ℂ) := ⨅ g, LinearMap.ker (r g - 1).mulVecLin

def St_roots : Prop := (∀ (n : ℕ) (F : LocalLanglandsTheory.Mat n), (∀ a : Multiset ℂ, (∀ m : ℕ, (F ^ m).trace = (a.map (· ^ m)).sum) → a = F.charpoly.roots) ∧
    ∀ M : ℕ, 0 < M → F ^ M = 1 → (∀ α ∈ F.charpoly.roots, α ^ M = 1) ∧ ∀ U : Submodule ℂ (Fin n → ℂ), (∀ y ∈ U, F.mulVecLin y ∈ U) →
      ∃ b : Multiset ℂ, b.card = Module.finrank ℂ U ∧ (∀ α ∈ b, α ^ M = 1) ∧ ∀ c : ℂ, detOn (1 - c • F) U = (b.map fun α => 1 - α * c).prod) ∧
  (∀ (n : ℕ) (J : LocalLanglandsTheory.Mat n), J * J = 1 → Module.finrank ℂ (Module.End.eigenspace J.mulVecLin 1) + Module.finrank ℂ (Module.End.eigenspace J.mulVecLin (-1)) = n ∧
    J.trace = (Module.finrank ℂ (Module.End.eigenspace J.mulVecLin 1) : ℂ) - Module.finrank ℂ (Module.End.eigenspace J.mulVecLin (-1)) ∧
    J.det = (-1) ^ Module.finrank ℂ (Module.End.eigenspace J.mulVecLin (-1))) ∧
  ∀ (k : Fld) (n : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat n), IsArtin r → ∃ M : ℕ, 0 < M ∧ ∀ g, r g ^ M = 1

def St_sums : Prop := ∀ (k : Fld) (n : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat n),
  (∀ (n' : ℕ) (r' : Gal k →* LocalLanglandsTheory.Mat n'), IsArtin r → IsArtin r' → ∃ s : Gal k →* LocalLanglandsTheory.Mat (n + n'), IsArtin s ∧ (∀ g, (s g).trace = (r g).trace + (r' g).trace) ∧
    Module.finrank ℂ (invariants s) = Module.finrank ℂ (invariants r) + Module.finrank ℂ (invariants r')) ∧
  (∀ (r' : Gal k →* LocalLanglandsTheory.Mat n) (a : LocalLanglandsTheory.Mat n), a * aᴴ = 1 → (∀ g, r g * a = a * r' g) → Module.finrank ℂ (invariants r) = Module.finrank ℂ (invariants r')) ∧
  (Irred r → Module.finrank ℂ (invariants r) = if ∀ g, (r g).trace = 1 then 1 else 0)

end MainClauses.ArithmeticGeometry.Artin
