import Gln.GaussianModel.LanglandsGroup.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers Filter
open GaussianFoundations.Ideles (Place pnorm primeClass)
open Maass.Legs (primesAbove)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]

variable (E) in
abbrev IdeleClasses := Ideles.Class E ⧸ Ideles.U E 1

noncomputable def primeDegree (𝔭 : Place E) : ℕ := ArithmeticFunction.cardFactors (pnorm 𝔭)

variable (N E) in
structure Labels where
  group : Subgroup Z
  isOpen : IsOpen (group : Set Z)
  index : group.index = Module.finrank ℚ E
  cls : group →ₜ* IdeleClasses E
  cycles : ∀ᶠ p in cofinite, ∀ θ, IsFrobenius N p θ → ∃ g : primesAbove E p → Z,
    Function.Bijective (fun x : Σ 𝔭 : primesAbove E p, Fin (primeDegree 𝔭.1) => (↑(θ ^ x.2.1 * g x.1) : Z ⧸ group)) ∧
      ∀ 𝔭, ∃ u : group, u = (g 𝔭)⁻¹ * θ ^ primeDegree 𝔭.1 * g 𝔭 ∧ cls u = primeClass 𝔭.1

namespace Labels
variable (Λ : Labels N E)

structure IsFrob (𝔭 : Place E) (u : Λ.group) : Prop where
  cls : Λ.cls u = primeClass 𝔭
  power : ∃ p θ, 𝔭 ∈ primesAbove E p ∧ IsFrobenius N p θ ∧ u = θ ^ primeDegree 𝔭

def Represents (α : Place E → Multiset ℂ) : Prop := ∃ (d : ℕ) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ),
  ∀ᶠ 𝔭 in cofinite, ∀ u, Λ.IsFrob 𝔭 u → (ρ u).1.charpoly.roots = α 𝔭

end Labels

def Represents (Θ : Integers.Theta L) (α : Place E → Multiset ℂ) : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (Λ : Labels N E), Λ.Represents α

end LanglandsGroupTheory
