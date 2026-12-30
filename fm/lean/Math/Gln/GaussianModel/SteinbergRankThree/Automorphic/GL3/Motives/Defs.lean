import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.Statement

noncomputable section
namespace SteinbergRankThree.Full
open Filter Polynomial Automorphic GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors
open Weights.Statement (Reps IsSystem rootsIn ResidueFieldSize)

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G]

structure IsPure (d : ℕ) (α : Place F → Multiset ℂ) : Prop where
  norm_eq : ∀ᶠ v in cofinite, ∀ z ∈ α v, ‖z‖ = 1
  galois : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (Q : Place F → M[X]) (ρ : Reps 2 F M d) (e : M →+* ℂ) (w : ℕ),
    IsSystem Q ρ ∧ ∀ᶠ v in cofinite, rootsIn e (Q v) = (α v).map fun z : ℂ => z * (√(ResidueFieldSize v) ^ w : ℝ)

structure Above (frob : ℕ → G) (H : Subgroup G) (Fr : Place F → H) : Prop where
  isOpen : IsOpen (H : Set G)
  index : H.index = Module.finrank ℚ F
  isChar {d} {f : H → ℂ} : IsChar d f → IsChar (Module.finrank ℚ F * d) (ind f)
  induce {d} {f : H → ℂ} : IsChar d f → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0,
    Real.log p * ind f (frob p ^ j) = localSum (fun v k => f (Fr v ^ k)) (p ^ j)

def HasSystems (frob : ℕ → G) : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ (H : Subgroup G) (Fr : Place K → H), Above frob H Fr ∧
  ∀ {d α}, IsPure d α → ∃ φ, IsChar d φ ∧ ∀ᶠ v in cofinite, ∀ j : ℕ, φ (Fr v ^ j) = ((α v).map (· ^ j)).sum

variable (G) in
structure Motivic [MeasurableSpace G] extends Weil ℚ G where
  frob : ℕ → G
  Fr_eq (v) : Fr v = frob (pnorm v)
  pos_frob {p : ℕ} : p.Prime → pos (frob p) = Real.log p
  terms_eq {d f} : IsChar d f → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, toLGroup.terms f (Real.log (p ^ j : ℕ)) = f (frob p ^ j)
  systems : HasSystems frob

end SteinbergRankThree.Full
