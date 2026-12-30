import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Defs

noncomputable section
namespace ShtukaTheory.Shtuka
open Filter TensorProduct

variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  (W : HeightedPlaceSystem) (V : I → GalRep R O)

def Frames (A : I → Set GalQ) : Prop := ∃ e, ∀ᶠ i in I.𝒰, ∃ g, (V i).IsFrame e g ∧ A i = ⋃ j, (V i).cls e (g j)

def Large (x : I → ℝ) : Prop := ∀ k : ℕ, ∀ᶠ i in I.𝒰, I.U i ^ k ≤ x i

abbrev spreadFlag (A : I → Set GalQ) (x s : I → ℝ) {n : I → ℕ} (y : ∀ i, W.Flag (Res R M (n i))) (i : I) :
    W.Flag (Res R (O ⊗[R] M) (n i)) := (V i).spread W (A i) (x i) (s i) (y i)

class HasCore : Prop where
  core {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr} {s : I → ℝ} {Y : I → W.Boxes R M} :
    Small V tr → (∀ i, 0 < s i) → W.LowLattice Y s → Core W V tr s Y

end ShtukaTheory.Shtuka
