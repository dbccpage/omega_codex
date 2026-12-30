import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Notation

namespace ShtukaTheory.Shtuka
open Filter TensorProduct

class HasCross (W : HeightedPlaceSystem) : Prop where
  cross {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr} {A : I → Set GalQ} {x s Δ : I → ℝ}
      {n p j : I → ℕ} {y : ∀ i, W.Flag (Res R M (n i))} :
    Small V tr → Frames V A → I.Admissible x → (∀ i, 0 < s i) → I.Modulus n → (W.generic I).State y → W.Low y s →
    Good V p → I.Moderate (fun i => (p i : ℝ) ^ j i) → (∀ k : ℕ, ∀ᶠ i in I.𝒰, Δ i * I.U i ^ k ≤ s i) →
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Mor (spreadFlag W V A x s y)
      (spreadFlag W V (fun i => {σ | σ * (W.frob (ω i) ^ j i)⁻¹ ∈ A i}) (fun i => (p i : ℝ) ^ j i * x i)
        (fun i => (p i : ℝ) ^ j i * s i) y)
      fun i => Res.map (n i) ((LinearMap.mulRight R ((V i).ρ (W.frob (ω i)) ^ j i)).rTensor M)

end ShtukaTheory.Shtuka
