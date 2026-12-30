import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Motives.FlagAutomorphisms
import Gln.GaussianModel.Foundations.LargeExtensions.Defs

namespace GaussianFoundations.Motives
open Galois Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) {Z : Flow} {ℓ r n : ℕ} [Fact ℓ.Prime]

structure Carries (θ : PrimePlace L → Z) (S : System ℓ r) (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ) : Prop where
  range (z) : ∃ g, Z.pos g = 0 ∧ π g = π z
  angles : HoldsForMostPlaces D fun x => spectrum ℂ (π (θ x)).1 = {z | z ∈ S.angles x.1}

end GaussianFoundations.Motives
