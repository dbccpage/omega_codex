import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Statement.SlidingFunctions

namespace GaussianFoundations.SlidingFunctions
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

def Tower.InClass (p : Nat.Primes) (z : Z) : Prop := ∃ g, (g * T.cls p * g⁻¹)⁻¹ * z ∈ T.inertia p

class HasPackets : Prop where
  theorems : T.Theorems
  every {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι} {w : Motive S ι → ℤ}
    {π : ∀ U : Motive S ι, T.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ} {p : Nat.Primes} {z} : (∀ U, T.Realises U (w U) (π U)) → S.Good p →
    (∀ U (g : T.above k), g.1 ∈ T.inertia p → π U g = 1) → T.InClass p z →
    ∀ U (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup), g = Z.phase (z ^ n) → σ = T.galois (z ^ n) →
      (π U g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w U : ℝ) / 2) : ℝ) : ℂ))
  connected {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι} {w : Motive S ι → ℤ}
    {π : ∀ U : Motive S ι, T.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ} : (∀ U, T.Realises U (w U) (π U)) →
    ∃ N : Subgroup GalQ, IsOpen (N : Set GalQ) ∧ N ≤ k.fixingSubgroup ∧ IsPreconnected ((fun g U => π U g) '' {g | T.galois g.1 ∈ N})

end GaussianFoundations.SlidingFunctions
