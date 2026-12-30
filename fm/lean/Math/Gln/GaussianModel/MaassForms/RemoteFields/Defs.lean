import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Defs
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.LargeExtensions.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Filter Topology MeasureTheory
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {I ι : Type} [Finite ι] (D : PrimeDivisors L Nat.Primes)

def win (x : PrimePlace L) : ℕ := ⌊Real.log x.1⌋₊

def depth (x : PrimePlace L) : ℝ := Real.log x.1 / x.1 * order (D.div x.1) x.2

variable (𝒱 : Ultrafilter I) (x : I → PrimePlace L)

def AvoidsNegligiblePlaceSets : Prop := ∃ 𝒰 : Ultrafilter ℕ, ↑𝒰 ≤ (atTop : Filter ℕ) ∧ Tendsto x 𝒱 (inMeasure 𝒰 fun n : ℕ => window D 1 n)

def Typical (Θ : Theta L) (𝒱 : Ultrafilter I) (x : I → PrimePlace L) : Prop :=
  ∀ t, ∀ ε > 0, ∃ h > 0, ∀ᶠ i in 𝒱, thickDist Θ.primes (x i) h (Θ.A t) (Θ.A (t - Real.log (x i).1)) ≤ ε

structure IsLow (B : ℕ → L.Sub ι) : Prop where
  bdl (n) : Bdl (B n)
  tendsto : Tendsto (fun i => ht (B (win (x i)))) 𝒱 (𝓝 0)

instance hasLim_window (B : ℕ → L.Sub ι) : HasLim fun i => B (win (x i)) := HasLim.comp (K := fun _ => L) B _

def low : SubField (FieldUltrapower 𝒱 L) :=
  sInf {F | ∀ (ι : Type) [Finite ι] (B : ℕ → L.Sub ι), IsLow 𝒱 x B → F (ulim 𝒱 fun i => B (win (x i)))}

variable {𝒱} [Tensor Ω] [Complete Ω]

structure IsRemote (Θ : Theta L) (x : I → PrimePlace L) (red : Point (FieldUltrapower 𝒱 L) Ω) : Prop where
  heavy : AvoidsNegligiblePlaceSets Θ.primes 𝒱 x
  typical : Typical Θ 𝒱 x
  isReduction : IsReduction (fun i => (x i).2) (fun i => depth Θ.primes (x i)) (𝓝[>] 0) red

structure Facts (Θ : Theta L) (x : I → PrimePlace L) (red : Point (FieldUltrapower 𝒱 L) Ω) : Prop where
  low_iff {ι : Type} [Finite ι] {Y : (FieldUltrapower 𝒱 L).Sub ι} : low 𝒱 x Y ↔ ∃ B, IsLow 𝒱 x B ∧ (ulim 𝒱 fun i => B (win (x i))) = Y
  constants_le : (constants L).image (udiag 𝒱 L) ≤ low 𝒱 x
  swaps : ((constants L).image (udiag 𝒱 L)).Swaps (low 𝒱 x)
  exists_emb : ∃ j : SitedFieldEmbedding L Ω, ∀ {ι : Type} [Finite ι] (Z : L.Sub ι), j Z = red (udiag 𝒱 L Z)
  exists_low : ∃ c : PartialFieldEmb (low 𝒱 x) Ω, ∀ {ι : Type} [Finite ι] (Y : (FieldUltrapower 𝒱 L).Sub ι), c Y = red Y
  frobenius {Z : Flow} (N : Cover Θ Z) (θ : I → Z) : (∀ᶠ i in 𝒱, θ i ∈ N.act.periods (x i).2 ∧ Z.pos (θ i) = Real.log (x i).1) →
    ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, N.field B →
      low 𝒱 x (ulim 𝒱 fun i => N.act (θ i)⁻¹ B) ∧ red (ulim 𝒱 fun i => N.act (θ i)⁻¹ B) = red (udiag 𝒱 L B)
  algebraic {E : SubField L} : IsGaloisExt Θ.field E → ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, E B → ∃ Y, low 𝒱 x Y ∧ red Y = red (udiag 𝒱 L B)

class Fields : Prop where
  exists_over {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Theta L) {A : Set (PrimePlace L)} {𝒰 : Ultrafilter ℕ} {c : ENNReal} :
    ↑𝒰 ≤ (atTop : Filter ℕ) → 0 < c → (∀ᶠ n : ℕ in 𝒰, c ≤ window Θ.primes 1 n A) →
      ∃ 𝒱 : Ultrafilter (PrimePlace L), A ∈ 𝒱 ∧ 𝒱.map win = 𝒰 ∧ AvoidsNegligiblePlaceSets Θ.primes 𝒱 id ∧ Typical Θ 𝒱 id
  exists_weight_bound₂ {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Theta L) {A : Set (PrimePlace L)} :
    (∃ᶠ x in most Θ.primes, x ∈ A) → ∃ 𝒱 : Ultrafilter (PrimePlace L), A ∈ 𝒱 ∧ AvoidsNegligiblePlaceSets Θ.primes 𝒱 id ∧ Typical Θ 𝒱 id
  tendsto_most {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {I : Type} {𝒱 : Ultrafilter I} {x : I → PrimePlace L} :
    AvoidsNegligiblePlaceSets D 𝒱 x → Tendsto x 𝒱 (most D)
  facts {L Ω : Lin} [World L] [Sheaves L] [Places L] [Large L] [Tensor Ω] [Complete Ω] {Θ : Theta L} {I : Type} {𝒱 : Ultrafilter I}
    {x : I → PrimePlace L} {red : Point (FieldUltrapower 𝒱 L) Ω} : IsRemote Θ x red → Facts Θ x red

end Maass.Remote
