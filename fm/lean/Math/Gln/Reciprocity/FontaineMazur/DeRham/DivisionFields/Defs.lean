import Gln.Reciprocity.FontaineMazur.DeRham.Noise.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BoundedConductor
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw

noncomputable section

open Real Matrix NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Cover

namespace FontaineMazurTheory.DeRham

variable {Ω r m : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]
  {ℓ : ℕ} [Fact ℓ.Prime]

structure Setting.Constants where
  (k a : ℕ)
  k_pos : 0 < k
  a_pos : 0 < a
  (tate compares discr : ℝ)

structure Setting (ρ : Gal(Ω/ℚ) →* Matrix r r ℤ_[ℓ]) (τ : Gal(Ω/ℚ) →* Matrix m m ℤ_[ℓ]) (ι : Type) [Fintype ι]
    (first w : ℕ) (c : Setting.Constants) (n : ℕ) where
  F : Type
  [field : Field F]
  [numberField : NumberField F]
  [isGalois : IsGalois ℚ F]
  [algebra : Algebra F Ω]
  ker_le : (restrict Ω F).ker ≤ (matrixMod ρ n).ker
  ramified_lt : ∀ p ∈ Primes.ramified F, p < first
  (𝔡 Δ : ℝ)
  different_nonneg : 0 ≤ 𝔡
  discr_le_different : logRootDiscr F ≤ 𝔡 * log ℓ + c.discr
  discr_le_level : logRootDiscr F ≤ c.discr * (n + 1)
  Λ : DepthSpace
  G : Ground Λ
  [registers : Registers G]
  P : PrimeDepths Λ
  V : PlaceDepths P (Primes.ramified F) (Primes.law F)
  Q : Form Gal(F/ℚ)
  L : Energy G Gal(F/ℚ) (P ℓ) Δ
  curves : ∀ d > (0 : ℝ), ∃ S : _ → G.Sub, IsCurve V.toPlaces Q d S ∧ IsLoss G.tensor S d (P ℓ) 𝔡 L ∧
    ∀ p : ℕ, p.Prime → p ∉ Primes.ramified F → IsLoss G.tensor S d (P p) 0 0
  cyclotomic : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ
  hasTate : Tate.HasTate P ℓ cyclotomic ι w c.tate
  compares : ∀ {A : Type} [AddCommGroup A] [Finite A] (σ : Gal(F/ℚ) → Equiv.Perm A) (f : (m → ℤ_[ℓ]) →+ A),
    Function.Surjective f → (∀ v : A, ℓ ^ n • v = 0) → (∀ g v, σ (restrict Ω F g) (f v) = f (τ g *ᵥ v)) →
    TruncatedTateFiltrationsNoise.Compares (fun μ b => {y | L.FiltrationFunctionalLECost μ y b}) σ cyclotomic w (ℓ ^ (n + c.a)) c.k c.compares

attribute [instance] Setting.field Setting.numberField Setting.isGalois Setting.algebra Setting.registers

theorem Setting.hasCurve {ρ : Gal(Ω/ℚ) →* Matrix r r ℤ_[ℓ]} {τ : Gal(Ω/ℚ) →* Matrix m m ℤ_[ℓ]} {ι : Type} [Fintype ι]
    {first w n : ℕ} {c} (s : Setting ρ τ ι first w c n) : s.G.HasCurve s.V.toPlaces s.Q :=
  (s.curves 1 one_pos).imp fun _ h => h.1

end FontaineMazurTheory.DeRham
