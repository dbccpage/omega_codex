import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.IteratedSequences
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Defs

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights Set

@[simps] def factor {K : Lin} [Tensor K] [ValuedField K] {P : Type} (N : Space K P) (deg : Bool → ℝ) (g : ℕ) : Amb K P :=
  ⟨N.sites, N.lat, N.kernel, N.rank, deg, g, 1⟩

def stretch (u : MainLog) (i : Bool) : ℝ := bif i then 1 else u.1.exp

def rod (s r : ℝ) (n : ℕ) (i : Bool) (k : ℕ) : Multiset Member := blocks (s / n) r ((bif i then 1 else k) * n) ((bif i then k else 1) * n)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

inductive IsBasic (ℓ r : ℝ) (m n : ℕ) (O : ℕ → Sys (Fun E) × ℝ) (u : MainLog) : Amb 𝓛.K 𝓛.Q.P → Prop
  | base {N : Space 𝓛.K 𝓛.Q.P} {g} : N.Valid → 𝓛.Reduces u ((O g).1 * prod S j (rod (ℓ ^ 2 / m) r n true 1)) N.toSample₂ → g ∈ Icc 1 9 →
    IsBasic ℓ r m n O u (factor N 0 g)
  | rod {N : Space 𝓛.K 𝓛.Q.P} {i k a} : N.Valid → 𝓛.Reduces u ((O 0).1 * prod S j (rod (ℓ ^ 2 / m) r n i (k * m + 1))) N.toSample₂ → 0 ≤ a →
    stretch u i * (k * ℓ ^ 2) - a ∈ Icc ℓ (9 * ℓ) → IsBasic ℓ r m n O u (factor N (Pi.single i a) 0)

structure IsBoundedDegreeFamily (H η ℓ r : ℝ) (m n : ℕ) (O : ℕ → Sys (Fun E) × ℝ) (u : MainLog) (U : Set Lattices.Lat) (𝒦 : Kit.Data 𝓛.K 𝓛.Q.P) : Prop where
  w : 𝒦.w = 𝓛.Q.w
  γ : 𝒦.γ = 𝓛.γ
  side (z) : 𝒦.side z ↔ 𝓛.Q.plane z ∈ U
  H_eq : 𝒦.H = H
  η_eq : 𝒦.η = η
  unit {g} : g ≤ 9 → 𝒦.unit g = (O g).2 / u.1.exp
  basic : 𝒦.Basic = IsBasic 𝓛 ℓ r m n O u
  canonical : 𝒦.Canonical (4 * m ^ 2)

def HasBoundedDegreeFamilies : Prop := ∃ C : ℕ, ∀ H ≥ 2, ∀ η ∈ Ioc (0 : ℝ) 1, ∀ ℓ ∈ Ioc 0 ((η / H) ^ C), ∃ m : ℕ, (m : ℝ) ∈ Icc ℓ⁻¹ (ℓ⁻¹ ^ C) ∧
  ∀ r ∈ Icc (ℓ⁻¹ ^ C) ℓ⁻¹.exp, ∀ 𝒰 : Finset (Set Lattices.Lat), (∀ U ∈ 𝒰, MeasurableSet U) →
    ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ n in atTop, ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10,
      𝓛.Likely (ℓ ^ 2 * ℓ ^ (2 * datum.d)) fun u => ∀ U ∈ 𝒰, ∃ 𝒦 : Kit 𝓛.K 𝓛.Q.P, IsBoundedDegreeFamily 𝓛 H η ℓ r m n O u U 𝒦.toData

end RankTwoForms.Lift
