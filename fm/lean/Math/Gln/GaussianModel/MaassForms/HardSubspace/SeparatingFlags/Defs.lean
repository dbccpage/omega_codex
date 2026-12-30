import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.BiasFlagCovariance
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Main

namespace Maass.HardSubspace₂.SeparatingFlags₂
open GaussianFoundations Filter
variable {L : Lin} [Ranked L] {ι : Type} [Finite ι]

def Lowers (g : Mat ι ι) (y : GaussianFoundations.Flag (L.Sub ι)) (w : ℝ) : Prop := ∀ t, ∀ v ∈ y t, g.app v ∈ y (t - w)

structure Tests where
  (n J : ℕ)
  pos : 0 < n
  g : Fin J → Mat (Bits n) (Bits n)

structure Tests.Fits (r : Tests) (c b ε : ℝ) (y : GaussianFoundations.Flag (L.Sub (Bits r.n))) : Prop where
  lawSupportedInIcc₂ : y.LawSupportedIn (Set.Icc (-b) b)
  norm : c ^ 2 * r.n * 2 ^ r.n ≤ ‖y‖ ^ 2
  mean : -ε ≤ y.mean
  semistable (Y : L.Sub Unit) : y.meanOn (Y.pow _) ≤ ε
  lowers (t : Fin r.J) : Lowers (r.g t) y (Real.log (2 * (t.1 + 1)))

def NoExpanders (P : Class L) : Prop := ∃ c > (0 : ℝ), ∀ r : Tests, ∃ (b : ℝ) (y : GaussianFoundations.Flag (L.Sub (Bits r.n))), (∀ t, P (y t)) ∧ r.Fits c b 0 y

class Lists : Prop where
  out : ∃ c > (0 : ℝ), ∃ (C : ℝ) (b : Tests → ℝ), ∀ (K : Type) [Field K] [NumberField K] (R : Finset Tests) (n : ℕ), ∀ ε > (0 : ℝ),
    ExistsAdmissibleModel K fun L _ => Nonempty (NearCube (Neutral : Class L) n C ε) ∧
      ∀ r ∈ R, ∃ y : GaussianFoundations.Flag (L.Sub (Bits r.n)), (∀ t, Neutral (y t)) ∧ r.Fits c (b r) ε y

class Category : Prop where
  out : ∃ (L : Lin) (_ : World L) (_ : AllFields .factorial L), (Neutral : Class L).HasSwaps ∧ Nonempty (GaussianFoundations.Statement.BitPermutationGraphs L) ∧
    NoExpanders (Neutral : Class L)

def HasSeparatingFlags (P : Class L) : Prop := ∃ C > (0 : ℝ), ∃ j₀ : ℕ, ∀ r : Request, j₀ ≤ r.level → (∀ j, Function.Injective ((r.g j).app (M := ℤ))) →
  ∃ y : GaussianFoundations.Flag (L.Sub (Bits (2 ^ r.level))), (∀ t, P (y t)) ∧ y.LawSupportedIn (Set.Icc (-1) 1) ∧ C⁻¹ ≤ displacement y unimodular_swap ∧
    ∀ j, ∃ z : GaussianFoundations.Flag (L.Sub _), (∀ t, z t = ((y t).right _).map (r.g j)) ∧
      (y.map (repeats _)).d2 z / √(2 ^ (r.k j + 2 ^ r.level)) ≤ C * (√(r.k j) + Real.log (2 * r.J)) / √(2 ^ r.level)

end Maass.HardSubspace₂.SeparatingFlags₂
