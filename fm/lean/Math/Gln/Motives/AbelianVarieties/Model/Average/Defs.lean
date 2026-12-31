import Gln.Motives.AbelianVarieties.Model.PrimeDivisors
import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.EmbeddingsHeights
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L]

open Classical in
def av (D : PrimeDivisors L Nat.Primes) (m : PrimePlace L → GaussianFoundations.Flag (L.Sub Unit)) : GaussianFoundations.Flag (L.Sub Unit) :=
  if h : Marks D m then (GaussianFoundations.Motives.average D (unitLoads h.supp.choose) 1 fun ω => (m ω)) else 0

variable {D : PrimeDivisors L Nat.Primes} {m : PrimePlace L → GaussianFoundations.Flag (L.Sub Unit)}

theorem Marks.avg (h : Marks D m) (T : Finset Nat.Primes) : GaussianFoundations.Motives.Avg D (unitLoads T) 1 fun ω => (m ω) :=
  ⟨unitLoads_nonneg T, one_pos, h.marks.map fun y => y⟩

theorem av_eq_average₂ (h : Marks D m) {T : Finset Nat.Primes} (z : ∀ ω : PrimePlace L, ω.1 ∉ T → m ω = 0) :
    (av D m) = GaussianFoundations.Motives.average D (unitLoads T) 1 fun ω => (m ω) := by
  have k {U : Finset Nat.Primes} (u : ∀ ω : PrimePlace L, ω.1 ∉ U → m ω = 0) (p v) : (1 * unitLoads U p) • (m (p, v)) = (m (p, v)) := by
    by_cases i : p ∈ U
    · rw [unitLoads_of_mem i, one_mul, GaussianFoundations.Flag.one_smul]
    · rw [u (p, v) i]; exact GaussianFoundations.Flag.smul_zero _
  have e := GaussianFoundations.Motives.average_congr (h.avg h.supp.choose) (h.avg T) fun p => .of_forall fun v => (k h.supp.choose_spec p v).trans (k z p v).symm
  rw [GaussianFoundations.Flag.one_smul, GaussianFoundations.Flag.one_smul] at e
  rw [av, dif_pos h]
  exact e

def Zones.hn (Z : Zones L) (C : AlgebraicPrime → GaussianFoundations.Flag (L.Sub Unit)) : GaussianFoundations.Flag (L.Sub Unit) := av Z.D fun ω => C (Z.pri ω)

end ShtukaTheory.ModelOverPrimes
