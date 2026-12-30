import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.LocalSolutions
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.SplitConditions
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.CongruentCurves
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.Peaks
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.AverageCount
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta
open Mx
open GaussianFoundations (Lin Sheaves Places)

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : ModelOverPrimes.Zones L} {M : ModelOverPrimes.Mx Z} {S : ModelOverPrimes.Sites Z.D} {𝒲 : HeightedPlaceSystem} {I : 𝒲.In S}
  (d : Disjoint M.sites I.sites)

def Mx.matrixConditionReductionAt (Ω : Type) [Finite Ω] [Nonempty Ω] (ω : 𝒲.Place) {Δ : ℝ} (p : 0 < Δ) : MatrixConditionReduction (𝒲.L Ω) (share 𝒲 ω Δ) M.ultra (𝒲.pri ω) Δ :=
  solver M (I.embed Ω).toIsSpec (Global.on_sub d) (I.site ω) p (I.len_eval ω Δ) (I.prime_site ω)

def Mx.counts (A Ω : Type) [Fintype A] [Nonempty A] [Finite Ω] [Nonempty Ω] : Counts 𝒲 A Ω where
  gen := Global.gen M I
  loc := Global.loc M I
  gen_le := Global.gen_le d
  loc_le {ω _ _ _} P Q p ok := (matrixConditionReductionAt d Ω ω p).loc_le P Q ok
  loc_add_le {ω _ _ _} P Q p _ := (matrixConditionReductionAt d Ω ω p).loc_add_le P Q
  gen_map := Global.gen_map d
  gen_le_loc := Global.gen_le_loc d
  liouville := Global.liouville d
  loc_graded {ω _ _ _ _ _} P p := (matrixConditionReductionAt d Ω ω p).loc_graded P
  loc_split {ω _ _ _ _ _} o p := (matrixConditionReductionAt d Ω ω p).loc_split o
  transport {ω _ _ _ _ _ _} π P p := (matrixConditionReductionAt d Ω ω p).transport π P
  peaks {ω _ _ _ _ _ _ _ _ _} P Q p ok hC hc _ := (matrixConditionReductionAt d Ω ω p).peaks P Q ok hC hc
  average := Global.average d

theorem hasCounts (I : 𝒲.In S) (M : ModelOverPrimes.Mx Z) : HasCounts 𝒲 :=
  (M.exists_apart I.countable).elim fun _ d => ⟨fun A Ω _ _ _ _ => ⟨counts d A Ω⟩⟩

end ShtukaTheory.Theta
