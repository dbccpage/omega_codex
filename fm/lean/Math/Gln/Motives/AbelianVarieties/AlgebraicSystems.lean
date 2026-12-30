import Gln.Motives.AbelianVarieties.Shtukas.Count.DitheredReadings
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.DitheredReadings
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags

abbrev Spaces.toAlg (S : Spaces) : FiniteCoverTheory.Shtuka₂.Spaces where
  L := S.L
  map := S.map
  inl := S.inl
  chart := S.chart

abbrev System.toAlg (S : System) : FiniteCoverTheory.Shtuka₂.System where
  toSpaces := S.toSpaces.toAlg
  total_eq := S.total_eq
  exists_map := S.exists_map
  map_refl := S.map_refl
  map_trans := S.map_trans
  exists_inl := S.exists_inl
  map_inl := S.map_inl
  assoc := S.assoc
  unit := S.unit
  pair_chart' c c' h := S.pair_chart h c c'
  law_chart c h := (S.displ_zero_chart h c).trans
    (congrArg (fun x : ℝ => ProbabilityTheory.gaussianReal 0 x.toNNReal) (S.size_chart_sq h c))
  chart_congr := S.chart_congr
  dist_read := S.dist_read
  move_chart := S.move_chart
  oplus_chart := S.oplus_chart

theorem Spaces.Exact.toAlg {S : System} (h : S.Exact) : S.toAlg.Exact := fun X Y => h X Y

namespace Count
variable {N S : System} {α : Type} [Fintype α] {μ : α → ℝ}

theorem IsMean.toAlg {Ψ : Rule N S α} (h : IsMean μ Ψ) : FiniteCoverTheory.Shtuka₂.Count.IsMean (N := N.toAlg) (S := S.toAlg) μ Ψ where
  nonneg := h.nonneg
  total := h.total
  mono := h.mono
  move := h.move
  zero := h.zero
  len_eq := h.len_eq
  shift_eq := h.shift_eq
  oplus := h.oplus
  le_pair := h.le_pair

theorem IsFlow.toAlg {Λ : ℝ → Rule N S α} (h : IsFlow μ Λ) :
    FiniteCoverTheory.Shtuka₂.Count.IsFlow (N := N.toAlg) (S := S.toAlg) μ Λ where
  mean l := (h.mean l).toAlg
  dil_eq := h.dil_eq

def Dither.toAlg {X : Type} [AddCommGroup X] {q : Setoid X} {B k : ℕ} {η K : ℝ} (D : Dither q B η k K) :
    FiniteCoverTheory.Shtuka₂.Count.Dither q B η k K where
  E := D.E
  v := D.v
  rounding₂ := D.rounding₂
  turn := D.turn
  reading := D.reading
  bad := D.bad
  count := D.count
  few := D.ncardClassesLe₂

end Count
end ShtukaTheory
