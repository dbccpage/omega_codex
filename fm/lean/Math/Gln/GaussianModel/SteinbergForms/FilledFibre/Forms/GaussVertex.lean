import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.ValuesAndJets
import Gln.GaussianModel.SteinbergForms.FilledFibre.ToricVertices

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

class Frames.Vertex.Good {Y : Frames n K} (v : Y.Vertex) : Prop where
  sections : v.Sections
  limit : v.Saturated
  graded : ∃ l, v.Graded l ∧ ∀ k i, (l k i).side = k

namespace Fibre
variable {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) {D : Divisor n} {a : Y.Pt → Bop K}

instance : Y.gauss.Good := ⟨Y.sections, Y.limit, _, Y.graded, fun _ _ => rfl⟩
instance (b r) : (T.vertex b r).Good := ⟨T.sections b r, T.limit b r, _, T.graded b r, fun _ _ => rfl⟩

@[simp] theorem gauss_weight (y D) : Y.gauss.weight y D = Y.weight y D := by simp [Frames.List.weight, Y.gauss_metric]
theorem integral_iff : Y.gauss.Integral D a ↔ Y.Integral D a := by constructor <;> exact fun h => ⟨h.1, by simpa using h.2⟩

theorem Toric.ae_weight (b r) (v : Y.List) (D) : ∀ᶠ y in v.mean.ae,
    (T.vertex b r).weight y D = v.height D + ∑ k, Divisor.deg D k * ⨆ i, r k i - v.height (.single (b • .coord k i) 1) := by
  have := v.neZero
  filter_upwards [v.ae_weight D, eventually_all.2 fun x : Fin 2 × Fin n => v.ae_weight (.single (b • Wall.coord x.1 x.2) 1)] with y e c
  have (k : Fin 2) : ⨆ i, r k i - v.height (.single (b • .coord k i) 1) = (T.vertex b r).metric k y - v.metric k y := by
    rw [T.metric_eq, ciSup_sub (Finite.bddAbove_range _)]
    simp [← Prod.forall.1 c, Frames.List.weight, Forms.weight, Pi.single_apply, sub_sub]
  simp only [this, ← e, Frames.List.weight, Fin.sum_univ_two]; ring

theorem Toric.lattice_le_twist (b r b' r' D) : (T.vertex b r).lattice D ≤
    twist (-∑ k, Divisor.deg D k * ⨆ i, r k i - (T.vertex b' r').height (.single (b • .coord k i) 1)) ((T.vertex b' r').lattice D) :=
  T.lattice_le ((T.ae_weight b r (T.vertex b' r').toList D).mono fun _ => le_of_eq)
end Fibre

end SteinbergForms.Filling
