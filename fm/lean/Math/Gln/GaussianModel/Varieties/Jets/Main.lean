import Gln.GaussianModel.Varieties.Jets.SyzygyMatrices
import Gln.GaussianModel.Varieties.Jets.ThickDiagonalLayers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Filter

variable {k : Type} [CommRing k] (X : Variety k) {S : Blocks} [e : Embedded X S] [base : Base X]

theorem exists_saturated : ∃ c, ∀ t v w, c + t ≤ v → c + t ≤ w → ∀ f ∈ (X.prod X).deg (e.unit v, e.unit w),
    (∀ a ∈ (X.prod X).irr, ∃ n : ℕ, a ^ n * f ∈ e.thick t) → f ∈ e.thick t := (exists_thick X).imp fun _ good t v w a b f m h => by
  have : ((X.prod X).O.quot (e.thick t)).Good (e.unit v, e.unit w) := (good t).2.at (e.mem_cone_prod.2 ⟨e.sub_mem_cone a, e.sub_mem_cone b⟩)
  exact (Submodule.Quotient.mk_eq_zero _).1 (this.eq_zero (Mod.mk_mem (M := (X.prod X).O) _ m) fun x k => (h x k).imp fun _ => (Submodule.Quotient.mk_eq_zero _).2)

theorem eventually_thick : ∀ᶠ a : ℕ in atTop, ∀ z : Size S, ∀ v w,
    ((X.prod X).O.sub (e.thick z.t)).Good (a • e.unit z.u + e.unit v, a • e.unit z.u + e.unit w) ∧
    ((X.prod X).O.quot (e.thick z.t)).Good (a • e.unit z.u + e.unit v, a • e.unit z.u + e.unit w) := by
  obtain ⟨c, h⟩ := exists_thick X
  filter_upwards [eventually_size c] with a l z v w
  simp only [← e.unit_times, ← e.unit_plus]
  have m (v) := e.sub_mem_cone ((l z).trans (le_self_add (b := v)))
  exact ⟨(h _).1.at (e.mem_cone_prod.2 ⟨m v, m w⟩), (h _).2.at (e.mem_cone_prod.2 ⟨m v, m w⟩)⟩

end GaussianVarieties.Jets
