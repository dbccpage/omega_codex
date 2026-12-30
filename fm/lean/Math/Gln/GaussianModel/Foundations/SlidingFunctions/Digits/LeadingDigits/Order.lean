import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice

namespace GaussianFoundations.SlidingFunctions.Projection
open GaussianFoundations.Flag MeasureTheory
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P Q : α → Prop} {x y y' z z' F : Flag α}

theorem pair_cross_le (h : y ≤ y') (k : z ≤ z') : pair y z' + pair y' z ≤ pair y z + pair y' z' :=
  ((integrates_pair y z').add (integrates_pair y' z)).le ((integrates_pair y z).add (integrates_pair y' z')) fun t => by
    have := ((y.integrates_meanOn (z' t)).add (y'.integrates_meanOn (z t))).le ((y.integrates_meanOn (z t)).add (y'.integrates_meanOn (z' t)))
      fun s => by linarith [rectangle (h s) (k t)]
    linarith

theorem pair_le_inf_sup (y z z' : Flag α) : pair y z + pair y z' ≤ pair y (z ⊓ z') + pair y (z ⊔ z') :=
  ((integrates_pair y z).add (integrates_pair y z')).le ((integrates_pair y _).add (integrates_pair y _)) fun t => by
    simp only [Flag.inf_apply, Flag.sup_apply]; linarith [Nullstellensatz.Shadow.meanOn_add_le y (z t) (z' t)]

theorem norm_inf_sup (y z : Flag α) : ‖y ⊓ z‖ ^ 2 + ‖y ⊔ z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  have i := (y ⊓ z).integrable_sq; have j := (y ⊔ z).integrable_sq
  rw [norm_sq, norm_sq]; simp only [law_inf, law_sup] at i j ⊢
  rw [integral_map (by fun_prop) i.1, integral_map (by fun_prop) j.1]
  exact (integral_add (i.comp_measurable (by fun_prop)) (j.comp_measurable (by fun_prop))).symm.trans <|
    (integral_quad y z 1 0 1 0 0 0 fun u v => by obtain l | l := le_total u v <;> simp [l, add_comm]).trans (by ring)

theorem d2_sort_le (h : y ≤ y') (z z' : Flag α) : d2 y (z ⊓ z') ^ 2 + d2 y' (z ⊔ z') ^ 2 ≤ d2 y z ^ 2 + d2 y' z' ^ 2 := by
  simp only [d2_sq]; linarith [norm_inf_sup z z', pair_le_inf_sup y z z', pair_cross_le h (le_sup_right : z' ≤ z ⊔ z')]

theorem d2_chain_le (h : x ≤ y) (k : y ≤ z) : d2 x y ^ 2 + d2 y z ^ 2 ≤ d2 x z ^ 2 := by
  simp only [d2_sq]; linarith [pair_cross_le h k, pair_self y]

variable [CompleteSpace α]

theorem d2_inf_sup (y z : Flag α) : d2 (y ⊓ z) (y ⊔ z) = d2 y z := by
  have := congr(‖$(inf_add_sup y z)‖ ^ 2)
  simp only [Flag.norm_add_sq, d2_eq] at this ⊢; congr 1; linarith [norm_inf_sup y z]

theorem inf_sup_add (h : Factors P Q) (a : y.In P) (b : z.In P) (f : F.In Q) :
    (y ⊓ z) + F = (y + F) ⊓ (z + F) ∧ (y + F) ⊔ (z + F) = (y ⊔ z) + F := by
  have l : (y ⊓ z) + F ≤ (y + F) ⊓ (z + F) := le_inf (by gcongr; simp) (by gcongr; simp)
  have u : (y + F) ⊔ (z + F) ≤ (y ⊔ z) + F := sup_le (by gcongr; simp) (by gcongr; simp)
  have p := d2_chain_le l inf_le_sup; have q := d2_chain_le (l.trans inf_le_sup) u
  rw [d2_inf_sup, h.d2_add_right a b f] at p; rw [h.d2_add_right (a.inf b h.left) (a.sup b h.left) f, d2_inf_sup] at q
  constructor <;> exact d2_eq_zero.1 (by nlinarith)

end GaussianFoundations.SlidingFunctions.Projection
