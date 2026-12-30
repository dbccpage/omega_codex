import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X : Sys Ω} {ξ : V.Cl} {η b c : ℝ}

theorem IsSharp.chord_le (sharp : V.IsSharp) (x : V.Finite X) (w : 0 < η) (l : η ≤ b) (t : Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 ξ))
    (h : ∀ ε > 0, ∃ᶠ p in V.pads η, b ^ 2 - c - ε ≤ (p.1 * X).hull V.const (p.2 * b ^ 2) / p.2) :
    b - c / (η + b) ≤ √((ξ + V.cls X) ⬝ (ξ + V.cls X)) := by
  have b0 := w.trans_le l
  refine le_of_forall_pos_le_add fun ε e => ?_
  have p : 0 < ε / 3 := by positivity
  obtain ⟨C, width⟩ := V.pad_width
  have root := sharp.sum_hull_le (s := .univ) (c := ![b / η / (η + b), 1 / (η + b)]) (Λ := ![η ^ 2, b ^ 2]) x w p
    (Fin.forall_fin_two.2 ⟨fun _ => by dsimp; positivity, fun _ => by dsimp; positivity⟩) (by simp [sq_nonneg]) fun u n => by
      obtain ⟨r, n, rfl⟩ : ∃ r ≥ 0, r ^ 2 = u := ⟨_, u.sqrt_nonneg, Real.sq_sqrt n⟩
      have : b * min (r ^ 2) (η ^ 2) + η * min (r ^ 2) (b ^ 2) ≤ η * (η + b) * r := by
        obtain i | i := le_total r η
        · grw [min_le_left, min_le_left]; linear_combination (η + b) * r * i
        obtain j | j := le_total r b
        · grw [min_le_right, min_le_left]; linear_combination η * mul_nonneg (sub_nonneg.2 i) (sub_nonneg.2 j)
        · grw [min_le_right, min_le_right]; linear_combination η * (η + b) * j
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_sq ‹r ≥ 0›]
      linear_combination (norm := (apply le_of_eq; field)) this / (η * (η + b))
  obtain ⟨q, h, root, ⟨width, κ⟩, full, near⟩ := ((h _ (mul_pos w p)).and_eventually <| root.and <| (width η w).and <| (V.full w (mul_pos w p)).and <|
    (((continuous_id.hodgeDot continuous_id).tendsto _).comp (t.add_const (V.cls X))).sqrt.eventually_le_const (lt_add_of_pos_right _ p)).exists
  grw [Sys.hull_le_mul V.polarised_const_rich (V.width_over width).source x.over (by positivity)] at full
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, cls_mul (.of_width width) x, Function.comp_apply, id] at root near
  linear_combination (norm := (apply le_of_eq; field)) root + near + h / (η + b) + b / η / (η + b) / q.2 * full

end SteinbergRankThree.Hodge.Variety
