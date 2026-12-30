import Gln.GaussianModel.RankTwo.Multipliers.Tails.FatPoint
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.LineBundleJets

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails

variable {K : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ}

@[simps] def MovingFatPoint.points (T : MovingFatPoint O B u) : Points (K.scaled u) :=
  ⟨fun n => (T.probe n).pt (T.mass_pos n), fun n => (T.probe n).jets, fun n _ _ c _ => (T.probe n).jets_sys c⟩

@[simp] theorem MovingFatPoint.points_jets (T : MovingFatPoint O B u) : T.points.jets = T.jets := rfl

theorem MovingFatPoint.Line.good {T : MovingFatPoint O B u} {X} (x : T.Line X) : T.points.Good X :=
  ⟨fun _ e => by filter_upwards [x.rational.over, x.eventually_excess_value₂ e] with n o h using ⟨o, h _ _ _⟩, x.rational_jets⟩

theorem MovingFatPoint.Line.deg_le_sq {T : MovingFatPoint O B u} {X b} {x : ℝ} (h : T.Line X) (box : (K.scaled u).Box X b) (x1 : 1 ≤ x) (l : ∀ k, b k ≤ x + 1) (i) :
    (K.scaled u).deg (T.jets X) i ≤ (‖(K.S.cls (O.prod B.members)).1‖ + 3) ^ 3 / O.weight B * x ^ 2 := by
  have w := T.small.weight_pos
  have lo := (Surf.nef_cls (S := K.S) (O.prod B.members)).fst_nonneg
  have one := h.deg_jets_le i
  have two := h.vol_le
  generalize (K.S.cls (O.prod B.members)).1 = d at *
  have hi (k) : d k ≤ ‖d‖ := (le_abs_self _).trans (norm_le_pi_norm d k)
  have vol : T.vol X ≤ ∏ _k : Fin 2, (‖d‖ + 3) * x := two.trans <| by
    rw [box.even.deg_eq]
    gcongr with k
    exacts [fun k _ => by linarith [lo k, box.even.nonneg k], by nlinarith [hi k, l k, norm_nonneg d]]
  have := lo i
  grw [one, vol, Fin.prod_const, (hi i).trans (le_add_of_nonneg_right zero_le_three)]
  exact le_of_eq (by ring)

end RankTwoForms
