import Gln.GaussianModel.MaassForms.RichFields.PointCalculus

noncomputable section
namespace GaussianFoundations.Spec
open Lin.Sub

variable {L L' : Lin} [Ranked L] [Ranked L'] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (x : Spec L L')

def testLoss (f : Mat ι κ) (X : L.Sub ι) : ℝ := rk (X.map f) - rk ((x X).map f)

variable (f : Mat ι κ) (f' : Mat ι μ) (X Y : L.Sub ι)

theorem dist_map_eq_testLoss : dist (x (X.map f)) ((x X).map f) = x.testLoss f X := by rw [dist_comm, dist_of_le (x.map_le X f), x.rk_eq, testLoss]

@[simp] theorem testLoss_nonneg : 0 ≤ x.testLoss f X := x.dist_map_eq_testLoss f X ▸ dist_nonneg

theorem testLoss_eq_zero : x.testLoss f X = 0 ↔ x (X.map f) = (x X).map f := by rw [← dist_map_eq_testLoss, dist_eq_zero]

theorem inf_ker_le : x (X ⊓ ker f) ≤ x X ⊓ ker f := le_inf (x.mono inf_le_left) (by simpa using x.le_comap (f := f) (Y := ⊥) (inf_le_right (a := X)))

theorem dist_inf_ker : dist (x (X ⊓ ker f)) (x X ⊓ ker f) = x.testLoss f X := by
  rw [dist_of_le (x.inf_ker_le f X), x.rk_eq, testLoss]
  linarith [rk_exact f X, rk_exact f (x X), x.rk_eq X]

theorem dist_comap_eq (Z : L.Sub κ) : dist (x (Z.comap f)) ((x Z).comap f) = exc (map f ⊤) Z - exc (map f ⊤) (x Z) := by
  rw [dist_of_le (x.comap_le Z f), x.rk_eq, rk_comap, rk_comap]; ring

theorem excess_map_inf_ker_le_testLoss : exc ((x X ⊓ ker f').map f) (x ((X ⊓ ker f').map f)) ≤ x.testLoss f' X := by
  grw [← x.map_le, excess_map_le₃, excess_le_dist₂, dist_comm, dist_inf_ker]

theorem _root_.RankTwoForms.rk_map_inf_ker : rk ((X ⊓ ker f').map f) = rk (X.map (f.pair f')) - rk (X.map f') := by
  have e : X ⊓ ker (f.pair f') = X ⊓ ker f' ⊓ ker f := by ext; simp [funext_iff]; tauto
  linarith [rk_exact f (X ⊓ ker f'), rk_exact f' X, e ▸ rk_exact (f.pair f') X]

theorem excess_map_inf_ker_le_testLoss_pair : exc (x ((X ⊓ ker f').map f)) ((x X ⊓ ker f').map f) ≤ x.testLoss (f.pair f') X := by
  rw [excess_swap₂]; grw [excess_map_inf_ker_le_testLoss]
  rw [x.rk_eq, RankTwoForms.rk_map_inf_ker, RankTwoForms.rk_map_inf_ker, testLoss, testLoss]; linarith

theorem dist_expr_le : dist (x ((X ⊓ ker f').map f)) ((x X ⊓ ker f').map f) ≤ x.testLoss (f.pair f') X + x.testLoss f' X :=
  add_le_add (x.excess_map_inf_ker_le_testLoss_pair f f' X) (x.excess_map_inf_ker_le_testLoss f f' X)

theorem excess_map_inf_le_sub : exc ((x X ⊓ x Y).map f) (x ((X ⊓ Y).map f)) ≤ exc X Y - exc (x X) (x Y) := by
  rw [← x.dist_inf]; grw [← x.map_le, excess_map_le₃, excess_le_dist₂, dist_comm]

theorem excess_relImage_le_sub (R : L.Sub (ι ⊕ κ)) :
    exc ((x R).relImage (x X)) (x (R.relImage X)) ≤ exc (X.comap .fst) R - exc ((x X).comap .fst) (x R) := by
  simpa only [x.map_comap_fst, relImage] using x.excess_map_inf_le_sub .snd (X.comap .fst) R

end GaussianFoundations.Spec
