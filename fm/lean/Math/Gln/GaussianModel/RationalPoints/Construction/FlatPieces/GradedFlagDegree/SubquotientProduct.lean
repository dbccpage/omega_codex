import Gln.GaussianModel.Foundations.Sites.Independence
import Gln.GaussianModel.Foundations.Classes.DirectSums

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Lin.Sub
variable {L : Lin} {ι : Type} [Finite ι] {P : Set Site} {Q' Q Y Y' : L.Sub ι} {A B X : L.Sub Unit}

def stairs (Q' Q : L.Sub ι) (A B : L.Sub Unit) : L.Sub ι := Q' ⊓ B.pow ι ⊔ Q ⊓ A.pow ι

@[gcongr] theorem stairs_mono (q : Q' ≤ Y) (a : A ≤ X) : stairs Q' Q A B ≤ stairs Y Q X B :=
  sup_le_sup (inf_le_inf_right _ q) (inf_le_inf_left _ (pow_mono a))

theorem stairs_le (q : Q' ≤ Q) (a : A ≤ B) : stairs Q' Q A B ≤ Q ⊓ B.pow ι := sup_le (inf_le_inf_right _ q) (inf_le_inf_left _ (pow_mono a))

theorem mem_stairs {C : Class L} (q' : C Q') (q : C Q) (a : C A) (b : C B) : C (stairs Q' Q A B) := by unfold stairs; in_class

variable [Tensor L]

structure PairOn (P : Set Site) (Q' Q : L.Sub ι) : Prop where
  left : On P Q'
  right : On P Q
  le : Q' ≤ Q

theorem PairOn.bot (h : On P Q) : PairOn P ⊥ Q := ⟨Class.bot _, h, bot_le⟩

theorem rk_stairs (q : PairOn Pᶜ Q' Q) (a : PairOn P A B) : rk (stairs Q' Q A B) = rk Q' * rk B + (rk Q - rk Q') * rk A := by
  rw [stairs, sup_comm, isProduct_inf_pow.rk_sup (On.indep_compl a.right q.left).symm (On.indep_compl a.left q.left).symm
    (On.indep_compl a.left q.right).symm q.le a.le]
  ring

theorem stairs_sup (y : On Pᶜ Y) (y' : On Pᶜ Y') (b : On P B) : stairs (Y ⊔ Y') Q A B = stairs Y Q A B ⊔ stairs Y' Q A B := by
  rw [stairs, sup_inf_pow (On.indep_compl b y).symm (On.indep_compl b y').symm, sup_sup_distrib_right]; rfl

theorem stairs_inf (y : PairOn Pᶜ Y Q) (y' : PairOn Pᶜ Y' Q) (a : PairOn P A B) : stairs (Y ⊓ Y') Q A B = stairs Y Q A B ⊓ stairs Y' Q A B := by
  refine eq_of_le_of_rk_le (le_inf (stairs_mono inf_le_left le_rfl) (stairs_mono inf_le_right le_rfl)) ?_
  have := rk_sup_add_inf (stairs Y Q A B) (stairs Y' Q A B)
  rw [← stairs_sup y.left y'.left a.right, rk_stairs y a, rk_stairs y' a, rk_stairs ⟨Class.sup _ y.left y'.left, y.right, sup_le y.le y'.le⟩ a] at this
  rw [rk_stairs ⟨Class.inf _ y.left y'.left, y.right, inf_le_left.trans y.le⟩ a]
  linear_combination this - (rk B - rk A) * rk_sup_add_inf Y Y'

theorem pow_inf_stairs_of_le (q : Q' ≤ Q) (x : X ≤ A) : X.pow ι ⊓ stairs Q' Q A B = stairs Q' Q X X := by
  rw [stairs, stairs, sup_eq_right.2 (inf_le_inf_right _ q)]
  exact le_antisymm (le_inf (inf_le_right.trans (sup_le (inf_le_left.trans q) inf_le_left)) inf_le_left)
    (le_inf inf_le_right (le_sup_of_le_right (inf_le_inf_left _ (pow_mono x))))

theorem pow_inf_stairs_of_ge (a : A ≤ X) (b : X ≤ B) : X.pow ι ⊓ stairs Q' Q A B = stairs Q' Q A X := by
  have : X.pow ι ≤ B.pow ι := pow_mono b
  rw [stairs, ← inf_sup_assoc_of_le _ (inf_le_right.trans (pow_mono a)), inf_left_comm, inf_eq_left.2 this, stairs]

theorem rk_stairs_inf (q : PairOn Pᶜ Q' Y) (y : PairOn Pᶜ Y Q) (a : PairOn P A X) (x : PairOn P X B) :
    rk (stairs Y Q A B ⊓ stairs Q' Q X B) - rk (stairs Q' Q A B) = (rk Y - rk Q') * (rk X - rk A) := by
  have e : stairs Y Q A B ⊔ stairs Q' Q X B = stairs Y Q X B :=
    le_antisymm (sup_le (stairs_mono le_rfl a.le) (stairs_mono q.le le_rfl)) (sup_le_sup le_sup_left le_sup_right)
  have := rk_sup_add_inf (stairs Y Q A B) (stairs Q' Q X B)
  have q' : PairOn Pᶜ Q' Q := ⟨q.1, y.2, q.le.trans y.le⟩
  have a' : PairOn P A B := ⟨a.1, x.2, a.le.trans x.le⟩
  rw [e, rk_stairs y x, rk_stairs y a', rk_stairs q' x] at this
  rw [rk_stairs q' a']; linarith

end GaussianFoundations.Points.Construction.GaussianMixingBounds
