import Gln.GaussianModel.Foundations.Slopes.Main
import Gln.GaussianModel.Foundations.Classes.Main

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub

structure Pieces (L : Lin) [World L] (J : Type) where
  (lo hi : J → L.Sub Unit)
  (weight shift : J → ℝ)
  subq (j) : IsSubbundlePair (lo j) (hi j)
  nonneg (j) : 0 ≤ weight j

namespace Pieces
variable {L : Lin} [World L] {J ι α : Type} [Finite ι] (W : Pieces L J) (X Y : J → L.Sub ι)

def StageInClass (P : Class L) : Prop := ∀ j, P (W.lo j) ∧ P (W.hi j)
def bot (j : J) : L.Sub ι := (W.lo j).pow ι
def top (j : J) : L.Sub ι := (W.hi j).pow ι

theorem isSubbundlePair_bot_top₂ (j) : IsSubbundlePair (W.bot j : L.Sub ι) (W.top j) := (alike_pow ι (W.subq j)).target

def pi [Fintype α] (W : α → Pieces L J) : Pieces L (α → J) where
  lo j := Finset.univ.inf (fun a => (W a).hi (j a)) ⊓ Finset.univ.sup fun a => (W a).lo (j a)
  hi j := Finset.univ.inf fun a => (W a).hi (j a)
  weight j := ∏ a, (W a).weight (j a)
  shift j := ∑ a, (W a).shift (j a)
  subq j := have b := Bdl.finsetInf (s := .univ) fun a _ => ((W a).subq (j a)).2
    ⟨Bdl.inf b (Bdl.finsetSup fun a _ => ((W a).subq (j a)).1), b, inf_le_left⟩
  nonneg _ := Finset.prod_nonneg fun a _ => (W a).nonneg _

variable [Fintype J]

protected def exc : ℝ := ∑ j, W.weight j * exc (X j) (Y j)
protected def h0 (w : ℝ) : ℝ := ∑ j, W.weight j * h0 (X j) (Y j) (W.shift j + w)
protected def h1 (w : ℝ) : ℝ := ∑ j, W.weight j * h1 (X j) (Y j) (W.shift j + w)

def size : ℝ := W.exc W.hi W.lo

def defect : ℝ := W.h0 W.lo W.hi 0 + W.h1 W.lo W.hi 0

theorem sum_le {f g : J → ℝ} (h : ∀ j, f j ≤ g j) : ∑ j, W.weight j * f j ≤ ∑ j, W.weight j * g j :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (W.nonneg j)

theorem sum_nonneg {f : J → ℝ} (h : ∀ j, 0 ≤ f j) : 0 ≤ ∑ j, W.weight j * f j := by simpa using W.sum_le h

theorem excess_nonneg₆ : 0 ≤ W.exc X Y := W.sum_nonneg (by simp)

theorem excess_top_bot : W.exc (W.top : J → L.Sub ι) W.bot = Nat.card ι * W.size := by
  simp only [size, Pieces.exc, Finset.mul_sum, excess_of_ge₂ (W.subq _).3, excess_of_ge₂ (W.isSubbundlePair_bot_top₂ _).3]
  congr! 1; simp only [top, bot, rk_pow]; ring

theorem excess_add₂ {X Y Z : J → L.Sub ι} (h : X ≤ Y) (k : Y ≤ Z) : W.exc Z Y + W.exc Y X = W.exc Z X := by
  simp [Pieces.exc, excess_of_ge₂ (h _), excess_of_ge₂ (k _), excess_of_ge₂ (h.trans k _), mul_sub]

end Pieces
end GaussianFoundations.Points.Isotropic
