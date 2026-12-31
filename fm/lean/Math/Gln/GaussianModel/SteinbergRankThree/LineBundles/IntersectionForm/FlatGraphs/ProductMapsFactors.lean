import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.ProductMaps

noncomputable section

namespace SteinbergRankThree.Bundles

open Maass Half Lam Function

variable [Datum] {σ : Scale} {ι A B : Type} [Fintype ι] [Fintype A] [Fintype B]

@[simps] def hsMap (a : ι) : Map (ι → Hs) (ι → Γ) (ι → G) Hs Γ G where
  hom := Pi.evalMonoidHom _ a
  leaf z := z a
  base g := g a
  isFn := by is_fn
  continuous := continuous_apply a
  measurable := measurable_pi_apply a
  leaf_smul _ _ := rfl
  base_smul _ _ := rfl

@[simp] theorem gapWeight_hsMap (a b : ι) : gapWeight (σ := σ) (hsMap a) (hsMap b) = graphWeight a b := rfl

@[simps -fullyApplied] def halfSpaceSlide [DecidableEq ι] (b : ι) : (hsMap b).Slide where
  toFun z y := update z b y
  isFn := isFn_update (P := fun _ => Hs) isFn_fst isFn_snd
  self := by simp
  leaf := by simp

theorem radial_hsMap [DecidableEq ι] {a b : ι} (n : a ≠ b) : (halfSpaceSlide b).Radial (hsMap a).leaf := fun _ _ _ => by simp [n]

variable [TatePeriod]

variable (B) in
@[simps -fullyApplied] def coordinateSlide [DecidableEq A] (b : A) : (Map.x B b).Slide where
  toFun z y := Pt.mk (update z.x b y) z.y
  isFn := by
    refine Pt.isFn_mk (fun a => ?_) fun c => (Pt.isFn_y c).comp isFn_fst
    obtain rfl | n := eq_or_ne a b
    · simpa using isFn_snd
    · simpa [n] using (Pt.isFn_x (B := B) a).comp (isFn_fst (Q := Hs))
  self _ := Pt.ext (by simp) (by simp)
  leaf := by simp

theorem radial_x [DecidableEq A] {a b : A} (n : a ≠ b) : (coordinateSlide B b).Radial (Map.x B a).leaf := fun _ _ _ => by simp [n]

theorem radial_y [DecidableEq A] (b : A) : (coordinateSlide B b).Radial Pt.y := fun _ _ _ => rfl

end SteinbergRankThree.Bundles
