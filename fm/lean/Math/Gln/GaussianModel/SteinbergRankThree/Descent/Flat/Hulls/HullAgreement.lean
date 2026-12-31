import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.StableHulls
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Hulls

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

theorem agrees {G : HaarGroup} {B : Base G} {T : RankTwoForms.Surf B.k} (σ : Compare.Link B T) : Agrees σ.same := by
  have e {u : ℕ → ℕ} (t : Tendsto u (hyperfilter ℕ) atTop) : family B.V t = Compare.scaled B t := by simp [Compare.scaled]
  refine ⟨fun t _ x r => e t ▸ σ.rational t x r, fun t _ _ x l => ?_⟩
  rw [e t, ← div_eq_iff_mul_eq two_ne_zero |>.1 (σ.hull_eq t x l).symm, mul_comm]
  rfl

instance {G : HaarGroup} {A : Base G} {B C : A.Over} (R : B.Ruling) (f : B.Hom C) {T : RankTwoForms.Surf C.k} (c : R.surf.IsChange T f.emb) :
    Agrees (B := C.toBase) (R.same f c) := R.same_eq f c ▸ agrees _

end SteinbergRankThree.Descent.Pads
