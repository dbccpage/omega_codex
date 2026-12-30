import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Ensemble

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub

structure FlatSheaf.Values.Refines {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
    {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K'] {F : FlatSheaf k U K} {F' : FlatSheaf k U K'}
    {N : Submodule ℝ S.N} [IsProbeSpace N] (G : F.Values N) (G' : F'.Values N) (A : ℝ) (gr : Spec K K') (gr' : Spec G.lin G'.lin) : Prop where
  Φ {ι : Type} [Finite ι] (Y : K.Sub ι) : gr' (G.Φ Y) = G'.Φ (gr Y)
  T {a} : a ≤ A → gr' (G.T a) = G'.T a
  ht {ι : Type} [Finite ι] {X : G.lin.Sub ι} {v} : (∀ φ, G.sheaf.Fin (v, φ) X) →
    ∀ φ, G'.sheaf.Fin (v, φ) (gr' X) ∧ G'.sheaf.ht (v, φ) (gr' X) ≤ G.sheaf.ht (v, φ) X

namespace Flat.Stages
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι]

structure Refinement (W W' : Stages c U I) where
  over₁ (n) : (W' n).J → (W n).J
  sites : W'.sites = W.sites
  vars (n j) : (W' n j).vars = (W n (over₁ n j)).vars
  probe (n j) : (W' n j).probe = (W n (over₁ n j)).probe
  form (n j) : (W' n j).form = (W n (over₁ n j)).form
  weight (n j) : (W' n).weight j = (W n).weight (over₁ n j)
  fills (n i) : Fills (fun j : {j // over₁ n j = i} => (W' n j).lo) (fun j => (W' n j).hi) (W n i).lo (W n i).hi

def Refinement.gr {W W' : Stages c U I} (R : Refinement W W') (X : W.Family ι) : W'.Family ι :=
  fun n j => X n (R.over₁ n j) ⊓ (W' n j).top ⊔ (W' n j).bot

end Flat.Stages
end GaussianFoundations.Points.Construction
