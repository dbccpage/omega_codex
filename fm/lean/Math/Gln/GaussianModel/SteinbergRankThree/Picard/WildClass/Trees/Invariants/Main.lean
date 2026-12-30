import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Invariants.TreeJets
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.BundleLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.WildCurveValues
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.StandardTwistTori
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.PencilDegree

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory

variable [Datum] [Isogeny.Tate] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_bundleTestTree {D : Isogeny.TwistData₂ K (Fin 2) Unit} (h : D.IsStandard) (L : Label K Hs Γ G) {f : RealForm} (s : IsSteinberg f.φ)
    (l : ∀ h s, |f.φ h s| ≤ 1) : ∃ 𝒯 : TestTree K, 𝒯.HasModels ∧ 𝒯.Lattices ∧
      ∃ d > 0, ∃ E, ∃ c ≠ 0, 𝒯.Numbers d E fun u => c * ∫ y, cochainMul f.φ f.φ u y ∂Γ.prob := by
  classical
  have : D.toTwist.Sound := ⟨D.regular, D.exact⟩
  have := h.leading
  obtain ⟨W, -⟩ := L.exists_framing one_pos
  have room := roomy_bundleTestTree W f D.hasDegree
  refine ⟨bundleTestTree W f D.hasDegree, hasModels W f D.hasDegree, lattices_bundleTestTree W f D.hasDegree, room.exists_numbers D.hasDegree s l fun T s => ?_⟩
  have e (𝔉) : (T.grove s).number f D.toTwist 𝔉 = (T.row D.toTwist).value f s (T.roomy room).wide 𝔉 := by
    rw [Grove.number]; exact (T.row _).value_copy f _ ((T.grove s).row _) _ (T.curveEquiv s) rfl (T.active_curveEquiv s) 𝔉
  rw [T.number_eq_grove, e, e]; rfl

end SteinbergRankThree.Picard.Wild
