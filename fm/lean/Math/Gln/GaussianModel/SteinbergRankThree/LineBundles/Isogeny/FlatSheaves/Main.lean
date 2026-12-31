import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SharpSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.Main
namespace SteinbergRankThree.Isogeny.Layers
open GaussianFoundations GaussianFoundations.Laurent
open scoped UpperHalfPlane

theorem Sheaf.exists_copies {K : Lin} [Ranked K] [Complete K] [Scalars K] [HasCompl K] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ}
    (F : Sheaf (Op K)ᵐᵒᵖ (Op K) ι τ) (e : τ true = .I) (v : F.Violates) (h : F.HasHeight) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Scalars L), HasCompl L ∧ Derived K L ∧
      ∃ u : ι → Coeffs (Op L), AreCopies (scalar (parameter (τ false))) (scalar .I) u := by
  have := v.choose.injective.nontrivial
  obtain ⟨h, p, k⟩ := F.exists_window v h
  obtain ⟨I, l, s, _, c⟩ := Counts.exists_counts (S := (Op K)ᵐᵒᵖ) (ι := ι) e <| (frequently_isSharp p).mono fun b ⟨u, l, o⟩ =>
    have ⟨N, _, _, _, _, W, w⟩ := k u l; have ⟨F, s⟩ := o N W w; ⟨N, F, s⟩
  exact c.exists_copies realisesAll
