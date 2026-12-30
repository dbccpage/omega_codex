import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSelection.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SubtorusRestriction
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Scalars.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms
namespace SteinbergRankThree.Isogeny.Limit
open GaussianFoundations GaussianFoundations.Laurent
open scoped UpperHalfPlane

theorem exists_sheaf {K : Lin} [Tensor K] (h : Maass.HardSubspace₂.Separating (⊤ : Class K)) (z : ∀ (n : ℕ) (v : K.M), n ≠ 0 → n • v = 0 → v = 0)
    (c : HasCompl K) (τ : Bool → ℍ) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Bool ↪ ι) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Scalars L) (_ : HasCompl L), Derived K L ∧
      ∃ F : Layers.Sheaf (Op L)ᵐᵒᵖ (Op L) ι τ, F.Violates ∧ F.HasHeight := by
  obtain ⟨k, _, _, _, d, ⟨j⟩, s⟩ := exists_scalars K z
  have : HasCompl k := s c
  obtain ⟨β, p, C, h⟩ := GaussianMixingBounds.exists_gaussianMixingBounds h (fun v e => z 2 v two_ne_zero (by rwa [two_smul])) j τ
  choose b α _ _ V h using fun ε : {ε : ℝ // 0 < ε} => h ε ε.2
  obtain ⟨n, E, β, p, F⟩ := exists_forget (fun ε => Sheaf.chains k (V ε)) (fun _ => Sheaf.lawful_chains) p (fun ε p => ⟨⟨ε, p⟩, h _⟩) ι
  obtain ⟨L, a, b, c, f, l, r⟩ := (hasNearlyFlatSheaves_of_ensemble (R := (Op k)ᵐᵒᵖ) (Op k) F p e (Free := fun V _ _ => EmbedsInFiniteFree (Op k)ᵐᵒᵖ V) (fun _ _ => .pi) fun _ C _ _ _ i q r =>
    let ⟨S⟩ := nonempty_stage C i q; ⟨S, S.nonempty_piece r⟩).exists_sheaf realises
  exact ⟨L, a, b, c, f, d.trans l, r⟩
