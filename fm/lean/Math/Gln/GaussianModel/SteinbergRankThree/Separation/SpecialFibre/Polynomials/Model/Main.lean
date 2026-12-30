import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Model.RationalReadings
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Model.BaseChange
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Main

namespace SteinbergRankThree.GenericPointFieldData
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Separation

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀) {𝓜 : Model W ρ}

theorem hasCoords {near grids} (c : 𝓜.ComesFrom (R.nearModel near grids)) : 𝓜.HasCoords := by
  obtain ⟨T, m, -⟩ := S₀.exists_frame one_pos
  obtain ⟨F, -⟩ := R.lam.le m
  obtain ⟨𝒮, e, meas⟩ := exists_seed R.lines (fun z => Pattern.map_eq_self R.in_p fun _ => R.fixed z) R.basic R.periodic
    (Presents.settles R.presents (R.lam.ge.trans S₀.subset_full) F.label R.under _) (f := CMPoint.toLam) fun _ _ => rfl
  exact ⟨𝒮.coords, 𝒮.isAlgebraic, 𝒮.hasLaw, meas.mono (R.tendsto_toLam c rfl).le_comap, R.reads c rfl rfl rfl 𝒮 e⟩

end SteinbergRankThree.GenericPointFieldData
