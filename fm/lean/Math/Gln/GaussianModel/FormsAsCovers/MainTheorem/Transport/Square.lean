import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.GenericAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main

namespace FormsAsCovers.Summit.Transport
open GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph Filter NumberField
open GaussianFoundations (Lin World)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} {T : Total 𝓖 𝓗 S} {h : T.HasSquare} {A : T.counted.Atlas} {B : h.counted.Atlas}

theorem hasCompanionCharts_square (k : h.Above A B) {n₀ : ℕ} {p} (s : HasCompanionCharts B.model n₀ p) : HasCompanionCharts k.model n₀ p := by
  obtain ⟨G, e, all⟩ := s
  let _ := G.group; let _ := G.module; have := G.countable
  refine ⟨{ E := G.E, exp := G.exp, exp_eq := G.exp_eq, weight := G.weight, lift := G.lift }, e, fun m l => ?_⟩
  obtain ⟨C, good⟩ := all m l
  exact ⟨⟨C.chart, C.x, fun q => (C.vol q).trans ((B.model.vol_eq q).symm.trans (k.model.vol_eq q)), C.maps, C.unit, C.narrow, C.rank, C.cancel⟩, good⟩

theorem IsSpare.square (s : IsSpare B.model) (k : h.Above A B) : IsSpare k.model := ⟨s.hard, fun n r m j => hasCompanionCharts_square k (s.spare n r m j)⟩

variable (h A) in
theorem exists_spare_square : ∃ (B : h.counted.Atlas) (k : h.Above A B), IsSpare k.model :=
  let ⟨B, k, s⟩ := ((h.eventually_above A).and ((eventually_isSpare h.counted).filter_mono Counted.aligned_le)).exists
  ⟨B, k, IsSpare.square s k⟩

end FormsAsCovers.Summit.Transport
