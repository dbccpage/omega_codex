import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Main
import Gln.GaussianModel.SteinbergRankThree.Labels.NormalBasis.Main
import Gln.GaussianModel.SteinbergRankThree.Labels.AmbientField.Origin
import Gln.GaussianModel.SteinbergRankThree.Labels.AmbientField.Places
import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.Main
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.FieldAtPlace

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable [Datum]

theorem Origin.hasLabels (O : Origin) : O.HasLabels := by
  intro S 𝒱 free J _ ι κ _ _ f X
  let A (v : {v // 0 < ord (ellDiv O.W) v}) := (nonempty_fieldAt O.W free O.dvd v.2).some
  obtain ⟨𝒰, T, first, late, lim, neutral, keep⟩ := RankPreservingPlaces.exists_places S.Λ (placeLaw_ellDiv O.W) S.tendsto f X
  obtain ⟨K, _, _, _, D, -, tests, labels⟩ := exists_labelled S.Λ free first (fun i => (A i.2).deep) T
    (fun f Y X θ t p => (lim f θ t).congr fun i => by
      rw [FieldAt.hat_eq]; exact tendsto_nhds_unique tendsto_const_nhds ((A i.2).tendsto_test f (fun _ => Y i.1) (mul_pos p (S.Λ.pos _)))) neutral
  refine ⟨⟨K, D, fun X h => labels X.isWindow fun s 𝒵 n _ p c i => ?_, fun f X _ x p => ?_⟩, fun j => le_of_forall_pos_le_add fun ε e => ?_⟩
  · exact late _ fun v => NearLabels.out s 𝒵 (h O.swaps (A v).deep) X.isWindow p c i
  · rw [← neutral f x p, tendsto_nhds_unique tendsto_const_nhds (tests f (fun _ => X) p), ulim_const_eq_ultrapowerDiagonal]
  obtain ⟨θ, p, l⟩ := keep j ε e
  rw [tendsto_nhds_unique tendsto_const_nhds (tests (f j) (fun _ => X j) p), ulim_const_eq_ultrapowerDiagonal, sub_le_iff_le_add'] at l
  exact l.trans (add_le_add (test_le_rk_map _ _ p) le_rfl)

theorem exists_origin : ∃ O : Origin, O.HasLabels := ⟨_, (Classical.arbitrary Origin).hasLabels⟩

end SteinbergRankThree
