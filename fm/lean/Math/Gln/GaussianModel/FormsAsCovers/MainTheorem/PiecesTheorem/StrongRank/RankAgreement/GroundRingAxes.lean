import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundRingPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety
variable {P : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {h : Deg H}

theorem Ends.Scalars.exists_divides (am : Transport.IsAmple (X.self.all.rich H) h) :
    ∃ 𝔸 : Ends.Scalars X.self h, ∀ Y : X.Over, Y.all.IsChart h (rooted Y <| 𝔸.x ·) ∧ Products.Lat.Divides Y (rooted Y <| 𝔸.x ·) h (d • h.1) := by
  obtain ⟨t, all⟩ := Summit.Far.Line.exists_ground (X := X) (A := h.1) am.nef
  obtain ⟨x, chart, e⟩ := all X.self
  have := Transport.IsAmple.same (A := X.self.all.rich H) (show Transport.IsAmple _ (Transport.axesOf am x).h from am) (Transport.noZero_axesOf am chart)
  refine ⟨⟨Transport.axesOf am x, x, rfl, Model.Over.mem_of_isChart chart, rfl⟩, fun Y => ?_⟩
  obtain ⟨y, k, f⟩ := all Y
  obtain rfl : y = (rooted Y <| x ·) := funext fun i => Subtype.ext ((f i).trans ((congrArg (Diagonal.PartialClassEmbedding.ground Y) (e i)).trans (funext fun _ => UltraPower.map_mk ..)).symm)
  refine ⟨k, Model.Over.mem_of_isChart k, fun D cv s m => ?_⟩
  obtain ⟨b, m, e⟩ := Model.exists_sum_of_koszul (N := fun j => Y.all.sec (D + j • h.1)) (s := s) (by rwa [succ_nsmul, ← add_assoc]) fun _ => Model.Over.koszul_of_isChart k cv
  exact ⟨b, m, e ▸ Finset.sum_congr rfl fun j _ => (Subring.mem_center_iff.1 (rooted Y (x j)).2 _).symm⟩

end FormsAsCovers.Summit.Prime
