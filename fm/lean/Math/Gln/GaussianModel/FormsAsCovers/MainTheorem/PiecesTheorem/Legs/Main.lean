import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Legs.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ShtukaField

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Total.Core
open GaussianFoundations GaussianFoundations.Galois Maass Grand Powers Cover.ClassField LegFunctions
open Blur.Dense (legFunctions)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}
  (T : Core 𝓖 𝓗 S) {ι : Type} [Finite ι] {X : (Sht (matrices L) n).Sub ι}

theorem emb_toOne (m : legFunctions _ n X) : T.source.𝓚.emb (some false) (toOne L n X) = T.source.𝓚.emb (some true) X :=
  Cover.Model.Host.Has.same _ _ _ (LegFunctions.emb_toOne T.ground.det m)

variable [Subsingleton (NumberField.InfinitePlace (Fld n))] (h : Receives n S.F)

theorem exists_square : ∃ c : normOne n, ∀ ⦃ι : Type⦄ [Finite ι] (Y : (RankOneShtuka L n).Sub ι),
    T.source.𝓚.emb (some false) Y = T.source.𝓚.emb none (h.emb (shift L n c Y)) :=
  (h.exists_translate T.ground.y).imp fun _ e _ _ Y => Cover.Model.Host.Has.same _ _ _ (e Y)

include h in
theorem mem_square (m : legFunctions _ n X) : (T.source.𝓚.emb none).range (T.source.𝓚.emb (some true) X) :=
  let ⟨_, e⟩ := T.exists_square h; ⟨_, trivial, (e _).symm.trans (T.emb_toOne m)⟩

end FormsAsCovers.Summit.Total.Core
