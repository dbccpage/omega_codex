import Gln.GaussianModel.SteinbergForms.Model.MixedCMPoints
import Gln.GaussianModel.SteinbergForms.Model.Reduction.GroundFieldPoints

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Filter Topology Theta CM
open SteinbergRankThree (Origin AdicAction RankTest KeepsRanks)

variable [Datum]

theorem CM.exists_regular_adic : ∃ d, ∃ c > 0, ∀ {s g B}, s = ∅ ∨ B = 1 → g ∈ fits s → ∀ {σ : Scale} {K : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction σ K]
    (p : Theta.Pattern K D) num t, p.Regular (adicFamily K num s g B t) d c :=
  let ⟨C, r⟩ := CM.exists_round
  let ⟨c, o, h⟩ := Reduction.exists_regular Abelian.Ix C
  ⟨_, c, o, fun k f _ _ _ _ _ _ _ num t => Theta.Pattern.regular_push.1 (((h (r k f t)).1 num).regular _)⟩

variable {O : Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W]

theorem exists_reduces (T : O.Stretch) (𝒱 : Ultrafilter ℕ) (C : TrueCover O) [C.Large] (p : NeutralPattern O) : ∃ s : Set (RankTest T.L), s.Countable ∧
    ∀ 𝔊 : GroundField T 𝒱, KeepsRanks (fun X => 𝔊.point X) s → ∀ y, y = ∅ ∨ y = {column} → ∀ g ∈ fits y, ∀ t,
      𝔊.leg C.N (p.val (CM.family O.W y g 1 1 t)) = (p.map 𝔊.const.toSitedFieldEmbedding).value (adicFamily 𝔊.K 𝔊.deep.num y g 1 t) := eventually_generalGround.1 <| by
  filter_upwards [eventually_all.2 fun s => C.eventually_val_adic T 𝒱 p s 1] with 𝔊 h s k g f t
  exact h s g f 1 t (k.imp_right (⟨·, rfl⟩))

end SteinbergForms
