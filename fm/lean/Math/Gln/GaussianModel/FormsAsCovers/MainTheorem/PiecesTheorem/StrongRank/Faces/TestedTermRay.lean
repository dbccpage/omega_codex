import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.AbstractTerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.Poles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open Filter GaussianFoundations.Laurent
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d N : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F}
  (ground : Option (Fin 2) → Summit.Generic.Test (X.self.all.axes H) → Prop) (θ : Option (Fin 2) → ℝ → Deg H → ℕ → ℕ → (Deg H → ℝ) → ℝ)

namespace Term.Stand.TestedTerm
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Variety Powers Closed
variable {ground θ} {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)]
  {Z : GaussianFoundations.Flow} {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ}
  {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}
attribute [local instance] Settled.field
variable {𝒮 : Stand A pull towerLevels S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {x : Query.Task place} {r : ℕ} (t : 𝒮.TestedTerm w count apart x r)

set_option maxHeartbeats 1600000 in
theorem hasAim {I D₁ D₂ z₁ z₂ β} (s : Interior.Sited I 𝒮.π D₁ D₂ z₁ z₂ β x.toSpot) (same : s.place = place x.toSpot) {C e}
    (fits : t.Φ.Fits F w.zone count apart t.inf C t.n t.steps ((x.job 𝒮.late).β t.n) (x.job 𝒮.late).L.f) (eq : (x.job 𝒮.late).g = x.g + e ∧ e .slow = 0) (late j am) {u v c}
    (legs : t.T.HasLegs u v) {aim : t.T.bed.AdaptedRay N} (lends : aim.TermValueCondition ground θ c u v) :
    Interior.View.HasAdaptedRay ground θ (x := x.toSpot) (t.T.view (s := 𝒮.𝒬.s) (t := 𝒮.𝒬.t) fits eq late x.r rfl j am) aim.Θ c (s.B.corner s.f.b) t.steps ((place x.toSpot).β t.n) :=
  ⟨_, _, u, v, _, _, _, _, _, _, t.T.V, _, t.T.bed, aim, rfl, t.hasCorner fits eq late j am legs, t.corner_eq s same, lends, t.T.bed.matrix.imp fun _ => And.left,
    fun J cv => @(Yoneda.low_pole t.T.bed (𝒮.𝒬.ready.taut_pow 𝒮.𝒬.ν 𝒮.𝒬.ν' t.n) (((S.stage.pow 𝒮.𝒬.ν').pow 𝒮.𝒬.ν).isTame.regular t.n) (Ends.isTied_relations x.r 𝒮.𝒬.s 𝒮.𝒬.t t.n) (.inl rfl)
      (Ends.finite_shifts x.r 𝒮.𝒬.s 𝒮.𝒬.t t.n) ⟨Products.Rough.convex_of (Interior.convex_plus t.T.high (t.Φ.baseComparison₃.isConvex zero_le_one)) (sub_add_cancel ..).symm, j, fun e m =>
        Products.Rough.convex_of (Interior.convex_plus (a := j • t.Φ.baseComparison₃.deg 1 + Ends.corner F x.g t.n (t.Φ.baseComparison₃.legs true) + e) (am e m).nef (F.convex_deg (s.B.corner s.f.b) t.n))
          (by rw [← t.corner_eq s same]; abel)⟩ J cv t.T.bed.bed c).2⟩

end Term.Stand.TestedTerm
end FormsAsCovers.Summit.Prime
