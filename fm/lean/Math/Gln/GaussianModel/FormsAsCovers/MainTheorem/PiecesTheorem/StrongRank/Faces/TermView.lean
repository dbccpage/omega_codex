import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.CommonRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.TestedTermRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.TestEquality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.CommonData

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main
open Filter Choices
open GaussianFoundations (Site)
attribute [local instance] Prime.Settled.field
variable {G : Given} (C : Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → signs)

set_option maxHeartbeats 6400000 in
theorem eventually_hasAim : ∀ᶠ H : (Summit.convex C.Top).Convex in Fibres.polars C.Top, (∃ δ > (0 : ℝ), δ • Grand.Limit.majorant ≤ H.1) →
    ∀ {Q} {F : C.Frame Q H} {𝔸 : C.base.counted.Atlas} {g : 𝔸.model.Hom C.total C.base.pull} {κ π size letters y K ε cost η} {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {place}
      {x : Prime.Term.Query.Task (𝒬 := 𝔅.stand.𝒬) (π := 𝔅.stand.π) place} {w : Prime.Weight C.Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart r N}
      (t : 𝔅.stand.TestedTerm w count apart x r) {I D₁ D₂ z₁ z₂ β} (Z : Prime.Interior.Sited I π D₁ D₂ z₁ z₂ β x.toSpot) {degrees p}
      (fits : t.Φ.Fits F.frame w.zone count apart t.inf degrees t.n t.steps ((place x.toSpot).β t.n) 𝔅.𝒬.L.f) (eq : (x.job 𝔅.late).g = x.g + p ∧ p .slow = 0) (late j am)
      {aim : t.T.bed.AdaptedRay N} {base o l} {cell : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter}, Z.place = place x.toSpot →
      Prime.Term.Floor.IsExact (Y := (𝔅.𝕊.Z t.n).base) F t.Φ t.n t.steps ((place x.toSpot).β t.n) 𝔅.𝒬.L.f → Fibres.Finer.IsAimed (Y := (𝔅.𝕊.Z t.n).base) C s a 1 t.Φ w aim base o l →
      Generic.reach C.dim ≤ N → cell.IsPower → Prime.Interior.View.HasAdaptedRay (fun k u => Fibres.Finer.IsGroundTest C s a aim.Θ.z u k)
        (C.powerCellTest s a H w (fun m => (𝔅.home.hosts.banded w.zone).length (cell.slow m)) (Real.exp t.Φ.guest.s * Real.log 2) (Real.exp t.Φ.guest.t * Real.log 2)) (x := x.toSpot)
        (t.T.view (s := 𝔅.𝒬.s) (t := 𝔅.𝒬.t) fits eq late x.r rfl j am) aim.Θ cell (Z.B.corner Z.f.b) t.steps ((place x.toSpot).β t.n) := by
  refine (C.eventually_termValueCondition s a).mono ?_
  intro H lending big Q F 𝔸 g κ π size letters y K ε cost η 𝔅 place x w rows shared count apart r N t I D₁ D₂ z₁ z₂ β Z degrees p fits eq late j am aim base o l cell same exact aimed long power
  exact (lending big aimed long fun _ => ⟨_, rfl⟩).elim fun u k => k.elim fun v k => have steps := F.legs_eq (𝔅.𝒬.site x.r x.g) exact.1 exact.2 k.1.1 k.1.2
    t.hasAim Z same fits eq late j am ⟨k.2.1, steps.1, steps.2, k.2.2.1⟩ (k.2.2.2 cell power)

end FormsAsCovers.Summit.Main
