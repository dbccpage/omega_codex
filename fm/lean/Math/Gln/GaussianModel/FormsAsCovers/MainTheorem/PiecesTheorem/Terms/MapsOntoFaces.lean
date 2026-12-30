import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.SmoothStage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.FaceMaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

open Products.Generic (relations)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {h : Ready E} {ν ν' : Mult ι} {g : Products.Lat.Point}
variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {inf : rows.Infinite} {J : Job h ν ν'} {κ : Type} [Fintype κ] {θ γ : ℝ} {D α b : ℕ} {n : ι} {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i}
  {Φ : Floor H f home 𝔽} {C : ℕ → ℕ} {e : Products.Lat.Point} {s t : ℚ≥0}

set_option maxHeartbeats 800000 in
theorem Job.Data.nonempty_linked (T : J.Data z count apart inf κ θ γ D α b n Φ) (eq : J.g = g + e ∧ e .slow = 0) {j : ℕ} {U V : Products.GradedSubmodules T.V.Q} (le : U ≤ V)
    (J₀ : Interior.Face (j • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true)) U (Φ.sites z count apart inf))
    (J₁ : Interior.Face (j • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true)) V (Φ.sites z count apart inf)) : Nonempty (Prime.Lift.Linked T.V.R J₀ J₁ (F.convex_deg e n)) := by
  have pole (j : ℕ) : T.V.poles.Mem (j • Φ.baseComparison₃.deg 1) 1 := by
    induction j with
    | zero => rw [zero_nsmul]; exact T.V.poles.one
    | succ j ih => simpa only [succ_nsmul, mul_one] using T.V.poles.mul ih T.fair.unit
  exact Prime.Lift.nonempty_linked T.V.R T.bed.bed.deep J₀ J₁ _ T.V.taut le (pole j) (by rw [← corner_eq (J := J) (n := n) eq]; abel)

end FormsAsCovers.Summit.Prime.Term
