import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.MeanValue

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Term

structure TestConstants.Rates {d r : ℕ} (π : TestConstants d r) (z : Fin (d + 1) → ℝ) (K C ε : ℝ) : Prop where
  weights (k) : |z k| * (2 * π.k) ≤ π.sides
  small : ε * (C * 4 * π.stiff K + π.k * K) ≤ π.k * (π.α / 256)
  flat : 16 * C * (π.stiff K * ((C + 1 + 1 + π.stiff K) * (ε * (2 * π.Λ)))) ≤ π.α / 128

namespace Stand.TestedTerm
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed
open Products.Generic (relations)
open Products.Lat (grid)
open FormsAsCovers.Close (flow)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}
variable {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)}
variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}
variable (𝒮 : Stand A pull towerLevels S) {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} (w : Weight Λ) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared)
variable {𝒮 w count apart} {x : Query.Task place} {r : ℕ} (t : 𝒮.TestedTerm w count apart x r) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C) (j : ℕ) (gap : (ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) → ℝ)

set_option maxHeartbeats 800000 in
variable {t fixed pos j} in
theorem lifts_of {z s Q} {K ε B : ℝ} {f g : flow (towerLevels j).labels → ℝ}
    (h : letI mean u := w.mean 𝒮.home.hosts (u ∘ (towerLevels j).q); letI gap := 𝒮.gap w (B / (2 * 𝒮.π.k / ε + 2)) j
      t.LiftGrowthAndTest fixed pos j z s (fun N => mean f N - 𝒮.𝒬.M.l * mean g N) (mean (𝒮.𝒟.double ((𝒮.𝒬.site x.r x.g).add (Dir.one.by (place x.toSpot).later)) j t.n Q))
        (ε * 𝒮.π.α / (256 * 𝒮.π.k) + gap ·) (𝒮.π.α / 256 + gap ·))
    (eq : 𝒮.𝒬.M.C = K ∧ 𝒮.𝒬.M.ε = ε) (rates : 𝒮.π.Rates z K 𝒮.C ε) (level : x.A ≤ 𝒮.C) (a : Continuous f) (b : Continuous g)
    (c : Continuous (𝒮.𝒟.double ((𝒮.𝒬.site x.r x.g).add (Dir.one.by (place x.toSpot).later)) j t.n Q))
    (sum : 𝒮.𝒟.product 𝒮.𝒬.M (𝒮.𝒬.site x.r x.g) j t.n Q = f - 𝒮.𝒬.M.l • g + 𝒮.𝒬.M.ε • 𝒮.𝒟.double (𝒮.𝒬.site x.r x.g) j t.n Q) :
    t.Lifts fixed pos j (fun N => 𝒮.gap w B j N + t.loss j N - 3 * 𝒮.π.α / 32) s Q := by
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨⟨k0, Λ0, α0, -⟩, one, mem, -⟩ := And.intro 𝒮.π.pos 𝒮.late.margins
  have ε0 := mem.1.trans_le mem.2; have k := map_continuous (towerLevels j).q
  intro I _ 𝒰 π
  refine LiftGrowthAndTest.lifts (I := I) @h rates.weights rates.small (mean_three (a.comp k) (b.comp k) (c.comp k) fun _ => by rw [Densities.moved, sum]; dsimp; ring) fun N => ?_
  obtain ⟨B, rfl⟩ : ∃ D, B = (2 * 𝒮.π.k / 𝒮.𝒬.M.ε + 2) * D := ⟨_, (mul_div_cancel₀ B (by positivity)).symm⟩
  have gap : 𝒮.gap w ((2 * 𝒮.π.k / 𝒮.𝒬.M.ε + 2) * B) j N = (2 * 𝒮.π.k / 𝒮.𝒬.M.ε + 2) * 𝒮.gap w B j N := by rw [Stand.gap, gapAt_mul _ (by positivity), Stand.gap]; ring
  have g0 : 0 ≤ 𝒮.gap w B j N := mul_nonneg zero_le_two (mul_nonneg (by positivity) (Real.sSup_nonneg fun _ ⟨_, _, _, e⟩ => e ▸ abs_nonneg _))
  have error : t.T.error ⊤ ≤ 𝒮.π.stiff 𝒮.𝒬.M.C * ((𝒮.C + 1 + 1 + 𝒮.π.stiff 𝒮.𝒬.M.C) * (𝒮.𝒬.M.ε * (2 * 𝒮.π.Λ))) := by
    have : 0 ≤ 𝒮.π.stiff 𝒮.𝒬.M.C := by unfold TestConstants.stiff cost; positivity
    obtain ⟨m0, le⟩ := t.mass_mem.1
    have key {e : ℝ} (top : e ≤ (x.A + 1 + 1) * (𝒮.𝒬.M.ε * t.T.m')) :
        e + 𝒮.π.stiff 𝒮.𝒬.M.C * (𝒮.𝒬.M.ε * t.T.m') ≤ (𝒮.C + 1 + 1 + 𝒮.π.stiff 𝒮.𝒬.M.C) * (𝒮.𝒬.M.ε * (2 * 𝒮.π.Λ)) := by grw [top, level, le, ← add_mul]
    exact mul_le_mul_of_nonneg_left (key t.T.top) this
  beta_reduce; rw [gap, mul_div_cancel_left₀ B (by positivity)]
  refine ⟨by positivity, by positivity, ?_⟩
  have first : 2 * 𝒮.π.k / 𝒮.𝒬.M.ε * (𝒮.𝒬.M.ε * 𝒮.π.α / (256 * 𝒮.π.k)) = 𝒮.π.α / 128 := by field_simp; norm_num
  linear_combination rates.flat + 16 * 𝒮.C * error + first

end Stand.TestedTerm
end FormsAsCovers.Summit.Prime.Term
