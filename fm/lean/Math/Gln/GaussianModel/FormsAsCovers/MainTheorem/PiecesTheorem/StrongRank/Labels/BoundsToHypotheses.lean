import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TestHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.MartingaleDifferences

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term.Stand.TestedTerm
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Closed
variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝕃 : Lin} [World 𝕃] [Arith 𝕃]
  {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow} {𝓦 : Integers.Cover (thetaCode 𝕃) Z}
  {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k}
  {κ₀} {S : Settled i₀ κ₀ E}
attribute [local instance] Settled.field
variable {𝒮 : Stand A pull towerLevels S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {x : Query.Task place} {r : ℕ} (t : 𝒮.TestedTerm w count apart x r) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C) (j : ℕ) {gap : (ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) → ℝ}

noncomputable abbrev label (V : (𝒮.𝒬.stage.Y t.n).Cx H) (N : ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) : ℝ :=
  𝒮.π.k * t.T.m' * (w.mean 𝒮.home.hosts (𝒮.𝒟.first ((x.job 𝒮.late).site.add (Products.Lat.Dir.one.by (place x.toSpot).offset)) j t.n V ∘ (towerLevels j).q) N / x.m)

set_option maxHeartbeats 1600000 in
theorem ties_of_continuous_of_near {V} (cont : ∀ Q, Continuous (𝒮.𝒟.first ((x.job 𝒮.late).site.add (Products.Lat.Dir.one.by (place x.toSpot).offset)) j t.n Q))
    (near : letI J := x.job 𝒮.late; ∀ ⦃c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter⦄, c.IsPower → ∃ dividingLine, ∀ ⦃U g Q⦄, (t.T.V.tuple t.T.V.poles).IsSub U →
      𝒮.home.hosts.isGeneric.inner 𝒮.𝔽 tripleUltrafilter ((𝒮.home.hosts.isGeneric.whole tripleUltrafilter).incl U) → t.T.Rounds dividingLine U g Q →
        |(t.test pos).val c U - (t.label j V c.slow - t.label j Q c.slow)| ≤ 𝒮.C * 2 * (J.K * (t.T.V.excess J.M.l U + J.K * (J.M.ε * t.T.m'))) + 𝒮.π.α / 8 + gap c.slow) :
    t.QuotientRoundingBound fixed pos j gap V := fun {c} _ power Y => (near power).imp fun dividingLine near g Q sub rounds => by
  replace near := (abs_sub_le_iff.1 (near sub ((congrArg (𝒮.home.hosts.isGeneric.inner 𝒮.𝔽 tripleUltrafilter ·) ((tames 𝒮.home.hosts w.zone count apart 𝒮.closed tripleUltrafilter).emb_lift
    (𝒮.home.hosts.isGeneric.inner_le 𝒮.𝔽 tripleUltrafilter) Y)).mpr ((𝒮.home.hosts.isGeneric.inner 𝒮.𝔽 tripleUltrafilter).incl_mem Y)) rounds)).2
  have lim {f : _ → ℝ} (k : Continuous f) := (𝒮.home.hosts.banded w.zone).tendsto_mean (ContinuousMap.norm_coe_le_norm ⟨_, k.comp ((towerLevels j).q.2.comp w.graph.2)⟩) c.slow
  have split {f g : _ → ℝ} (p : Continuous f) (q : Continuous g) : w.mean 𝒮.home.hosts ((f - g) ∘ (towerLevels j).q) c.slow =
      w.mean 𝒮.home.hosts (f ∘ (towerLevels j).q) c.slow - w.mean 𝒮.home.hosts (g ∘ (towerLevels j).q) c.slow :=
    (((lim p).sub (lim q)).congr fun _ => (MeasureTheory.integral_sub (Prime.integrable (map_continuous _)) (Prime.integrable (map_continuous _))).symm).limUnder_eq
  rw [split (cont V) (cont Q), sub_div, mul_sub]
  exact (sub_le_iff_le_add'.1 near).trans_eq (by rw [← add_assoc, ← add_assoc])

set_option maxHeartbeats 1600000 in
theorem top_bound_of_near {V} (near : letI J := x.job 𝒮.late; ∀ ⦃c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter⦄, c.IsPower →
    |(t.test pos).val c ⊤ - t.label j V c.slow| ≤ 𝒮.C * 4 * (J.K * (t.T.V.excess J.M.l ⊤ + J.K * (J.M.ε * t.T.m'))) + 𝒮.π.α / 16 + gap c.slow) : t.WholeQuotientBound pos j gap V :=
  fun _ _ power => (sub_le_iff_le_add'.1 (le_of_abs_le (near power))).trans_eq (by rw [← add_assoc, ← add_assoc])

end FormsAsCovers.Summit.Prime.Term.Stand.TestedTerm
