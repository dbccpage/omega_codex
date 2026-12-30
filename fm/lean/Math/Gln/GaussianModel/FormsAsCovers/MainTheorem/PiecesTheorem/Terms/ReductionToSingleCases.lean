import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Exhaustion

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace FormsAsCovers.Summit.Prime.Term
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

variable {G : Main.Given} {C : Main.Choices G} {P ι P₀ : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}
  [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {i₀ : Op (Far.Const C.L) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}

attribute [local instance] Settled.field

variable (𝒮 : Stand A pull C.tower.towerLevels.C S) (place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π)

def Stand.Parts (w : Weight C.Λ) : Prop := ∃ (rows shared : Set Site) (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared)
  (Ours : ∀ ⦃x : Query.Task place⦄ ⦃r⦄, 𝒮.TestedTerm w count apart x r → Prop) (gap : ℕ → (ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) → ℝ),
  (∀ c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter, (∀ j, 0 ≤ gap j c.slow) ∧ Tendsto (gap · c.slow) atTop (𝓝 0)) ∧
  (∀ x : Query.Task place, x.A ≤ 𝒮.C → ∀ r j, (C.tower.towerLevels.C j).Carries w.ψ → ∀ κ > 0, ∀ κ' > 0, ∀ μ μ', ∃ b, ∀ᶠ n in F.𝒰, ∃ t : 𝒮.TestedTerm w count apart x r,
    (t.n = n ∧ t.b = b) ∧ Ours t ∧ ∀ fixed pos, t.IsSolved pos ∧ (∀ ⦃V⦄, x.Whole κ μ t.n V → t.QuotientRoundingBound fixed pos j (gap j) V ∧ t.WholeQuotientBound pos j (gap j) V) ∧
      ∀ ⦃V⦄ ⦃σ : ℝ⦄, x.Rounds κ' μ' t.n V → |σ| = 1 → t.Lifts fixed pos j (fun N => gap j N + t.loss j N - 3 * 𝒮.π.α / 32) (𝒮.π.lift * σ) V) ∧
  ∀ (x : ℕ → Query.Task place) (t : ∀ l, 𝒮.TestedTerm w count apart (x l) l), (∀ l, Ours (t l)) → ∀ α ≥ 𝒮.π.α / 384, ∀ k s r,
    ∃ a : ℕ → Fin 𝒮.letters → Op (𝒮.home.tame w.zone count apart).L, (∀ l i, a l i ∈ ((t l).T.V.plain (t l).T.V.poles).ops ∧ Lies (rows ∪ shared) (a l i)) ∧
      Prime.Decide (𝒮.home.tame w.zone count apart) (fun l => (t l).T.V.plain (t l).T.V.poles) (t · |>.loose.t) a (2 * 𝒮.η) α k s r

theorem Stand.serves_of {Q} (obeys : C.tower.Obeys Q) (same : 𝒮.𝔽 = C.surface.F) (parts : ∀ u : ℝ, ∃ U ∈ 𝓝 u, ∀ w : Weight C.Λ, (flow C.Λ).pos '' tsupport w.ψ ⊆ U ∩ Set.Icc (-𝒮.y) 𝒮.y →
    𝒮.Fixed w → (∃ j, (C.tower.towerLevels.C j).Carries w.ψ) → 𝒮.Parts place w) : 𝒮.Serves place := fun u => by
  refine (parts u).imp fun U => .imp_right fun parts w fixed pos j x V Q sign late narrow each level whole rounds => ?_
  obtain ⟨rows, shared, count, apart, Ours, gap, small, some, decide⟩ := parts w narrow fixed ⟨_, (each 0).2.1⟩
  choose κ₁ p₁ μ₁ whole using whole
  choose κ₂ p₂ μ₂ rounds using rounds
  have one (l) : ∃ t : 𝒮.TestedTerm w count apart (x l) l, (t.n ∈ late l t.b ∧ t.QuotientRoundingBound fixed pos (j l) (gap (j l)) (V l _) ∧ t.WholeQuotientBound pos (j l) (gap (j l)) (V l _) ∧
      t.Lifts fixed pos (j l) (fun N => gap (j l) N + t.loss (j l) N - 3 * 𝒮.π.α / 32) (𝒮.π.lift * sign l) (Q l _)) ∧ Ours t ∧ t.IsSolved pos := by
    obtain ⟨b, some⟩ := some (x l) (level l) l (j l) (each l).2.1 _ (p₁ l) _ (p₂ l) (μ₁ l) (μ₂ l)
    obtain ⟨_, ⟨t, ⟨rfl, same⟩, ours, all⟩, whole, rounds, last⟩ := (some.and ((whole l).and ((rounds l).and ((each l).2.2.2 b)))).exists
    obtain ⟨solved, ties, lifts⟩ := all fixed pos
    exact ⟨t, ⟨by rw [same]; exact last, (ties whole).1, (ties whole).2, lifts rounds (each l).2.2.1⟩, ours, solved⟩
  choose t facts ours solved using one
  have last := Stand.exhaust fixed pos obeys same t solved
  exact ⟨rows, shared, count, apart, t, (gap <| j ·), facts, fun c => ⟨fun _ => (small c).1 _, (small c).2.comp (tendsto_atTop_mono (each · |>.1) tendsto_id)⟩, decide x t ours, last⟩

end FormsAsCovers.Summit.Prime.Term
