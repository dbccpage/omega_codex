import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.NeutralQuotientScores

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
open Products.Lat (grid)
open FormsAsCovers.Close (flow Recurrence AreFrobenius)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}
  {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ}

variable {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} {Fr : GaussianFoundations.Ideles.DegOne (Fld n₀) → flow Λ} {P₁ : Type} [Limit.Divisors P₁] {places : Finset (GaussianFoundations.Ideles.Place (Fld n₀))}
  {pr : P₁ → FormsAsCovers.Graph.Pair n₀} {B : Fibres.TowerBands Fr places pr} {y c : ℝ} {rec : Recurrence (Fld n₀)}

variable {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}

attribute [local instance] Settled.field

namespace Stand
variable {𝒮 : Stand A pull B.C S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {τ₁ t₂ τ₂ : (B.profiles 𝒮.y).Ψ → ι → Transport.Test H} (read : 𝒮.𝒟.Read c rec 𝒮.𝒬 τ₁ t₂ τ₂)
  (nums : 𝒮.π.Suits c 𝒮.𝒬.M (𝒮.C * 4) 𝒮.late.ζ)
include read nums

set_option maxHeartbeats 3200000 in
theorem obeys (serves : 𝒮.Serves place) (pos : 0 ≤ 𝒮.C) (fine : 0 < 𝒮.η ∧ 4 * (𝒮.C * 4) * 𝒮.η ≤ 𝒮.π.α / 384) {β : ℝ} (small : 24 * 𝒮.π.rows * 𝒮.π.α ≤ β * 𝒮.π.k * 𝒮.π.lift)
    (fixed : ∀ (w : Weight Λ) j, (B.C j).Carries w.ψ → 𝒮.Fixed w) {k₀ : Lin} [Ranked k₀] (hard : Emb k₀ 𝒮.home.k.lin) {ψ}
    (sum : Decomposes B rec k₀ (Fin 𝒮.letters) 𝒮.y (𝒮.C * 4) 𝒮.π.α 𝒮.η 𝒮.θ 𝒮.γ (𝒮.π.ε 𝒮.𝒬.M.C (𝒮.C * 4) 𝒮.𝒬.M.ε) (2 * 𝒮.π.price c 𝒮.𝒬.M.C + 3 * 𝒮.π.extra c 𝒮.𝒬.M.C) ψ) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (χ : Fin k → _), (B.profiles 𝒮.y).IsMean ψ w χ ∧ ∀ (r : Presented ((S.stage.pow 𝒮.𝒬.ν').pow 𝒮.𝒬.ν)) (g : Products.Lat.Point),
      g.Pos ∧ g .slow = 1 ∧ r.e none = 0 ∧ r.Has (g + Dir.two.by 𝒮.𝒬.t + Dir.one.by 𝒮.𝒬.s) →
        (𝒮.𝒬.site r g).Obeys 𝒮.𝒬.M 𝒮.𝒬.q₂ (𝒮.𝒬.ready.stage.natural 𝒮.𝒬.ν 𝒮.𝒬.ν') w (τ₁ ∘ χ) (t₂ ψ) (τ₂ ψ) β := by
  classical
  obtain ⟨⟨k, w, χ, mean, j₀, carries, sum⟩, D, bounded⟩ := And.intro sum read.product
  obtain ⟨⟨k0, Λ0, α0, -⟩, ⟨c0, ε1⟩, one, δ, η⟩ := And.intro 𝒮.π.pos (And.intro nums.pos 𝒮.late.margins)
  have ε0 := δ.1.trans_le δ.2; have C0 := zero_le_one.trans one; have G0 := 𝒮.π.bound_pos c0 C0
  obtain ⟨e0, e1⟩ := 𝒮.π.ε_mem C0 (mul_nonneg pos zero_le_four) ε0
  by_contra no
  have (j : ℕ) : ∃ (x : 𝒮.𝒬.Spot) (bad : Finset (Fin (k j))) (v : _) (s : ℝ) (Q : ∀ n, (𝒮.𝒬.stage.Y n).Cx H), ∑ i ∈ bad, w j i ≤ 𝒮.𝒬.M.η ∧ |s| = 1 ∧
      (𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 (place x).b 0)).IsStable 𝒮.𝒬.M (badᶜ.image (τ₁ ∘ χ j)) (𝒮.𝒬.ready.stage.natural 𝒮.𝒬.ν 𝒮.𝒬.ν') x.m v ∧
      (𝒮.𝒬.site x.r x.g).HasImages 𝒮.𝒬.M (badᶜ.image (τ₁ ∘ χ j)) (𝒮.𝒬.ready.stage.natural 𝒮.𝒬.ν 𝒮.𝒬.ν') x.m ∧
      ∃ κ > 0, ∃ μ, ∀ᶠ n in F.𝒰, x.Rounds κ μ n (Q n) ∧ β * 𝒮.𝒬.M.ε * x.m < s * Term.product (𝒮.𝒬.site x.r x.g) 𝒮.𝒬.M (t₂ ψ) (τ₂ ψ) n (Q n) := by
    by_contra none
    refine no ⟨_, _, _, mean j, fun r g given m m0 bad few smooth stable images κ κ0 μ => ?_⟩
    obtain ⟨v, stable⟩ := stable _ (place ⟨r, g, m, given, m0, smooth⟩).b.2
    exact eventually_abs_le fun s e Q h => none ⟨⟨r, g, m, given, m0, smooth⟩, bad, v, s, Q, few, e, by convert stable, by convert images, κ, κ0, μ, h⟩
  choose x bad v s Q few sign stable images κ κ0 μ large using this
  choose neutral labels using fun j k => letI s := (place (x j)).side; exists_neutral <|
    images j _ _ (s.lt k) (s.endo 𝒮.𝒬.ready 𝒮.𝒬.ν 𝒮.𝒬.ν') ⟨s.low _, rfl⟩ (fun t => s.commutes _ _ _ (𝒮.𝒬.p.u t)) (s.le_pull 𝒮.𝒬.ready 𝒮.𝒬.ν 𝒮.𝒬.ν' (x j).r 𝒮.𝒬.s 𝒮.𝒬.t)
  choose V κ' κ0' μ' whole using fun j => exists_whole read nums (stable j) (x j).pos j
  replace sign' (j) : |𝒮.π.lift * s j| ≤ 1 := by rw [abs_mul, sign, mul_one, abs_of_pos 𝒮.π.lift_mem.1]; exact 𝒮.π.lift_mem.2
  let u (j n) := (place (x j)).rank n
  let T (j n) : C(flow Λ, ℝ) := ⟨fun z => u j n / (x j).m * (𝒮.π.lift * s j) / 𝒮.π.ε 𝒮.𝒬.M.C (𝒮.C * 4) 𝒮.𝒬.M.ε * 𝒮.𝒟.product 𝒮.𝒬.M (𝒮.𝒬.site (x j).r (x j).g) j n (Q j n) ((B.C j).q z),
    continuous_const.mul ((read.holds ..).2.comp (map_continuous _))⟩
  choose U near serves using serves
  specialize sum 𝒮.home.hosts 𝒮.closed (fun _ => F.𝒰) bad T (D := ((2 * 𝒮.π.rows : ℝ)⁻¹ ⊔ 2 * 𝒮.π.Λ) * |D| / 𝒮.π.ε 𝒮.𝒬.M.C (𝒮.C * 4) 𝒮.𝒬.M.ε) (U := (interior <| U ·)) hard
    (fun j => (mul_le_mul_of_nonneg_left (few j) (by unfold TestConstants.price TestConstants.extra; positivity)).trans nums.small.2)
    (fun j => ((large j).and (bounded (x j) j _ (κ0 j) _)).mono fun n h z p => abs_scaled (by positivity) ((place (x j)).rank_mem n) (x j).pos e0 (sign' j)
      (h.2 _ h.1.1 _ ((congrArg abs ((B.C j).restricts.pos z)).trans_le (ψ.2.near z p)))) (fun _ => isOpen_interior) (fun a _ => Set.mem_iUnion.2 ⟨a, mem_interior_iff_mem_nhds.2 (near a)⟩) fun a p j G all narrow => by
    have on (l) := (carries (j l) (le_of_add_le_left (all l).1)).2
    have some (l) : ∃ i, i ∉ bad (j l) := not_forall.1 fun h => (η.2.trans_lt ε1).not_ge ((mean (j l)).2.1.ge.trans (Finset.eq_univ_of_forall h ▸ few (j l)))
    have mem {l i} (h : i ∉ bad (j l)) := Finset.mem_image_of_mem (τ₁ ∘ χ (j l)) (Finset.mem_compl.2 h)
    let X (l) : Query.Task place := ⟨x (j l), _, _, 𝒮.π.bound c 𝒮.𝒬.M.C + 1, stable (j l), (some l).elim fun i good => (whole (j l)).exists.elim fun n h => ⟨_, mem good, by
      have k := abs_profile (χ (j l) i) h.2.2
      rw [← (read.labels _ (on l i) h.1.2.1).1] at k
      rw [Function.comp_apply]
      linarith only [(abs_le.1 k).1, (abs_le.1 (h.2.1 (τ₁ (χ (j l) i)) (mem good))).2, mul_le_of_le_one_left (x (j l)).pos.le (η.2.trans ε1.le)]⟩, neutral (j l)⟩
    have scores (l) := eventually_all.2 fun k => letI s := (place (x (j l))).side
      eventually_neutral_quotient_score_le read nums (x (j l)) ⟨s.row k, Nat.lt_of_add_right_lt (s.lt k)⟩ (s.le_pull 𝒮.𝒬.ready 𝒮.𝒬.ν 𝒮.𝒬.ν' (x (j l)).r 𝒮.𝒬.s 𝒮.𝒬.t) (neutral (j l) k) (j l) (place (x (j l))).later
        (Set.Nonempty.image (χ (j l) · |>.1) (s := {i | i ∉ bad (j l)}) (some l))
        ((labels (j l) k).mono fun _ k => Set.forall_mem_image.2 fun i h => ⟨on l i, (χ (j l) i).2, k _ (mem h)⟩)
    have late (l b) := ((all l).2.2.eventually.and (show ∀ᶠ n in F.𝒰, 𝒮.EventualTermCondition (X l) c (j l) b n from read.first _ (j l) (b + 1 : ℝ)⁻¹ (by positivity) b _ (x (j l)).pos)).and
      ((whole (j l)).and <| (scores l).and <| ((large (j l)).and (read.double (x (j l)) (j l) (place (x (j l))).later.2.1 (η.2.trans ε1.le) _ (κ0 (j l)) (μ (j l)))).and
        (eventually_zero read nums (X l) (j l) b (κ0' (j l)) ((whole (j l)).mono fun _ => And.left)))
    choose set large' late using fun l b => (late l b).exists_mem
    obtain ⟨rows, shared, count, apart, t, gap, each, gaps, decide, exhaust⟩ := serves a p (fixed p _ (all 0).2.1) pos j X (V <| j ·) (Q <| j ·) (s <| j ·)
      set (narrow.trans (Set.inter_subset_inter_left _ interior_subset))
      (fun l => ⟨le_of_add_le_right (all l).1, (all l).2.1, sign _, large' l⟩)
      (fun _ => le_of_mul_le_mul_right nums.more.2.1 four_pos) (fun l => ⟨_, κ0' _, _, (whole (j l)).mono fun _ => And.left⟩) fun l => ⟨_, κ0 _, _, (large (j l)).mono fun _ => And.left⟩
    have robust := areDeterminedTests_of (A := 𝒮.home.tame p.zone count apart) (V := fun l : ℕ => (t l).T.V.plain (t l).T.V.poles) (κ := Fin 𝒮.letters) (s := 𝒮.size) (α := 𝒮.π.α / 192)
      (fun l : ℕ => (t l).T.V.termSharedConstants (t l).T.V.poles) (fun l : ℕ => (t l).loose) pos fine.1 (decide (𝒮.π.α / 192 - 4 * (𝒮.C * 4) * 𝒮.η) (by linarith only [fine.2]))
    refine ⟨(t · |>.n), fun l => (late _ _ _ (each l).1).1.1, _, inferInstance, tripleUltrafilter, inferInstance, rows, shared, count, apart, _, 𝒮.𝔽, inferInstance, (t · |>.above (fixed p _ (all 0).2.1)), _, (3 * gap · ·), robust,
      fun _ => rfl, fun c => by simpa only [mul_zero] using (gaps c).2.const_mul 3, exhaust, fun l β absorbs => ?_⟩
    obtain ⟨⟨⟨-, late⟩, whole, scores, ⟨rounds, double⟩, zero⟩, ties, tops, lifts⟩ := (each l).imp_left (late _ _ _)
    replace zero := @zero _ _ _ _ _ _ (t l) (fixed p _ (all 0).2.1) pos (gap l) rfl rfl (fun z n => abs_le.2 (narrow ⟨z, subset_tsupport _ n, rfl⟩).2)
    have slab (z) (n : p.ψ z ≠ 0) : |(flow Λ).pos z| ≤ 𝒮.y := abs_le.2 (narrow ⟨z, subset_tsupport _ n, rfl⟩).2
    have more : gap l ≤ fun N => gap l N + 𝒮.π.extra c 𝒮.𝒬.M.C * β N := fun N => le_add_of_nonneg_right (mul_nonneg (by unfold TestConstants.extra; positivity) (absorbs.nonneg N))
    have sum {g a b c e : ℝ} (h : a - b + c ≤ e) : g + a - b + c ≤ g + e := by linarith only [h]
    have moved : (t l).Lifts (fixed p _ (all 0).2.1) pos (j l) (fun N => gap l N + 𝒮.π.extra c 𝒮.𝒬.M.C * β N) (𝒮.π.lift * s (j l)) (Q (j l) (t l).n)
        (𝒮.𝒟.product 𝒮.𝒬.M (𝒮.𝒬.site (X l).r (X l).g) (j l) (t l).n (Q (j l) (t l).n)) := by
      intro I _ 𝒰 π
      exact TestedTerm.Lifts.move (g := fun N => gap l N + 𝒮.π.extra c 𝒮.𝒬.M.C * β N) nums (@lifts) (sign' _) (NNRat.cast_nonneg _) slab (read.holds ..).2 (double _ rounds.1)
        fun N => sum ((t l).loss_le nums (absorbs.nonneg N) (scores · absorbs slab N))
    have k := (t l).exists_storey read nums (TestedTerm.QuotientRoundingBound.mono (zero.2 @ties) more) ((zero.1 tops).mono more)
      @moved
      (fun c => ((gaps c).1 l).trans (more _)) late whole.1.2.1 whole.2.1 whole.2.2 rfl absorbs (Set.Nonempty.image _ (some l))
      (Set.forall_mem_image.2 fun i h => ⟨on l i, (χ (j l) i).2, mem h⟩) fine
    rw [← (t l).rank_eq] at k
    simpa only [show ∀ a p e b α g : ℝ, a - 2 * p * b - α - 3 * (g + e * b) = a - (2 * p + 3 * e) * b - α - 3 * g by intros; ring] using! k
  obtain ⟨j, le, sum⟩ := ((eventually_ge_atTop j₀).and sum).exists
  obtain ⟨n, ⟨rounds, lt⟩, sum⟩ := ((large j).and sum).exists
  simp only [T, ContinuousMap.coe_mk, mul_left_comm (ψ.1 _), MeasureTheory.integral_const_mul] at sum
  rw [← (read.labels _ (carries j le).1 rounds.2.1).2] at sum
  linarith only [mul_lt_mul_of_pos_left lt 𝒮.π.lift_mem.1,
    product_le (β := β * 𝒮.π.lift) (by positivity) ((place (x j)).rank_mem n).1 (x j).pos k0 α0.le ε0.le e0 e1 (small.trans_eq (mul_right_comm ..)) sum]

end Stand
end FormsAsCovers.Summit.Prime.Term
