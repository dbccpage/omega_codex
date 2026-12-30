import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TupleOverCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.UniformTwist

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (NearSectionPair Sites ClosureSquareData Decides whole whole_apply)
open Ends (Ready StepScaleParameters corner generic Labels)
open Closed

theorem unit_near {ρ : Type} [Fintype ρ] {x y : ρ → ℝ} {u r : ℝ} (one : ∑ i, x i = 1) (pos : 0 < ∑ i, y i) (u0 : 0 < u) (small : Fintype.card ρ * r ≤ (∑ i, y i) / 2)
    (h : ∀ i, |x i - y i * u| ≤ r * u) : u ∈ Set.Icc (1 / (2 * ∑ i, y i)) (2 / ∑ i, y i) := by
  have k := abs_le.1 ((Finset.abs_sum_le_sum_abs _ .univ).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i))
  rw [Finset.sum_sub_distrib, one, ← Finset.sum_mul, nsmul_eq_mul, Finset.card_univ] at k
  replace small := mul_le_mul_of_nonneg_right small u0.le
  exact ⟨(div_le_iff₀ (by positivity)).2 (by linarith [mul_pos pos u0]), (le_div_iff₀ pos).2 (by linarith)⟩

theorem top_le {x y a b l u r ε m C K : ℝ} (l0 : 0 ≤ l) (u0 : 0 ≤ u) (e0 : 0 ≤ ε * m) (p : |x - a * u| ≤ r * u) (q : |y - b * u| ≤ r * u) (top : a - l * b ≤ C * (ε * m))
    (small : (1 + l) * r ≤ ε * m) (k : C + 1 ≤ K) : x - l * y ≤ K * (ε * (m * u)) := by
  linarith [(abs_le.1 p).2, mul_le_mul_of_nonneg_left (abs_le.1 q).1 l0, mul_le_mul_of_nonneg_right (add_le_add top small) u0, mul_le_mul_of_nonneg_right k (mul_nonneg e0 u0)]

variable {P ι : Type} [Divisors P] {d t c s : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {m : ℝ} {h : Ready E} {ν ν' : Mult ι}
  (Δ : StepScaleParameters d (F.r₁ + 1)) {p : Presented ((E.pow ν').pow ν)} {N₀ : ((E.pow ν').pow ν).Sub} {N : ((h.stage.pow ν').pow ν).Sub} {g : Products.Lat.Point} {L : Leg ι} {M : Margins} (ω : Windows)
  {β : ι → ℕ} {e 𝔥 : ι → Deg H}

def Windows.total {W : Stage F} (S : Products.Generic.Site W) : ℝ := ∑ r, generic S ω.q (ω.level d r)

variable (follows : h.Follows ν ν' N₀ N) (slow : g .slow = 1) (formula : ∀ δ > 0, ((h.stage.pow ν').pow ν).plain.Formula (Function.update g .slow δ) N)
  (deg : ∀ n, 𝔥 n = F.deg (tick .one ω.q 1) n + e n) (tiny : F.Tiny e) (cv : ∀ n, Limit.IsConvex (e n).1 ∧ 0 ≤ (e n).1) (pos : 0 < ω.total (h.site ν ν' p N g L))
include follows slow formula deg tiny cv pos

set_option maxHeartbeats 800000 in
theorem eventually_piece (side) : ∀ᶠ n in F.𝒰, ∀ {R : Type} [OpField R] [Consts (E.Y n).C R] [Serves (E.Y n).C R] {Ξ : Yoneda.Exchange (E.Y n).C R} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter}
    (Φ : Sites T A) (s) {α β : ℕ} {Λ : ℝ × ℝ →ₗ[ℝ] Deg H}, (α + 1 : ℝ) • Λ (1, 0) = F.slow.deg n → (β + 1 : ℝ) • Λ (0, 1) = F.deg (Dir.fast.by L.f) n →
      (∀ a b : ℕ, Λ (a, b) - T.legs side (a, b) ∈ Ends.principal (E.Y n) H) → T.HasPencils → B.shared.Infinite →
      Transport.IsAmple ((E.Y n).all.rich H) (ω.step • 𝔥 n) → Limit.IsConvex (corner F g n (T.legs side) - T.deg 1).1 → Nonempty (Piece (Y := E.Y n) Φ (N₀ n) ω (corner F g n (T.legs side)) (𝔥 n) s) := by
  obtain ⟨r, -, z⟩ := Finset.exists_lt_of_sum_lt (Finset.sum_const_zero.trans_lt pos)
  filter_upwards [Ends.le_generic (S := h.site ν ν' p N g L) slow formula tiny ω.q (ω.level d r) (half_pos z)] with n near R _ _ _ Ξ T B A Φ s α β Λ x y same pencils inf ample high
  have taut := h.taut_pow ν ν' n
  have := taut.space
  have c : Limit.IsConvex (𝔥 n).1 := deg n ▸ (F.convex_deg _ n).add (cv n).1
  refine nonempty_piece Φ ω s pencils F.big taut (((E.pow ν').pow ν).isTame.regular n) (follows n).1 ((follows n).2 · |>.1) inf ample c high
    (sum_limit_pos Φ pencils F.big ((follows n).1.quot taut ((follows n).2 · |>.1)) ((Yoneda.isFed (((E.pow ν').pow ν).isTame.regular n)).quot _) high
      (fun i => by rw [ω.deg_eq]; exact nsmul_mem (S := (convex P).Convex) c _) r side α β (mul_pos (half_pos z) (((h.stage.pow ν').pow ν).pos n)) (near.mono fun i k => ?_))
  beta_reduce at k; rw [← deg] at k
  rw [← Ends.dim_shift _ (b := F.deg ((h.site ν ν' p N g L).far i) n + ω.deg d (𝔥 n) r)
    (Set.mem_of_eq_of_mem (by abel) (Ends.corner_sub (h.site ν ν' p N g L) slow x y same i)), ω.deg_eq, dim_quot, ← ((follows n).2 _).Rk_eq]
  exact le_trans (le_of_eq (by unfold Products.Generic.Site.unit; ring)) (le_sub_iff_add_le.1 (abs_le.1 k).1)

omit follows slow formula deg tiny cv pos in
variable (h ν ν' M m t) in
def ObeysDeficitBounds (S : Products.Generic.Site ((h.stage.pow ν').pow ν)) (𝒯 : Finset (ι → Transport.Test H)) (v : (ι → Transport.Test H) → ℝ)
    (b : ℕ) (ζ : ℝ) {n} {R : Type} [OpField R] [Consts (E.Y n).C R] [Serves (E.Y n).C R] {Ξ : Yoneda.Exchange (E.Y n).C R}
    {𝕋 : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {Φ : Sites 𝕋 A} {o 𝔥 : Deg H} {m'} (V : Piece (Y := E.Y n) Φ (N₀ n) ω o 𝔥 s) (poles : V.inner.Poles Φ.splits)
    (T : (h.term ν ν' Δ S M m ω.q n 𝔥 V.axes.x).Twists V.cast m') {Ω : Type} [OpField Ω] {φ : R →ₒ Ω} (Γ : Yoneda.Standard Ξ φ 𝕋.reserved) (U : A.L.Sub Unit) : Prop :=
  letI K := cost ω (Δ.C * 2 ^ (F.r₁ + 5)) M.C
  (-(K * (M.ε * m')) ≤ V.excess M.l U - ζ ∧ (V.tuple poles).irr U + ζ ≤ K * (V.excess M.l U - ζ + K * (M.ε * m'))) ∧
    ∃ U' γ Z, dist U U' ≤ 8 * ζ ∧ Labels S M 𝒯 v m t ω.q 𝔥 b n γ Z ∧ Nonempty (T.Pinned (V := h.all ν ν' n) (S.N n).1 Γ U' γ fun i a => (Z (t * a) (2 ^ i) n).1 _)

set_option maxHeartbeats 2000000 in
theorem eventually_tuple (side) {𝒯 v} (st : (h.site ν ν' p N g L).IsStable M 𝒯 (h.stage.natural ν ν') m v) (m0 : 0 < m) (one : 1 ≤ M.C) (slope : M.l / (d + 1) ∈ Set.Icc 0 4)
    (δ0 : M.δ ∈ Set.Ioc 0 M.ε) (η0 : M.η ∈ Set.Icc 0 M.ε) (t0 : 0 < t) (eq : t * ω.q = M.q) (step : ω.step = 2 ^ Δ.i) (le : ∀ r, ω.level d r ≤ ω.q)
    (fits : ∀ k, Δ.A * 2 ^ Δ.i ≤ ω.start k ∧ ω.start k + Δ.A * 2 ^ Δ.i ≤ ω.q) (card : (4 * Yoneda.size 1 c + 12 + 1) * Fintype.card (Finset (Fin (d + 1)) × ω.Idx) = M.c + 1)
    {level : ℝ} (top : generic (h.site ν ν' p N g L) ω.q ω.q - M.l * generic (h.site ν ν' p N g L) ω.q 0 ≤ level * (M.δ * m)) (large : Tendsto β F.𝒰 atTop)
    {ζ τ : ℝ} (ζ0 : 0 < ζ) (τ0 : 0 < τ) (D : ℕ) (small : letI a := m / (2 * ω.total (h.site ν ν' p N g L)); 12 * ζ < M.ζ * a ∧ 8 * ζ ≤ M.ε * a ∧ (s + 2 : ℝ)⁻¹ ≤ M.ε * a) :
    letI S := h.site ν ν' p N g L
    ∃ k > (0 : ℕ), ∃ (α : ι → ℕ) (b : ℕ), (∀ᶠ n in F.𝒰, α n + 1 ≤ (β n + 1) ^ 3) ∧
      ∀ᶠ n in F.𝒰, ∀ {R : Type} [OpField R] [Consts (E.Y n).C R] [Serves (E.Y n).C R] {Ξ : Yoneda.Exchange (E.Y n).C R} {𝕋 : NearSectionPair H Ξ} {B : Ground}
      {A : B.Tame tripleUltrafilter} {Φ : Sites 𝕋 A} {V : Piece (Y := E.Y n) Φ (N₀ n) ω (corner F g n (𝕋.legs side)) (𝔥 n) s} {poles : V.inner.Poles Φ.splits},
      V.HasAdmissiblePoles poles → 𝕋.Clears → ∀ {Λ : ℝ × ℝ →ₗ[ℝ] Deg H}, (α n + 1 : ℝ) • Λ (1, 0) = F.slow.deg n → (β n + 1 : ℝ) • Λ (0, 1) = F.deg (Dir.fast.by L.f) n →
      (∀ a b : ℕ, Λ (a, b) - 𝕋.legs side (a, b) ∈ Ends.principal (E.Y n) H) → Transport.IsAmple ((E.Y n).all.rich H) (𝔥 n) →
      (∀ {U : P → ℝ}, Limit.IsConvex U → ∃ p, (𝕋.deg 1).1 p < U p + (𝔥 n).1 p) → letI w := k * (β n + 1)
      ∃ m' ∈ Set.Icc (m / (2 * ω.total S)) (2 * m / ω.total S), ∃ T : (h.term ν ν' Δ S M m ω.q n (𝔥 n) V.axes.x).Twists V.cast m',
        m * (V.w * ((h.stage.pow ν').pow ν).unit n / ((α n + 1) * (β n + 1))) = m' ∧ V.excess M.l ⊤ ≤ (level + 1) * (M.δ * m') ∧
        (∀ i, ∀ s ≤ (1 : ℕ), dim V.Q (ω.level d i • 𝔥 n + s • 𝕋.deg 1 + corner F g n (𝕋.legs side) + 𝕋.deg (w, w)) < (τ + Mx.rk (V.R _ (V.cast.G.isConvex i)).P) * w ^ 2) ∧
        ∀ {Ω : Type} [OpField Ω] {φ : R →ₒ Ω} (Γ : Yoneda.Standard Ξ φ 𝕋.reserved) U Z, (V.tuple poles).IsSub U →
          FormsAsCovers.Labels.Built (Sites.level Γ V.cast.G (D * w) : Set (Op A.L)) c Z → dist U Z ≤ 2 * ζ →
          ObeysDeficitBounds (N₀ := N₀) t m h ν ν' Δ M ω S 𝒯 v b ζ V poles T Γ U := by
  have l0 : 0 ≤ M.l := (le_div_iff₀ (by positivity)).1 slope.1 |>.trans_eq' (zero_mul _)
  have ε0 := δ0.1.trans_le δ0.2
  have few (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ r in 𝓝[>] 0, a * r ≤ b := nhdsWithin_le_nhds (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p)
  obtain ⟨r, ⟨r₁, r₂, r₃⟩, r0 : 0 < r⟩ := (((few (Fintype.card (Finset (Fin (d + 1)) × ω.Idx)) (half_pos pos)).and <| (few (1 + M.l) (mul_pos δ0.1 m0)).and <|
    (few (2 * (2 / ω.total (h.site ν ν' p N g L))) τ0)).and eventually_mem_nhdsWithin).exists
  obtain ⟨k, k0, α, low, few, settled⟩ := Ready.eventually_settled (S := h.site ν ν' p N g L) (m := m) Δ M side follows slow formula deg tiny le large r0
  obtain ⟨b, good⟩ := Ready.eventually_good (α := α) (D := fun n => D * (k * (β n + 1))) (k := D * k) Δ side st follows slow one l0 δ0.1 η0.1 m0 t0 eq
    ⟨_, ω.level_edge (d := d) false 0⟩ ⟨⟨_, ω.level_edge true 0⟩, Set.forall_mem_range.2 le⟩ card deg tiny cv
    (by simpa only [mul_zero, mul_div_assoc', Nat.cast_mul, mul_assoc] using low.const_mul (D : ℝ)) large fun n => by
      simp only [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨k, k0, α, b, few, ?_⟩
  filter_upwards [settled, good] with n settled good R _ _ _ Ξ 𝕋 B A Φ V poles fair clears Λ x y same ample thin
  obtain ⟨u, u0, weight, twists, sizes⟩ := settled V.cast x y same
  obtain ⟨T⟩ := twists V.axes.x
  have rank (i) := Sites.rk_one V.R (V.cast.G.isConvex i) ▸ (sizes i).1
  obtain ⟨lo, hi⟩ := unit_near (sum_rk V.cast.G) pos u0 r₁ rank
  replace lo : m / (2 * ω.total (h.site ν ν' p N g L)) ≤ m * u := (mul_one_div ..).ge.trans (mul_le_mul_of_nonneg_left lo m0.le)
  have tol : 2 * r * u ≤ τ := (mul_le_mul_of_nonneg_left hi (mul_pos two_pos r0).le).trans ((mul_right_comm ..).trans_le r₃)
  have convex : Limit.IsConvex (𝔥 n).1 := deg n ▸ (F.convex_deg _ n).add (cv n).1
  refine ⟨_, ⟨lo, (mul_le_mul_of_nonneg_left hi m0.le).trans_eq (by rw [Windows.total]; ring)⟩, T, congrArg (m * ·) weight, ?_,
    fun i s l => ((sizes i).2 s l).trans_le (mul_le_mul_of_nonneg_right (add_le_add tol le_rfl) (sq_nonneg _)), fun Γ U Z sub built close => ?_⟩
  · have a := rank (ω.edge d true 0)
    have b := rank (ω.edge d false 0)
    rw [ω.level_edge] at a b; rw [V.excess_top]
    exact top_le l0 u0.le (mul_pos δ0.1 m0).le a b top r₂ le_rfl
  obtain ⟨S, few, keeps⟩ := Piece.exists_fresh sub
  have := V.axes.same
  have := Ends.isChain (Y := E.Y n) convex (fun c => (thin c).imp fun p => (𝕋.nonneg zero_le_one p).trans_lt) (ω.level d)
  obtain ⟨U', γ, Z, close, labels, k⟩ := good (Φ := Φ) (σ := V.cast) Γ ⟨V.axes.𝔸, V.axes.x, step ▸ V.axes.deg, by rw [← step]; exact V.axes.mem, by rw [← step]; exact V.axes.cen⟩
    T clears x y same ample thin fair.injects (ζ := 2 * ζ) few keeps built close
    (by linarith only [small.1, mul_le_mul_of_nonneg_left lo (pos_of_mul_pos_left (small.1.trans' (by positivity)) (by positivity)).le])
  replace close := close.trans_eq (show _ = 8 * ζ by ring)
  replace lo := mul_le_mul_of_nonneg_left lo ε0.le
  exact ⟨Piece.inequalities (E := h.term ν ν' Δ (h.site ν ν' p N g L) M m ω.q n (𝔥 n) V.axes.x) V poles k.some.toGood rfl labels.1 ⟨rfl, step, fits⟩
    ⟨one, by dsimp only; positivity, slope, δ0.2, η0.2⟩ (by positivity) sub (close.trans (small.2.1.trans lo)) (show ζ ≤ M.ε * (m * u) by linarith only [small.2.1, lo, ζ0]) (small.2.2.trans lo),
    U', γ, Z, close, labels, k⟩

end FormsAsCovers.Summit.Prime.Term
