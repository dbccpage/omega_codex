import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TwistDrift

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

theorem abs_mean_sub {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Integers.Realisation (absolute 𝕃) L'} {k : SubField Ω} [Volume.Exact k] [Wild k]
    {σ : SitedFieldEmbedding (CoverField.closure 𝕃).Sq Ω} {hosts : ContainsCurveConstants R k σ} {w : Weight Λ} {C : LieCover Λ} {f g : flow C.labels → ℝ} (p : Continuous f) (q : Continuous g)
    (slab : ∀ z, w.ψ z ≠ 0 → |(flow Λ).pos z| ≤ y) {a} (u : ∀ z, |(flow _).pos z| ≤ y → |f z - g z| ≤ a) (N) : |w.mean hosts (f ∘ C.q) N - w.mean hosts (g ∘ C.q) N| ≤ a := by
  have x := mean_drift (hosts := hosts) (b := 0) p continuous_zero q continuous_zero slab (fun z l => (abs_sub_comm ..).trans_le (u z l)) (by simp) N
  have z := mean_drift (hosts := hosts) (b := 0) q continuous_zero p continuous_zero slab u (by simp) N
  simp only [sub_zero] at x z; exact abs_le.2 ⟨by linarith only [x, z], by linarith only [x, z]⟩

omit [NeZero d] in
theorem colength_anti {N Z : E.Sub} (le : N ≤ Z) (n a) : Products.xs ⊤ ((Z n).1 a) ≤ Products.xs ⊤ ((N n).1 a) :=
  have := (E.isTame.plain n).space a; ENNReal.toReal_mono (Yoneda.Rk_finite _ _) (Rk.anti_right (le n a))

theorem move_le {e u m s a b ε t f g z k Λ o : ℝ} (m0 : 0 < m) (k0 : 0 < k) (z0 : 0 < z) (o0 : 0 ≤ o) (mem : u ∈ Set.Icc 0 (2 * Λ)) (sign : |s| ≤ 1) (near : |a - b| ≤ z * (o * m))
    (half : z / (2 * k) ≤ ε) (le : f + 4 * k * Λ * o ≤ g) : e + u / m * s * b + ε * (t - g) ≤ e + u / m * s * a + ε * (t - f) := by
  have u0 := mem.1; have Λ0 : 0 ≤ Λ := by linarith only [u0, mem.2]
  have x : u / m * (s * (b - a)) ≤ ε * (4 * k * Λ * o) := by grw [le_abs_self (s * _), abs_mul, sign, abs_sub_comm, near, mem.2, ← half]; exact le_of_eq (by field_simp; ring)
  linarith only [x, mul_le_mul_of_nonneg_left le (half.trans' (by positivity))]

namespace Stand
variable {𝒮 : Stand A pull B.C S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {τ₁ t₂ τ₂ : (B.profiles 𝒮.y).Ψ → ι → Transport.Test H} (read : 𝒮.𝒟.Read c rec 𝒮.𝒬 τ₁ t₂ τ₂)
  (nums : 𝒮.π.Suits c 𝒮.𝒬.M (𝒮.C * 4) 𝒮.late.ζ)

section
variable {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {r j : ℕ} {x : Query.Task place} {t : 𝒮.TestedTerm w count apart x r}
  {fixed : 𝒮.Fixed w} {pos : 0 ≤ 𝒮.C} {f g : (ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) → ℝ}

set_option maxHeartbeats 800000

theorem TestedTerm.QuotientRoundingBound.mono {V row C α} (h : t.QuotientRoundingBound fixed pos j f V row C α) (le : f ≤ g) : t.QuotientRoundingBound fixed pos j g V row C α := by
  intro c a b Y; exact (h a b Y).imp fun _ h u Q sub rounds => (h u Q sub rounds).trans (add_le_add le_rfl (le _))

theorem TestedTerm.WholeQuotientBound.mono {V row α} (h : t.WholeQuotientBound pos j f V row α) (le : f ≤ g) : t.WholeQuotientBound pos j g V row α := fun _ a b => (h a b).trans (add_le_add le_rfl (le _))

include nums in
theorem TestedTerm.Lifts.move {s o Q} {D e : flow (B.C j).labels → ℝ} (h : t.Lifts fixed pos j f s Q (D + 𝒮.𝒬.M.ε • e)) (sign : |s| ≤ 1) (o0 : 0 ≤ o) (slab : ∀ z, w.ψ z ≠ 0 → |(flow Λ).pos z| ≤ 𝒮.y)
    (cont : Continuous D) (small : Continuous e ∧ ∀ σ, |(flow _).pos σ| ≤ 𝒮.y → |e σ| ≤ o * (c * x.m)) (le : ∀ N, f N + 4 * 𝒮.π.k * 𝒮.π.Λ * (o * c) ≤ g N) : t.Lifts fixed pos j g s Q D := by
  obtain ⟨-, δ, -⟩ := 𝒮.late.margins
  have ε0 := δ.1.trans_le δ.2
  have mem : t.T.m' ∈ Set.Icc 0 (2 * 𝒮.π.Λ) := ⟨((place x.toSpot).unit.2.1.trans t.T.mem.1).trans' (by positivity), t.T.mem.2.trans (place x.toSpot).unit.2.2⟩
  have near := abs_mean_sub (hosts := 𝒮.home.hosts) (f := D + 𝒮.𝒬.M.ε • e) (a := 𝒮.𝒬.M.ε * (o * c * x.m)) (cont.add (small.1.const_smul _)) cont slab fun z p => by
    simpa [abs_of_pos ε0, ε0, mul_assoc] using small.2 z p
  intro I _ 𝒰 π e u a b
  exact (h e u a b).imp fun _ => .imp fun _ => .imp_right (.imp_right (le_trans (move_le x.pos 𝒮.π.pos.1 ε0 (mul_nonneg o0 nums.pos.1) mem sign (near _) nums.more.2.2.2 (le _))))

end

include read nums

set_option maxHeartbeats 800000 in
theorem eventually_neutral_quotient_score_le (x : 𝒮.𝒬.Spot) (b : Fin 𝒮.𝒬.M.q') {Z} (le : (𝒮.𝒬.site x.r x.g).N ≤ Z) (N : Neutral (𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 b 0)) 𝒮.𝒬.M Z x.m) (j) (o : 𝒮.π.Offset)
    {good : Set (flow Λ → ℝ)}
    (some : good.Nonempty) (labels : ∀ᶠ n in F.𝒰, ∀ χ ∈ good, (B.C j).Carries χ ∧
      ∃ p, |(𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 b 0)).label (τ₁ ⟨χ, p⟩) n (N.Q n) - -N.γ / 𝒮.𝒬.M.ε| ≤ 𝒮.𝒬.M.C * 𝒮.𝒬.M.ε * x.m) :
    ∀ᶠ n in F.𝒰, ∀ {w : Weight Λ} {β}, w.Absorbs Fr 𝒮.home.hosts rec 𝒮.y (B.C j) good β → (∀ z, w.ψ z ≠ 0 → |(flow Λ).pos z| ≤ 𝒮.y) → ∀ u,
      |N.γ / 𝒮.𝒬.M.ε + w.mean 𝒮.home.hosts (𝒮.𝒟.first ((𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 b 0)).add (Dir.one.by o)) j n (N.Q n) ∘ (B.C j).q) u| / x.m ≤
        𝒮.π.bound c 𝒮.𝒬.M.C * β u + (𝒮.𝒬.M.C + 𝒮.π.bound c 𝒮.𝒬.M.C) * 𝒮.𝒬.M.ε + 7 * c * o.1 := by
  obtain ⟨⟨c0, ε1⟩, m0, one, δ, -⟩ := And.intro nums.pos (And.intro x.pos 𝒮.late.margins)
  have ε0 := δ.1.trans_le δ.2; have C0 := zero_le_one.trans one; have G0 := mul_pos (𝒮.π.bound_pos c0 C0) m0
  filter_upwards [labels, N.rounds, read.first (𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 b 0)) j _ N.pos N.μ _ m0, x.plain_le b 𝒮.late.finer.2,
    read.drift (𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 b 0)) j 𝒮.late.mesh 𝒮.π.fine o.2.1 _ N.pos N.μ _ (mul_pos m0 nums.drift.1)] with n labels ⟨tame, rounds⟩ first plain drift w β absorbs slab u
  replace drift := drift (s := 6 * x.m) rounds.1 tame fun a l => have l := (Nat.mul_le_mul_left _ l).trans 𝒮.late.mesh.le
    (row_at (Z := fun _ _ => Z) (s := 2 * x.m) rounds l <| (plain _ l).mono fun _ => le_trans (colength_anti le n _)).mono fun i k =>
      k.trans (mul_le_mul_of_nonneg_right (by linarith only [mul_le_of_le_one_left m0.le nums.more.2.2.1]) (Products.Generic.Site.unit_pos ..).le)
  replace drift := abs_le.1 (abs_mean_sub (hosts := 𝒮.home.hosts) (read.holds ..).1.1 (read.holds ..).1.1 slab drift u)
  have small (σ p) : _ ≤ 𝒮.π.bound c 𝒮.𝒬.M.C * x.m := (first rounds.1 tame (fun a i => row_at (Z := fun _ _ => Z) (s := 2 * x.m) rounds i.2 <| (plain a i.2).mono fun _ =>
    le_trans (colength_anti le n _)) σ p).trans <| by
      have k : 2 + 4 * 𝒮.𝒬.M.C ≤ 2 * 𝒮.𝒬.M.C ^ 2 + 4 * (𝒮.𝒬.M.C * (2 * 𝒮.π.rows + 7 + 𝒮.𝒬.M.C)) := by nlinarith only [one, 𝒮.π.rows.cast_nonneg (α := ℝ)]
      grw [TestConstants.bound, ← k, ε1.le]; exact le_of_eq (by ring)
  obtain ⟨ψ, mem⟩ := some
  obtain ⟨χ, p, lo⟩ := exists_profile (ψ := ⟨ψ, (labels ψ mem).2.1⟩) absorbs mem (read.holds ..).1 G0 small ε0 u
  obtain ⟨χ', q, hi⟩ := exists_profile_ge (ψ := ⟨ψ, (labels ψ mem).2.1⟩) absorbs mem (read.holds ..).1 G0 small ε0 u
  obtain ⟨⟨on, p, a⟩, on', q, e⟩ := And.intro (labels χ p) (labels χ' q)
  rw [(read.labels _ (ψ := ⟨χ, p⟩) on rounds.1).1, abs_le, neg_div] at a
  rw [(read.labels _ (ψ := ⟨χ', q⟩) on' rounds.1).1, abs_le, neg_div] at e
  rw [div_le_iff₀ m0, abs_le]; exact ⟨by linarith only [lo, a.1, drift.1], by linarith only [hi, e.2, drift.2]⟩

omit read in
theorem TestedTerm.loss_le {w rows shared count apart r j β N} {x : Query.Task place} (t : 𝒮.TestedTerm w (rows := rows) (shared := shared) count apart x r) (β0 : 0 ≤ β)
    (h : ∀ k, |(x.neutral k).γ / 𝒮.𝒬.M.ε + w.mean 𝒮.home.hosts (𝒮.𝒟.first ((𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 ((place x.toSpot).side.row k) 0)).add
      (Dir.one.by (place x.toSpot).later)) j t.n ((x.neutral k).Q t.n) ∘ (B.C j).q) N| / x.m ≤
      𝒮.π.bound c 𝒮.𝒬.M.C * β + (𝒮.𝒬.M.C + 𝒮.π.bound c 𝒮.𝒬.M.C) * 𝒮.𝒬.M.ε + 7 * c * (place x.toSpot).later.1) :
    t.loss j N - 3 * 𝒮.π.α / 32 + 4 * 𝒮.π.k * 𝒮.π.Λ * ((place x.toSpot).later.1 * c) ≤ 𝒮.π.extra c 𝒮.𝒬.M.C * β := by
  obtain ⟨⟨-, Λ0, -⟩, m0⟩ := And.intro 𝒮.π.pos x.pos
  have hi : t.T.m' ≤ 2 * 𝒮.π.Λ := t.T.mem.2.trans (place x.toSpot).unit.2.2
  have k0 := 𝒮.π.pos.1; have c0 := nums.pos.1; have near := (place x.toSpot).later.2.2
  grw [← nums.more.1] at near
  grw [TestedTerm.loss, hi, Finset.sum_le_sum fun k _ => h k, TestConstants.extra, Fin.sum_const]; rw [nsmul_eq_mul]; push_cast
  generalize (place x.toSpot).later.1 = o at near
  linarith only [near, nums.sides, show 0 ≤ c * 𝒮.π.Λ * o * (32 * d * 𝒮.π.k + 28 * 𝒮.π.k + 18 * (d + 1) * 𝒮.π.sides) by positivity]

end Stand
end FormsAsCovers.Summit.Prime.Term
