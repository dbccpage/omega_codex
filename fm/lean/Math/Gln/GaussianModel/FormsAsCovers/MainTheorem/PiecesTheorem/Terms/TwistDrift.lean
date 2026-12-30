import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TestedTermLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TotalLength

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

open Products (xs)

theorem top_drift {k u Λ m c x α z p q g v : ℝ} (k0 : 0 < k) (u0 : 0 < u) (m0 : 0 < m) (c0 : 0 ≤ c) (hi : u ≤ 2 * Λ) (x0 : 0 ≤ x) (near : 192 * c * k * Λ * x ≤ α)
    (h : q ≤ p + x * (c * (6 * m) + m * c)) (tie : v ≤ k * u * (q / m) + z + α / 16 + g) : v ≤ k * u * (p / m) + z + 3 * α / 16 + g := by
  have a : 12 * c * k * u * x ≤ α / 8 := by grw [hi, ← near]; exact le_of_eq (by ring)
  have b : k * u * (q / m) ≤ k * u * (p / m) + 7 * c * k * u * x := by grw [h]; exact le_of_eq (by field_simp; ring)
  linarith only [a, b, tie, show 0 ≤ c * k * u * x by positivity]

theorem drift_le {k u Λ m c x α C K L z p q g v : ℝ} (k0 : 0 < k) (u0 : 0 < u) (m0 : 0 < m) (c0 : 0 ≤ c) (hi : u ≤ 2 * Λ) (mem : x ∈ Set.Icc 0 1) (z0 : 0 ≤ z) (le : L ∈ Set.Icc 0 K)
    (near : 192 * c * k * Λ * x ≤ α) (big : 10 * c * k ≤ C * 4) (h : p ≤ q + (x * (c * (6 * m) + m * c) + x * (c * ((4 + 5 * L * (z / u)) * m) + m * c)))
    (tie : k * u * (q / m) ≤ v + C * 2 * (K * z) + α / 8 + g) : k * u * (p / m) ≤ v + C * 4 * (K * z) + α / 4 + g := by
  obtain ⟨⟨x0, x1⟩, L0, LK⟩ := And.intro mem le
  have K0 := L0.trans LK
  have a : 12 * c * k * u * x ≤ α / 8 := by grw [hi, ← near]; exact le_of_eq (by ring)
  have b : 10 * c * k * x * (L * z) ≤ C * 4 * (K * z) := by grw [x1, LK, mul_one, big]
  grw [h]
  refine le_trans (le_of_eq (b := k * u * (q / m) + 12 * c * k * u * x + 10 * c * k * x * (L * z) / 2) (by field_simp; ring)) (by linarith only [a, b, tie])

section
variable {h : Ready E} {ν ν' : Mult ι} {J : Job h ν ν'} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {κ : Type} [Fintype κ] {θ γ : ℝ}
  {D steps b : ℕ} {n : ι} {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i} {Φ : Floor H f home 𝔽} {T : J.Data z count apart inf κ θ γ D steps b n Φ}

theorem row_at {S : Products.Generic.Site E} {M : Margins} {Z : ℕ → ℕ → E.Sub} {x s n Q a} (r : S.Rounds (fun a : Finset.Iic M.q => tick .one M.q a) (Z ·) x n Q) (le : a ≤ M.q)
    (k : ∀ᶠ i in atTop, xs ⊤ ((S.row M a).space (Z a) n i) ≤ s * S.unit n i) : ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg ((S.row M a).far i) n) ≤ (s + 4 * x) * S.unit n i := by
  obtain ⟨b, rfl⟩ : ∃ b : Finset.Iic M.q, b.1 = a := ⟨⟨a, Finset.mem_Iic.2 le⟩, rfl⟩
  have e := r.row_le (k := b) (s := s)
  beta_reduce at e; exact e k

theorem colength_le {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [IsLat K V] {N U Z : Submodule Kᵐᵒᵖ V} (le : N ≤ U) : xs ⊤ Z ≤ xs ⊤ N + (xs U Z + xs Z U) :=
  (ENNReal.toReal_le_add ((Rk.triangle ⊤ U Z).trans (add_le_add (Rk.anti_right le) le_rfl)) (Yoneda.Rk_finite _ _) (Yoneda.Rk_finite _ _)).trans
    (add_le_add le_rfl (le_add_of_nonneg_right ENNReal.toReal_nonneg))

variable (J) in
theorem Job.cost_constant_mem_Icc : J.M.C ∈ Set.Icc 0 J.K := have p := zero_le_one.trans J.margins.1; ⟨p, by rw [K, cost, add_right_comm]; exact le_add_of_nonneg_left (by positivity)⟩

theorem Job.Data.Rounds.nonneg {dividingLine U g Q} (r : T.Rounds dividingLine U g Q) : 0 ≤ T.V.excess J.M.l U + J.K * (J.M.ε * T.m') := by
  obtain ⟨⟨m0, -, -, total⟩, one, δ, -⟩ := And.intro J.pos J.margins
  have u0 : 0 < T.m' := T.mem.1.trans_lt' (by positivity)
  have ε0 := δ.1.trans_le δ.2
  have large : J.M.C + 9 ≤ J.K := by rw [K, cost, add_assoc]; exact le_add_of_nonneg_left (by positivity)
  linarith only [r.gain.2, mul_le_mul_of_nonneg_right r.gain.1 u0.le, J.small.2.1.trans (mul_le_mul_of_nonneg_left T.mem.1 ε0.le), mul_le_mul_of_nonneg_right δ.2 u0.le,
    mul_le_mul_of_nonneg_right large (mul_pos ε0 u0).le, mul_pos ε0 u0]

set_option maxHeartbeats 800000 in
theorem Job.Data.Rounds.row_le {dividingLine U g Q} (r : T.Rounds dividingLine U g Q) (small : J.M.ε ≤ 1) {a} (le : a ≤ J.ω.q)
    (ours : ∀ᶠ i in atTop, xs ⊤ ((J.N n).1 (F.deg (J.site.far i) n + a • J.𝔥 n)) ≤ 2 * J.m * J.site.unit n i) : ∀ᶠ i in atTop,
      Tests.Mods.row Q (F.deg ((J.site.row J.M (J.t * a)).far i) n) ≤ (4 + 5 * J.M.C * ((T.V.excess J.M.l U + J.K * (J.M.ε * T.m')) / T.m')) * J.m * J.site.unit n i := by
  obtain ⟨⟨U', Z, near, ⟨G⟩, same, rounds⟩, ⟨m0, -, -, total⟩, one, δ, -⟩ := And.intro r.model (And.intro J.pos J.margins)
  have u0 : 0 < T.m' := T.mem.1.trans_lt' (by positivity)
  have ε0 := δ.1.trans_le δ.2; have C0 := zero_le_one.trans one
  have large : J.M.C + 9 ≤ J.K := by rw [K, cost, add_assoc]; exact le_add_of_nonneg_left (by positivity)
  obtain ⟨x, e⟩ : ∃ x, T.V.excess J.M.l U + J.K * (J.M.ε * T.m') = x * T.m' := ⟨_, (div_mul_cancel₀ _ u0.ne').symm⟩
  have key : T.V.excess J.M.l U + 40 * J.ζ + (J.M.C * J.M.ε + 2 * J.M.δ) * T.m' ≤ x * T.m' := by
    linarith only [e, J.small.2.1.trans (mul_le_mul_of_nonneg_left T.mem.1 ε0.le), mul_le_mul_of_nonneg_right δ.2 u0.le, mul_le_mul_of_nonneg_right large (mul_pos ε0 u0).le, mul_pos ε0 u0]
  have gain : g + J.M.C * J.M.ε ≤ x := le_of_mul_le_mul_right (by linarith only [key, r.gain.2]) u0
  have growth : G.r J.ω.q - J.M.l * G.r 0 + (J.M.C * J.M.ε + 2 * J.M.δ) * T.m' ≤ x * T.m' := by
    linarith only [key, near, T.V.excess_le J.slope U U', T.V.excess_eq (l := J.M.l) (U := U') (r := G.r) fun b => G.rank (J.ω.edge_injective b)]
  rw [e, mul_div_cancel_right₀ _ u0.ne']
  refine (row_at (S := J.site) (M := J.M) (s := (4 + J.M.C * x) * J.m) rounds ((Nat.mul_le_mul_left _ le).trans J.mesh.1.le) ?_).mono fun i k =>
    k.trans (mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left gain (mul_nonneg C0 m0.le)]) (J.site.unit_pos n i).le)
  filter_upwards [G.near (J.M.C * (x * T.m') + T.m' / 2) ((mul_le_mul_of_nonneg_left growth C0).trans_lt (lt_add_of_pos_right _ (half_pos u0))), same, ours,
    (T.twists.unit.const_mul (J.M.C * x + 1)).eventually_const_lt (show J.M.C * (x * T.m') + T.m' / 2 < _ by linarith only [u0])] with i near same ours lim
  replace near := lt_of_mul_lt_mul_left (((near a le).trans_lt lim).trans_eq (mul_left_comm ..)) (div_nonneg T.V.pos.le (by positivity))
  replace near : xs ⊤ ((Z (J.t * a) (2 ^ i) n).1 (F.deg (J.site.far i) n + a • J.𝔥 n)) ≤ 2 * J.m * J.site.unit n i + (J.M.C * x + 1) * (J.m * J.site.unit n i) :=
    (@colength_le _ _ _ _ _ ((((h.stage.pow ν').pow ν).isTame.plain n).space (F.deg (J.site.far i) n + a • J.𝔥 n)) _ _ _ le_sup_left).trans (add_le_add ours near.le)
  linarith only [near, (abs_le.1 (same a le)).1, mul_le_of_le_one_left (mul_pos m0 (J.site.unit_pos n i)).le (δ.2.trans small), mul_pos m0 (J.site.unit_pos n i)]

end

theorem Query.Spot.rows_le {𝒬 : Query E} (x : 𝒬.Spot) (b : Fin 𝒬.M.q') {q : ℕ} (dvd : q ∣ 𝒬.M.q') {e} (tiny : F.Tiny e) : letI S := 𝒬.site x.r (x.g + grid 𝒬.M.q' 0 b 0)
    ∀ᶠ n in F.𝒰, ∀ a ≤ q, ∀ᶠ i in atTop, xs ⊤ ((S.N n).1 (F.deg (S.far i) n + a • (F.deg (tick .one q 1) n + e n))) ≤ 2 * x.m * S.unit n i := by
  obtain ⟨k, mesh⟩ := exists_eq_mul_left_of_dvd dvd
  have formula := formula_row (r := x.r.copy ((𝒬.ready.copy.pow 𝒬.ν').pow 𝒬.ν)) x.given.1 x.given.2.2.2 (grid 𝒬.M.q' 0 b 0)
  refine (Set.finite_Iic q).eventually_all.2 fun a le => Eventually.mono (Prime.Ends.le_generic (S := 𝒬.site x.r (x.g + grid 𝒬.M.q' 0 b 0)) (by simp [x.given.2.1, grid]) formula tiny q a x.pos)
    fun n h => h.mono fun i h => ?_
  have top : 1 * Prime.Ends.generic (𝒬.site x.r (x.g + grid 𝒬.M.q' 0 b 0)) q a ≤ x.m :=
    generic_le (S := 𝒬.site x.r x.g) (M := 𝒬.M) x.given.2.1 formula b.2 mesh.symm <| Eventually.mono (x.smooth.size (k * a) (mesh ▸ Nat.mul_le_mul_left k le) b b.2) fun n =>
      (·.mono fun i l => (one_mul _).trans_le (le_of_eq_of_le (congrArg (fun c => xs ⊤ (((𝒬.site x.r x.g).N n).1 c))
        (by simp only [Products.Generic.Site.far, F.deg_add, Nat.cast_mul]; abel)) l))
  linarith only [(abs_le.1 h).2, mul_le_mul_of_nonneg_right top ((𝒬.site x.r (x.g + grid 𝒬.M.q' 0 b 0)).unit_pos n i).le]

theorem Query.Spot.plain_le {𝒬 : Query E} (x : 𝒬.Spot) (b : Fin 𝒬.M.q') (dvd : 𝒬.M.q ∣ 𝒬.M.q') : letI S := 𝒬.site x.r (x.g + grid 𝒬.M.q' 0 b 0)
    ∀ᶠ n in F.𝒰, ∀ a ≤ 𝒬.M.q, ∀ᶠ i in atTop, xs ⊤ ((S.row 𝒬.M a).space S.rel n i) ≤ 2 * x.m * S.unit n i :=
  (x.rows_le b dvd (e := 0) fun θ p => .of_forall fun n => by simpa using! Limit.Divisors.smul_mem p.le (F.convex_deg 1 n)).mono fun n h a l => (h a l).mono fun i =>
    le_of_eq_of_le (congrArg (fun c => xs ⊤ (((𝒬.site x.r x.g).N n).1 c)) (by simp only [Products.Generic.Site.far, F.deg_add, F.deg_by, Pi.zero_apply]; push_cast; module))

theorem mean_drift {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Integers.Realisation (absolute 𝕃) L'} {k : SubField Ω} [Volume.Exact k] [Wild k]
    {σ : SitedFieldEmbedding (CoverField.closure 𝕃).Sq Ω} {hosts : ContainsCurveConstants R k σ} {w : Weight Λ} {C : LieCover Λ} {f g f' g' : flow C.labels → ℝ} (p : Continuous f) (q : Continuous g) (p' : Continuous f')
    (q' : Continuous g') (slab : ∀ z, w.ψ z ≠ 0 → |(flow Λ).pos z| ≤ y) {a b} (u : ∀ z, |(flow _).pos z| ≤ y → |f' z - f z| ≤ a) (v : ∀ z, |(flow _).pos z| ≤ y → |g' z - g z| ≤ b) (N) :
    w.mean hosts ((f - g) ∘ C.q) N ≤ w.mean hosts ((f' - g') ∘ C.q) N + (a + b) := by
  have k := w.le_mean hosts (g := fun z => ((f' - g') ∘ C.q) z + -1 * ((f - g) ∘ C.q) z + (a + b)) (a := 0) (by fun_prop) (fun z n => by
    have e := (congrArg abs (C.restricts.pos z)).trans_le (slab z n)
    simp only [Function.comp, Pi.sub_apply]; linarith only [(abs_le.1 (u _ e)).1, (abs_le.1 (v _ e)).2]) N
  rw [w.mean_affine hosts (by fun_prop) (by fun_prop)] at k; linarith only [k]

namespace Stand
variable {𝒮 : Stand A pull B.C S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {τ₁ t₂ τ₂ : (B.profiles 𝒮.y).Ψ → ι → Transport.Test H} (read : 𝒮.𝒟.Read c rec 𝒮.𝒬 τ₁ t₂ τ₂)
  (nums : 𝒮.π.Suits c 𝒮.𝒬.M (𝒮.C * 4) 𝒮.late.ζ)
include read nums

set_option maxHeartbeats 1600000 in
theorem eventually_zero (x : Query.Task place) (j b) {κ μ} {V : ∀ n, (𝒮.𝒬.stage.Y n).Cx H} (κ0 : 0 < κ) (whole : ∀ᶠ n in F.𝒰, x.Whole κ μ n (V n)) : ∀ᶠ n in F.𝒰,
    ∀ {w rows shared count apart r} (t : 𝒮.TestedTerm w (rows := rows) (shared := shared) count apart x r) {fixed pos gap}, t.n = n → t.b = b →
      (∀ z, w.ψ z ≠ 0 → |(flow Λ).pos z| ≤ 𝒮.y) → (t.WholeQuotientBound pos j gap (V t.n) → t.WholeQuotientBound pos j gap (V t.n) (x.job 𝒮.late).site (3 * 𝒮.π.α / 16)) ∧ (t.QuotientRoundingBound fixed pos j gap (V t.n) →
      t.QuotientRoundingBound fixed pos j gap (V t.n) (x.job 𝒮.late).site (𝒮.C * 4) (𝒮.π.α / 4)) := by
  have dvd := (Dvd.intro_left _ 𝒮.late.mesh).trans 𝒮.late.finer.2
  obtain ⟨⟨c0, big, cost⟩, ⟨k0, Λ0, -⟩, m0, ⟨one, δ, η⟩, low, near⟩ := And.intro nums.drift (And.intro 𝒮.π.pos (And.intro x.pos (And.intro 𝒮.late.margins (place x.toSpot).near)))
  grw [← big] at near
  have drift := read.drift (x.job 𝒮.late).site j 𝒮.late.mesh 𝒮.π.fine low
  filter_upwards [whole, drift κ κ0 μ _ (mul_pos m0 c0), drift (b + 1 : ℝ)⁻¹ (by positivity) b _ (mul_pos m0 c0), x.toSpot.rows_le (place x.toSpot).b dvd (place x.toSpot).tiny.1,
    x.toSpot.plain_le (place x.toSpot).b 𝒮.late.finer.2] with n whole first second ours plain w rows shared count apart r t fixed pos gap e f slab
  subst e f
  have le {a} (l : a ≤ 𝒮.π.q) := (Nat.mul_le_mul_left _ l).trans 𝒮.late.mesh.le
  replace first := first (s := 6 * x.m) whole.2.1 whole.1 fun a l => (row_at (Z := fun _ => (x.job 𝒮.late).site.rel) whole.2 (le l) (plain _ (le l))).mono fun i k =>
    k.trans (mul_le_mul_of_nonneg_right (by linarith only [mul_le_of_le_one_left m0.le (η.2.trans nums.pos.2.le)]) (Products.Generic.Site.unit_pos ..).le)
  have u0 : 0 < t.T.m' := ((place x.toSpot).unit.2.1.trans t.T.mem.1).trans_lt' (by positivity)
  refine ⟨fun tops cell within power => top_drift k0 u0 m0 c0.le (t.T.mem.2.trans (place x.toSpot).unit.2.2) (NNRat.cast_nonneg _) near (by
    simpa only [sub_zero, add_zero] using mean_drift (hosts := 𝒮.home.hosts) (g := 0) (g' := 0) (b := 0) (read.holds ..).1.1 continuous_zero (read.holds ..).1.1 continuous_zero slab
      (fun z p => (abs_sub_comm ..).trans_le (first z p)) (by simp) cell.slow) (tops within power), ?_⟩
  intro ties cell within power Y
  obtain ⟨dividingLine, ties⟩ := ties within power Y
  refine ⟨dividingLine, fun g Q sub rounds => ?_⟩
  obtain ⟨-, _, -, -, -, rounded⟩ := rounds.model
  replace second := second rounded.1 (tame_mono (𝒮.𝒬.stage.pos _) rounds.tame) fun a l => rounds.row_le nums.pos.2.le l (ours a l)
  exact drift_le k0 u0 m0 c0.le (t.T.mem.2.trans (place x.toSpot).unit.2.2) ⟨NNRat.cast_nonneg _, mod_cast low⟩ rounds.nonneg (x.job 𝒮.late).cost_constant_mem_Icc near cost
    (mean_drift (read.holds ..).1.1 (read.holds ..).1.1 (read.holds ..).1.1 (read.holds ..).1.1 slab first second cell.slow) (ties g Q sub rounds)

end Stand
end FormsAsCovers.Summit.Prime.Term
