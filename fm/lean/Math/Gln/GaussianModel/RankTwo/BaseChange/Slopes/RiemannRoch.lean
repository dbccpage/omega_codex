import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Gauge

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι] {k : SubField Ω} {Y S : Ω.Sub ι} {u v u' x y c m ε Λ : ℝ} {t : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ}

theorem Pad.corank (P : Pad Ω) (i : Indep Y P.A) : Nat.card ι - rk (Y ⊔ P.A.pow ι) = P.r * (Nat.card ι - rk Y) := by rw [rk_sup_pow i, Pad.r]; ring

theorem rankModulo_sup_sup_right (X Y Z : Ω.Sub ι) : exc (X ⊔ Z) (Y ⊔ Z) = exc X (Y ⊔ Z) := by rw [exc, exc, sup_assoc, sup_of_le_right (le_sup_right (a := Y))]

variable [Complete Ω]

theorem Pad.exists_sections (P : Pad Ω) (k) (l : 0 ≤ Λ) (Y : Ω.Sub ι) : ∃ S, k S ∧ P.r * P.cost k Λ Y = exc ⊤ S / P.κ + Λ * exc S (Y ⊔ P.A.pow ι) := by
  have s := isMinimiser k.top (mul_nonneg l P.κ_pos.le) (Y ⊔ P.A.pow ι)
  exact ⟨_, s.mem, by have := P.r_pos; have := P.κ_pos; rw [Pad.cost, s.eq]; field_simp⟩

namespace Frames
variable {𝓐 : Frames k ⊤}

omit [Complete Ω] in
theorem IsLimit.twist (h : 𝓐.IsLimit u y @t) (x0 : 0 < x) (y0 : 0 < y) (T : Tendsto (fun P : Pad Ω => P.cost k (y + u) Y) (𝓐.pad (x + y)) (𝓝 c)) :
    Tendsto (fun V : Pad Ω => t (Y ⊔ V.A.pow ι) / V.r) (𝓐.pad x) (𝓝 (c - y * (Nat.card ι - rk Y))) := by
  obtain ⟨l, le, _, H⟩ := h
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [𝓐.mul x0 y0 (T (Metric.closedBall_mem_nhds c e)), 𝓐.indep x Y] with V ev i
  have := Metric.isClosed_closedBall.mem_of_tendsto ((H (Y ⊔ V.A.pow ι)).div_const V.r) <| le <| (ev.and (𝓐.indep y V.A)).mono
    fun P ⟨⟨Q, q, a, b⟩, j⟩ => Pad.cost_functional_join j a b k _ Y ▸ q
  rw [V.corank i, add_div, mul_left_comm, mul_div_cancel_left₀ _ V.r_pos.ne'] at this
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_sub_eq_add_sub, add_comm] using this

omit [Complete Ω] in
theorem IsLimit.tendsto_pad (h : 𝓐.IsLimit u y @t) (x0 : 0 < x) (y0 : 0 < y) (l : x ≤ u) : Tendsto (fun V : Pad Ω => t V.A / V.r) (𝓐.pad x) (𝓝 x) := by
  simpa [rk_bot] using h.twist x0 y0 (𝓐.tendstoCostBot₂ (add_pos x0 y0) (by linarith))

variable (𝓐) [Plenty k]

theorem castelnuovo (x0 : 0 < x) (y0 : 0 < y) (e : 0 < ε) : ∀ᶠ u in atTop, ∀ {t}, 𝓐.IsLimit u y @t →
    ∀ᶠ P in 𝓐.pad x, ∀ S : Ω.Sub ι, k S → t (S ⊔ P.A.pow ι) ≤ exc ⊤ S / P.κ + ε * P.r := by
  obtain ⟨δ, δ0, δ1, δε⟩ := exists_small ((small (ε := 1) id).and (small (ε := ε) (Nat.card ι * · * (x + 4))))
  replace δ1 : 0 ≤ 1 - δ := sub_nonneg.2 δ1
  obtain ⟨D, D0, hD⟩ : ∃ D, 0 < D ∧ δ * D = x + 3 := ⟨(x + 3) / δ, by positivity, by field_simp⟩
  filter_upwards [eventually_ge_atTop (D + δ), eventually_ge_atTop (δ + x)] with u u₁ u₂ t h
  have u0 : 0 ≤ u := by linarith
  have g := h.gauge u0 y0
  obtain ⟨θ, θ0, θ₁, θ₂⟩ := exists_small ((small (ε := 1) ((u + y) * ·)).and (small (ε := δ) (2 * (1 - δ) * x * u * ·)))
  have := 𝓐.neBot D0; have := 𝓐.neBot δ0
  have Dx := add_pos D0 x0
  obtain ⟨V, lo, gen, flat⟩ := ((𝓐.mul D0 δ0 ((h.tendsto_pad (add_pos D0 δ0) y0 u₁).eventually_const_le (lt_add_of_pos_right D δ0))).and <|
    (𝓐.generates D0 δ0 θ0).and <| 𝓐.mul D0 x0 (((𝓐.tendstoCostBot₂ Dx (lt_add_one _).le).sub (𝓐.tendstoCostBot₂ Dx le_rfl)).eventually_le_const (u := θ) (by simpa))).exists
  obtain ⟨O, ⟨Q, lo, eQ, -⟩, ⟨J, kJ, gen⟩, iO, hi⟩ := (lo.and <| gen.and <| (𝓐.indep δ V.A).and <|
    𝓐.mul δ0 x0 ((h.tendsto_pad (add_pos δ0 x0) y0 u₂).eventually_le_const (lt_add_of_pos_right _ δ0))).exists
  rw [le_div_iff₀ Q.r_pos, Pad.r_join iO eQ, eQ] at lo
  rw [pow_unit] at gen
  obtain ⟨R, cR, oV, oO, oJ⟩ := Site.exists_large ((eventually_on V.A).and ((eventually_on O.A).and (eventually_on J)))
  filter_upwards [flat, hi, 𝓐.off x cR, (𝓐.tendstoCostBot₂ x0 le_rfl).eventually_const_le (sub_lt_self x δ0)] with P ⟨Q₁, flat, e₁, u₁⟩ ⟨Q₂, hi, e₂, _⟩ oP full S s
  wlog oS : On Rᶜ S generalizing S
  · obtain ⟨σ, fix, o⟩ := exists_perm_off cR oP S
    rw [← g.perm σ, ← (perm σ).excess_hom_eq]
    simpa only [Hom.map_sup, Lax.map_pow, Lax.map_top, fix] using this _ (k.perm_mem σ s) o
  have := V.r_pos; have := O.r_pos; have := P.r_pos; have κ0 := P.κ_pos
  have iV := On.indep_compl oV oP; have iP := On.indep_compl oO oP
  rw [div_le_iff₀ Q₂.r_pos, Pad.r_join iP e₂, e₂, sup_comm] at hi
  simp only [Pad.cost, pow_unit, bot_sup_eq, ← sub_div, Pad.r_join iV e₁, e₁, u₁] at flat full
  rw [div_le_iff₀ (by positivity)] at flat
  rw [le_div_iff₀ (by positivity)] at full
  have z := isMinimiser (Λ := (D + x + 1) * P.κ) k.top (by positivity) ((V.A ⊔ P.A).pow ι)
  have iZ := indep_minimiser (k := k) (N := ⊤) (A := (V.A ⊔ P.A).pow ι) (Y := O.A) z.nonneg .top_left (have := iP.symm; by indep)
  generalize minimiser k _ _ ((V.A ⊔ P.A).pow ι) = Z at z iZ
  have sh : exc Z ((V.A ⊔ P.A).pow ι) ≤ Nat.card ι * θ * V.r * P.r := by
    have := z.tangent (Λ' := (D + x) * P.κ) (by positivity)
    rw [rawHull_pow z.nonneg, rawHull_pow (by positivity)] at this
    exact le_of_mul_le_mul_left (by linear_combination this + (Nat.card ι : ℝ) * flat) κ0
  have err : exc Z (P.A.pow ι ⊔ (J ⊔ O.A).pow ι) ≤ 2 * Nat.card ι * θ * V.r * P.r * O.r := by
    have a := excess_sup_pow₂ (X' := (V.A ⊔ P.A).pow ι) iZ (have := iP.symm; by indep)
    have b := excess_sup_pow_of_indep (X := P.A.pow ι) (On.indep_compl (Class.sup _ oV oO) (Class.pow _ oP)).symm (On.indep_compl (Class.sup _ oJ oO) (Class.pow _ oP)).symm
    rw [rankModulo_sup_sup_right, show (V.A ⊔ P.A).pow ι ⊔ O.A.pow ι = P.A.pow ι ⊔ (V.A ⊔ O.A).pow ι by simp only [Lin.Sub.pow_sup]; ac_rfl, ← Pad.r] at a
    rw [rk_pow, ← mul_one_sub, ← Pad.r] at b
    linear_combination excess_triangle₄ Z (P.A.pow ι ⊔ (V.A ⊔ O.A).pow ι) (P.A.pow ι ⊔ (J ⊔ O.A).pow ι) + a + b + O.r * sh +
      (Nat.card ι : ℝ) * P.r * ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le gen))
  have cas := g.castelnuovo (c := (D + x + 1) * P.κ * V.r) (a := (1 - δ) * O.r / P.κ) (ν := x * P.κ) (d := V.r * O.r) u0 cR (Class.pow _ oP) oO oJ kJ z.mem iZ
    (fun S s o => (z.exc_le_mul_exc_sup s le_top).trans <| by
      grw [← le_sup_left (b := Z), sup_comm V.A, Lin.Sub.pow_sup, ← rankModulo_sup_sup_right,
        excess_sup_pow₂ (On.indep_compl oV o).symm (On.indep_compl oV (Class.pow _ oP)).symm, ← Pad.r, mul_comm (exc ..), ← mul_assoc])
    (by positivity) (by positivity) (by positivity)
    (by
      rw [show (1 - δ) * O.r / P.κ * ((D + x + 1) * P.κ * V.r) = (1 - δ) * (D + x + 1) * V.r * O.r by field_simp]
      linear_combination lo + g.le_dist u0 y0.le (J ⊔ O.A) (V.A ⊔ O.A) + (u + y) * gen + V.r * O.r * (θ₁ - hD + (x + 1) * δ0.le)) s oS
  grw [err] at cas
  replace cas : (1 - δ) * O.r * (rawHull k (x * P.κ) S (P.A.pow ι) / P.κ) - t (S ⊓ (P.A.pow ι ⊔ O.A.pow ι)) ≤ Nat.card ι * P.r * O.r * (2 * (1 - δ) * x * u * θ) :=
    le_of_mul_le_mul_left (a := V.r * O.r) (by convert cas using 1 <;> field_simp) (by positivity)
  have big : Nat.card ι * (x - δ) * P.r ≤ rawHull k (x * P.κ) S (P.A.pow ι) / P.κ + exc ⊤ S / P.κ := by
    have := rawHull_le_add_excess (k := k) (mul_pos x0 κ0).le ⊤ S (P.A.pow ι)
    rw [rawHull_pow (by positivity)] at this
    rw [← add_div, le_div_iff₀ κ0]
    linear_combination this + (Nat.card ι : ℝ) * full
  have p := (g.pieces s _).trans (g.pow_le (P.A ⊔ O.A))
  have q := g.le_left (On.indep_compl oO (Class.sup _ oS (Class.pow _ oP))).symm
  rw [Lin.Sub.pow_sup, inf_comm, sup_comm _ S, ← sup_assoc] at p
  rw [← Pad.r] at q
  refine le_of_mul_le_mul_left ?_ O.r_pos
  linear_combination p + q + cas + (1 - δ) * O.r * big + (Nat.card ι : ℝ) * hi + P.r * O.r * (δε + (Nat.card ι : ℝ) * (θ₂ + δ * δ0.le)) +
    δ * O.r * div_nonneg (exc_nonneg ⊤ S) κ0.le

theorem untwist (x0 : 0 < x) (l : x ≤ y) (v0 : 0 ≤ v) (e : 0 < ε) : ∀ᶠ u in atTop, ∀ {t}, 𝓐.IsLimit u y @t → ∀ {Y : Ω.Sub ι} {u' m}, 0 ≤ u' →
    (∀ X, m ≤ t X + u' * exc X Y + v * exc Y X) → ∀ᶠ P in 𝓐.pad x, ∀ G, P.A.pow ι ≤ G →
      P.r * (m - ε) + x * (Nat.card ι - rk G) ≤ t G + u' * exc G (Y ⊔ P.A.pow ι) + v * exc (Y ⊔ P.A.pow ι) G := by
  have y0 := x0.trans_le l
  obtain ⟨τ, τ0, τ₁, τ₂⟩ := exists_small ((small (ε := x) (2 * ·)).and (small (ε := ε) (Nat.card ι * · * (2 * v + 3))))
  obtain ⟨D, D0, f, _, H⟩ := 𝓐.knife (w := x - τ) (by linarith) τ0
  filter_upwards [eventually_ge_atTop D] with u big t h Y u' m u1 min
  have u0 := D0.trans big
  have g := h.gauge u0 y0
  obtain ⟨θ, θ0, θ₁, θ₂⟩ := exists_small ((small (ε := τ) id).and (small (ε := τ) ((u + y) * ·)))
  dsimp at θ₁
  obtain ⟨K, ⟨-, rK, lo⟩, -, -, gen⟩ := ((H y (by linarith) (y + u) (by linarith) θ θ0).and (H x (by linarith) _ le_rfl θ θ0)).exists
  have tK : x - 2 * τ ≤ t K := by
    obtain ⟨l, le, _, T⟩ := h
    simpa using ge_of_tendsto (b := y * (1 - rk K) + (x - 2 * τ)) (T K) (le (lo.mono fun P p => by linarith [(abs_le.1 p.1).1]))
  replace min (X) : max m 0 ≤ t X + u' * exc X Y + v * exc Y X :=
    max_le (min X) (by have := g.nonneg X; have := exc_nonneg X Y; have := exc_nonneg Y X; positivity)
  have m1 : max m 0 ≤ v * Nat.card ι := (min ⊥).trans (by
    simpa [g.const (Class.bot _), excess_eq_zero₂.2 (bot_le (a := Y))] using mul_le_mul_of_nonneg_left (rk_le_card Y) v0)
  filter_upwards [gen, 𝓐.indep x Y, 𝓐.indep x K] with P ⟨_, C, c, near⟩ iY iK G le
  rw [pow_unit] at near
  have main := g.untwist u0 y0.le u1 v0 (le_max_right ..) min iY iK c near le
  have := P.r_pos; have := sub_nonneg.2 (rk_le_card G)
  have rG : Nat.card ι - rk G ≤ Nat.card ι * P.r := by have := rk_mono le; rw [rk_pow] at this; rw [Pad.r]; linarith
  rw [← Pad.r] at main
  linear_combination main + (Nat.card ι - rk G) * tK + 2 * τ * rG + P.r * (le_max_left m 0 + max m 0 * (rK + θ₁) + 2 * τ * m1 + (Nat.card ι : ℝ) * θ₂ + τ₂)

theorem le_sections (x0 : 0 < x) (l : x ≤ y) (v0 : 0 ≤ v) (e : 0 < ε) : ∀ᶠ u in atTop, ∀ {t}, 𝓐.IsLimit u y @t → ∀ {Y : Ω.Sub ι} {u' m}, 0 ≤ u' →
    (∀ X, m ≤ t X + u' * exc X Y + v * exc Y X) → ∀ᶠ P in 𝓐.pad x, ∀ S, k S →
      P.r * (x * (Nat.card ι - rk Y) + m - ε) + (x - v) * exc (Y ⊔ P.A.pow ι) (S ⊔ P.A.pow ι) ≤ exc ⊤ S / P.κ + (x + u') * exc S (Y ⊔ P.A.pow ι) := by
  filter_upwards [𝓐.castelnuovo (ι := ι) x0 (x0.trans_le l) (half_pos e), 𝓐.untwist (ι := ι) x0 l v0 (half_pos e)] with u a b t h Y u' m u1 min
  filter_upwards [a h, b h u1 min, 𝓐.indep x Y] with P a b i S s
  rw [← rankModulo_sup_sup_right S Y]
  linear_combination a S s + b _ (le_sup_right (a := S)) + x * (excess_swap₂ (S ⊔ P.A.pow ι) (Y ⊔ P.A.pow ι) - P.corank i)

theorem cost_eventually_le_functional (x0 : 0 < x) (l : x ≤ y) (e : 0 < ε) : ∀ᶠ u in atTop, ∀ {t}, 𝓐.IsLimit u y @t → ∀ {Y : Ω.Sub ι} {u' m}, 0 ≤ u' →
    (∀ X, m ≤ t X + u' * exc X Y + x * exc Y X) → ∀ᶠ P in 𝓐.pad x, x * (Nat.card ι - rk Y) + m - ε ≤ P.cost k (x + u') Y :=
  (𝓐.le_sections x0 l x0.le e).mono fun _ H _ h Y u' _ u1 min => (H h u1 min).mono fun P H => by
    obtain ⟨S, s, e⟩ := P.exists_sections k (add_nonneg x0.le u1) Y
    exact le_of_mul_le_mul_left (by linarith [H S s]) P.r_pos

omit [Complete Ω] [Plenty k] in
theorem exists_isLimit {𝒰 : Ultrafilter (Pad Ω)} (le : 𝒰 ≤ 𝓐.pad x) (p : 0 ≤ x + u) : ∃ t : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ,
    ∀ {ι : Type} [Finite ι] (Y : Ω.Sub ι), Tendsto (fun P : Pad Ω => P.cost k (x + u) Y) 𝒰 (𝓝 (x * (Nat.card ι - rk Y) + t Y)) := by
  refine ⟨fun {ι} _ Y => limUnder 𝒰 (fun P : Pad Ω => P.cost k (x + u) Y) - x * (Nat.card ι - rk Y), fun {ι} _ Y => ?_⟩
  rw [add_sub_cancel]
  refine tendsto_nhds_limUnder (((isCompact_Icc (a := 0) (b := (x + u) * (Nat.card ι - rk Y))).ultrafilter_le_nhds (𝒰.map _) ?_).imp fun _ => And.right)
  refine le_principal_iff.2 (le ((𝓐.indep x Y).mono fun P i => ?_))
  have q := mul_pos P.κ_pos P.r_pos; have l := mul_nonneg p P.κ_pos.le
  exact ⟨div_nonneg (unnormalisedHull_nonneg l) q.le, (div_le_iff₀ q).2 ((unnormalisedHull_le_mul k.top l).trans_eq (by rw [excess_of_ge₂ le_top, rk_top, P.corank i]; ring))⟩

@[irreducible] def tilt (u x : ℝ) {ι : Type} [Finite ι] (Y : Ω.Sub ι) : ℝ := limUnder (𝓐.pad x) (·.cost k (x + u) Y) - x * (Nat.card ι - rk Y)

theorem cost_tendsto_corank_add_tilt (u0 : 0 ≤ u) (x0 : 0 < x) (Y : Ω.Sub ι) :
    Tendsto (fun P : Pad Ω => P.cost k (x + u) Y) (𝓐.pad x) (𝓝 (x * (Nat.card ι - rk Y) + 𝓐.tilt u x Y)) := by
  have key {𝒰 : Ultrafilter (Pad Ω)} (le : 𝒰 ≤ 𝓐.pad x) : ∃ c, Tendsto (fun P : Pad Ω => P.cost k (x + u) Y) 𝒰 (𝓝 c) ∧
      ∀ ε > 0, ∀ᶠ P in 𝓐.pad x, c - ε ≤ P.cost k (x + u) Y := by
    obtain ⟨t, T⟩ := 𝓐.exists_isLimit le (add_nonneg x0.le u0)
    refine ⟨_, T Y, fun ε e => ?_⟩
    obtain ⟨U, big, H⟩ := ((eventually_ge_atTop u).and (𝓐.cost_eventually_le_functional (ι := ι) x0 le_rfl e)).exists
    obtain ⟨t', T'⟩ := 𝓐.exists_isLimit (u := U) le (by linarith)
    refine H (t := @t') ⟨𝒰, le, inferInstance, T'⟩ u0 fun X => ?_
    have := le_of_tendsto_of_tendsto' (T X) (T' X) fun P => by have := P.r_pos; have := P.κ_pos; unfold Pad.cost; gcongr
    linarith [(IsLimit.gauge (𝓐 := 𝓐) (t := @t) ⟨𝒰, le, inferInstance, T⟩ u0 x0).le_add X Y]
  have := 𝓐.neBot x0
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (𝓐.pad x)
  obtain ⟨c, T, H⟩ := key le
  rw [tilt, add_sub_cancel]
  refine tendsto_nhds_limUnder ⟨c, (tendsto_iff_ultrafilter ..).2 fun 𝒱 le' => ?_⟩
  obtain ⟨c', T', H'⟩ := key le'
  rwa [le_antisymm (le_of_forall_sub_le fun ε e => ge_of_tendsto T' (le' (H ε e))) (le_of_forall_sub_le fun ε e => ge_of_tendsto T (le (H' ε e)))]

theorem isLimit (u0 : 0 ≤ u) (x0 : 0 < x) : 𝓐.IsLimit u x (𝓐.tilt u x) := ⟨_, le_rfl, 𝓐.neBot x0, 𝓐.cost_tendsto_corank_add_tilt u0 x0⟩

theorem gauge (u0 : 0 ≤ u) (x0 : 0 < x) : Gauge k u x (𝓐.tilt u x) := (𝓐.isLimit u0 x0).gauge u0 x0

theorem le_tilt (u0 : 0 ≤ u) (x0 : 0 < x) (l : x ≤ y) (h : ∀ᶠ U in atTop, ∀ X, m ≤ 𝓐.tilt U y X + u * exc X Y + x * exc Y X) : m ≤ 𝓐.tilt u x Y := by
  refine le_of_forall_sub_le fun ε e => ?_
  obtain ⟨U, U0, h, H⟩ := ((eventually_ge_atTop 0).and (h.and (𝓐.cost_eventually_le_functional (ι := ι) x0 l e))).exists
  have := 𝓐.neBot x0
  linarith [ge_of_tendsto (𝓐.cost_tendsto_corank_add_tilt u0 x0 Y) (H (𝓐.isLimit U0 (x0.trans_le l)) u0 h)]

theorem tendsto_twist (u0 : 0 ≤ u) (x0 : 0 < x) (y0 : 0 < y) (Y : Ω.Sub ι) :
    Tendsto (fun V : Pad Ω => 𝓐.tilt (x + u) y (Y ⊔ V.A.pow ι) / V.r) (𝓐.pad x) (𝓝 (x * (Nat.card ι - rk Y) + 𝓐.tilt u (x + y) Y)) := by
  convert (𝓐.isLimit (add_nonneg x0.le u0) y0).twist x0 y0 (by rw [add_left_comm, ← add_assoc]; exact 𝓐.cost_tendsto_corank_add_tilt u0 (add_pos x0 y0) Y) using 2
  ring

theorem tilt_mono (u0 : 0 ≤ u) (x0 : 0 < x) (l : u ≤ u') (l' : x ≤ y) (Y : Ω.Sub ι) : 𝓐.tilt u x Y ≤ 𝓐.tilt u' y Y := by
  have step {u u' x w} (u0 : 0 ≤ u) (l : u ≤ u') (w0 : 0 < w) (l' : w ≤ x) : 𝓐.tilt u x Y ≤ 𝓐.tilt u' (w + x) Y := by
    have x0 := w0.trans_le l'
    refine le_of_forall_sub_le fun ε e => 𝓐.le_tilt (u0.trans l) (add_pos w0 x0) le_rfl ?_
    filter_upwards [eventually_ge_atTop u, (tendsto_atTop_add_const_left _ w tendsto_id).eventually (𝓐.untwist (ι := ι) w0 l' x0.le e)] with U big H X
    have := 𝓐.neBot w0; have := 𝓐.neBot x0
    have mono (Z : Ω.Sub ι) := le_of_tendsto_of_tendsto' (𝓐.cost_tendsto_corank_add_tilt u0 x0 Z) (𝓐.cost_tendsto_corank_add_tilt (u := w + U) (by linarith) x0 Z) fun P => by
      have := P.r_pos; have := P.κ_pos; unfold Pad.cost; gcongr; linarith
    have := ge_of_tendsto (b := 𝓐.tilt u x X - ε + w * (Nat.card ι - rk X)) (𝓐.tendsto_twist (u0.trans big) w0 x0 X) <| by
      filter_upwards [H (𝓐.isLimit (u := w + U) (by linarith) x0) (Y := X) (m := 𝓐.tilt u x X) u0
        fun Z => by linarith [mono Z, (𝓐.gauge u0 x0).le_add Z X], 𝓐.indep w X] with P H i
      specialize H _ (le_sup_right (a := X))
      rw [P.corank i, excess_self₃] at H
      exact (le_div_iff₀ P.r_pos).2 (by linarith)
    linarith [(𝓐.gauge u0 x0).le_add X Y, mul_le_mul_of_nonneg_right l (exc_nonneg X Y), mul_nonneg w0.le (exc_nonneg Y X)]
  have := 𝓐.neBot x0
  have base : 𝓐.tilt u x Y ≤ 𝓐.tilt u' x Y := le_of_add_le_add_left <| le_of_tendsto_of_tendsto' (𝓐.cost_tendsto_corank_add_tilt u0 x0 Y) (𝓐.cost_tendsto_corank_add_tilt (u0.trans l) x0 Y)
    fun P => by have := P.r_pos; have := P.κ_pos; unfold Pad.cost; gcongr
  obtain rfl | lt := l'.eq_or_lt
  · exact base
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / x)
  have n0 := (div_pos (sub_pos.2 lt) x0).trans hn
  have w0 := div_pos (sub_pos.2 lt) n0
  have all (j : ℕ) : 𝓐.tilt u x Y ≤ 𝓐.tilt u' (j * ((y - x) / n) + x) Y := by
    induction j with
    | zero => simpa
    | succ j ih =>
      refine ih.trans ((step (u0.trans l) le_rfl w0 (le_add_of_nonneg_of_le (by positivity) ((div_lt_comm₀ x0 n0).1 hn).le)).trans_eq ?_)
      congr 1; push_cast; ring
  simpa [mul_div_cancel₀ _ n0.ne'] using all n

end Frames
end RankTwoForms.Slopes
