import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.Main

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Polytopes
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology
open FormsAsCovers.Blur.Hodge (IsGeneric height divisor)
open FormsAsCovers.Blur.True (special thetas special_le absDet_special)
open scoped Pointwise

variable {P : Type} {n d : ℕ} [HasField n] [Meets d P] {X : Model P (d + 1)} (c : P → Chain n)

abbrev Low (δ : ℝ) (u : P → ℝ) : Prop := ∀ᶠ p in along (point c), u p ≤ δ * height 1 (c p)

def Thetas.polar (Θ : Thetas n) (g : GL (Fin n) 𝔸) (j : ℕ) (κ : ℝ) (u : P → ℝ) (i : ℕ) : P → ℝ :=
  (1 - κ) • (hull c (Θ.γ 0) (g • Θ.Φ j) + u) + κ • fun p => (c p).G (Θ.γ 0 - g • Θ.γ i)

variable {c} [NeZero n]

theorem Thetas.exists_le_height (Θ : Thetas n) : ∃ C > 0, ∀ᶠ g in 𝓝 1, g ∈ special n → ∀ᶠ N in atTop, ∀ c : Chain n, IsGeneric c →
    divisor c (g • Θ.γ N) ≤ C * height 1 c := by
  obtain ⟨φ₀, m, e⟩ := Θ.mixed
  obtain ⟨⟨A, one, up⟩, B, z, near⟩ := And.intro (Blur.Equation.Size.mixed one_ne_zero m).upper (Blur.Hodge.eventually_height_le (n := n) 1)
  refine ⟨2 * A * B + 1, by positivity, near.mono fun g near s => (Blur.Equation.mixed_tail one_ne_zero m 1).mono fun N tail c k => ?_⟩
  have k' := k.smul (inv_mem (special_le s))
  have : divisor (g⁻¹ • c) (Θ.γ N) ≤ _ := ge_of_tendsto ((Blur.Equation.tendsto_mixed one_ne_zero m k').const_mul 2) <| (eventually_ge_atTop N).mono fun i l => by
    have t := (tail i l).1.divisor_nonneg (g⁻¹ • c)
    rw [add_nsmul, one_nsmul, one_nsmul, k'.proper.divisor_sub, k'.proper.divisor_add] at t
    rw [e]; linarith
  rw [← Blur.Hodge.divisor_act _ g, smul_inv_smul] at this
  nlinarith [show _ ≤ A * height 1 _ from up _ k', near (absDet_special g s) c (k.hasHeight one_ne_zero), Blur.Hodge.height_nonneg 1 c]

omit [Meets d P] in
theorem Thetas.hull_le (Θ : Thetas n) {g θ p} (s : g ∈ special n) (m : θ ∈ thetas n) (k : IsGeneric (c p)) (j) : hull c θ (g • Θ.Φ j) p ≤ divisor (c p) θ := by
  obtain ⟨_, ⟨φ, i, rfl⟩, e⟩ := exists_vertex (c := c) ((Θ.finite j).smul_set (a := g)) (Θ.nonempty j).smul_set θ p
  have t := smul_mem_thetas (absDet_special g s) (Θ.subset j i)
  linarith [G_sub k m t, t.1.divisor_nonneg (c p)]

namespace IsShtukas
variable (h : IsShtukas X c) (Θ : Thetas n)
include h

theorem tendsto_low : ∃ C > (0 : ℝ), ∀ᶠ j in atTop, ∀ δ > (0 : ℝ), ∀ u, IsDivisor u → Low c δ u → ∀ x, Made IsPoly x →
    Tendsto (fun i => deg (cl (u - (δ * C) • Θ.div c j i)⁺ * (point c * x))) atTop (𝓝 0) := by
  obtain ⟨φ₀, m, e⟩ := Θ.mixed
  obtain ⟨N, tail⟩ := eventually_atTop.1 (Blur.Equation.mixed_tail one_ne_zero m 1)
  refine ⟨32, by positivity, (Θ.le_div c).mono fun j half δ y u a l x => ?_⟩
  have b (i) := (Θ.isHull h.units j (γ := Θ.γ i)).convex.isDivisor
  refine tendsto_along h.areLegs.made (fun i => isDivisor_excess a ((b i).const_mul _)) (fun _ => posPart_nonneg _)
    (fun k => a.sub ((b (k + N)).const_mul (8 * δ))) ?_ fun k => (eventually_ge_atTop (k + N)).mono fun i o => h.generic.mono fun p g => max_le_max_right _ ?_
  · filter_upwards [l, h.generic] with p le g
    obtain ⟨k, s⟩ : ∃ k, height 1 (c p) / 4 ≤ divisor (c p) (Θ.γ (k + N)) := by
      obtain o | o := le_or_gt (height 1 (c p)) 0
      · exact ⟨0, le_trans (by linarith) ((Θ.mem _).1.divisor_nonneg _)⟩
      simp only [e]
      exact (((Blur.Equation.tendsto_mixed one_ne_zero m g).comp (tendsto_add_atTop_nat N)).eventually_const_le
        (by linarith [show height 1 (c p) ≤ _ from (Blur.Equation.Size.mixed one_ne_zero m).lower g])).exists
    exact ⟨k, by nlinarith [half (k + N) p g]⟩
  · have t := (tail _ le_add_self i o).1.divisor_nonneg (c p)
    rw [add_nsmul, one_nsmul, one_nsmul, ← e, ← e, g.proper.divisor_sub, g.proper.divisor_add] at t
    dsimp; nlinarith [half i p g, Θ.div_le c g j (k + N)]

theorem low_le : ∃ C > (0 : ℝ), ∀ᶠ j in atTop, ∀ δ > (0 : ℝ), ∀ u, IsDivisor u → Low c δ u →
    X.ExcessTendstoZero (legs c) atTop (fun _ => u) fun i => (δ * C) • Θ.div c j i := by
  obtain ⟨C, z, k⟩ := h.tendsto_low Θ
  obtain ⟨M, M0, height⟩ := h.le_height
  refine ⟨3 * C, by positivity, k.mono fun j k δ y u ⟨H, a⟩ l U big => ?_⟩
  replace big := big.smul (c := 3⁻¹) (by simp)
  obtain ⟨ε, ⟨x, x'⟩, pos, small⟩ := (((big.eventually_near a.convex_add).and (big.eventually_near a.convex)).and (Ioo_mem_nhdsGT (div_pos y M0))).exists
  obtain ⟨⟨A, pA, nA⟩, B, pB, nB⟩ := And.intro (Meets.dense a.convex_add ε pos) (Meets.dense a.convex ε pos)
  replace x := (x A pA.convex (by simpa only [h.weak, abs_sub_comm] using nA)).2
  replace x' := (x' B pB.convex (by simpa only [h.weak, abs_sub_comm] using nB)).1
  have b (i) := (isHull_iff.2 pB).add ((Θ.isHull h.units j (γ := Θ.γ i)).smul (t := 3 * δ * C) (by positivity))
  refine (h.areLegs.excessTendstoZero_of_deg_tendsto_zero h.vol (l := atTop) (fun _ => pA.convex) (b · |>.convex) (fun V v r s => ?_) big).mono fun i e => e.mono fun N e =>
    ((x.add x').add e).mono fun p => ?_
  · refine (k (3 * δ) (by positivity) (A - B) (pA.convex.isDivisor.sub pB.convex.isDivisor) ((l.and height).mono fun p l => ?_) _
      (made_mul (made_pow ((isHull_iff.2 pA).add v).poly r) (made_pow ((b 0).add v).poly s))).congr fun i => ?_
    · dsimp; linarith [abs_le.1 (nA p), abs_le.1 (nB p), mul_le_mul_of_nonneg_left l.2 pos.le,
      mul_le_mul_of_nonneg_right ((lt_div_iff₀ M0).1 small).le (Blur.Hodge.height_nonneg 1 (c p))]
    rw [sub_sub]; congr 5
    rw [hull_origin (Θ.γ i) (Θ.γ 0)]; simp only [map_add cl, map_smul cl, cl_unit (h.units.unit _), add_zero]
  simp only [posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, legs, Thetas.div]
  clear * -; grind

theorem cauchy {g} (s : g ∈ special n) :
    X.ExcessTendstoZero (legs c) (comap Prod.fst atTop) (fun (k : ℕ × ℕ) p => |(c p).G (g • Θ.γ (max k.1 k.2) - g • Θ.γ k.1)|) fun _ => 0 := fun U big => by
  obtain ⟨⟨j, half⟩, φ₀, m, e⟩ := And.intro (Θ.le_div c).exists Θ.mixed
  have q := (Θ.isHull h.units j (γ := Θ.γ 0)).smul zero_le_four
  obtain ⟨k, eff⟩ := (((tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
    ((big.smul one_half_pos).eventually_smul q.convex)).exists
  refine (tendsto_comap.eventually (Blur.Equation.mixed_tail one_ne_zero m k)).mono fun ⟨N, i⟩ tail => ?_
  have a := smul_mem_thetas (absDet_special g s) (tail _ (le_max_left N i))
  have b := smul_mem_thetas (absDet_special g s) (Θ.mem N)
  dsimp only [Function.comp] at a eff ⊢
  rw [← e, ← e, smul_sub, smul_comm g (k + 1), smul_comm g k] at a
  generalize g • Θ.γ (max N i) = φ at a; generalize g • Θ.γ N = ψ at a b
  have pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have unit := add_mem (h.units.unit ((k + 1) • φ - k • ψ - Θ.γ 0)) (h.units.unit (ψ - Θ.γ 0))
  have le := h.atMost (IsDivisor.of_unit (h.units.unit (φ - ψ))).abs ((q.add (.of_unit unit)).smul (inv_pos.2 pos).le).convex.isDivisor fun p o => by
    have x := G_sub o a (Θ.mem 0); have y := G_sub o b (Θ.mem 0)
    rw [Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ pos, ← abs_of_pos pos, ← abs_mul, abs_le]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_nsmul (c p).G] at x ⊢
    simp only [nsmul_eq_mul (α := ℝ)] at x ⊢; push_cast at x ⊢
    constructor <;> linarith [half 0 p o, a.1.divisor_nonneg (c p), b.1.divisor_nonneg (c p)]
  refine (le (big.smul one_half_pos)).mono fun M x => ((eff.add x).add (.of_convex (.of_unit (Submodule.smul_mem _ (-((k + 1 : ℕ) : ℝ)⁻¹) unit)))).mono fun p => ?_
  simp only [posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, sub_zero, max_eq_left (abs_nonneg (_ : ℝ))]
  grw [← le_max_left]; linarith only

theorem translate_le : ∃ C > (0 : ℝ), ∃ S ∈ 𝓝 1, ∀ᶠ j in atTop, ∀ g ∈ S, g ∈ special n →
    X.ExcessTendstoZero (legs c) atTop (fun i => hull c (g • Θ.γ i) (g • Θ.Φ j)) fun i => C • Θ.div c j i := by
  obtain ⟨⟨A, a, near⟩, B, b, low⟩ := And.intro Θ.exists_le_height (h.low_le Θ)
  refine ⟨A * B, by positivity, _, near, low.mono fun j low g near s U big => ?_⟩
  obtain ⟨N, le, tail⟩ := ((near s).and (eventually_comap.1 (h.cauchy Θ s (big.smul one_half_pos)))).exists
  filter_upwards [low A a _ (isHull_hull h.units ((Θ.finite j).smul_set (a := g)) (Θ.nonempty j).smul_set (g • Θ.γ N)).convex.isDivisor
    (h.generic.mono fun p o => (Θ.hull_le s (smul_mem_thetas (absDet_special g s) (Θ.mem N)) o j).trans (le _ o)) (big.smul one_half_pos), eventually_ge_atTop N] with i x l
  refine ((tendsto_id.atTop_div_const two_pos).eventually (x.and (tail (N, i) rfl))).mono fun M e => (e.1.add e.2).mono fun p => ?_
  simp only [posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, id, max_eq_right l, hull_origin (g • Θ.γ i) (g • Θ.γ N)]
  clear * -; grind

theorem exists_close : ∃ S ∈ 𝓝 1, ∀ x > (0 : ℝ), ∀ᶠ j in atTop, ∀ g ∈ S, g ∈ special n → ∀ i ≥ 1, ∀ m ≥ j,
    X.AtMost (legs c) |hull c (Θ.γ 0) (g • Θ.Φ m) - Θ.Q c j| (x • Θ.div c j i) ∧ X.AtMost (legs c) (-hull c (g • Θ.γ i) (g • Θ.Φ j)) (x • Θ.div c j i) := by
  obtain ⟨S, near, small⟩ := Θ.exists_small
  refine ⟨S, near, fun x z => ?_⟩
  filter_upwards [small _ (half_pos z), Θ.le_div c] with j small half g mem s i one m l
  have div (θ m) := (isHull_hull h.units ((Θ.finite m).smul_set (a := g)) (Θ.nonempty m).smul_set θ).convex.isDivisor
  have edge := ((Θ.isHull h.units j (γ := Θ.γ i)).smul z.le).convex.isDivisor
  have key {g θ p m} (mem : g ∈ S) (s : g ∈ special n) (t : θ ∈ thetas n) (o : IsGeneric (c p)) (l : j ≤ m) :
      divisor (c p) θ ≤ hull c θ (g • Θ.Φ m) p + x * Θ.div c j i p := by
    obtain ⟨φ, a, b⟩ := small g mem s i (.inr one) _ o
    linarith [G_sub o t (smul_mem_thetas (absDet_special g s) (Θ.subset j a)), mul_le_mul_of_nonneg_left (half i p o) z.le,
      le_hull (c := c) (Θ.finite m).smul_set (Set.smul_mem_smul_set (a := g) (Θ.mono l a)) θ p]
  refine ⟨h.atMost ((div ..).sub (Θ.isHull h.units j).convex.isDivisor).abs edge fun p o => ?_, h.atMost (div ..).neg edge fun p o => ?_⟩
  · have := key (mem_of_mem_nhds near) (one_mem _) (Θ.mem 0) o le_rfl
    rw [one_smul] at this
    refine abs_le.2 ⟨?_, ?_⟩ <;> dsimp <;> linarith [key mem s (Θ.mem 0) o l, Θ.hull_le s (Θ.mem 0) o m, Θ.div_le c o j 0]
  · have t := smul_mem_thetas (absDet_special g s) (Θ.mem i)
    dsimp; linarith [key mem s t o le_rfl, t.1.divisor_nonneg (c p)]

theorem polar_close : ∃ C > (0 : ℝ), ∃ S ∈ 𝓝 1, ∀ x > (0 : ℝ), ∀ᶠ j in atTop, ∀ κ ∈ Set.Ioc (0 : ℝ) 1, C * κ ≤ x → ∀ u, IsDivisor u → 0 ≤ u → Low c (κ / C) u →
    X.ExcessTendstoZero (legs c) atTop (Θ.polar c 1 j κ u) (fun _ => Θ.Q c j) ∧
      ∀ g ∈ S, g ∈ special n → X.ExcessTendstoZero (legs c) atTop (fun i => |Θ.polar c g j κ u i - Θ.Q c j|) fun i => x • Θ.div c j i := by
  obtain ⟨⟨A, a, low⟩, ⟨B, b, S, near, move⟩, S', near', close⟩ := And.intro (h.low_le Θ) (And.intro (h.translate_le Θ) (h.exists_close Θ))
  refine ⟨A + 2 * B + 2, by positivity, _, inter_mem near near', fun x z => ?_⟩
  filter_upwards [low, move, close (x / 4) (by positivity), h.div_nonneg Θ] with j low move close eff κ ⟨pos, one⟩ le u div u0 small
  replace low := low (κ / A) (by positivity) u div (small.mono fun p l => l.trans (mul_le_mul_of_nonneg_right (by gcongr; linarith) (Blur.Hodge.height_nonneg ..)))
  rw [div_mul_cancel₀ _ a.ne'] at low
  have eq (g i p) : Θ.polar c g j κ u i p = hull c (Θ.γ 0) (g • Θ.Φ j) p + (1 - κ) * u p - κ * hull c (g • Θ.γ i) (g • Θ.Φ j) p := by
    simp only [Thetas.polar, hull, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub]; ring
  have part (p) : 0 ≤ (1 - κ) * u p ∧ 0 ≤ κ * u p := ⟨mul_nonneg (sub_nonneg.2 one) (u0 p), mul_nonneg pos.le (u0 p)⟩
  refine ⟨low.mono (.of_forall fun i p => le_max_of_le_left (by simp only [eq, one_smul, Pi.smul_apply, smul_eq_mul]; linarith [part p])), fun g m s => ?_⟩
  have both := (eventually_ge_atTop 1).mono fun i l => close g m.2 s i l j le_rfl
  have first := Model.ExcessTendstoZero.of_eventually (both.mono fun _ => And.left)
  replace eff := Model.ExcessTendstoZero.of_eventually (l := atTop) (.of_forall eff)
  have := mul_pos a pos; have := mul_pos b pos
  refine (((first.add low).add ((Model.ExcessTendstoZero.of_eventually (both.mono fun _ => And.right)).smul pos.le)).add
    (eff.smul (c := x - x / 4 - κ - κ * (x / 4)) (by nlinarith))).combine ((first.add ((move g m.1 s).smul pos.le)).add (eff.smul (c := x - x / 4 - κ * B) (by linarith)))
    fun i p => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.abs_apply, Pi.zero_apply, smul_eq_mul, eq]
  have o := abs_le.1 (le_refl |hull c (Θ.γ 0) (g • Θ.Φ j) p - Θ.Q c j p|)
  rw [abs_eq_max_neg, ← max_sub_sub_right]
  exact max_le (le_add_of_le_of_nonneg (le_max_of_le_left (by linarith only [o, part p])) (le_max_right ..))
    (le_add_of_nonneg_of_le (le_max_right ..) (le_max_of_le_left (by linarith only [o, part p])))

end IsShtukas
end FormsAsCovers.Summit.Robustness.Polytopes
