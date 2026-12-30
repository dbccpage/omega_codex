import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.DiagonalBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.ChartRatios

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open scoped FormsAsCovers.Blur.True
open Ambient (self)
set_option maxHeartbeats 1600000

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Setup L n) {ε : ℝ}

theorem eventually_step (d : ℕ) (Z : ℝ) (p : 0 < ε) : ∀ᶠ ω : ℝ in 𝓝 0, ∀ x ≤ Z, ∀ y, x ≤ y + 6 * ω → max x 0 ^ d ≤ max y 0 ^ d + ε := by
  have : Continuous fun x : ℝ × ℝ => max x.2 0 ^ d - max (x.2 - 6 * x.1) 0 ^ d := by fun_prop
  refine ((isCompact_Icc (a := 0) (b := Z)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun ω x => max x 0 ^ d - max (x - 6 * ω) 0 ^ d ≤ ε)
    fun x _ => (this.tendsto (0, x)).eventually_le_const (by simpa)).mono fun ω h x l y k => ?_
  obtain q | q := le_total x 0
  · exact le_add_of_le_of_nonneg (by gcongr ?_ ^ d; simp [q]) p.le
  grw [← sub_le_iff_le_add.2 k]; linarith [h x ⟨q, l⟩]

theorem Setup.label : c.𝔾 ≤ Label n := fun g m => ⟨True.special_le (c.le m), True.absDet_special g (c.le m)⟩

theorem exists_trades {T ω : ℚ} {𝓣 : Finset ℚ} (pT : 0 ≤ T) (pω : 0 < ω) (low : ∀ t ∈ 𝓣, ω ≤ t) {Δ : ℝ≥0∞} (p : 0 < Δ) : ∃ l l', ∀ η₁ > 0, ∃ w > 0, 4 * w < ω ∧
    ∀ᶠ x in (𝓝 (1 : Label n)).smallSets ×ˢ 𝓝 (0 : ℝ), ∀ η > 0, ∃ (row : ProportionalRows c.R l) (lifts : ℚ → ProportionalRows c.R l') (s s' : c.R), IsBare c.γ η (T + w) row.q ∧
      (s ∈ (sections c.R).sec w ∧ s * s' ∈ (sections c.R).sec (2 * w) ∧ IsUnit (s * s') ∧ Lies (even '' .range even)ᶜ (s * s')) ∧
      (row.σ ∈ (sections c.R).sec w ∧ (∀ i, row.p i ∈ (sections c.R).sec (T + w)) ∧ HasNearlyEqualRatios c.Q c.mem x.1 x.2 (5 * η₁) T w s row.σ row.q row.p) ∧
      l' * c.Y.G (c.Y.Γ (T + ω : ℚ)) (⨆ i, c.Y.im (shared (row.p i)) (ω - w : ℚ)) ≤ Δ ∧ ∀ t, letI r := lifts t
      (r.σ ∈ (sections c.R).sec w ∧ (∀ i, r.p i ∈ (sections c.R).sec (t - ω + w)) ∧ HasNearlyEqualRatios c.Q c.mem x.1 x.2 (5 * η₁) (t - ω) (2 * w) (s * s') r.σ r.q r.p) ∧ (t ∈ 𝓣 →
        (∀ i, ∃ q ∈ (sections c.R).sec (t - ω + w), r.q i = s * q ∧ ∀ n, q ⫫ ev (ev (row.p n))) ∧ ∀ T ∈ 𝓣, c.Y.G (c.Y.Γ (t - ω + T : ℚ)) (⨆ i, c.Y.im (shared (r.p i)) (T - w : ℚ)) ≤ Δ) := by
  obtain ⟨l', u', mu', fills⟩ := exists_fill c.M (𝓣.image (· - ω) ×ˢ 𝓣) (by grind) p
  obtain ⟨l, u, mu, fill⟩ := exists_fill c.M {(T, ω)} (by simp [*]) (ENNReal.div_pos p.ne' (ENNReal.natCast_ne_top l'))
  refine ⟨l, l', fun η₁ pη₁ => ?_⟩
  obtain ⟨ε, pε, fills, fill, le⟩ := (fills.and (fill.and (eventually_le_nhds pη₁))).exists_gt
  obtain ⟨w, pw, small⟩ := exists_pos_rat_lt (show 0 < min ε (ω / 8) by positivity)
  rw [lt_min_iff] at small
  obtain ⟨σ, mσ, -, τ, mτ, one⟩ := exists_letters c.Q c.mem c.generated (Setup.label c) c.settles (T := fun _ : Unit => T) (fun _ => pT) mu pw pε
  obtain ⟨σ', mσ', unit, τ', mτ', two⟩ := exists_letters c.Q c.mem c.generated (Setup.label c) c.settles (T := fun t : 𝓣 => t - ω) (fun t => sub_nonneg.2 (low t t.2)) mu' pw pε
  refine ⟨w + w, add_pos pw pw, Rat.cast_lt (K := ℝ) |>.1 (by push_cast; linarith), (one.and two).mono fun x ⟨one, two⟩ η pη => ?_⟩
  obtain ⟨s, ms, us, lies, q, bare, one⟩ := (one ()).2 η pη
  obtain ⟨j, -, off, -⟩ := exists_fresh fun i => Diagonal.mono c.M (T • u i) * τ () i
  choose q' two using (two · |>.1)
  have weak {f} (h : c.square.Nearly x.1 x.2 (5 * ε) f) := h.mono le_rfl (show _ ≤ 5 * η₁ by linarith)
  refine ⟨⟨od σ, q, _⟩, fun t => if m : t ∈ 𝓣 then ⟨moveHom j (od σ'), fun i => s * moveHom (Layer.lift (Layer.lift j)) (q' ⟨t, m⟩ i), fun i => moveHom j (Diagonal.mono c.M ((t - ω) • u' i) * τ' ⟨t, m⟩ i)⟩
    else ⟨0, 0, 0⟩, s, od σ', bare, ⟨ms, two_mul (w + w) ▸ Graded.mul_mem _ ms (Image.move_mem odd mσ'), us.mul (unit.map od), lies_mul lies ((Variety.lies_range_odd_oddEmbedding _).mono (by simp [Set.range_subset_iff]))⟩,
    ⟨Image.move_mem odd mσ, fun i => Graded.mul_mem _ (Layer.mono_sec pT (mu i)) (mτ () i).1, fun i => (one i).imp_right weak⟩,
    (mul_le_mul_right (fill _ (Finset.mem_singleton_self _) (w + w) (by push_cast; linarith) _ (mτ ())) _).trans ENNReal.mul_div_le, fun t => ?_⟩
  dsimp only; split_ifs with m
  · refine ⟨⟨Image.move_mem j (Image.move_mem odd mσ'), fun i => Image.move_mem j ((sections c.R).mul_mem (Layer.mono_sec (sub_nonneg.2 (low t m)) (mu' i)) (mτ' ..).1),
      fun i => ((two ⟨t, m⟩).move ms j i).imp_right weak⟩, fun _ => ⟨fun i => ⟨_, Image.move_mem _ (two ⟨t, m⟩ i).1, rfl, fun n => (fresh_apart (lies_lift (lies_lift (off.apply n))) _).symm⟩, fun T k => ?_⟩⟩
    simp only [map_mul (moveHom j), move_scalar (isScalar_mono _)]
    exact fills (t - ω, T) (by grind) (w + w) (by push_cast; linarith) _ fun i => ⟨Image.move_mem j (mτ' ..).1, (mτ' ..).2.trans (norm_hom (moveHom j) _).ge⟩
  have key {R R₂ : Type} [OpField R] [OpField R₂] (y x : R →ₒ R₂) (a b) : 0 = y 0 * a - b * x (ev (ev 0)) := by simp
  exact ⟨⟨zero_mem _, fun _ => zero_mem _, fun _ => ⟨zero_mem _, (congrArg _ (key (R := c.R) c.square.fst c.square.snd ..)).mp (nearly_zero.mono le_rfl (by positivity))⟩⟩, (absurd · m)⟩

theorem len_gens {R Λ : Type} [Sections R] [Ring Λ] {G : Gauge Λ} {Y m k l} {A : Ambient R Λ} (h : A.IsShort G Y m) (X : Scheme R k l) (mem : ∀ s ∈ X.few, s ∈ (sections R).sec (X.ω - X.e)) :
    G (X.gens A) ⊥ ≤ m * Y.G (⨆ s : X.few, Y.im (shared s.1) X.e) ⊥ := by
  have := h.thick.le (Ω := Unit) (Gen := .range fun s : X.few => (X.ω - X.e, fun _ => shared s.1)) (Rel := ∅) X.ω (by
    rintro _ (⟨s, rfl⟩ | ⟨⟨⟩⟩) _; exact Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (mem s s.2)))))
  simp only [SubquotientModule₂.span, spanOf, iSup_emptyset, iSup_range, Finset.sum_singleton, sub_zero, sub_sub_cancel, Pi.bot_apply, Submodule.pi_univ_bot, sup_bot_eq] at this
  rw [Scheme.gens, iSup_subtype']
  refine le_trans (le_trans (le_of_eq ?_) (G.map_le (.proj ()) _ ⊥)) (this.trans (mul_le_mul_right (le_trans (le_of_eq ?_) (Y.G.map_le (.pi fun _ : Unit => .id) _ ⊥)) _)) <;>
    simp only [Space.times, Submodule.map_iSup, ← Submodule.map_comp, Submodule.map_bot] <;> rfl

theorem _root_.FormsAsCovers.Summit.Robustness.presents (thick : c.IsThick) : Presents c := by
  intro m 𝓓 𝓑 T b w τ δ v₀ ⟨pT, lT⟩ window p𝓑 pb pw pδ pv₀
  have pv := c.M.X.tower.v_pos; have pV := c.square.vol_pos; have pτ := pT.trans lT
  have rat := Rat.continuous_coe_real.tendsto' 0 0 Rat.cast_zero
  have cast {x y : ℚ} := (Rat.cast_le (K := ℝ) (p := x) (q := y)).2
  have p₀ : 0 < ENNReal.ofReal δ / 23 / m := by simpa
  obtain ⟨e, pe, slim, ew, e₁⟩ := ((rat.eventually (Layer.eventually_nearly_surjective (M := c.M) (𝓓.finite_toSet.image Rat.cast).isCompact p₀)).and
    ((eventually_lt_nhds pw).and (eventually_le_nhds one_pos))).exists_gt
  obtain ⟨ε, pε, small⟩ := ((ENNReal.Tendsto.const_mul (a := 16) ((ENNReal.continuous_ofReal.comp (continuous_const_mul c.M.X.tower.v)).tendsto 0) (by simp)).eventually_le_const
    (u := min (.ofReal e * c.Y.G (c.Y.Γ e) ⊥) (ENNReal.ofReal δ / 23 / m)) (by simp only [Function.comp, mul_zero, ENNReal.ofReal_zero]; exact lt_min (by rw [len_Γ]; positivity) p₀)).exists_gt
  replace small := le_min_iff.1 small; dsimp only [Function.comp] at small
  obtain ⟨B, pB, Bb, B₁, Bw⟩ := ((eventually_lt_nhds pb).and <| (eventually_le_nhds one_pos).and <|
    (rat.const_mul ((frank n * frank n : ℕ) + 2 : ℝ)).eventually_le_const (u := (w : ℝ)) (by simpa)).exists_gt
  obtain ⟨ζ, pζ, ζε⟩ := exists_pos_mul_lt pε ((τ : ℝ) ^ (2 * frank n - 2))
  obtain ⟨ω, pω, step, grow, ωw, ωB, gap⟩ := ((rat.eventually (eventually_step (2 * frank n - 2) (8 * τ + 11) (half_pos pε))).and <|
    (((rat.const_add (B : ℝ)).pow (2 * frank n - 2)).eventually_lt_const (u := B ^ (2 * frank n - 2) + ζ * B ^ (2 * frank n - 2)) (by simp; positivity)).and <|
      (eventually_le_nhds pw).and <| (eventually_le_nhds pB).and <| 𝓓.eventually_all.2 fun t _ => 𝓑.eventually_all.2 fun a _ => eventually_or_distrib_left.2 <|
        (le_or_gt (t + a) T).imp_right fun l => (tendsto_id.const_add T).eventually_le_const (u := t + a) (by simpa)).exists_gt
  obtain ⟨𝓣, sub, inside, grid⟩ : ∃ 𝓣 : Finset ℚ, 𝓓 ⊆ 𝓣 ∧ (∀ t ∈ 𝓣, t ∈ Set.Icc ω (τ + 1 + 2 * ω)) ∧ ∀ n : ℕ, n * ω ∈ Set.Icc ω (τ + 1 + 2 * ω) → n * ω ∈ 𝓣 :=
    ⟨{t ∈ 𝓓 ∪ (Finset.Iic ⌊(τ + 1 + 2 * ω) / ω⌋₊).image fun n : ℕ => n * ω | t ∈ Set.Icc ω (τ + 1 + 2 * ω)}, fun t m => by have := window m; grind, fun _ m => (Finset.mem_filter.1 m).2,
      fun n m => Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (Nat.le_floor ((le_div_iff₀ pω).2 m.2)))), m⟩⟩
  obtain ⟨l, l', trades⟩ := exists_trades c pT pω (inside · · |>.1) (ENNReal.ofReal_pos.2 (mul_pos pv pε))
  obtain ⟨α, pα, tiny⟩ := exists_between (lt_min (show 0 < ε / (8 * (l + l' + 1)) by positivity) (div_pos (sub_pos.2 grow) four_pos))
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at tiny
  have αε : 8 * α ≤ ε := by linarith [show 0 ≤ α * (l + l') by positivity]
  obtain ⟨η₁, pη₁, fine⟩ := exists_fine c thick pα (Z := 8 * τ + 11) (v := c.M.X.tower.v ^ 2 / v₀) (by positivity) (by positivity)
  obtain ⟨u, pu, uω, trades⟩ := trades (η₁ / 5) (by positivity)
  rw [mul_div_cancel₀ _ (by simp)] at trades
  refine ⟨m * (c.M.X.tower.v ^ 2 / v₀ * (3 * 2 ^ c.square.d * 2 ^ c.square.d * c.M.X.tower.v / (η₁ * c.square.vol))).toNNReal, η₁ / 5, by positivity, fun 𝓐 => ?_⟩
  choose _ denom swaps using fun a : 𝓑 => exists_swap c.Q c.mem (Setup.label c) c.settles (p𝓑 a a.2) pu (show 0 < η₁ / 5 by positivity)
  obtain ⟨U, mU, near⟩ := (trades.and (𝓐.eventually_all.2 fun a _ => eventually_congruent (Q := c.Q) (mem := c.mem) (a := ev (c.Q.pair.fam a : c.R))
    (move_bare even ⟨a, (fam_eq a).symm⟩) (show 0 < η₁ / 5 by positivity)) |>.and (eventually_all.2 swaps)).curry.exists_mem_of_smallSets
  obtain ⟨β, pβ, near, βω, βα⟩ := (((tendsto_closedBall_smallSets 0).eventually (eventually_smallSets_forall.2 near)).and <| (eventually_le_nhds (show (0 : ℝ) < ω / 2 by positivity)).and <|
    (tendsto_id.const_mul (2 * c.square.vol * 2 ^ c.square.d * c.square.d * τ ^ (c.square.d - 1))).eventually_lt_const (u := α) (by simpa)).exists_gt
  obtain ⟨A, θ, mθ, N, pN, x, px, xβ, xρ, fine⟩ := fine U mU β pβ
  obtain ⟨⟨trades, keeps⟩, swaps⟩ := near θ (by simpa [abs_of_pos mθ.1] using mθ.2)
  obtain ⟨ρ, eρ⟩ : ∃ ρ, ρ = c.M.X.tower.v ^ 2 / v₀ / N := ⟨_, rfl⟩
  have pρ : 0 < ρ := by rw [eρ]; positivity
  rw [← eρ] at xρ fine
  have pΔ := ENNReal.ofReal_pos.2 (mul_pos pρ pα)
  obtain ⟨k, stencil⟩ := exists_stencil c.Q c.mem A θ c.generated (Setup.label c) c.settles pB.le Bb ω (τ + 1 + 2 * ω) (7 * (τ + 1) + 1) pΔ
  obtain ⟨𝔣, fin, sec, eqs, span⟩ := exists_span c.Q c.mem A θ (τ + 1 + 2 * ω) (7 * (τ + 1) + 1) pΔ
  obtain ⟨_, _, _, _, _, _⟩ : (0 : ℝ) ≤ τ ∧ (ω : ℝ) ≤ B ∧ (0 : ℝ) < ω ∧ (ω : ℝ) ≤ w ∧ (4 * u : ℝ) < ω ∧ (B : ℝ) ≤ 1 := by norm_cast
  have ed : (c.Q.square c.mem).d = 2 * frank n - 2 := rfl
  obtain ⟨e', pe', few, mem, cost, onto⟩ := fine.exists_finset_diagonal_bound (ω := ω) px pρ pα pη₁ pτ (Rat.cast_le (K := ℝ) |>.1 (by push_cast; linarith)) (by linarith) <|
    lt_of_le_of_lt (le_of_eq_of_le (by simp only [mul_pow]; erw [ed]; ring) ((mul_le_mul_of_nonneg_left xρ (show 0 ≤ c.square.vol * 2 ^ c.square.d * c.square.d * τ ^ (c.square.d - 1) by positivity)).trans_eq
      (by dsimp only [id]; ring))) (mul_lt_mul_of_pos_left βα pρ)
  have unit {y} : ENNReal.ofReal (ρ / c.M.X.tower.v) * .ofReal (c.M.X.tower.v * y) = .ofReal (ρ * y) := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have err {y} (l : y ≤ ε) : .ofReal (ρ * y) ≤ ENNReal.ofReal (ρ / c.M.X.tower.v) * .ofReal (c.M.X.tower.v * ε) := by grw [unit, l]
  have main {y t} (l : y ≤ max t 0 ^ (2 * frank n - 2) + ε) : .ofReal (ρ * y) ≤ ENNReal.ofReal (ρ / c.M.X.tower.v) * (c.Y.G (c.Y.Γ t) ⊥ + .ofReal (c.M.X.tower.v * ε)) := by
    grw [len_Γ, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, unit, l]
  refine ⟨k, l, l', N, pN, fun η pη => ?_⟩
  obtain ⟨P, bare, len, within⟩ := stencil η pη
  obtain ⟨row, lifts, s, s', slow, den, first, fill, second⟩ := trades η pη
  let X : Diagram c.Q c.mem k l (.ofReal (ρ / c.M.X.tower.v)) (.ofReal (c.M.X.tower.v * ε)) :=
    { ω, w := u, eqs := P, row, lifts, few, e := e', T, τ := τ + 1, U, A, θ, η := η₁, 𝔣, 𝓣, s, s', finite := fin, sub := sec, den, first, fill, grid := grid _
      order := ⟨pu, by linarith, by linarith, pT, by linarith⟩
      span := span.trans (err (by linarith))
      inside := within.trans (err (by linarith))
      upper := fun {t T T'} ⟨a, a'⟩ ⟨b, b'⟩ l => by
        rify at a a' b b' l
        have := step (t + T) (by linarith) T' l
        rw [max_eq_left (by linarith)] at this; exact (fine.upper (by linarith) (by linarith) (by linarith)).trans (main (by rw [ed]; linarith))
      lower := fun {E σ T} d l => by
        rify at l; rw [len_Γ, unit]
        exact le_trans (by rw [ed]; gcongr; push_cast; apply max_le <;> linarith) ((fine.lower (by push_cast; linarith) (by linarith) d).trans (Space₂.excess_mono _ subset_rfl eqs))
      near := fun m k => (mul_le_mul_right (fine.near (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) m k) _).trans <| by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_left_comm]; exact err (by push_cast; linarith [show 0 ≤ α * (l + l') by positivity])
      second := fun t m => ⟨inside t m, (second t).1⟩
      factor := fun t m => ((second t).2 m).1
      fills := fun t m => ((second t).2 m).2
      step := fun {T T'} a ⟨b, _⟩ => by
        rify at a b; rw [len_Γ, len_Γ, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]; gcongr; linarith [step T (by linarith) T' (by linarith)] }
  have fixed {ι D} {q : ι → c.R} : IsBare c.γ η D q → ∃ w : ℚ, 0 ≤ w ∧ w ≤ η ∧ ∃ σ ∈ Blur.sec c.R w, IsUnit σ ∧ ∀ i, ∃ a ∈ Set.range c.Q.pair.fam, ‖c.Θ (D - w) * ev a * od σ - q i‖ ≤ η :=
    fun ⟨w, a, b, σ, m, u, h⟩ => ⟨w, a, b, σ, m, u, fun i => (h i).imp fun _ => .imp_left (.imp fun a => (fam_eq a).trans)⟩
  refine ⟨X.toScheme, ⟨pu, show u < ω by linarith, ωw, (bare · |>.1), ⟨first.1, (second · |>.1.1)⟩, ⟨pe', mem⟩, fun i => ⟨(first.2.2 i).1, first.2.1 i⟩,
    fun t i => by simpa only [← sub_add] using ⟨((second t).1.2.2 i).1, (second t).1.2.1 i⟩, fun r => fixed (bare r).2, fixed slow⟩, rfl, fun F letters fin deg => ?_⟩
  have all : (.range fun i => ((P.deg i, P.deg' i), eqn c.Q c.mem (P.q i) (P.c i))) ⊆ c.square.graded.all := Set.range_subset_iff.2 fun i => by
    have := eqn_mem (Q := c.Q) (mem := c.mem) (D := P.deg i) (w := P.deg' i) (P.mem i) (P.mem' i); exact this
  have whole : 23 * (ENNReal.ofReal δ / 23) = .ofReal δ := ENNReal.mul_div_cancel (by simp) (by simp)
  rw [← whole]
  refine (X.eventually_chart (m := m) (δ := .ofReal δ / 23) (η := η₁ / 5) (e := e) (ζ := e) (τ := τ) letters fin deg pw.le (le_add_of_nonneg_right zero_le_one) (Set.subset_inter window sub)
    ⟨pe, show e ≤ τ + 1 by linarith⟩ (by positivity) (show _ ≤ η₁ by linarith) (le_of_eq_of_le (by ring) small.1) (le_of_eq_of_le (by ring) (ENNReal.mul_le_of_le_div small.2)) mem
    (fun t k s m l => ENNReal.mul_le_of_le_div' (by simpa only [Rat.cast_sub] using! slim t ⟨t, k, rfl⟩ e (le_add_of_nonneg_left (by positivity)) s m l)) (fun t mt => ?_) (fun t mt => ?_)
    (𝓑 := 𝓑) ωw gap fun a m => ⟨p𝓑 a m, fun t T (p : ω ≤ t) (l : _ ≤ τ + 1) ⟨(q : ω ≤ T), (k : _ ≤ τ + 1)⟩ i => ?_⟩).mono
      fun μ h j scale => (h j ?_).imp fun C ⟨⟨eq, big⟩, h⟩ => ⟨⟨eq ▸ ⟨pe, ew⟩, fun p m => (big p m).imp_left (le_trans (by grw [ew]))⟩,
        fun Λ _ G A free => ⟨?_, (h G A free).imp_right (.imp_left fun h a₀ m a near => h a ?_)⟩⟩
  · have pt := pw.trans_le mt.1
    have := macaulay (r := ρ * (1 + ζ) / c.M.X.tower.v) c.uniform all (Set.finite_range _) pB pω.le pt (Bw.trans (cast mt.1))
    have eq (t : ℝ) : .ofReal (ρ * (1 + ζ) / c.M.X.tower.v) * c.Y.G (c.Y.Γ t) ⊥ = .ofReal (ρ * ((1 + ζ) * max t 0 ^ (2 * frank n - 2))) := by
      rw [len_Γ, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    rw [Layer.gens, ← Set.range_comp, eq, eq] at this
    refine (this ((coker_le_of_len (Set.range_subset_iff.2 fun i => all ⟨i, rfl⟩) len).trans_lt ?_)).trans (main ?_)
    · grw [fine.upper (by linarith) (by linarith) (by linarith), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_lt_ofReal_iff (by positivity), mul_left_comm 3, ← mul_add, max_eq_left (by positivity), ed]; gcongr; linarith
    · rw [max_eq_left (by positivity)]; grw [← ζε, ← cast mt.2]; exact le_of_eq (by ring)
  · obtain ⟨a, b⟩ := mt; have := cast a; have := cast b
    refine (onto t ⟨Rat.cast_le (K := ℝ) |>.1 (by linarith), b⟩).trans (err ?_)
    have := step (t + ω) (by linarith) t (by linarith)
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at this; rw [ed]; linarith
  · have sec (i : Bool) : c.square.fst (cond i (c.Θ a) (origin c a)) * c.square.snd (cond i (origin c a) (c.Θ a)) ∈ c.square.graded.sec (a, a) := by
      have {s t : c.R} (x : s ∈ (sections c.R).sec a) (y : t ∈ (sections c.R).sec a) := c.square.graded.mul_mem (Setup.fst_mem x) (Setup.snd_mem y)
      rw [Prod.mk_add_mk, add_zero, zero_add] at this
      have x := c.Θ_mem (p𝓑 a m); have y := (powers c.M c.mem).mem (p𝓑 a m); cases i; exacts [this y x, this x y]
    have pa := p𝓑 a m; rify at p l q k pa; rw [Rat.cast_add, Rat.cast_add]
    refine (fine.swap pρ.le (by positivity) (sec i) (sec !i) (denom ⟨a, m⟩ i) (denom ⟨a, m⟩ !i) ((swaps ⟨a, m⟩ i).mono le_rfl (by linarith)) pa (by positivity)
      (by push_cast; linarith) (by push_cast; linarith) (by dsimp; linarith)).trans ?_
    have := step (t + T) (by linarith) (t - (u + u : ℚ) + (T - (u + u : ℚ))) (by push_cast; linarith)
    rw [max_eq_left (by linarith), max_eq_left (by push_cast; linarith)] at this
    grw [ed, this, add_assoc, add_sub_cancel_left, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]; exact err (by linarith)
  · rw [← ENNReal.ofReal_mul' (by positivity), show μ.ν / _ * _ = (j + 1 : ℝ)⁻¹ by rw [eρ]; field_simp; linarith, ENNReal.ofReal_inv_of_pos (by positivity)]; norm_cast
  swap
  · have key {R : Type} [OpField R] {S : Square L n} (y x : R →ₒ S.R) {a b : R} {η} (h : S.Nearly U θ η (y (ev b) - x (ev b))) (near : ‖a - b‖ ≤ η) : S.Nearly U θ (3 * η) (y (ev a) - x (ev a)) := by
      rw [← norm_hom ev] at near
      convert (h.add (.of_norm ((y.rank_map _).trans_le near))).sub (.of_norm ((x.rank_map _).trans_le near)) using 1; ring; simp only [map_sub]; abel
    exact key (R := c.R) c.square.fst c.square.snd (keeps a₀ m) near
  refine (mul_le_mul_right ((len_gens free X.toScheme mem).trans (mul_le_mul_right cost _)) _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), eρ, ← mul_assoc (N : ℝ), mul_div_cancel₀ _ (by positivity)]; rfl

end FormsAsCovers.Summit.Robustness.Slow
