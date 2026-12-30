import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Subspace
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Defs

namespace RankTwoForms.Hybrid.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
open Maass.General

theorem exists_subsystem_half_rank {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {N A : Ω.Sub Unit} {T : Sys Ω} {S : Set Site} {Λ μ θ : ℝ} (h : k.Rich) (c : S.Countable)
    (n : k N) (oN : On S N) (oA : On S A) (w : 0 < exc N A) (x : T.Over k F) (l : 0 < Λ) (m : 0 < μ) (full : 3 / 4 * μ ≤ T.hull k μ)
    (growth : (sys N A * T).hull k Λ - T.hull k Λ ≤ μ / 8) (tail : (sys N A * T).hull k Λ - (sys N A * T).hull k (Λ / 2) ≤ θ * Λ / 4) :
    ∃ X : Sys Ω, (X.IsSub k T ∧ 1 / 2 * T.rank ≤ X.rank) ∧ HasRatioModuloSubsystem k S (3 / 2) θ X N A := by
  obtain ⟨Y, B, U, -, d, oY, oB, rfl⟩ := T.exists_off c
  replace oY := On.compl oY d; replace oB := On.compl oB d
  obtain ⟨y, -, v⟩ := Sys.over_sys.1 x
  have j := isMinimiser (k.inf n y) l.le (A ⊔ B)
  generalize minimiser k Λ (N ⊓ Y) (A ⊔ B) = J at j
  obtain ⟨P, p, -⟩ := exists_isPetridis (t := 3 / 2 * exc N A) k (by positivity) c oN Y J
  simp only [sys_mul oN oA oY oB, Sys.hull_sys, excess_inf_sup_of_on_compl₂ oN oA oY oB] at full growth tail
  rw [le_div_iff₀ v] at full
  rw [← mul_div_mul_left (rawHull k Λ Y B) _ w.ne'] at growth
  rw [← sub_div, div_le_iff₀ (mul_pos w v)] at growth tail
  have a := p.min y le_rfl oY
  have b := (le_unnormalisedHull_inf_sup (A := B) (B := A) h l.le p.mem n p.off oB (by rwa [compl_compl]) (by rwa [compl_compl])).trans (rawHull_le l.le j.mem)
  have e := rawHull_le_add_excess (k := k) l.le Y P B
  rw [excess_of_ge₂ p.le] at e
  rw [inf_comm Y] at a
  rw [sup_comm] at b
  have corank : rk Y - rk P ≤ μ / 4 * exc Y B := le_of_mul_le_mul_left (by linarith [j.eq, mul_le_mul_of_nonneg_right e w.le]) w
  have share : 1 / 2 * exc Y B ≤ exc P B :=
    le_of_mul_le_mul_left (by linarith [unnormalisedHull_le_mul (A := B) p.mem m.le, rawHull_le_add_excess (k := k) m.le Y P B, excess_of_ge₂ p.le]) m
  have small : exc J (A ⊔ B) ≤ θ * (exc N A * (1 / 2 * exc Y B)) := le_of_mul_le_mul_left (by have := Fractions.share_le j; rw [Fractions.unnormalizedTail] at this; linarith) l
  have θ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans small) (by positivity)
  exact ⟨sys P B, ⟨Sys.isSub_sys p.mem p.le B, by simpa only [Sys.rank_sys]⟩, P, B, J, p.off, oB, rfl, p.mem, j.mem, p.ratio,
    small.trans (by gcongr), by linarith⟩

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {N A : ∀ n, (Ω n).Sub Unit} {X Y : ∀ n, Sys (Ω n)} {S : I → Set Site} {c : ℝ}

local notation "d" => Fintype.card ι

theorem eventually_half_cover_condition (x : 𝓕.Rational fun n => sys (N n) (A n)) (c0 : 0 < c) (o : ∀ n, (S n).Countable ∧ On (S n) (N n) ∧ On (S n) (A n)) :
    ∀ᶠ t : ℝ in atTop, ∃ X, 𝓕.Rational X ∧ (∀ i, 𝓕.deg X i ≤ t) ∧ ∀ᶠ n in 𝓕.𝒰, HasRatioModuloSubsystem (𝓕.const n) (S n) (3 / 2) (c / t) (X n) (N n) (A n) := by
  obtain ⟨D, D0, deg⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (𝓕.deg (fun n => sys (N n) (A n)) i))).exists
  obtain ⟨K, K1, e⟩ : ∃ K ≥ 1, (1 + 4 * D / c) ^ d = K := ⟨_, one_le_pow₀ (le_add_of_nonneg_right (by positivity)), rfl⟩
  filter_upwards [eventually_gt_atTop 0, ((((tendsto_id (α := ℝ)).const_div_atTop (32 * K * D)).const_add 1).pow d).eventually_lt_const (u := 17 / 16) (by norm_num)] with t t0 big
  obtain ⟨T, w, a⟩ := exists_pad (fun _ : Unit => x.over) (a := fun _ => t) fun _ => t0
  have q := pow_pos t0 d
  have y := T.over.mul x.over
  have h {s : ℝ} (p : 0 < s) (l : (1 + s) ^ d ≤ 2 * K) := (a ()).even_mul (σ := D / (s * t)) (Λ := (1 + s) ^ d * t ^ d) (Λ' := 2 * K * t ^ d) T.κ_pos T.even x (by positivity) (by
    calc _ ≤ ∏ _ : ι, (t + D / (D / (s * t))) := by
          rw [w]; gcongr with i
          exacts [fun i _ => add_nonneg t0.le (div_nonneg (deg_nonneg ..) (by positivity)), deg i]
      _ = _ := by rw [Finset.prod_const, div_div_cancel₀ D0.ne', ← mul_pow, one_add_mul]; rfl) (by gcongr)
  have mean := h (s := 32 * K * D / t) (by positivity) (big.le.trans (by linarith))
  grw [hullIn_le y T.κ_pos (Λ := _ ^ d * _) (by positivity), sub_le_self _ (by positivity), show D / (32 * K * D / t * t) * (2 * K * t ^ d) = t ^ d / 16 by field_simp; norm_num] at mean
  have tail := h (s := 4 * D / c) (by positivity) (by linarith)
  rw [e, show D / (4 * D / c * t) = c / t / 4 by field_simp] at tail
  have pad {K : ℝ} (l : 1 ≤ K) := tendsto_hullIn T.over T.κ_pos (Λ := K * t ^ d) (by positivity)
  have eq {K : ℝ} (l : 1 ≤ K) : 𝓕.hullIn T.sys T.κ (K * t ^ d) = t ^ d := by rw [T.isPad.hullIn_eq (by positivity)]; simpa [w, q]
  have two : 1 ≤ 2 * K := by linarith
  have lim {K : ℝ} (l : 1 ≤ K) := tendsto_hullIn y T.κ_pos (Λ := K * t ^ d) (by positivity)
  have : ∀ᶠ n in 𝓕.𝒰, ∃ X : Sys (Ω n), (X.IsSub (𝓕.const n) (T.sys n) ∧ 1 / 2 * (T.sys n).rank ≤ X.rank) ∧ HasRatioModuloSubsystem (𝓕.const n) (S n) (3 / 2) (c / t) X (N n) (A n) := by
    filter_upwards [x.over, T.over, (pad le_rfl).eventually_const_le (u := 3 / 4 * t ^ d) (by linarith [eq le_rfl]),
      ((lim two).sub (pad two)).eventually_le_const (u := t ^ d / 8) (by rw [id] at big; linarith [eq two, mul_lt_mul_of_pos_right big q]),
      ((lim two).sub (lim K1)).eventually_le_const (u := c / t * K * t ^ d / 2) (by linarith [show 0 < c / t * K * t ^ d by positivity])] with n x pad full growth tail
    have κ := T.κ_pos n
    rw [Sys.over_sys] at x
    rw [le_div_iff₀ κ] at full
    rw [← sub_div, div_le_iff₀ κ, Pi.mul_apply, mul_comm (T.sys n)] at growth tail
    refine exists_subsystem_half_rank (Λ := 2 * K * t ^ d * T.κ n) (μ := 1 * t ^ d * T.κ n) (𝓕.term n).rich (o n).1 x.1 (o n).2.1 (o n).2.2 x.2.2 pad (by positivity) (by positivity)
      (by linarith) (by linarith) ?_
    rw [show 2 * K * t ^ d * T.κ n / 2 = K * t ^ d * T.κ n by ring]; linarith
  obtain ⟨X, spec⟩ := skolem.1 this
  obtain ⟨r, l⟩ := T.even.sub (by simp) (spec.mono fun _ h => h.1)
  exact ⟨X, r, by rwa [w] at l, spec.mono fun _ h => h.2⟩

theorem moving_up {c : 𝓕.Chow} (m : Moving c) : ∀ᶠ k in 𝓕.slow, Moving (𝓕.upChow k c) := by
  induction m with
  | one => simp [Moving.one]
  | of h => exact h.up.mono fun _ h => by simpa using .of h
  | add _ _ a b => filter_upwards [a, b] with _ a b using by simpa using a.add b
  | mul _ _ a b => filter_upwards [a, b] with _ a b using by simpa using a.mul b
  | smul p _ a => exact a.mono fun _ a => by simpa using a.smul p

variable [Nonempty ι]

theorem cls_le_of_le (h : Order.IsCoveredByLineBundle 𝓕 X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : NS.cls 𝓕 X ≤ NS.cls 𝓕 Y := fun c m => by
  refine (eventually_const (f := 𝓕.slow)).1 ?_
  filter_upwards [h.slow, up_cls x, up_cls y, moving_up m, inter_up (𝓕.cls X * c : 𝓕.Chow), inter_up (𝓕.cls Y * c : 𝓕.Chow), x.slow, y.slow] with k ⟨Z, z, c⟩ ex ey m p q x y
  have := inter_mul_mono (Covers.cls_le (𝓕 := 𝓕.scale k) c (y.rational.mul z.rational) x.rational) m
  rw [cls_mul y.rational z.rational, cls_eq_zero (congrFun z.deg_eq), add_zero, ← ex, ← ey] at this
  simp only [NS.coe_mk, ← map_mul, Cyc.deg_mk]
  simpa only [← p, ← q, map_mul, upChow_coe] using this

theorem exists_bounded (x : 𝓕.Rational X) : ∃ U, 𝓕.Over U ∧ 𝓕.Incl U X ∧ (∀ᶠ n in 𝓕.𝒰, (U n).size ≤ 3 * (U n).rank) ∧ NS.cls 𝓕 X ≤ NS.cls 𝓕 U := by
  obtain ⟨N, A, rfl⟩ := Norms.exists_reps X
  choose S o using fun n => Sys.exists_sites (N n) (A n)
  have hosts (j : ℕ) : ∃ m₀ > 0, ∀ m : ℕ, ∃ X, 𝓕.Rational X ∧ (∀ i, 𝓕.deg X i ≤ 1 / (j + 1) * (m₀ + m : ℕ)) ∧
      ∀ᶠ n in 𝓕.𝒰, HasRatioModuloSubsystem (𝓕.const n) (S n) (3 / 2) (1 / (j + 1) / (m₀ + m : ℕ) / 2) (X n) (N n) (A n) := by
    obtain ⟨m₀, h⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop (r := (1 / (j + 1) : ℝ)) (by positivity)).eventually
      (eventually_half_cover_condition (c := 1 / (j + 1) ^ 2 / 2) x (by positivity) o)))
    refine ⟨m₀, (h _ le_rfl).1, fun m => ?_⟩
    obtain ⟨p, X, r, l, h⟩ := h (m₀ + m) (by simp)
    exact ⟨X, r, l, by convert h using 3; field_simp⟩
  choose m₀ pos X r deg host using hosts
  have big (j m) : (0 : ℝ) < (m₀ j + m : ℕ) := by have := pos j; positivity
  obtain ⟨U, spec⟩ := exists_diagonal (l := (𝓕.𝒰 : Filter I)) (p := fun (a : ℕ × ℕ) n (U : (Ω n).Sub Unit) =>
    (𝓕.const n U ∧ U ≤ N n ∧ rk U ≤ 3 * exc (N n) (A n) ∧ exc U (A n) = exc (N n) (A n)) ∧
      Fills (𝓕.const n) (1 / (a.1 + 1) / (m₀ a.1 + a.2 : ℕ)) (X a.1 a.2 n) (N n) (A n) U) fun s => by
    filter_upwards [x.over, (eventually_all_finset s).2 fun a _ => (host a.1 a.2).and (r a.1 a.2).over] with n x host
    obtain ⟨c, f, w⟩ := Sys.over_sys.1 x
    have h := (𝓕.term n).rich
    obtain ⟨G, ⟨g, l, rG⟩, fills⟩ := exists_fills (α := s) (θ' := fun a => 1 / (a.1.1 + 1) / (m₀ a.1.1 + a.1.2 : ℕ)) h (o n).1 c (o n).2.1 (o n).2.2 w
      (by norm_num) (fun a => half_lt_self (div_pos (by positivity) (big ..))) fun a => (host a a.2).1
    obtain ⟨G', g', l', rG', gen, -⟩ := Fractions.exists_exact h c (h.swaps_iff_le_exchangeable.1 (𝓕.term n).swaps f) g l
    refine ⟨G ⊔ G', fun a m => ⟨⟨Class.sup _ g g', sup_le l l', by linarith [rk_sup_add_inf G G', rk_nonneg (G ⊓ G')],
      (excess_mono₃ (sup_le l l') le_rfl).antisymm (gen ▸ excess_mono₃ le_sup_right le_rfl)⟩, ?_⟩⟩
    simpa only [add_zero] using (fills ⟨a, m⟩).move (δ := 0) h (host a m).2.source c l g (Class.sup _ g g') (by simp [excess_eq_zero₂.2 (le_sup_left : G ≤ G ⊔ G')])
  have base := (spec 0).mono fun _ h => h.1
  have u : 𝓕.IsSubsystem N A U 1 := ⟨base.mono fun _ h => h.1, base.mono fun _ h => h.2.1,
    x.over.isSubsystem.share.congr' (base.mono fun _ h => by simp only [h.2.2.2])⟩
  have y := u.rational x one_pos
  refine ⟨_, y.over, u.incl x.over, base.mono fun _ h => by simpa [h.2.2.2] using h.2.2.1, cls_le_of_le (fun ε e => ?_) x y⟩
  obtain ⟨j, lt⟩ := exists_nat_one_div_lt e
  filter_upwards [eventually_ge_atTop (m₀ j)] with m l
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  refine ⟨X j m, r j m, fun i => (deg j m i).trans (by gcongr), ?_⟩
  filter_upwards [spec (j, m), x.over, y.over, (r j m).over] with n ⟨⟨g, _, _, gen⟩, f⟩ x y r
  have ⟨c, _, w⟩ := Sys.over_sys.1 x
  refine ((covers_pow (f.covers r c g w gen) y x _).trans (Sys.covers_mul (𝓕.term n).rich (x.pow _) r)).mono ?_
  rw [mul_div_cancel₀ _ (big j m).ne']; linarith

end RankTwoForms.Hybrid.Growth
