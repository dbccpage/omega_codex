import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Saturation

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound RamanujanBound.Slicing Topology Real FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular HeartRankSequence.Space Finset
open Order.Ideal (principal)
variable {ι : Type} {T : HeartRankSequence ι} {r : ℕ} {s : Setting r} {τ : Stability s.D} {K β γ η : ℝ}

theorem Drops.slow {t u} (h : Drops τ K u β) (k : Drops τ K t β) (l : t ≤ u) {X Y} (y : Y ⟶ X) (low : τ.below (π / 2) Y) {B : Sat τ u X} (le : y ≫ B.p = 0) :
    letI f t := (rowRank τ t).r B.ι - (rowRank τ t).r y; sin β * (f t - f u) ≤ 2 * Regular.speed r K * (u - t) * (f 0 + f t) := by
  have := two_le_pi; have := h.sin_pos; have := speed_nonneg r K; have m : t ∈ Set.Icc 0 u := ⟨k.narrow.1.le, l⟩
  have pos : (0 : ℝ) ≤ u - t := by simpa
  obtain ⟨A, least, -, -, last, -⟩ := k.exists_closure y low ⟨by angles, le_rfl⟩
  obtain ⟨P, _, p, i, _, t₁, t₂, e₁, e₂, heart⟩ := k.exists_piece ((least ⟨B.ι, B.p, B.tri, B.below, h.down m B.above⟩).2 le)
  have big (t) : (rowRank τ t).r y ≤ (rowRank τ t).r A.ι := (A.tri.lift y ((least A).1 A.tri.zero)).choose_spec ▸ RankFn.right ..
  have rank {t} (m : t ∈ Set.Icc 0 u) : (rowRank τ t).r B.ι - (rowRank τ t).r A.ι = τ.rk 0 ((s.T t).obj P) := by
    rw [← rank_quot _ A.tri e₁, ← e₂, RankFn.comap_r, Functor.map_comp, RankFn.onto_comp _ (rank_of_below' (t₁.map (s.T t)) (h.up m A.below)),
      rank_of_above (t₂.map (s.T t)) (h.down m B.above), dim_rankFn]
  have total {a} (m : a ∈ Set.Icc 0 t) : Ordinary.Total (fun j => τ.rk (j * π) ((s.T a).obj P)) (τ.rk 0 ((s.T a).obj P)) := fun J => by
    refine (sum_le_hasSum J (by simp) (hasSum_single 0 fun j n => ?_)).trans (by simp)
    obtain l | l : j ≤ -1 ∨ 1 ≤ j := by omega
    all_goals rify at l
    exacts [τ.rk_of_above (heart a m).1 (by nlinarith only [pi_pos, l]), τ.rk_of_below (heart a m).2 (by nlinarith only [pi_pos, l])]
  have bound := k.mass_le_rows (X := P) (((total k.first).add (total k.last)).mono (fun j => by rw [τ.rk_iso (s.nil P)]) le_rfl)
  have near := (Complex.re_le_norm _).trans (h.good.choose_spec.near (a := u - t) (by
    rw [Rat.cast_sub, abs_of_nonneg pos]; have := m.1; rify at this; nlinarith [h.narrow.2, two_le_speed r K]) ((s.T t).obj P))
  rw [τ.additive.iso (s.sum (a := t) (b := u - t) u P), Rat.cast_sub, abs_of_nonneg pos] at near
  grw [h.mass_twist m] at near
  have cut := (τ.isCut (-(π / 2)) ((s.T u).obj P)).cuts
  have neg := τ.proj_nonneg (θ := 0 - π) ((h.turns.above (k.above (heart t k.last).1)).between_lo (-(π / 2))).mono
  have top := (τ.rk_eq_proj (θ := 0) ((h.up h.last ((heart 0 k.first).2.of_iso (s.nil P))).between_hi (-(π / 2))).mono).ge.trans (τ.rk_hi_le ..)
  have key : τ.rk 0 ((s.T t).obj P) - τ.rk 0 ((s.T u).obj P) ≤ Regular.speed r K * (u - t) * τ.mass P := by
    have add := τ.proj_additive 0 cut.1
    rw [τ.rk_eq_proj (heart t k.last).mono]; rw [τ.proj_sub_pi] at neg
    simp only [Stability.proj, cos_zero, sin_zero, Complex.sub_re] at *; linarith
  rw [← rank m, ← rank h.last] at key; rw [← rank m, ← rank h.first] at bound
  dsimp only; grw [← big, ← big] at bound; grw [last, ← big u] at key
  linear_combination sin β * key + Regular.speed r K * (u - t) * bound

namespace Ray
variable (R : Ray T) {I J : R.P.Part} {t : T.Row} (drops : ∀ n, Drops (T.S n).τ T.K (T.c * t.1) T.β) (near : 2 * speed T.r T.K * ((T.c * T.u : ℚ) - (T.c * t.1 : ℚ)) ≤ γ)
  (m : γ ∈ Set.Icc 0 (sin T.β / 2))
include drops near m

theorem slow (h : Wide I) (k : Wide J) (v : J ≤ R.close I) :
    sin T.β * ex (R.span t (R.close I)) (R.span t J) ≤ 2 * (ex (R.span ⊤ I) (R.span ⊤ J) + γ * ex (R.close I) J) := le_of_small 4 fun η p => by
  obtain ⟨A, ⟨w, a, low⟩, le, fill⟩ := R.exists_low k {t, ⊥, ⊤} p
  obtain ⟨C, zero, -, fill'⟩ := R.exists_closed h a low (le.1.mono le_rfl v) {t, ⊥, ⊤} p
  have lim (t) := (R.tendsto_size t C.shows C.low).sub (R.tendsto_size t a low)
  simp only [← (R.span_within _ (within_principal.2 (a.within C.shows fun n => (C.X n).tri.lift _ (zero n)))).ex_eq] at lim
  have main := le_of_tendsto_of_tendsto' (((lim t).sub (lim ⊤)).const_mul (sin T.β)) (((lim ⊥).add (lim t)).const_mul (2 * speed T.r T.K * ((T.c * T.u : ℚ) - (T.c * t.1 : ℚ)))) fun n => by
    rw [show (T.c * (⊥ : T.Row).1 : ℚ) = 0 from mul_zero _]; simp only [← sub_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((T.drops n).slow (drops n) (T.mem t).2 _ (low.self_of_nhds n).mono (zero n)) (T.pos n).2.le
  replace main := main.trans (mul_le_mul_of_nonneg_right near (add_nonneg (ex_nonneg ..) (ex_nonneg ..)))
  have e (t m) := (fill' t m).ex (fill t m)
  rw [← R.ex_first (R.wide_close h) k, ← (R.span_close I).ex_eq .rfl]
  nlinarith only [main, m.1, m.2, p, (e t (by simp)).1, (e ⊥ (by simp)).2, (e ⊤ (by simp)).2, T.sin_pos, sin_le_one T.β, ex_nonneg (R.span t (principal C.A)) (R.span t (principal A)),
    ex_nonneg (R.span ⊤ (principal C.A)) (R.span ⊤ (principal A))]

theorem vanishingSubmodule {Y N : ℕ → R.P.Part} (hY : ∀ j, Wide (Y j)) (hN : ∀ j, Wide (N j)) (u : ∀ j, Y j ≤ N j) (v : ∀ j, N j ≤ Y (j + 1)) {k : ℕ} (top : Y k = ⊤) (p : 0 ≤ η)
    (ker : ∀ j, ex (Y (j + 1) ⊓ R.close (N j)) (N j) ≤ η) (dies : ∀ j, ex (R.span ⊤ (N j)) (R.span ⊤ (Y j)) ≤ γ * (ex (N j) (Y j) + η)) :
    sin T.β * ∑ j ∈ range k, ex (R.span t (N j)) (R.span t (Y j)) ≤ 12 * γ * ∑ j ∈ range k, (ex (N j) (Y j) + η) := by
  obtain ⟨Z, even, odd⟩ : ∃ Z : ℕ → R.P.Part, (∀ j, Z (2 * j) = Y j) ∧ ∀ j, Z (2 * j + 1) = N j :=
    ⟨fun n => if n % 2 = 0 then Y (n / 2) else N (n / 2), by simp, by simp [Nat.mul_add_div]⟩
  have next (j) : Z (2 * j + 1 + 1) = Y (j + 1) := even (j + 1)
  have sum (f : ℕ → ℝ) (k) : ∑ j ∈ range (2 * k), f j = ∑ j ∈ range k, (f (2 * j) + f (2 * j + 1)) := by induction k <;> simp [mul_add, sum_range_succ, add_assoc, *]
  have chain {t a b} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (torsion : ∀ {I J}, Wide I → Wide J → I ≤ J → J ≤ R.close I → a * ex (R.span t (R.close I)) (R.span t J) ≤ b * ex (R.close I) J) :
      a * ∑ j ∈ range k, R.err t (Y j) (N j) ≤ 2 * b * ∑ j ∈ range k, (ex (N j) (Y j) + η) := by
    have := R.chain_of t a0 b0 torsion (Y := Z) (monotone_nat_of_le_succ fun n => by obtain ⟨j, rfl | rfl⟩ := n.even_or_odd' <;> simp only [even, odd, next, u, v])
      (fun n => by obtain ⟨j, rfl | rfl⟩ := n.even_or_odd' <;> simp only [even, odd, hY, hN]) (2 * k)
    simp only [sum, even, odd, next, top, ex_eq_zero le_top, add_zero] at this
    refine le_trans ?_ (this.trans ?_) <;> gcongr with j
    exacts [le_add_of_nonneg_right (R.err_nonneg ..), ex_mono inf_le_left le_rfl, ker j]
  have := m.1; have := T.sin_pos
  have first := chain (t := ⊥) zero_le_one zero_le_one fun h k _ _ => by rw [R.ex_first (R.wide_close h) k]
  have last := chain (t := t) (b := 2 * γ) this.le (by positivity) fun h k u v => by linarith [R.slow drops near m h k v, ex_eq_zero (R.span_mono ⊤ u)]
  have each (j) : sin T.β * ex (R.span t (N j)) (R.span t (Y j)) ≤ sin T.β * R.err t (Y j) (N j) + 2 * γ * R.err ⊥ (Y j) (N j) + 4 * γ * (ex (N j) (Y j) + η) := by
    have slow := R.slow drops near m (hN j) (R.wide_close (hY j)) (R.close_mono (u j))
    have a := ex_mono (le_refl (N j)) (R.le_close (Y j)); have b := ex_mono (R.span_mono t (R.le_close (N j))) (le_refl (R.span t (R.close (Y j))))
    rw [Alike.rfl.ex_eq (R.span_close (Y j))] at slow
    simp only [err, R.ex_first, hN, hY, R.wide_close]
    linear_combination slow + 2 * dies j + 4 * γ * a + 2 * sin T.β * b + 2 * γ * p
  grw [mul_sum, sum_le_sum fun j _ => each j, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linear_combination last + 2 * γ * first

end Ray
end FormsAsCovers.Summit.Products.Spans
