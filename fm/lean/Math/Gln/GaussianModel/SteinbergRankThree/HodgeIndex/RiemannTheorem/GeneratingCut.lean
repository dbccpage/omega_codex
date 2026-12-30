import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.SerreBound

noncomputable section

namespace SteinbergRankThree.Hodge.Riemann
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {W G X K O P S L : ℕ → Sys Ω} {p : ℕ → Sys Ω × ℝ} {σ Λ a c r ρ T ε : ℝ}
  {𝒮 : Set (Sys Ω)}

variable (𝓕) in
def Thin (O : ℕ → Sys Ω) : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, V.Width (O n) (ε * 𝓕.unit n)

theorem Thin.null (h : Thin 𝓕 O) : 𝓕.Null O := fun ε e => (h ε e).mono fun _ h => .of_width h e.le

theorem Thin.mul (h : Thin 𝓕 O) (h' : Thin 𝓕 P) : Thin 𝓕 (O * P) := fun ε e =>
  ((h _ (half_pos e)).and (h' _ (half_pos e))).mono fun _ h => V.width_mono (V.width_mul h.1 h.2) (by linarith)

theorem hull_le_of_tendsto (h : 𝓕.Late p X) (b : 𝓕.IsBase p) (x : 𝓕.Over X) (l : 0 ≤ Λ) (s : 𝓕.HasShare K (fun n => (p n).1 * X n) σ)
    (t : Tendsto (fun n => (((p n).1 * X n).size - (K n).size) / ((p n).1 * X n).rank / ((p n).2 * 𝓕.unit n ^ 2)) 𝓕.𝒰 (𝓝 c)) :
    𝓕.hull X Λ ≤ σ * 𝓕.hull K Λ + c := by
  refine le_of_forall_pos_le_add fun ε e => (h.hull_le_sub (c := c + ε) l s ?_).trans_eq (add_assoc ..).symm
  filter_upwards [t.eventually_le_const (lt_add_of_pos_right c e), b.pos, b.null.over, x] with n t p o x
  rwa [div_le_iff₀ (mul_pos p (𝓕.sq_unit_pos n)), div_le_iff₀ (o.mul x).pos] at t

variable [Complete Ω]

theorem exists_thin_mem (often : ∀ η > 0, ∃ᶠ p in V.pads η, p.1 ∈ 𝒮) (x : 𝓕.Over X) (y : 𝓕.Over P) :
    ∃ p : ℕ → Sys Ω × ℝ, (∀ n, (p n).1 ∈ 𝒮) ∧ 𝓕.IsBase p ∧ 𝓕.Late p X ∧ 𝓕.Late p P ∧ Thin 𝓕 fun n => (p n).1 := by
  obtain ⟨k, ⟨S, s, h⟩, z, t⟩ := ((slow_isBase (𝓕 := 𝓕) (X := ![X, P]) (by simp [x, y])).and (slow_pos.and slow_tendsto)).exists
  obtain ⟨C, c⟩ := V.pad_width
  have pos := fun n => div_pos (𝓕.unit_pos n) (Nat.cast_pos.2 (z n))
  choose p mem m w _ using fun n => ((often _ (pos n)).and_eventually (Eventually.and (s n) (c _ (pos n)))).exists
  obtain ⟨b, l⟩ := h p (.of_forall m)
  refine ⟨p, mem, b, l 0, l 1, fun ε e => ?_⟩
  filter_upwards [((tendsto_const_div_atTop_nhds_zero_nat C).comp t).eventually_le_const e] with n l
  exact V.width_mono (w n) (le_of_eq_of_le (by simp; ring) (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le))

omit [Complete Ω] in
theorem often_univ : ∀ η > 0, ∃ᶠ p in V.pads η, p.1 ∈ Set.univ := fun _ w => by simpa using V.pads_neBot w

theorem exists_thin (x : 𝓕.Over X) (y : 𝓕.Over P) : ∃ p, 𝓕.IsBase p ∧ 𝓕.Late p X ∧ 𝓕.Late p P ∧ Thin 𝓕 fun n => (p n).1 :=
  (exists_thin_mem often_univ x y).imp fun _ h => h.2

theorem exists_minimiser (h : 𝓕.Late p X) (b : 𝓕.IsBase p) (x : 𝓕.Over X) (l : 0 ≤ Λ) : ∃ K σ, 𝓕.HasShare K (fun n => (p n).1 * X n) σ ∧
    Tendsto (fun n => (((p n).1 * X n).size - (K n).size) / ((p n).1 * X n).rank / ((p n).2 * 𝓕.unit n ^ 2)) 𝓕.𝒰 (𝓝 (𝓕.hull X Λ - Λ * σ)) := by
  have o : 𝓕.Over fun n => (p n).1 * X n := b.null.over.mul x
  obtain ⟨K, m⟩ := ((o.and b.pos).mono fun n h => Sys.exists_minimiser h.1.source (mul_nonneg (mul_pos h.2 (𝓕.sq_unit_pos n)).le l)).choice
  obtain ⟨σ, s⟩ := exists_hasShare (𝓕 := 𝓕) (m.mono fun _ h => h.1)
  refine ⟨K, σ, s, (h.hull_eq l ▸ (tendsto_hullIn o b.pos l).sub (s.share.const_mul Λ)).congr' ?_⟩
  filter_upwards [m, o, b.pos] with n m o z
  have := o.pos
  have := 𝓕.unit_pos n
  rw [Sys.hull_eq_div, m.2.1]; field_simp; ring

theorem hull_add_hull_le (x : 𝓕.Rational X) (p : 0 < r) (l : r ≤ ρ) : r * 𝓕.hull X (ρ ^ 2) + ρ * 𝓕.hull X (r ^ 2) ≤ √(𝓕.vol X) * (r * (r + ρ)) := by
  have q := p.trans_le l
  have z : 0 < r * (r + ρ) := by positivity
  have := sum_hull_le (s := .univ) (c := ![r / (r * (r + ρ)), ρ / (r * (r + ρ))]) (Λ := ![ρ ^ 2, r ^ 2]) x
    (by simp; constructor <;> positivity) (by simp [sq_nonneg])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_eq_mul_div, ← add_div, div_le_iff₀ z] at this
  refine this fun u h => ?_
  obtain ⟨s, o, rfl⟩ : ∃ s, 0 ≤ s ∧ s ^ 2 = u := ⟨√u, u.sqrt_nonneg, Real.sq_sqrt h⟩
  rw [Real.sqrt_sq o]
  obtain a | a := le_total s r
  · grw [min_le_left (s ^ 2), min_le_left (s ^ 2)]; nlinarith [mul_nonneg (mul_nonneg o (sub_nonneg.2 a)) (add_pos p q).le]
  obtain b | b := le_total s ρ
  · grw [min_le_left _ (ρ ^ 2), min_le_right _ (r ^ 2)]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 a)) p.le]
  · grw [min_le_right _ (ρ ^ 2), min_le_right _ (r ^ 2)]; nlinarith

theorem exists_inter_le (w : 𝓕.Rational W) (v : 0 < 𝓕.vol W) (g : 𝓕.Rational G) : ∃ C ≥ 0, ∀ P, 𝓕.Rational P → 𝓕.inter P G ≤ C * (𝓕.inter W P + 1) := by
  refine ⟨(1 + 𝓕.inter W G) ^ 2 / (2 * 𝓕.vol W), by positivity, fun P p => ?_⟩
  have z := inter_nonneg w p
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, 𝓕.inter W P < j ∧ j ≤ 𝓕.inter W P + 1 := ⟨⌊𝓕.inter W P⌋₊ + 1, by simp [Nat.lt_floor_add_one, Nat.floor_le z]⟩
  have h := vol_mul_vol_le w (p.mul (g.pow j))
  rw [vol_mul p (g.pow j), inter_mul w p (g.pow j), inter_pow w g, inter_pow p g] at h
  have := inter_nonneg w g
  grw [lo.le] at h
  grw [← hi]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by nlinarith [vol_nonneg p, vol_nonneg (g.pow j)]) (z.trans_lt lo)

namespace Knife
variable (k : Knife 𝓕 W G) (x : 𝓕.Pure P)
include k x

theorem exists_count (often : ∀ η > 0, ∃ᶠ p in V.pads η, p.1 ∈ 𝒮) (b : 𝓕.BoundedBy (P * W) (𝓕.vol (P * W))) :
    ∃ (O S L : ℕ → Sys Ω) (σ : ℝ), (∀ n, O n ∈ 𝒮) ∧ Thin 𝓕 O ∧ Cuts 𝓕 W (O * P) S L σ ∧ 2 * 𝓕.vol P - 𝓕.vol (P * W) ≤ σ * 𝓕.hull S (𝓕.vol P) := by
  have y := x.rational.mul k.left
  have v := vol_nonneg y
  have u := vol_nonneg x.rational
  have w := null_plain k.left.over
  have y' := x.rational.over.mul w.over
  obtain ⟨p, mem, base, late, highIterateCombination_smul, thin⟩ := exists_thin_mem often y.over y'
  have top := b (𝓕.vol (P * W) + 1) (by positivity)
  obtain ⟨K, θ, s, t⟩ := exists_minimiser (Λ := 𝓕.vol (P * W) + 1) late base y.over (by positivity)
  obtain rfl : θ = 0 := le_antisymm (by
    nlinarith [hull_le_of_tendsto late base y.over v s t, s.nonneg, (isHull_hull s.sourced).le v]) s.nonneg
  have : ∀ᶠ n in 𝓕.𝒰, ∃ S L, Cut V.const ((K n).rank / ((p n).1 * (P * W) n).rank) (W n) ((p n).1 * P n) S L ∧ S.size = (K n).size := by
    filter_upwards [s.sub, base.null.over.mul y.over] with n s o
    exact exists_cut (by rwa [mul_assoc]) (by rw [← Sys.rank_mul, mul_assoc]; exact (div_mul_cancel₀ _ o.pos.ne').ge)
  obtain ⟨S, c⟩ := this.choice
  obtain ⟨L, c⟩ := c.choice
  obtain ⟨σ, h⟩ := exists_hasShare (𝓕 := 𝓕) (c.mono fun _ h => h.1.splits.isSub)
  refine ⟨_, S, L, 2 * σ, mem, thin, ⟨⟨_, s.share, c.mono fun _ h => h.1⟩, by rwa [mul_div_cancel_left₀ _ two_ne_zero]⟩, ?_⟩
  have := hull_le_of_tendsto highIterateCombination_smul base y' u (by simpa only [mul_assoc, Pi.mul_apply] using h)
    ((t.div_const 2).congr' ((c.and k.size).mono fun n h => by
      simp only [Pi.mul_apply, Sys.size_mul, Sys.rank_mul, size_plain, rank_plain, h.1.2, h.2]; ring))
  rw [w.hull_mul x.rational.over u, x.hull_eq u, min_self] at this
  linarith [price_hull_le_parameter₄ y.over v]

variable (r0 : 0 < r) (t0 : 0 ≤ T) (vol : 𝓕.vol P = (r + T) ^ 2) (ia : 𝓕.inter P W = a * (r + T)) (ig : 𝓕.inter P G ≤ T * (r + T))
include r0 t0 vol ia ig

theorem radius_le (o : 𝓕.Null O) (h : Cuts 𝓕 W (O * P) S L σ) (p : 0 < σ) : σ * √(𝓕.vol S) ≤ σ * r + T - a := by
  have m := x.rational
  have y := o.rational.mul m
  have u := vol_nonneg m
  have s := h.rational k y p
  have hi := h.inter_add_le k y m
  have lo := h.le_inter_quot (c := 𝓕.vol P) k y m u (by rw [o.mul_hull m.over u, x.hull_eq u, min_self]) (sq _).le
  have hodge : (r + T) * √(𝓕.vol S) ≤ 𝓕.inter P S :=
    (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt (vol_nonneg s), ← vol]; exact vol_mul_vol_le m s) (inter_nonneg m s)).2
  rw [inter_mul m o.rational m, o.inter_eq m, inter_self m, vol] at hi lo
  refine le_of_mul_le_mul_left (a := r + T) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hodge p.le, mul_le_mul_of_nonneg_left ig (sub_nonneg.2 (h.le_one k y.over))]

theorem high_le (o : 𝓕.Null O) (h : Cuts 𝓕 W (O * P) S L σ) (p : 0 < σ) (la : a ≤ T) :
    σ * (𝓕.hull S ((r + T) ^ 2) - 𝓕.hull S (r ^ 2)) ≤ (r + (r + T)) * (T - a) := by
  have y := o.rational.mul x.rational
  have s := h.rational k y p
  have le : r ≤ r + T := by linarith
  have z : 0 < r + (r + T) := by positivity
  obtain ⟨q, base, late, -⟩ := exists_thin s.over s.over
  obtain ⟨K, θ, m, t⟩ := exists_minimiser late base s.over (sq_nonneg r)
  have hull (Λ : ℝ) := hull_le_of_tendsto late base s.over (sq_nonneg Λ) m t
  have top := mul_le_mul_of_nonneg_left (hull (r + T)) p.le
  obtain rfl | pos := m.nonneg.eq_or_lt
  · linarith only [top, mul_nonneg z.le (sub_nonneg.2 la)]
  obtain ⟨_, c, -⟩ := h.mul y.over k.left.over base.null.over
  rw [mul_right_comm O P, mul_comm S] at c
  obtain ⟨_, c⟩ := c.sub m
  have full : r ^ 2 ≤ 𝓕.hull K (r ^ 2) := le_of_mul_le_mul_left (by linarith only [hull r]) pos
  have : 𝓕.hull K ((r + T) ^ 2) - r ^ 2 ≤ (r + (r + T)) * (√(𝓕.vol K) - r) := le_of_mul_le_mul_left (by
    linarith only [hull_add_hull_le (c.rational k ((o.mul base.null).rational.mul x.rational) (mul_pos pos p)) r0 le,
      mul_le_mul_of_nonneg_left full (r0.le.trans le)]) r0
  linarith only [mul_le_mul_of_nonneg_left (k.radius_le x r0 t0 vol ia ig (o.mul base.null) c (mul_pos pos p)) z.le,
    mul_le_mul_of_nonneg_left this (mul_pos pos p).le, top]

theorem estimate (o : 𝓕.Null O) (h : Cuts 𝓕 W (O * P) S L σ) (count : 2 * 𝓕.vol P - 𝓕.vol (P * W) ≤ σ * 𝓕.hull S (𝓕.vol P)) (la : a ≤ T)
    (lb : 𝓕.vol W ≤ T ^ 2) (lr : 2 * T ≤ r) : (1 - σ) * r ^ 2 ≤ 2 * T ^ 2 ∧ r * (r + T - a - √(𝓕.vol S)) ≤ 2 * T ^ 2 := by
  have y := o.rational.mul x.rational
  rw [vol_mul x.rational k.left, vol, ia] at count
  have p : 0 < σ := lt_of_le_of_ne (by linarith only [h.share.nonneg]) (by rintro rfl; nlinarith only [count, la, lb, lr, r0, t0])
  have s := h.rational k y p
  have le : r ≤ r + T := by linarith
  have z : 0 < r + (r + T) := by positivity
  have high := k.high_le x r0 t0 vol ia ig o h p la
  have low : r ^ 2 - 𝓕.vol W - a * T ≤ σ * 𝓕.hull S (r ^ 2) := by linarith
  have small := mul_le_mul_of_nonneg_right la t0
  refine ⟨by linarith [mul_le_mul_of_nonneg_left (price_hull_le_parameter₄ s.over (sq_nonneg r)) p.le], ?_⟩
  have : (r - a) * (r + T) - 𝓕.vol W ≤ σ * (r * √(𝓕.vol S)) := le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_left (hull_add_hull_le s r0 le) p.le, mul_le_mul_of_nonneg_left count r0.le,
      mul_le_mul_of_nonneg_left low (r0.le.trans le)]) z
  linarith [mul_le_of_le_one_left (b := r * √(𝓕.vol S)) (by positivity) (h.le_one k y.over)]

end Knife

theorem Knife.eventually_cuts_mem (k : Knife 𝓕 W G) (often : ∀ η > 0, ∃ᶠ p in V.pads η, p.1 ∈ 𝒮) (v : 0 < 𝓕.vol W) (B : ℝ) (e : 0 < ε) :
    ∀ᶠ ρ in atTop, ∀ P, 𝓕.Pure P → 𝓕.BoundedBy (P * W) (𝓕.vol (P * W)) → ρ ≤ √(𝓕.vol P) → 𝓕.inter W P ≤ B * ρ →
      ∃ (O S L : ℕ → Sys Ω) (σ : ℝ), (∀ n, O n ∈ 𝒮) ∧ Thin 𝓕 O ∧ Cuts 𝓕 W (O * P) S L σ ∧
        (1 - σ) * ρ < ε ∧ √(𝓕.vol P) - 𝓕.inter W P / √(𝓕.vol P) - ε < √(𝓕.vol S) := by
  obtain ⟨C, c0, c⟩ := exists_inter_le k.left v k.right
  obtain ⟨T, tw, tb, tg⟩ := ((eventually_ge_atTop √(𝓕.vol W)).and ((eventually_ge_atTop |B|).and (eventually_ge_atTop (C * (|B| + 1))))).exists
  obtain ⟨t0, tw⟩ := Real.sqrt_le_iff.1 tw
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (3 * T), eventually_gt_atTop (4 * T ^ 2 / ε + T)] with ρ one wide big P x b lo hi
  obtain ⟨O, S, L, σ, mem, o, h, count⟩ := k.exists_count x often b
  obtain ⟨r, hr⟩ : ∃ r, √(𝓕.vol P) = r + T := ⟨_, (sub_add_cancel _ T).symm⟩
  rw [hr] at lo ⊢
  have r0 : 0 < r := by linarith
  have z : 0 < r + T := by linarith
  replace hi : 𝓕.inter W P ≤ |B| * (r + T) := hi.trans (mul_le_mul (le_abs_self B) lo (by linarith) (abs_nonneg B))
  replace big := (div_lt_iff₀ e).1 (show 4 * T ^ 2 / ε < r by linarith)
  obtain ⟨p, q⟩ := k.estimate (a := 𝓕.inter W P / (r + T)) x r0 t0 (by rw [← hr, Real.sq_sqrt (vol_nonneg x.rational)])
    (by rw [div_mul_cancel₀ _ z.ne', inter_comm x.rational k.left])
    ((c P x.rational).trans (by linarith [mul_le_mul_of_nonneg_right tg z.le, mul_le_mul_of_nonneg_left (add_le_add hi (one.trans lo)) c0]))
    o.null h count (((div_le_iff₀ z).2 hi).trans tb) tw (by linarith)
  refine ⟨O, S, L, σ, mem, o, h, lt_of_mul_lt_mul_left ?_ r0.le, lt_of_mul_lt_mul_left (by linarith [sq_nonneg T]) r0.le⟩
  linarith [mul_le_mul_of_nonneg_left (show ρ ≤ 2 * r by linarith) (mul_nonneg r0.le (sub_nonneg.2 (h.le_one k (o.null.over.mul x.rational.over))))]

theorem Knife.eventually_cuts (k : Knife 𝓕 W G) (v : 0 < 𝓕.vol W) (B : ℝ) (e : 0 < ε) : ∀ᶠ ρ in atTop, ∀ P, 𝓕.Pure P →
    𝓕.BoundedBy (P * W) (𝓕.vol (P * W)) → ρ ≤ √(𝓕.vol P) → 𝓕.inter W P ≤ B * ρ → ∃ O S L σ, Thin 𝓕 O ∧ Cuts 𝓕 W (O * P) S L σ ∧
      (1 - σ) * ρ < ε ∧ √(𝓕.vol P) - 𝓕.inter W P / √(𝓕.vol P) - ε < √(𝓕.vol S) := by
  simpa only [Set.mem_univ, implies_true, true_and] using k.eventually_cuts_mem often_univ v B e

end SteinbergRankThree.Hodge.Riemann
