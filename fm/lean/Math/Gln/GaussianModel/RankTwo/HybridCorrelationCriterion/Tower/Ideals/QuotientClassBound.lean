import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.LocalProportions
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles
import Gln.GaussianModel.MaassForms.Variety.Roof.RoofOfCut

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Lin.Sub
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {P P' M X Y Q C G U V W : ∀ n, Sys (Ω n)} {ξ η ξ' η' : NS 𝓕} {j : I → ℕ} {θ σ τ t r : ℝ}

open Varieties Real

theorem NS.cls_le_of_le (h : Order.IsCoveredByLineBundle 𝓕 X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : NS.cls 𝓕 X ≤ NS.cls 𝓕 Y := fun c m => by
  simp only [NS.coe_mk, ← map_mul, Cyc.deg_mk]
  have up : ∀ᶠ k in 𝓕.slow, Varieties.Moving (𝓕.upChow k c) := by
    induction m with
    | one => simp [Varieties.Moving.one]
    | of n => exact n.up.mono fun _ h => by simpa using .of h
    | add _ _ a b => exact (a.and b).mono fun _ h => by simpa using h.1.add h.2
    | mul _ _ a b => exact (a.and b).mono fun _ h => by simpa using h.1.mul h.2
    | smul p _ a => exact a.mono fun _ h => by simpa using h.smul p
  refine (eventually_const (f := 𝓕.slow)).1 ?_
  filter_upwards [h.slow, up_cls x, up_cls y, up, inter_up ((𝓕.cls X).toChow * c), inter_up ((𝓕.cls Y).toChow * c), x.slow, y.slow] with k ⟨Z, z, c⟩ ex ey a p q x y
  have := inter_mul_mono (Covers.cls_le (𝓕 := 𝓕.scale k) c (y.rational.mul z.rational) x.rational) a
  rw [Varieties.cls_mul y.rational z.rational, cls_eq_zero (congrFun z.deg_eq), add_zero, ← ex, ← ey] at this
  simpa only [← p, ← q, map_mul, upChow_coe] using this

theorem cls_le_of_cuts (time : 𝓕.Timed V j τ) (p : 0 < τ) (v : 𝓕.Rational V) (x : 𝓕.Rational X) (w : 𝓕.Rational W) (g : 𝓕.IsCut V j σ G X) (t0 : 0 < θ) (t1 : θ < 1)
    (first : (1 - θ) * exp (-τ) < σ) (cuts : ∀ i : ℕ, 0 < i → ∃ s > (1 - 2 * θ / ((i + 1) * (i + 2))) * exp (-τ), 𝓕.HasCut V j s (X * W ^ i)) :
    (1 - θ) • NS.cls 𝓕 G + τ • NS.cls 𝓕 V ≤ NS.cls 𝓕 X + (2 * θ) • NS.cls 𝓕 W := by
  have t2 := sub_pos.2 t1
  have rg := g.rational (first.trans' (by positivity)) x
  refine NS.le_of_forall_le_add (NS.cls 𝓕 G + NS.cls 𝓕 V + NS.cls 𝓕 W) fun ε e => ?_
  obtain ⟨q, q0, small⟩ := exists_nat_pos_inv_lt e
  have q1 : (0 : ℝ) < q := by positivity
  have near {x : ℝ} (p : 0 < x) : ∃ u : ℕ, u / q < x ∧ x ≤ u / q + ε := by
    obtain ⟨u, h⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (mul_pos p q1))
    obtain ⟨a, b⟩ := (Nat.ceil_eq_iff (by simp)).1 h
    exact ⟨u, (div_lt_iff₀ q1).2 a, by grw [← small, ← one_div, ← add_div, le_div_iff₀ q1]; exact_mod_cast b⟩
  obtain ⟨u, u0, u1⟩ := near t2
  obtain ⟨r, r0, r1⟩ := near p
  obtain ⟨c, c0, c1⟩ : ∃ c : ℕ, 2 * θ < c / q ∧ c / q ≤ 2 * θ + ε := ⟨⌊2 * θ * q⌋₊ + 1, (lt_div_iff₀ q1).2 (mod_cast Nat.lt_floor_add_one _), by
    push_cast; grw [Nat.floor_le (by positivity), ← small]; field_simp; rfl⟩
  suffices Order.IsCoveredByLineBundle 𝓕 (G ^ u * V ^ r) (X ^ q * W ^ c) by
    have := smul_le_smul_of_nonneg_left (NS.cls_le_of_le this ((rg.pow u).mul (v.pow r)) ((x.pow q).mul (w.pow c))) (inv_pos.2 q1).le
    simp only [NS.cls_mul (rg.pow u) (v.pow r), NS.cls_mul (x.pow q) (w.pow c), NS.cls_pow, rg, v, x, w, smul_add, smul_smul, inv_mul_eq_div, div_self q1.ne'] at this
    class_combination this + smul_le_smul_of_nonneg_right u1 (NS.cls_nonneg (𝓕 := 𝓕) G) + smul_le_smul_of_nonneg_right r1 (NS.cls_nonneg (𝓕 := 𝓕) V) +
      smul_le_smul_of_nonneg_right c1 (NS.cls_nonneg (𝓕 := 𝓕) W)
  intro ε e
  obtain ⟨δ, d0, d1⟩ := exists_between (lt_min one_pos (half_pos e))
  rw [lt_min_iff] at d1
  filter_upwards [(tendsto_id.const_mul_atTop' q0).eventually
    (Roofs.eventually_isCut time g w.over t0 t1 first cuts (Roofs.tendsto_fraction c q) (Roofs.tendsto_fraction u q) c0 u0 d0), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (q * τ / (q * τ - r) ^ 2)).eventually_lt_const (show 0 < ε - 2 * δ by linarith)] with m ⟨s, S, cut, share, cov⟩ m0 small
  have m1 : (0 : ℝ) < m := by positivity
  simp only [id, Nat.mul_div_cancel_left _ q0] at cut share cov
  have := cut.covers (m := m * r) (ε := ε - δ) (time.mul (q * m)) (pos_of_mul_pos_left ((sub_pos.2 d1.1).trans_le share) (exp_pos _).le)
    (by push_cast; nlinarith [(div_lt_iff₀ q1).1 r0]) (by
      rw [show (q * m : ℕ) * τ / ((q * m : ℕ) * τ - (m * r : ℕ)) ^ 2 = q * τ / (q * τ - r) ^ 2 / m by push_cast; field_simp]; linarith)
  rw [mul_pow, mul_pow, ← pow_mul X, ← pow_mul' W, ← pow_mul' G, ← pow_mul' V]
  exact (((Order.Within.of_covers (X := G ^ (m * u)) cov le_rfl).mul_right (v.over.pow _)).trans (.of_covers this le_rfl)).mono (by simp) (by rw [add_zero]; positivity)

omit [Nonempty ι] in
theorem exists_cut_quot (h : 𝓕.IsCut V j r C X) (le : (1 - θ) * exp (-τ) ≤ r) (t : 𝓕.Timed V j τ) (q : 𝓕.Over Q) (s : 0 < σ)
    (l : ∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (Q n) (X n) ∧ σ * (X n).rank ≤ (Q n).rank) :
    ∃ r' D, (1 - θ / σ) * exp (-τ) ≤ r' ∧ 𝓕.IsCut V j r' D Q ∧ ∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (D n) (C n) := by
  have key {n} {V C X Q : Sys (Ω n)} {j η η'} (c : Sys.IsCut (𝓕.const n) V j η C X) (x : 𝓕.const n X.source) (q : Cut.IsQuot Q X) (e : η * X.rank ≤ η' * Q.rank) :
      ∃ D, Sys.IsCut (𝓕.const n) V j η' D Q ∧ Cut.IsQuot D C ∧ C.rank - (1 - V.rank) ^ j * (X.rank - Q.rank) - η * X.rank ≤ D.rank := by
    obtain ⟨N, A, B, l, rfl, rfl⟩ := q
    have ⟨_, _, _, _, b, _⟩ := c
    obtain ⟨S, J, ⟨n, a, p⟩, b, o⟩ := b.exists_apart fun S => On S N ∧ On S A ∧ On S B
    have i {Z : (Ω _).Sub Unit} (z : On S Z) (l) := On.indep_compl z (o l)
    obtain ⟨C, h, rfl⟩ := c.exists_on b (i n) (i a)
    rw [Sys.source_mem_sys] at x
    exact ⟨_, ⟨J, C, N, B, b, (h.quot x l (i p)).mono (by simpa using e), rfl, rfl⟩, ⟨_, _, _, (inf_le_inf_right _ h.le).trans l, rfl, rfl⟩,
      by simpa [Hulls.excess_inf_right_of_le₂ h.le] using (h.quot x le_rfl (i (Class.inf _ n a))).share_quot b l (i p)⟩
  obtain ⟨η, p, e, c⟩ := exists_slow_pos fun η e => (h.cut η e).and (h.over.and l)
  obtain ⟨r', D, d, g⟩ := q.exists_isCut (η := (η · / σ))
    (c.mono fun n ⟨c, x, q, l⟩ => key c x.source q (by have := p n; grw [← l]; field_simp; rfl)) (by simpa using e.div_const σ)
  refine ⟨r', D, le_trans ?_ (le_of_tendsto_of_tendsto (t.tendsto_pow.sub (((t.tendsto_pow.add e).sub h.share).div_const σ)) d.share ?_), d, g.mono fun _ h => h.1⟩
  · linear_combination le / σ
  · filter_upwards [c, g, q] with n ⟨c, x, _, l⟩ g q
    have a := mul_le_mul_of_nonneg_left ((le_div_iff₀' s).2 l) (sub_nonneg.2 ((div_le_iff₀ x.pos).2 c.share_le))
    rw [le_div_iff₀ q.pos]
    linear_combination g.2 + a + div_mul_cancel₀ (C n).rank x.pos.ne'

theorem flat_zero (P) : Flat 𝓕 P 0 0 := fun _ Q _ _ _ s _ => by simpa using smul_nonneg s.le (NS.cls_nonneg Q)

set_option linter.unusedSectionVars false in
theorem Flat.mul_right (h : Flat 𝓕 P ξ η) (m : 𝓕.Over M) : Flat 𝓕 (P * M) ξ η := fun _ _ _ o q s l => h (m.mul o) q s (by simpa only [Pi.mul_apply, mul_assoc] using l)

omit [Nonempty ι] [∀ n, Complete (Ω n)] in
theorem quot_share_le (p : 𝓕.Over P) (h : ∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (Q n) (P n) ∧ σ * (P n).rank ≤ (Q n).rank) : σ ≤ 1 := by
  obtain ⟨n, ⟨⟨P, A, B, l, e, f⟩, h⟩, o⟩ := (h.and p).exists
  refine (mul_le_iff_le_one_left o.pos).1 (h.trans ?_)
  simpa [← e, ← f] using excess_mono₃ (le_refl P) l

theorem Flat.mono {ρ} (h : Flat 𝓕 P ξ η) (p : 𝓕.Over P) (r : 0 ≤ ρ) (l : ξ' ≤ ξ + ρ) (l' : η + ρ ≤ η') : Flat 𝓕 P ξ' η' := fun M Q σ m q s c => by
  class_combination h m q s c + smul_le_smul_of_nonneg_left l s.le + l' + smul_le_smul_of_nonneg_right (quot_share_le (p.mul m) c) r

theorem Flat.step (f : Flat 𝓕 P' ξ η) (x0 : 0 ≤ ξ) (e0 : 0 ≤ η) (p : 𝓕.Over P) (p' : 𝓕.Over P') (time : 𝓕.Timed V j τ) (τ0 : 0 < τ) (t0 : 0 < t)
    (u : 𝓕.Rational U) (v : 𝓕.Rational V) (w : 𝓕.Rational W) (cuts : ∀ i : ℕ, 𝓕.HasCut V j ((1 - t / (i + 1) ^ 2) * exp (-τ)) (P * (U * W ^ i))) :
    Flat 𝓕 (P * P') (ξ + τ • NS.cls 𝓕 V) (η + (2 * t) • (ξ + τ • NS.cls 𝓕 V) + NS.cls 𝓕 U + (4 * t) • NS.cls 𝓕 W) := fun M Q σ m q s l => by
  have pos {t : ℝ} (p : 0 < t) (X) := smul_nonneg p.le (NS.cls_nonneg (𝓕 := 𝓕) X)
  obtain small | big := le_or_gt σ (2 * t)
  · class_combination smul_le_smul_of_nonneg_right small (add_nonneg x0 (pos τ0 V)) + e0 + pos s Q + pos one_pos U + pos (mul_pos four_pos t0) W
  have ep := exp_pos (-τ)
  have quot (Z : ∀ n, Sys (Ω n)) : ∀ᶠ n in 𝓕.𝒰, Cut.IsQuot ((Q * Z) n) ((P * Z * (P' * M)) n) ∧ σ * ((P * Z * (P' * M)) n).rank ≤ ((Q * Z) n).rank := l.mono fun n h => by
    rw [show (P * Z * (P' * M)) n = (P * P') n * M n * Z n by simp only [Pi.mul_apply]; ac_rfl, Pi.mul_apply Q, Sys.rank_mul (Q n), Sys.rank_mul (_ * M n), ← mul_assoc σ]
    exact ⟨h.1.mul_right _, mul_le_mul_of_nonneg_right h.2 (Sys.rank_nonneg _)⟩
  obtain ⟨r, C, le, c⟩ : 𝓕.HasCut V j ((1 - t) * exp (-τ)) (P * U) := by simpa using cuts 0
  have s1 := quot_share_le ((p.mul p').mul m) l
  have c' := c.mul_right (p'.mul m)
  obtain ⟨r', G, le', g, im⟩ := exists_cut_quot c' le time (q.mul u).over s (quot U)
  have t1 : 2 * t / σ < 1 := (div_lt_one s).2 big
  have first : (1 - 2 * t / σ) * exp (-τ) < r' := le'.trans_lt' (by gcongr; linarith)
  have a := cls_le_of_cuts time τ0 v (q.mul u) w g (by positivity) t1 first fun i _ =>
    ⟨_, by gcongr (1 - ?_) * _; field_simp; linarith [i.cast_nonneg (α := ℝ)],
      mul_assoc Q .. ▸ ((cuts i).mul_right (p'.mul m)).quot time (q.mul (u.mul (w.pow i))).over s (quot _)⟩
  have b := f ((c.over_left (le.trans_lt' (mul_pos (by linarith) ep))).mul m) (g.rational (first.trans' (mul_pos (sub_pos.2 t1) ep)) (q.mul u)) (sub_pos.2 big) (by
    filter_upwards [im, quot U, c'.over, (c'.share.const_mul (1 - 2 * t / σ)).eventually_lt g.share
      (first.trans_le' (mul_le_mul_of_nonneg_left (c.share_le time) (sub_pos.2 t1).le))] with n i ⟨_, l⟩ o h
    rw [Pi.mul_apply C, mul_left_comm]
    have := o.pos
    grw [← l] at h
    · exact ⟨i, by field_simp at h; exact h.le⟩
    · exact Sys.rank_nonneg _)
  replace a := smul_le_smul_of_nonneg_left a s.le
  simp only [NS.cls_mul q u, smul_add, smul_smul, show σ * (1 - 2 * t / σ) = σ - 2 * t by field_simp, show σ * (2 * (2 * t / σ)) = 4 * t by field_simp; ring] at a
  class_combination a + b + smul_le_smul_of_nonneg_right s1 (NS.cls_nonneg (𝓕 := 𝓕) U) + pos (show 0 < 2 * t * τ by positivity) V

omit [Nonempty ι] in
theorem NS.cls_box (w : 𝓕.Box W fun _ => t) : NS.cls 𝓕 W = t • NS.H 𝓕 := by rw [NS.cls, w.cls_eq, ← Finset.smul_sum, map_smul]; rfl

omit [Nonempty ι] in
theorem NS.cls_even (w : 𝓕.Even W 0) : NS.cls 𝓕 W = 0 := by rw [NS.cls, cls_eq_zero (congrFun w.deg_eq), map_zero]

theorem flat_of_roots {a} (h : Growth.HasRoots 𝓕 P a) : Flat 𝓕 P (NS.cls 𝓕 P) 0 := by
  suffices ∀ t > (0 : ℝ), Flat 𝓕 P (NS.cls 𝓕 P) (t • ((2 : ℝ) • NS.cls 𝓕 P + (5 : ℝ) • NS.H 𝓕)) from
    fun _ _ _ m q s l => NS.le_of_forall_le_add _ fun t p => by rw [add_zero]; exact this t p m q s l
  intro t t0
  obtain ⟨ω, w0, w1⟩ := exists_between (lt_min t0 one_pos)
  obtain ⟨W, w⟩ := 𝓕.exists_box fun _ => w0.le
  obtain ⟨l, l0, thin, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat ‖a‖).eventually_le_const w0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (cutConst (Fintype.card ι) * (‖a‖ / ω) ^ 2)).eventually_le_const t0))).exists
  have l1 : (0 : ℝ) < l := by positivity
  obtain ⟨V, E, v, e, rfl⟩ := h l l0
  obtain ⟨Z, z, th⟩ := 𝓕.exists_thin
  obtain ⟨j, time⟩ := exists_timed (v.mul z).over (th V) l1.le
  obtain ⟨O, o, cut⟩ := Roofs.exists_base_cuts (α := ‖a‖ / l) w w0 (v.mul z) fun i => by
    simpa [inv_mul_eq_div] using div_le_div_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm a i)) l1.le
  have oz : 𝓕.Even (O * Z ^ l) 0 := by simpa using o.even.mul (z.pow l)
  have := (flat_zero E).step le_rfl le_rfl (v.over.pow l) e.over time l1 t0 (oz.rational.mul w.even.rational) (v.mul z).rational w.even.rational fun i => by
    convert (cut (i := i + 1) time (by simp) (thin.trans (le_mul_of_one_le_left w0.le (by simp)))).mono _ using 1
    · rw [Nat.floor_natCast, mul_pow, pow_succ]; generalize W ^ i = A; generalize V ^ l = B; generalize Z ^ l = C; ac_rfl
    · grw [← small]; apply le_of_eq; push_cast; field_simp
  simp only [NS.cls_mul oz.rational w.even.rational, NS.cls_mul v.rational z.rational, NS.cls_mul (v.rational.pow l) e.rational, NS.cls_pow v.rational, NS.cls_even oz,
    NS.cls_even z, NS.cls_even e, NS.cls_box w, add_zero, zero_add] at this ⊢
  refine this.mono h.even.over le_rfl (by simp) ?_
  rw [lt_min_iff] at w1
  class_combination smul_le_smul_of_nonneg_right (show ω + 4 * t * ω ≤ 5 * t by nlinarith) (NS.H_nonneg (𝓕 := 𝓕))

end RankTwoForms.Hybrid
