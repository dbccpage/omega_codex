import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.WeightBound
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.Main

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set

variable {Ω : Lin} [Tensor Ω] (V : Variety Ω) {ε C θ : ℝ} {all : Prop}

def cost : ℝ := sInf {C | 0 < C ∧ V.BoundsCostPadVanishing False C}

variable {V} in
theorem BoundsCostPadVanishing.pointCodim_le_of_bound (h : V.BoundsCostPadVanishing False C) (p : 0 < C) : V.cost ≤ C := csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨p, h⟩

variable [Complete Ω]

theorem exists_boundsCostPadVanishing : ∃ C, 0 < C ∧ V.BoundsCostPadVanishing False C := by
  obtain ⟨C, h⟩ := V.cheap
  have p : 0 < max C 1 := by positivity
  refine ⟨max C 1 + 1, by positivity, boundsCostPadVanishing_of_small_codim p (lt_add_one _) ((h.and_eventually (eventually_gt_atTop 0)).mono fun ρ ⟨h, w⟩ => ?_)⟩
  obtain ⟨s₀, h⟩ := eventually_atTop.1 h
  refine ⟨max s₀ 0, le_max_right .., False.elim, fun s big ε e => ?_⟩
  obtain ⟨a, b⟩ := max_lt_iff.1 big
  exact (h s a.le ε e).mp ((V.eventually_pad (mul_pos w b)).mono fun q ⟨_, k⟩ h => ⟨_, by gcongr; exact le_max_left C 1, h⟩)

theorem boundsCostPadVanishing_false_of_lt (lt : V.cost < C) : V.BoundsCostPadVanishing False C := by
  obtain ⟨B, h, l⟩ := exists_lt_of_csInf_lt V.exists_boundsCostPadVanishing lt
  exact h.2.mono l.le

theorem cost_pointCodim_pos : 0 < V.cost := by
  obtain ⟨c, p, ρ, w, h⟩ := V.dear
  exact p.trans_le (le_csInf V.exists_boundsCostPadVanishing fun C b => (b.2.lt p w h b.1).le)

variable {V} in
theorem IsSharp.boundsCostPadVanishing_true_of_lt (sharp : V.IsSharp) (lt : V.cost < C) : V.BoundsCostPadVanishing True C := by
  obtain ⟨β, p, cheap, dear⟩ := sharp
  obtain ⟨B, l, u⟩ := exists_between lt
  have le : β ≤ V.cost := le_csInf V.exists_boundsCostPadVanishing fun C b => not_lt.1 fun l =>
    have ⟨_, e, _, w, h⟩ := dear C l
    (b.2.lt e w h b.1).false
  exact boundsCostPadVanishing_of_small_codim (V.cost_pointCodim_pos.trans l) u ((cheap B (le.trans_lt l)).mono fun ρ h =>
    ⟨0, le_rfl, fun _ => rfl, fun s p ε e => (h ε e s p).mono fun q h => ⟨_, le_rfl, h⟩⟩)

theorem exists_not_padsHaveQuadraticVanishingCodim (θ0 : 0 < θ) (θ1 : θ < 1) : ∃ ρ > 0, ∀ᶠ s in atTop, ¬V.PadsHaveQuadraticVanishingCodim (ρ * s) s (θ * V.cost) := by
  by_contra! cheap
  have β0 := V.cost_pointCodim_pos
  obtain ⟨γ, γ0, saves⟩ := V.points.saves_pow_of_small_codim θ0 θ1
  obtain ⟨δ, d0, d1, room⟩ := exists_small_lt (f := fun δ => (1 + 2 * δ) ^ 3 / (1 + γ)) (g := fun δ => (1 - δ) ^ 2)
    (by fun_prop) (by fun_prop) (by simpa using inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 γ0))
  have d' := sub_pos.2 d1
  suffices V.BoundsCostPadVanishing False ((1 - δ) * V.cost) by nlinarith [this.pointCodim_le_of_bound (by positivity)]
  intro R
  have lim : Tendsto (fun r : ℕ => √(r * ((1 + 2 * δ) * V.cost / (1 + γ)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  obtain ⟨r, ⟨M, m, saves⟩, r0, wide⟩ := ((saves δ d0).and ((eventually_gt_atTop 0).and (lim.eventually_ge_atTop (R / δ)))).exists
  obtain ⟨ρ, ρ0, wide, sq⟩ : ∃ ρ > 0, R / δ ≤ ρ ∧ ρ ^ 2 = r * ((1 + 2 * δ) * V.cost / (1 + γ)) := ⟨_, by positivity, wide, Real.sq_sqrt (by positivity)⟩
  obtain ⟨σ, σ0, weight⟩ := (V.boundsCostPadVanishing_false_of_lt (C := (1 + δ) * V.cost) (by nlinarith)).exists_weight (B := (1 + 2 * δ) * V.cost) (by positivity) (by nlinarith) m
  obtain ⟨s₀, z, -, weight⟩ := weight ρ
  obtain ⟨s, cheap, big⟩ := ((cheap ρ ρ0).and_eventually (eventually_gt_atTop s₀)).exists
  have p := z.trans_lt big
  have w := mul_pos ρ0 p
  obtain ⟨n₀, saves⟩ := eventually_atTop.1 saves
  refine ⟨max (n₀ * s) (s / δ), by positivity, False.elim, fun S large η ⟨η0, narrow⟩ => ?_⟩
  obtain ⟨l₁, l₂⟩ := max_lt_iff.1 large
  have S0 := (div_pos p d0).trans l₂
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, S ≤ n * s ∧ n * s ≤ (1 + δ) * S := ⟨⌈S / s⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos S0 p).le) p
    rw [add_mul, div_mul_cancel₀ _ p.ne'] at this; linarith [(div_lt_iff₀ d0).1 l₂]⟩
  refine padsHaveQuadraticVanishingCodim_of_saves (n := n) (r := r) (t := (1 - δ) * r) η0 w (by positivity) ?_ fun ε e => ?_
  · calc _ ≤ ((1 + 2 * δ) * ρ * S) ^ 2 := by
          gcongr; linarith [mul_le_mul_of_nonneg_left hi ρ0.le, mul_le_mul_of_nonneg_left ((div_le_iff₀ d0).1 wide) S0.le]
      _ = (1 + 2 * δ) ^ 3 / (1 + γ) * (r * V.cost * S ^ 2) := by rw [mul_pow, mul_pow, sq]; ring
      _ < (1 - δ) ^ 2 * (r * V.cost * S ^ 2) := by gcongr
      _ = _ := by ring
  obtain ⟨Λ, Λ0, saves⟩ := saves n (by exact_mod_cast le_of_mul_le_mul_right (l₁.le.trans lo) p) ε e
  have m0 := one_pos.trans_le m
  have := V.pads_neBot w
  refine Eventually.frequently ?_
  filter_upwards [weight s big w (add_zero _).le (V.narrow_one_zero σ0.le) Λ Λ0, V.eventually_pad w, V.eventually_full w m0,
    cheap ((M + Λ) * ((1 + 2 * δ) * V.cost * s ^ 2)) (by positivity)] with q ⟨b, weight, le⟩ ⟨o, k⟩ full cheap
  have pos : 0 < (1 + 2 * δ) * V.cost * q.2 * s ^ 2 := by positivity
  rw [Sys.rank_pow]
  refine (saves q.1 b _ s _ (by positivity) p (by positivity) o weight (by simpa using le) full (fun d => cheap ?_) ?_).of_order_le S0 lo
  · exact d.mono p le_rfl (by nlinarith) (by positivity) (by nlinarith) (by linarith [show 0 ≤ θ * δ * V.cost * q.2 * s ^ 2 by positivity])
  · rw [mul_pow, sq]; field_simp; rfl

theorem eventually_atTop_vanishingCodimGe (e : 0 < ε) : ∀ᶠ ρ : ℝ in atTop, ∀ᶠ s in atTop, ∃ Λ ≥ 0, ∀ᶠ p in V.pads (ρ * s),
    V.points.VanishingCodimGe p.1 s (V.cost * p.2 * s ^ 2) (Λ * p.2) ((1 - ε) * (V.cost * p.2 * s ^ 2)) := by
  have β0 := V.cost_pointCodim_pos
  obtain ⟨x, x0, x1, le⟩ := exists_small_lt (f := id) (g := fun _ => ε) (by fun_prop) (by fun_prop) e
  have sq := pow_pos x0 2
  obtain ⟨R, R0, h⟩ := V.exists_not_padsHaveQuadraticVanishingCodim (θ := (1 + x ^ 2)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  obtain ⟨t, t1, lt⟩ := exists_between ((one_lt_div (by positivity)).2 (show 1 + x ^ 2 < 1 + 2 * x ^ 2 by linarith))
  have t0 := one_pos.trans t1
  have lim : Tendsto (fun ρ : ℝ => t * (R / ρ + 1) ^ 2) atTop (𝓝 t) := by
    simpa using (((tendsto_id.const_div_atTop R).add_const 1).pow 2).const_mul t
  filter_upwards [lim.eventually_lt_const lt, eventually_gt_atTop 0] with ρ lt ρ0
  obtain ⟨s₀, z, -, cheap⟩ := V.boundsCostPadVanishing_false_of_lt (lt_mul_of_one_lt_left β0 t1) ρ
  filter_upwards [h, eventually_gt_atTop s₀] with s h big
  have p := z.trans_lt big
  have w := mul_pos ρ0 p
  contrapose! h
  refine padsHaveQuadraticVanishingCodim_of_wide (mul_pos R0 p) w p (mul_pos t0 β0) ⟨x0.le, x1.le⟩ ?_ fun Λ Λ0 => (h Λ Λ0).mp ?_
  · rw [mul_div_mul_right _ _ p.ne']; rw [div_eq_mul_inv (1 + _)] at lt; linarith [mul_lt_mul_of_pos_left lt β0]
  filter_upwards [cheap s big _ ⟨w, le_rfl⟩ Λ Λ0, V.eventually_pad w] with q cheap ⟨_, k⟩ h
  refine ⟨cheap, .inr fun d => h (.of_mul (d.mono p le_rfl (by linarith) (by positivity) le_rfl ?_) p (by positivity) t1.le)⟩
  linarith [mul_lt_mul_of_pos_left (show x < ε from le) (show 0 < t * V.cost * q.2 * s ^ 2 by positivity)]

theorem hasCostPointCodim_least_bound : V.HasCostPointCodim V.cost := by
  have β0 := V.cost_pointCodim_pos
  refine ⟨β0, fun {ε} e => ?_, V.eventually_atTop_vanishingCodimGe⟩
  obtain ⟨δ, d0, -, small⟩ := exists_small_lt (f := (6 * ·)) (g := fun _ => min ε (ε ^ 2)) (by fun_prop) (by fun_prop) (by simp [e])
  obtain ⟨small, tiny⟩ := lt_min_iff.1 small
  obtain ⟨C, lo, hi⟩ := exists_between (lt_mul_of_one_lt_left β0 (lt_add_of_pos_right 1 d0))
  obtain ⟨σ, σ0, weight⟩ := (V.boundsCostPadVanishing_false_of_lt lo).exists_weight (M := 1 + ε / 2) (β0.trans lo) hi (by linarith)
  refine ⟨σ, σ0, ?_⟩
  filter_upwards [V.eventually_atTop_vanishingCodimGe d0, eventually_gt_atTop 0] with ρ dear ρ0 R
  obtain ⟨s₀, z, -, weight⟩ := weight (ρ + R)
  filter_upwards [dear, eventually_gt_atTop s₀] with s ⟨Λ₀, z₀, dear⟩ big X x ε' e'
  have p := z.trans_lt big
  have w := mul_pos ρ0 p
  obtain ⟨Λ, Λ0, l₁, l₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (Λ₀ / (V.cost * s ^ 2))).and (eventually_ge_atTop ((1 + 2 * δ) / ε')))).exists
  rw [div_le_iff₀ (by positivity)] at l₁ l₂
  filter_upwards [weight s big w (add_mul ..).ge x Λ Λ0.le, dear, V.eventually_pad w] with q ⟨b, weight, le⟩ dear ⟨o, k⟩ N A E eq const sub
  obtain ⟨c, c0, ec⟩ : ∃ c > 0, V.cost * q.2 * s ^ 2 = c := ⟨_, by positivity, rfl⟩
  have z : 0 ≤ Λ * c := by positivity
  have both := o.mul x.1
  replace dear := (dear.mono (l' := c) (Λ' := Λ * c) (c' := (1 - δ) * c) p le_rfl ec.le (by positivity)
    (by rw [← ec]; nlinarith) (by rw [ec])).mul o.source p c0.le z x.1
  have cheap : ¬V.points.VanishingCodimGe (q.1 * X) s ((1 + ε / 2) * c) (Λ * c) ((1 + δ) * c) := fun d =>
    weight.cheap both ⟨div_le_self p.le (by linarith), le_mul_of_one_le_right p.le (by linarith)⟩ <| d.mono p le_rfl
      (by rw [← ec]; linarith [show 0 ≤ (1 + ε / 2) * δ * V.cost * q.2 * s ^ 2 by positivity]) z
      (by rw [← ec]; linarith [show 0 ≤ Λ * δ * V.cost * q.2 * s ^ 2 by positivity])
      (by rw [← ec]; linarith [mul_le_mul_of_nonneg_right le (sq_nonneg s)])
  obtain ⟨Q, kq, ne, cheap⟩ := Points.not_vanishingCodimGe_iff.1 cheap
  obtain ⟨S, cS, oN, oA, oE⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on E)))
  obtain ⟨T, kt, oT, r, same⟩ : ∃ T, V.const T ∧ On Sᶜ T ∧ rk Q = rk T ∧ sys Q ⊥ = sys T ⊥ :=
    have ⟨g, o⟩ := exists_on_compl cS Q
    ⟨_, V.const.perm_mem g kq, o, by simp, sys_eq_iff.2 ⟨g, rfl, by simp⟩⟩
  have T0 := r ▸ rk_pos_of_ne ne
  have pos : 0 < exc N A * rk T := mul_pos (by simpa [← eq] using both.pos) T0
  have has {l u} : V.points.HasVanishingWithCodimCost s l (Λ * c) (q.1 * X * sys Q ⊥) (u * ((q.1 * X).rank * rk Q)) ↔ V.points.Has s l (Λ * c) (N ⊓ T) A (u * (exc N A * rk T)) := by
    rw [← eq, same, r, sys_mul oN oA oT (Class.bot _), sup_bot_eq, Sys.rank_sys, Points.cost_sys_vanishing_bound_iff_has p z]
  rw [has] at cheap
  obtain ⟨A', Y, best⟩ := cheap.exists_optimal (τ := δ * (c * (exc N A * rk T))) p (by positivity) z (by positivity)
  have up := cheap.cost_vanishingCodim_le_of_has p (by positivity) z
  have low : (1 - δ) * c * (exc N A * rk T) ≤ V.points.cost s c (Λ * c) (N ⊓ T) A :=
    le_csInf ⟨_, cheap.mono p le_rfl (by nlinarith) z le_rfl le_rfl⟩ fun u h => le_of_not_ge fun l =>
      Points.not_vanishingCodimGe_iff.2 ⟨Q, kq, ne, has.2 (Points.Has.mono h p le_rfl le_rfl z le_rfl l)⟩ dear
  have unit := mul_pos c0 pos
  have f : V.field (A ⊔ A') := Class.sup _ (by simpa [← eq] using both.kernel) best.field
  have kE : V.const (E ⊓ T) := Class.inf _ const kt
  have new := (IsNew.const kE).inf best.new
  refine ⟨T, A ⊔ A', _, kt, by rintro rfl; simp [rk_bot] at T0, On.indep_compl oN oT, On.indep_compl oA oT, On.indep_compl oE oT, f, le_sup_left, new,
    fun _ => inf_le_left, ?_, ?_, (best.share kE (inf_le_inf_right T sub)).mono fun y h => ?_⟩
  · refine (excess_sup_le₂ ..).trans (le_of_mul_le_mul_left ?_ (mul_pos e c0))
    rw [excess_self₃]; linarith [best.slope c0.le, mul_lt_mul_of_pos_left tiny unit]
  · refine (Points.defect_le p f best.field new best.new inf_le_right le_sup_right).trans (le_of_mul_le_mul_left ?_ (mul_pos Λ0 c0))
    linarith [best.defect, mul_le_mul_of_nonneg_left l₂ unit.le]
  · have a : exc (E ⊓ T) (A ⊔ A') ≤ exc E A * rk T := (excess_mono₃ le_rfl le_sup_left).trans (excess_inf_eq_mul_rk₂ oE oA oT).le
    have b : ε * c * (exc E A * rk T) ≤ ε * c * (exc N A * rk T) := by gcongr
    rw [Pi.inf_apply, Hulls.excess_self_inf₃, ec]
    linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ (1 + ε / 2) * c by positivity), mul_lt_mul_of_pos_left small unit, mul_pos d0 unit]

end SteinbergRankThree.Hodge.Variety
