import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests
import Gln.GaussianModel.RankTwo.Square.Margins.Basic
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.Basic

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {ψ : Posn → ℝ} {u : Posn} {ℓ θ ε : ℝ}

theorem Factor.taylor_K (F : Q.Factor) (q : Profile ψ) (wide : mass ψ + ℓ * ℓ ≤ F.width) (p : 0 < ℓ) (e : ∀ σ ∈ boxAt u ℓ, ψ σ = exp (-σ.1))
    (small : sideOf ℓ + ℓ * exp u.1 ≤ ε) (one : ε ≤ 1) (d : 0 < θ) :
    F.width * Q.taylor θ u (fun _ => F.K ψ) (fun t => F.K (strip t ℓ ℓ)) - ℓ * ℓ * max (1 - 1 / θ) 0 ∈ Icc 0 (ℓ * ℓ * ε) := by
  refine isClosed_Icc.mem_of_tendsto ((((IsFn.const (P := ⊤) trivial).tendsto_huge (.K_strip (P := ⊤) F ℓ p.le) d u).const_mul _).sub_const _) ?_
  obtain ⟨R, _, near⟩ := q.exists_bound
  have w := F.width_pos
  filter_upwards [Q.eventually_unit, Q.hugeFor_le_large (Q.tendsto_log_large.eventually_ge_atTop (R + |u.1| + sideOf ℓ)),
    (Q.tendsto_leg u).eventually ((profile_strip (ξ := 0) (ℓ := ℓ) p.le).eventually_disjoint q)] with x o (big : _ ≤ log _) apart
  have lp := log_prime_pos x.1
  have φ := profile_strip (ξ := u + x.1.frob) (ℓ := ℓ) p.le
  rw [shift_strip, zero_add, inf_comm] at apart
  constructor
  · have h := Crossings.length F (a := θ * Q.unit x) o .zero q φ (openProfile_iff.1 (openProfile_strip p.le)).2.2.1 apart
      (by rwa [zero_add, mass_add q φ, mass_strip p.le]) le_rfl (by positivity)
    have c : cross x.1.frob ψ (strip (u + x.1.frob) ℓ ℓ) = mass (strip u ℓ ℓ) := integral_congr_ae <| .of_forall fun σ => by
      by_cases m : σ ∈ boxAt u ℓ
      · simp [strip_of_mem m, strip_of_mem (add_mem_boxAt.2 m), e σ m, lp.le, ← exp_add]
      · simp [strip_of_notMem m, strip_of_notMem (add_mem_boxAt.not.2 m)]
    rw [tsum_eq_single 1 fun n z => integral_eq_zero_of_ae <| .of_forall fun σ => by
      by_contra k
      have a := abs_lt.1 (σ.abs_fst_le.trans_lt (near σ (right_ne_zero_of_mul (left_ne_zero_of_mul k)))); have b := mem_of_strip (right_ne_zero_of_mul k)
      simp only [Prod.fst_add, Prod.smul_fst, zsmul_eq_mul, RayPrime.frob_fst] at b
      obtain l | l : (n : ℝ) ≤ 0 ∨ (2 : ℝ) ≤ n := by norm_cast; omega
      all_goals nlinarith [le_abs_self u.1, neg_abs_le u.1]] at h
    simp only [T_width, inf_top_eq, excTo_eq_reductionRankModulo, one_smul, c, mass_strip p.le, zero_add] at h
    rw [sub_nonneg, mul_max_of_nonneg _ _ (by positivity), mul_zero]
    refine max_le (le_of_mul_le_mul_left ?_ (mul_pos d o)) (mul_nonneg w.le (by simp))
    linear_combination h - Q.unit x * ℓ * ℓ * mul_inv_cancel₀ d.ne'
  have v := F.reductionRankModulo_strips (ξ := u) (t := u + x.1.frob) (ℓ := ℓ) (n := 1) (θ := ℓ + (1 - ε) / exp u.1) o (by simp) .zero p.le
    (le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 one) (exp_pos u.1).le))
  rw [min_eq_left (by simp [lp.le]), add_sub_cancel_left, div_mul_cancel₀ _ (exp_ne_zero u.1), zero_add, zero_add] at v
  have n : 0 ≤ ε := small.trans' (add_nonneg (sideOf_nonneg ℓ) (by positivity))
  have n' := sub_nonneg.2 one
  replace v := (Q.reductionRankModulo_mono x _ (F.K_anti (profile_strip (by positivity)) q fun σ => by
    rw [strip_apply]; split_ifs with m
    · rw [e σ (mem_boxAt.2 m)]; field_simp; rw [← exp_add]; linarith [add_one_le_exp (u.1 + -σ.1)]
    · exact q.nonneg σ) le_rfl).trans v.le
  obtain l | l := le_total θ (1 - ε)
  · grw [Q.reductionRankModulo_mono_depth _ _ l, v, ← le_max_right]; simp only [mul_zero, sub_zero]; positivity
  have k : (θ - (1 - ε)) / θ ≤ max (1 - 1 / θ) 0 + ε := by
    obtain k | k := le_total θ 1
    · grw [← le_max_right]; field_simp; nlinarith
    · grw [← le_max_left]; field_simp; nlinarith
  have r : F.width * exc (F.K ψ) (F.K (strip (u + x.1.frob) ℓ ℓ)) ≤ ℓ * ℓ := by grw [exc, rk_le_one (_ ⊔ _), F.width_mul_corank_kernel_le φ, mass_strip p.le]
  have l := sub_nonneg.2 l
  grw [Q.reductionRankModulo_le_add_depth _ _ n' d, v, abs_of_nonneg l]; linear_combination (θ - (1 - ε)) / θ * r + ℓ * ℓ * k

theorem Margin.taylor_D {a n β : ℝ} (m : Q.Margin ψ a a) {F G : Q.Factor} (s : Disjoint F.sites G.sites) (wF : F.width = n) (wG : G.width = n)
    (room : a + ℓ * ℓ ≤ n) (p : 0 < β) (le : β ≤ ℓ) (e : ∀ σ ∈ boxAt u ℓ, ψ σ = exp (-σ.1)) (small : sideOf ℓ + ℓ * exp u.1 ≤ min ε 1)
    (h₁ : exc (F.D G ψ) (F.K ψ ⊔ G.K (strip 0 β β)) ≤ ε * (ℓ / n) ^ 2 * (β * β)) (d : 0 < θ) :
    |Q.taylor θ u (fun _ => F.D G ψ) (fun t => F.K (strip t ℓ ℓ) ⊔ G.K (strip 0 β β)) - ℓ * ℓ / n * (β * β / n) * max (1 - 1 / θ) 0| ≤
      ℓ * ℓ / n * (β * β / n) * (ε + ε) := by
  have q := m.tame.profile; have α := profile_strip (ξ := 0) (ℓ := β) p.le; have pos := wF ▸ F.width_pos
  have off φ := On.compl (F.on_K φ) s.symm
  have c (X : L.Sub Unit) : Q.IsFn ⊤ fun _ => X := .const trivial
  have K := IsFn.K_strip (P := ⊤) F ℓ (p.le.trans le); have sq := mul_self_le_mul_self p.le le; have long := p.trans_le le
  have cork := G.corank_kernel_eq_mass_div_width α (by rw [mass_strip p.le]; linarith [m.mass_le, q.mass_nonneg])
  have h₂ := m.uniform (F := F) (G := G) (by linarith [mul_pos p p]) le_rfl s le_rfl 0 _ .zero α (by rw [mass_strip p.le, mass_zero]; linarith)
  simp only [Factor.T_width, Factor.K_zero, inf_top_eq, zero_add, zero_mul, abs_nonpos_iff, sub_eq_zero, pow_unit] at h₂
  rw [mass_strip p.le, wG] at h₂ cork
  have o := G.on_K (strip 0 β β); generalize G.K (strip 0 β β) = E, F.D G ψ = Γ at *
  have h₃ : exc (F.K ψ ⊔ E) (Γ ⊔ E) = exc Γ (F.K ψ ⊔ E) := by
    have := exc_pow_eq_rk_mul_one_sub (On.indep_compl o (off ψ)).symm
    rw [pow_unit, cork, ← mul_div_assoc, ← h₂, mul_div_cancel_left₀ _ pos.ne', exc, exc, sub_left_inj] at this
    rw [exc, exc, ← this]; congr 2; order
  have h₄ := (c (F.K ψ)).taylor_sup_pow (ξ := u) K d (c E) (fun _ => off _) (fun _ => off _) fun _ => o
  simp only [pow_unit, show grk (fun _ => E) = _ from tendsto_const_nhds.limUnder_eq, cork] at h₄
  have h₅ := F.taylor_K (u := u) q (by linarith [m.mass_le]) long e small (min_le_right ..) d
  have t (X Y : L.Sub Unit) := (c X).taylor_triangle (ξ := u) (c Y) d (K.sup (c E))
  simp only [Q.taylor_const d] at t
  have h₆ := (K.sup (c E)).taylor_sup_le (ξ := u) d Γ E
  rw [Q.taylor_of_le (A := fun _ => E) fun _ => le_sup_right] at h₆; rw [wF] at h₅
  have k := congr($(mul_inv_cancel₀ pos.ne') * (β * β / n) * Q.taylor θ u (fun _ => F.K ψ) fun t => F.K (strip t ℓ ℓ))
  have z : 0 ≤ ε := (le_min_iff.1 small).1.trans' (add_nonneg (sideOf_nonneg ℓ) (by positivity))
  rw [abs_le]; constructor
  · linear_combination t (F.K ψ ⊔ E) (Γ ⊔ E) + h₆ + h₃ + h₁ - h₄ + β * β / n ^ 2 * (h₅.1 + ℓ * ℓ * z) + k
  · linear_combination t Γ (F.K ψ ⊔ E) + h₁ + h₄ + β * β / n ^ 2 * (h₅.2 + ℓ * ℓ * min_le_left ε 1) - k

variable (Q)

structure IsPower (T : Set Site) (I : Set ℝ) (H τ ε : ℝ) (Z : Posn → L.Sub Unit) (Γ : L.Sub Unit) : Prop where
  countable : T.Countable
  on_Z (t) : On T (Z t)
  on_Γ : On T Γ
  neutral : Neutral Γ
  isFn : Q.IsFn₂ Z
  genericRank_lt_one : grk Z < 1
  powerBoundedAtBothEndsCost : BoundedAtBothEndsCost Θ.field ((1 - grk Z) * H) ((1 - grk Z) * H) Z
  taylor : ∀ u : Posn, u.1 ∈ I → ∀ θ > 0, |Q.taylor θ u (fun _ => Γ) Z - (1 - grk Z) * max (1 - τ / θ) 0| ≤ (1 - grk Z) * ε

variable [HasCopies L] [Q.Kernels] [Q.Margins]

theorem exists_power_one (lo hi : ℝ) : ∃ C > 0, ∀ ε > 0, ∀ V : Set Site, V.Countable → ∃ T Z Γ, Disjoint V T ∧ Q.IsPower T (Icc lo hi) C 1 ε Z Γ := by
  obtain ⟨ψ, a, m, e⟩ : ∃ ψ a, Q.Margin ψ a a ∧ ∀ σ : Posn, σ.1 ∈ Icc lo (hi + 1) → ψ σ = exp (-σ.1) := by
    let ρ : ContDiffBump (0 : ℝ) := ⟨|lo| + |hi| + 1, |lo| + |hi| + 2, by positivity, by simp⟩
    obtain ⟨M, g⟩ := exists_gentle (φ := fun σ => ρ σ * exp (-σ)) (R := ρ.rOut) (ρ.contDiff.mul (by fun_prop)) (fun _ => mul_nonneg ρ.nonneg (exp_pos _).le)
      fun σ n => le_of_not_ge fun l => left_ne_zero_of_mul n (ρ.zero_of_le_dist (by simpa))
    exact ⟨_, _, (Q.exists_margin _).choose_spec.2 g, fun σ m => by rw [ρ.one_of_mem_closedBall (by simp [ρ]; grind), one_mul]⟩
  have q := m.tame.profile
  obtain ⟨n, big⟩ := exists_nat_gt (a + 1)
  have pos : (0 : ℝ) < n := by linarith [m.mass_le, q.mass_nonneg]
  obtain ⟨D, d, tame⟩ := Kernels.strips (Q := Q)
  refine ⟨n * exp 1 + D, by positivity, fun ε p V c => ?_⟩
  obtain ⟨F, wF, f⟩ := Q.exists_factor_eq c (mod_cast pos : 0 < n)
  obtain ⟨G, wG, g⟩ := Q.exists_factor_eq (c.union F.countable) (mod_cast pos : 0 < n)
  obtain ⟨g, s⟩ := disjoint_union_left.1 g
  have off φ := On.compl (F.on_K φ) s.symm
  obtain ⟨ℓ, ⟨long, one⟩, small : _ ≤ _⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) <| nhdsWithin_le_nhds <|
    (Continuous.tendsto' (f := fun ℓ => sideOf ℓ + ℓ * exp hi) (by fun_prop) 0 0 (by simp)).eventually_le_const (lt_min (half_pos p) one_pos)).exists
  obtain ⟨δ, dp, values⟩ := G.raw.values (F.raw.alg_K _) (off ψ) (ε / 2 * (ℓ / n) ^ 2) (by positivity)
  obtain ⟨β, b, thin, le⟩ : ∃ β > 0, sideOf β ≤ δ ∧ β ≤ ℓ := ⟨_, lt_min (volOf_pos dp) long, (sideOf_le_iff dp.le).2 (min_le_left ..), min_le_right ..⟩
  have probe (F : Q.Factor) (w : F.width = n) {ℓ} (long : 0 < ℓ) (one : ℓ ≤ 1) t : 1 - rk (F.K (strip t ℓ ℓ)) = ℓ * ℓ / n ∧ Bdl (F.K (strip t ℓ ℓ)) ∧
      ht (F.K (strip t ℓ ℓ)) ≤ ℓ * ℓ / n * (n * exp 1 + D) * exp t.1 := by
    obtain ⟨k, E⟩ := tame t ℓ ℓ long.le one long.le
    refine ⟨?_, F.bundle_K k, ?_⟩
    · rw [F.corank_kernel_eq_mass_div_width k.profile, mass_strip long.le, w]; rw [mass_strip long.le]; linarith [m.mass_le, q.mass_nonneg, mul_self_le_mul_self long.le one]
    · grw [F.ht_K_le k, w, E, comass_strip_le long.le long.le, exp_add, exp_le_exp.2 (sideOf_le_one one)]; apply le_of_eq; field_simp
  choose rF bF hF using probe F wF long one
  obtain ⟨rG, bG, hG⟩ := probe G wG b (le.trans one) 0
  have r : 1 - grk (fun t => F.K (strip t ℓ ℓ) ⊔ G.K (strip 0 β β)) = ℓ * ℓ / n * (β * β / n) := by
    simp only [grk, (G.indep_K (off _) _).rk_sup, rF, rG]; rw [tendsto_const_nhds.limUnder_eq, sub_sub_cancel]
  have mem t := Θ.field.sup (F.K_mem (strip t ℓ ℓ)) (G.K_mem (strip 0 β β))
  have Z := (IsFn.K_strip (P := Θ.field) F ℓ long.le).sup (.const (G.K_mem (strip 0 β β)))
  refine ⟨F.sites ∪ G.sites, _, F.D G ψ, f.union_right g, F.countable.union G.countable, fun _ => Class.sup _ (On.inl (F.on_K _)) (On.inr (G.on_K _)),
    F.on_D G ψ, F.neutral_D G ψ, ⟨Z, mem⟩, sub_pos.1 (by rw [r]; positivity), .of_ht fun t => ⟨mem t, Bdl.sup (bF t) bG, ?_⟩, fun u i θ d => ?_⟩
  · grw [(G.indep_K (off _) _).ht_sup (bF t) bG, rF, rG, hF, hG, r, Prod.fst_zero, exp_zero]; linear_combination
  have h : exc (F.D G ψ) (G.K (strip 0 β β) ⊔ F.K ψ) ≤ _ := values _ (thin_strip b b thin ((le_sideOf β).trans thin)).raw
  rw [mass_comp_out, mass_strip b.le, sup_comm] at h; rw [r, ← add_halves ε]
  exact m.taylor_D s wF wG (by linear_combination big + mul_self_le_mul_self long.le one) b le
    (fun σ k => e σ ⟨i.1.trans k.1.1.le, k.1.2.le.trans (add_le_add i.2 (sideOf_le_one one))⟩) (small.trans' (by grw [i.2])) h d

theorem exists_power [Q.Reciprocity] (lo hi : ℝ) :
    ∃ C > 0, ∀ τ > 0, ∀ ε > 0, ∀ V : Set Site, V.Countable → ∃ T Z Γ, Disjoint V T ∧ Q.IsPower T (Icc lo hi) (C * τ) τ ε Z Γ := by
  refine (Q.exists_power_one lo hi).imp fun C => .imp_right fun h τ p ε e V c => ?_
  obtain ⟨T, Z, Γ, d, h⟩ := h ε e V c
  have r : grk (scale Θ (log τ, 0) (log τ, 0) Z) = grk Z := by simp only [grk, scale, add_sub_cancel_right, (Θ.tr _).rk_eq (h.isFn.mem _)]
  refine ⟨T, scale Θ (log τ, 0) (log τ, 0) Z, Γ, d, h.countable, fun _ => Θ.on_tr _ (h.isFn.mem _) (h.on_Z _), h.on_Γ, h.neutral,
    Reciprocity.isFn_scale _ _ h.isFn, r ▸ h.genericRank_lt_one, ?_, fun u i θ q => ?_⟩
  · convert h.powerBoundedAtBothEndsCost.scale h.isFn.mem (log τ, 0) (log τ, 0) using 1 <;> rw [r, exp_log p] <;> ring
  · have := Reciprocity.taylor_scale (log τ, 0) (log τ, 0) u (.const (Θ.neutral_mem h.neutral)) h.isFn (div_pos q p)
    rw [exp_log p, mul_div_cancel₀ _ p.ne', add_sub_cancel_right, show scale Θ _ _ (fun _ => Γ) = fun _ => Γ from funext fun _ => Θ.tr_neutral _ h.neutral] at this
    simpa only [this, r, one_div_div] using h.taylor u i _ (div_pos q p)

end RankTwoForms.Square
