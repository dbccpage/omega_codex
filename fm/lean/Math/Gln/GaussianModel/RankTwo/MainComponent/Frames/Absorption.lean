import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Defs
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.NarrowBases
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.HullHomogeneity
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

noncomputable section
namespace RankTwoForms.Component.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Heights Set

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {γ ε : ℝ}

theorem continuous_div_ratio (m : Member) : Continuous fun u => m * (ratio u)⁻¹ := continuous_induced_rng.2 <| .prodMk (continuous_const (y := m.g * 1⁻¹)) <|
  continuous_pi fun i => by fin_cases i <;> simp [ratio] <;> fun_prop

theorem eventually_hull_le (s : Multiset Member) (v : MainLog) (p : 0 < γ) : ∀ᶠ u in 𝓝 v, ∀ M : Sys Ω, M.Over S.const ⊤ → ∀ Λ ≥ 0,
    (M * S.prod (s.map (· * (ratio u)⁻¹))).hull S.const Λ ≤ (M * S.prod (s.map (· * (ratio v)⁻¹))).hull S.const Λ + γ * Λ := by
  induction s using Multiset.induction generalizing γ with
  | empty => exact .of_forall fun _ _ _ _ _ => le_add_of_nonneg_right (by positivity)
  | cons m s k =>
    filter_upwards [k (half_pos p), Metric.tendsto_nhds.1 ((S.continuous_member.comp (continuous_div_ratio m)).tendsto v) (γ / 4) (by positivity)]
      with u k (d : dist (S.member (m * (ratio u)⁻¹)) (S.member (m * (ratio v)⁻¹)) < _) M o Λ l
    have a := k _ (o.mul (S.over_sys (m * (ratio u)⁻¹))) Λ l
    have b := Varieties.Stable.abs_hull_sub_le (A := S.member (m * (ratio v)⁻¹)) (A' := S.member (m * (ratio u)⁻¹)) (Class.top _)
      (o.mul (S.over_prod (s.map (· * (ratio v)⁻¹)))) l
    rw [← Sys.rank_sys, ← Members.sys, ← Members.sys, S.rank_sys, top_inf_eq, top_inf_eq, dist_comm, mul_left_comm _ M, mul_left_comm _ M] at b
    grw [← le_abs_self, d.le] at b
    simp only [Multiset.map_cons, S.prod_cons, mul_assoc] at a ⊢; linarith

theorem eventually_stage_hull_le (D : ℝ) (p : 0 < γ) (g1 : γ ≤ 1) : ∃ C : ℝ, ∀ (R s), (∀ i, Member.degree s i ≤ D) → ∀ᶠ x in stages S,
    0 < x.κ ∧ x.O.Over S.const ⊤ ∧ x.δ ∈ Ioo 0 γ ∧ ∀ m k : ℕ, (m : ℝ) * x.δ ∈ Icc C R → (k : ℝ) * x.δ ∈ Icc C R → ∀ Λ ≥ 0,
      (x.base S * S.prod (blocks x.δ x.r m k) * S.prod s).hull S.const (Λ * x.κ) ≤ (m * x.δ * (k * x.δ) + 3 * γ * Λ) * x.κ := by
  classical
  obtain ⟨d, d0, drop⟩ := Bases.hull_mul_le_hull S.variety p
  have y0 : 0 < (|D| + 2) / d := by positivity
  refine ⟨5 / γ * ((|D| + 2) / d), fun R s deg => ?_⟩
  obtain ⟨η, η0, flat⟩ := Bases.hull_box S.variety p g1 y0 R
  obtain ⟨θ, box, (θ0 : 0 < θ)⟩ := ((S.eventually_isBox (a := 5 / γ * ((|D| + 2) / d)) η0 (by positivity) R).and self_mem_nhdsWithin).exists
  simp only [stages, eventually_bind, eventually_map, eventually_principal]
  filter_upwards [Ioo_mem_nhdsGT one_pos] with w ⟨w0, w1⟩
  filter_upwards [Ioo_mem_nhdsGT p] with ε ⟨_, e⟩ σ _
  filter_upwards [Ioo_mem_nhdsGT one_pos] with z ⟨_, z1⟩
  filter_upwards [Ioo_mem_nhdsGT p, Ioo_mem_nhdsGT θ0] with δ mem ⟨δ0, δ1⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_id.const_div_atTop δ).eventually_le_const (mul_pos θ0 δ0)] with r r1 (r2 : δ / r ≤ _)
  let Z := S.prod (blocks δ r ⌊w / δ⌋₊ ⌊w / δ⌋₊ + s)
  filter_upwards [eventually_ge_atTop (Finset.image₂ (fun m k => Z * S.prod (blocks δ r m k)) (.Iic ⌊R / δ⌋₊) (.Iic ⌊R / δ⌋₊))] with t sub ⟨O, κ⟩ base
  refine ⟨base.pos, base.over, mem, fun m k x y Λ l => (div_le_iff₀ base.pos).1 ?_⟩
  have q : 0 < δ / r := by positivity
  have h₁ := base.upper (a := fun _ => 1) (sub (Finset.mem_image₂_of_mem (Finset.mem_Iic.2 (Nat.le_floor ((le_div_iff₀ δ0).2 x.2)))
    (Finset.mem_Iic.2 (Nat.le_floor ((le_div_iff₀ δ0).2 y.2))))) ((S.over_prod _).mul (S.over_prod _)) (fun _ => z1.le) l
  have h₂ := drop (Z := Z) (a := fun _ => (|D| + 2) / d) (b := fun _ => 1) (S.over_prod (blocks δ r m k)) (S.over_prod _)
    (fun _ => ⟨one_pos, by rw [mul_div_cancel₀ _ d0.ne']; linarith [abs_nonneg D]⟩) (fun i Λ l => (S.tilt_prod _ i l).trans <| by
      have n := (le_div_iff₀ δ0).1 (Nat.floor_le (div_pos w0 δ0).le)
      have := mul_le_mul_of_nonneg_left (div_le_self δ0.le r1) (Nat.cast_nonneg ⌊w / δ⌋₊)
      grw [mul_div_cancel₀ _ d0.ne', Member.degree_add, deg]
      fin_cases i <;> simp [blocks, δ0, q] <;> linarith [le_abs_self D]) l
  have h₃ := le_of_abs_le <| flat _ _ (box (skew δ r) (skew δ r).mirror (by simp [GenericSurface.AreSmallAndSkew, δ0, q, δ1.le, r2]) ![m, k] (by simpa [δ0] using ⟨x, y⟩))
    (by simpa [δ0] using ⟨x, y⟩) Λ l
  grw [min_le_left] at h₃
  rw [show ∏ i, S.sys (![skew δ r, (skew δ r).mirror] i) ^ ![m, k] i = S.prod (blocks δ r m k) by simp [blocks]] at h₃
  simp [δ0] at h₁ h₂ h₃
  rw [mul_right_comm, Stage.base, mul_assoc O, ← S.prod_add, mul_assoc O]
  exact h₁.trans (by nlinarith)

theorem eventually_absorbs (s : Multiset Member) (c : ℝ) (e : 0 < ε) : ∃ C > (0 : ℝ), ∀ a ≥ C, ∀ b ≥ C, ∀ᶠ x in stages S, ∀ u : MainLog, ‖u‖ ≤ c →
    ∃ m k : ℕ, a ≤ k * x.δ ∧ b ≤ m * (x.δ * u.1.exp) ∧ (x.base S * S.prod (blocks x.δ x.r m k + s.map (· * (ratio u)⁻¹))).hull S.const
      (a * b / ε * (x.κ / u.1.exp)) ≤ a * b * (1 + ε) * (x.κ / u.1.exp) := by
  obtain ⟨γ, small, p, g1⟩ := ((((by fun_prop : ContinuousAt (fun γ => (1 + γ) ^ 2 + 4 * γ / ε) 0).eventually_lt_const (u := 1 + ε)
    (by simpa)).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨C, h⟩ := eventually_stage_hull_le S (Member.total s * c.exp) p g1.le
  refine ⟨max C 1 * (|c| + 1).exp, by positivity, fun a ha b hb => ?_⟩
  have a1 : max C 1 ≤ a := ha.le.trans' (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have a0 : 0 < a := a1.trans_lt' (by positivity)
  have b0 : 0 < b := hb.le.trans_lt' (by positivity)
  simp only [← mem_closedBall_zero_iff]
  refine (eventually_prod_principal_iff (p := fun x : Stage Ω × MainLog => ∃ m k : ℕ, a ≤ k * x.1.δ ∧ b ≤ m * (x.1.δ * x.2.1.exp) ∧
    (x.1.base S * S.prod (blocks x.1.δ x.1.r m k + s.map (· * (ratio x.2)⁻¹))).hull S.const (a * b / ε * (x.1.κ / x.2.1.exp)) ≤
      a * b * (1 + ε) * (x.1.κ / x.2.1.exp)) (s := Metric.closedBall 0 c)).1 <| prod_mono_right _ principal_le_nhdsSet <| 
        (isCompact_closedBall ..).mem_prod_nhdsSet_of_forall fun v hv => ?_
  replace hv := abs_le.1 ((norm_fst_le v).trans (mem_closedBall_zero_iff.1 hv))
  have h := h (a + b * (1 - v.1).exp + 1) (s.map (· * (ratio v)⁻¹)) fun i => by
    rw [Member.degree_mul]
    refine mul_le_mul (Member.degree_le_total ..) ?_ (Member.pos ..).le (Member.total_nonneg _)
    fin_cases i <;> simp [ratio, Real.exp_pos, ← Real.exp_neg] <;> linarith [hv.1, hv.2]
  filter_upwards [h.prod_mk ((eventually_hull_le S s v p).and ((continuous_fst.tendsto v).eventually (Ioo_mem_nhds (sub_one_lt v.1) (lt_add_one v.1))))]
  rintro ⟨x, u⟩ ⟨⟨κ0, o, ⟨δ0, δ1⟩, h⟩, near, u1, u2⟩
  have up {a : ℝ} (l : max C 1 ≤ a) : ∃ k : ℕ, a ≤ k * x.δ ∧ C ≤ k * x.δ ∧ k * x.δ ≤ a + 1 ∧ k * x.δ ≤ (1 + γ) * a := by
    obtain ⟨l, l'⟩ := max_le_iff.1 l
    have lo := (div_le_iff₀ δ0).1 (Nat.le_ceil (a / x.δ))
    have hi := (lt_div_iff₀ δ0).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity : 0 ≤ a / x.δ)))
    exact ⟨_, lo, l.trans lo, by linarith, by nlinarith⟩
  obtain ⟨k, k1, k2, k3, k4⟩ := up a1
  obtain ⟨m, m1, m2, m3, m4⟩ := up (a := b / u.1.exp) ((le_div_iff₀ u.1.exp_pos).2 (hb.le.trans' (by gcongr; linarith [hv.2, le_abs_self c])))
  have : b / u.1.exp ≤ b * (1 - v.1).exp := by rw [div_eq_mul_inv, ← Real.exp_neg]; gcongr; linarith
  have : 0 < b / u.1.exp := by positivity
  refine ⟨m, k, k1, by rwa [← mul_assoc, ← div_le_iff₀ u.1.exp_pos], ?_⟩
  dsimp only at h near ⊢
  grw [S.prod_add, ← mul_assoc (x.base S), near (x.base S * S.prod (blocks x.δ x.r m k)) ((o.mul (S.over_prod _)).mul (S.over_prod _)) _ (by positivity), ← small, ← mul_comm_div,
    h m k ⟨m2, by linarith⟩ ⟨k2, by linarith⟩ _ (by positivity), m4, k4]
  apply le_of_eq; ring

end RankTwoForms.Component.Frames
