import Gln.GaussianModel.MaassForms.Variety.Roof.ClassSubtraction

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Set

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X Y Z P B : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl} {ε δ v c C : ℝ} {φ ψ : ℝ → ℝ}

local notation "d" => Fintype.card ι

theorem HasResidualClass.after (h : HasResidualClass 𝓕 ε Z X v) (r : 𝓕.Roof δ (P * Z) Y) (p : 𝓕.Rational P) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) :
    HasResidualClass 𝓕 (ε + δ) Y (P * X) v := by
  refine HasResidualClass.trans (h.mp ?_) r (p.mul x) (p.mul z) y
  filter_upwards [lifts p, lifts z] with k p z ⟨S, s, h, l⟩
  exact ⟨S, s, by convert h.mul_right z.rational p.rational using 1 <;> rw [map_mul] <;> ac_rfl, l⟩

theorem exists_below (ξ : 𝓕.Cl) : ∃ C, ∀ᶠ k in 𝓕.slow, ∀ η, Nef η → η ≤ 𝓕.up k ξ → Below C η := by
  classical
  obtain ⟨C, l⟩ := Finite.exists_le fun i => 𝓕.degree i ξ
  refine ⟨C, ?_⟩
  filter_upwards [eventually_all.2 𝓕.up_ruling, eventually_all.2 fun i : ι => inter_up ((ξ : 𝓕.Chow) * ∏ j ∈ {i}ᶜ, (𝓕.ruling j : 𝓕.Chow))] with k r u η n h
  exact ⟨n, fun i => (degree_mono i h).trans (le_of_eq_of_le (by simpa [degree_apply, r] using u i) (l i))⟩

theorem eventually_euler (h : ∀ t, HasDerivAt φ (ψ t) t) (c : Continuous ψ) (e : 0 < ε) :
    ∀ᶠ s in 𝓝[>] 0, ∀ t ∈ Icc (0 : ℝ) 1, φ (t + s) ≤ φ t + s * (ψ t + ε) := by
  obtain ⟨δ, p, u⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := 0) (b := 2)).uniformContinuousOn_of_continuous c.continuousOn) ε e
  filter_upwards [Ioo_mem_nhdsGT p, Ioo_mem_nhdsGT one_pos] with s ⟨s0, _⟩ ⟨_, _⟩ t ⟨_, _⟩
  obtain ⟨x, ⟨_, _⟩, m⟩ := exists_hasDerivAt_eq_slope φ ψ (lt_add_of_pos_right t s0) (HasDerivAt.continuousOn fun x _ => h x) fun x _ => h x
  have := lt_of_abs_lt (u x ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩ (abs_lt.2 ⟨by linarith, by linarith⟩))
  rw [m, add_sub_cancel_left, sub_lt_iff_lt_add, div_lt_iff₀ s0] at this
  linarith

theorem flow (b : 𝓕.Rational B) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (der : ∀ t, HasDerivAt φ (ψ t) t) (cont : Continuous ψ)
    (pos : ∀ t ∈ Icc 0 1, 0 < φ t) (start : φ 0 ≤ power (𝓕.cls B)) (d0 : 0 < δ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ k in 𝓕.slow, ∀ ξ, Nef ξ → ξ ≤ 𝓕.up k (𝓕.cls B + t • (𝓕.cls Y - 𝓕.cls X) + δ • 𝓕.rulings) → φ t ≤ power ξ →
      ψ t + δ ≤ d * along ξ (𝓕.up k (𝓕.cls Y - 𝓕.cls X))) : HasResidualClass 𝓕 δ (Y * B) X (φ 1) := by
  obtain ⟨v, v0, low⟩ := isCompact_Icc.exists_forall_le' (HasDerivAt.continuousOn fun t _ => der t) pos
  obtain ⟨C, below⟩ := exists_below (𝓕.cls B + 𝓕.cls Y + δ • 𝓕.rulings)
  have e0 : 0 < δ / 3 := by positivity
  obtain ⟨M, m0, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i =>
    (eventually_ge_atTop (𝓕.deg X i)).and (eventually_ge_atTop (𝓕.deg Y i)))).exists
  have lim {M : ℝ} (p : 0 < M) : Tendsto (fun N : ℕ => M / N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat M, (eventually_gt_atTop 0).mono fun _ _ => mem_Ioi.2 (by positivity)⟩
  obtain ⟨N, n0, euler, sub, ⟨s0, s1⟩, small⟩ := ((eventually_gt_atTop 0).and (((lim one_pos).eventually (eventually_euler der cont e0)).and
    ((lim m0).eventually ((eventually_subtracts ι (C + 1) v0 (div_pos e0 m0)).and (Eventually.and (Ioc_mem_nhdsGT one_pos)
      (show ∀ᶠ s in 𝓝[>] 0, d * d * s * M * bound ι C < δ / 3 from small_lt (by simpa))))))).exists
  have slow := tendsto_smul_slow 𝓕 n0
  let P (j : ℕ) (𝓖 : Varieties Ω ι) (k : I → ℕ) := ∃ Z, 𝓖.Rational Z ∧
    𝓖.Roof (j / N * (δ / 3)) (bundle k X ^ j * Z) (bundle k Y ^ j * bundle k B ^ N) ∧ φ (j / N) ≤ power (𝓖.cls Z)
  suffices ∀ j ≤ N, ∃ᶠ k in 𝓕.slow, P j (𝓕.scale (N • k)) k from
    slow.frequently ((this N le_rfl).mono fun k ⟨Z, z, r, l⟩ => by
      rw [div_self (by positivity)] at r l
      exact ⟨Z, z, by simpa only [map_mul, bundle_smul] using r.mono (by linarith), l⟩)
  intro j l
  induction j with
  | zero =>
    refine Eventually.frequently ?_
    filter_upwards [slow.eventually (lifts b), slow.eventually (lift_power (𝓕.cls B))] with k b e
    exact ⟨_, b.rational, by simpa only [bundle_smul, pow_zero, one_mul] using ((Incl.refl b.even.over).roof_zero_of_incl b.rational).mono (by simp),
      by rw [b.cls, e]; simpa⟩
  | succ j i =>
    have t : (j / N : ℝ) ∈ Icc 0 1 := ⟨by positivity, div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩
    refine frequently_scale_smul (P (j + 1)) n0 ((i (by omega)).mp ?_)
    have le : 𝓕.cls B + (j / N : ℝ) • (𝓕.cls Y - 𝓕.cls X) + δ • 𝓕.rulings ≤ 𝓕.cls B + 𝓕.cls Y + δ • 𝓕.rulings := by
      gcongr _ + ?_ + _
      exact (smul_le_smul_of_nonneg_left (sub_le_self _ (Nef.cls X).nonneg) t.1).trans (smul_le_of_le_one_left (Nef.cls Y).nonneg t.2)
    filter_upwards [roots b n0, roots x n0, roots y n0, slow.eventually (below.and ((h _ t).and ((up_mono le).and (lift_rulings 𝓕))))]
      with k ⟨b, cb⟩ ⟨x, cx⟩ ⟨y, cy⟩ ⟨below, h, le, o⟩ ⟨Z, z, r, p⟩
    have ry := (y.rational.pow j).mul (b.rational.pow N)
    have lz : (𝓕.scale (N • k)).cls Z ≤ 𝓕.up (N • k) (𝓕.cls B + (j / N : ℝ) • (𝓕.cls Y - 𝓕.cls X) + δ • 𝓕.rulings) := by
      have := (r.mono (δ := δ) (by grw [t.2]; linarith)).cls_le ((x.over.pow j).mul z.over)
      rw [cls_mul (x.rational.pow j) z, cls_mul (y.rational.pow j) (b.rational.pow N), cls_pow x.rational, cls_pow y.rational, cls_pow b.rational,
        cx, cy, cb, smul_inv_smul₀ (by positivity), ← le_sub_iff_add_le'] at this
      exact this.trans_eq (by simp only [map_add, map_sub, map_smul, o]; module)
    have bz := below _ (.cls Z) (lz.trans le)
    have bx := below_cls (C := M / N) x.rational fun i => by grw [x.deg_eq, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, (big i).1]
    have bY := below_cls (C := M / N) y.rational fun i => by grw [y.deg_eq, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, (big i).2]
    have step := sub (z.mul y.rational) x.rational
    rw [cls_mul z y.rational] at step
    refine Frequently.mono (((step ((bz.add bY).mono (by linarith)) (((low _ t).trans p).trans (power_mono bz.nef (bz.add bY).nef
      (le_add_of_nonneg_right bY.nef.nonneg))) bx).after (mul_assoc _ Z _ ▸ r.mul_right ry y.rational) (x.rational.pow j) x.rational
      (ry.mul y.rational) (z.mul y.rational)).mono (δ := (j + 1 : ℕ) / N * (δ / 3)) (w := φ ((j + 1 : ℕ) / N))
      (le_of_eq (by push_cast; field_simp; ring)) ?_) fun l ⟨S, s, r, p⟩ => ⟨S, s, ?_, p⟩
    · have a := (power_add_mem bz.nef bY.nef).1
      have b := bz.along_add_le bY bx s0 s1 s0
      have c := h _ (.cls Z) lz p
      have ex := congrArg (along ((𝓕.scale (N • k)).cls Z)) cx
      have ey := congrArg (along ((𝓕.scale (N • k)).cls Z)) cy
      simp only [map_sub, map_smul, smul_eq_mul] at c ex ey
      rw [Nat.cast_succ, add_div, div_mul_div_cancel₀ m0.ne']
      linear_combination euler _ t + p + a + (d : ℝ) * b + (N : ℝ)⁻¹ * (c + small) + d * (ex - ey)
    · rw [mul_right_comm (_ ^ j), ← pow_succ, ← pow_succ] at r
      simpa only [bundle_mul, map_mul, map_pow] using r

end Maass.Roofs
