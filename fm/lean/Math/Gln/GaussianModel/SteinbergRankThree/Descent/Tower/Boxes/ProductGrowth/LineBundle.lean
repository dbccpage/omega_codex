import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.ProductGrowth.HighMultiplicities
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Ideal.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.ProportionalVolumes
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Ruling

namespace SteinbergRankThree.Descent.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Compare
variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {X : Sys B.Ω} {ε : ℝ}

theorem exists_thin {T α C} (f : B.v.tower.Fits T α) (le : C ≤ T.space) (c : B.v.const C) (half : exc T.space (T.K B.v.pt α) ≤ 2 * exc C (T.K B.v.pt α)) :
    letI X := sys C (T.K B.v.pt α)
    ∃ Y, Thin B Y T.width (B.S.bound * α.peak) ∧ X.IsSub B.V.const Y ∧ Y.rank ≤ 2 * X.rank ∧ B.V.cls X ≤ (2 : ℝ) • B.V.cls Y ∧
      ∀ i, R.N i ⬝ B.V.cls Y ≤ R.N i ⬝ B.V.cls X := by
  obtain ⟨n, k, p⟩ := Sys.over_sys.1 (B.v.over_pad f.mem f.fits f.ne_zero)
  obtain ⟨D, d, le', apart, span, -⟩ := B.V.polarised_const_rich.exists_compl_in (B.V.polarised_const_rich.swaps_iff_le_exchangeable.1 B.V.swaps (Class.sup _ (B.V.le c) k)) n
  have rank : exc (C ⊔ D) (T.K B.v.pt α) = exc T.space (T.K B.v.pt α) := by
    have : C ⊔ D ⊔ T.K B.v.pt α = T.space ⊔ T.K B.v.pt α := by
      refine le_antisymm (by gcongr; exact sup_le le le') (sup_le ?_ le_sup_right)
      grw [← span, inf_le_left, sup_right_comm]
    simp only [exc, this]
  have kernel : (C ⊔ D) ⊓ T.K B.v.pt α = C ⊓ T.K B.v.pt α := by
    nth_rw 1 [← inf_eq_right.2 (le_sup_right (a := C) (b := T.K _ α)), ← inf_assoc, sup_inf_assoc_of_le _ le_sup_left, inf_comm D, apart, sup_bot_eq]
  have y : Thin B (sys (C ⊔ D) (T.K B.v.pt α)) T.width (B.S.bound * α.peak) :=
    ⟨Unit, inferInstance, fun _ => T, fun _ => α, ⟨fun _ => f.mem, fun _ => f.fits, fun _ => f.fixes, fun _ => f.ne_zero⟩, by simp, by simp, by
      rw [Fintype.prod_unique]; exact ⟨Sys.isSub_sys (Class.sup _ c d) (sup_le le le') _, by simpa [Surface.Var.pad]⟩⟩
  have sub := Sys.isSub_sys (k := B.V.const) (N := C ⊔ D) c le_sup_left (T.K B.v.pt α)
  have x := y.finite.of_isSub sub (by rw [Sys.rank_sys]; linarith)
  refine ⟨_, y, sub, by simpa [rank], fun Z => ?_, fun i => ?_⟩
  · have := chern_add_le y.finite c le_sup_left Z
    simp only [chern, add_dot, smul_dot, Sys.rank_sys, rank] at this ⊢
    grw [← le_add_of_nonneg_right (mul_nonneg (exc_nonneg _ _) (cls_dot_nonneg _ Z))] at this
    exact le_of_mul_le_mul_left (by linear_combination 2 * this + mul_le_mul_of_nonneg_right half (cls_dot_nonneg (V := B.V) (sys C (T.K B.v.pt α)) Z)) p
  · have := R.ht (1 - i) y.finite
    simp only [kernel, R.ht _ x, sub_sub_cancel, chern, dot_smul] at this
    refine le_of_mul_le_mul_left (this ▸ ?_) y.finite.over.pos
    exact mul_le_mul_of_nonneg_right sub.rank_le ((R.isNull i).nef.dot_nonneg (nef_cls _))

theorem dot_flow (x : B.V.Finite X) (i s) : R.N i ⬝ B.V.cls (R.flow.sys s X) = Real.exp s * (R.N i ⬝ B.V.cls X) := by
  have := R.flow.dot_cl (s := s) (R.N i) (B.V.cls X)
  rw [(R.isNull i).scales, smul_dot, sq, mul_assoc, ← R.flow.cls_sys x] at this
  exact mul_left_cancel₀ (Real.exp_ne_zero s) this

theorem sq_le_of_skew {ξ : B.SurfaceClass} {a} {s C t : ℝ} (n : Nef ξ) (p : 0 < s) (small : R.N a ⬝ ξ ≤ C * s * t) (large : R.N (1 - a) ⬝ ξ ≤ C * t) :
    ξ ⬝ ξ ≤ 2 * s * (C * t) ^ 2 := by
  have h := (R.isNull a).nef.add ((R.isNull (1 - a)).nef.smul p.le)
  have e : (R.N a + s • R.N (1 - a)) ⬝ (R.N a + s • R.N (1 - a)) = 2 * s := by
    fin_cases a <;> simp [(R.isNull _).null, R.N_dot, dot_comm (R.N 1) (R.N 0), two_mul]
  have := (h.timelike (e ▸ by positivity)).index ξ |>.trans <|
    pow_le_pow_left₀ (b := 2 * s * (C * t)) (h.dot_nonneg n) (by rw [add_dot, smul_dot]; linear_combination small + s * large) 2
  rw [e] at this
  exact le_of_mul_le_mul_left (by linear_combination this / 2) p

theorem exists_skew (a) {s η : ℝ} (p : 0 < s) (l : s ≤ 1) (n : 0 < η) :
    ∃ Z, Thin B Z 2 η ∧ R.N a ⬝ B.V.cls Z ≤ 2 * s ∧ s / 4 ≤ B.V.cls Z ⬝ B.V.cls Z := by
  have null := R.isNull a
  obtain ⟨ε, e, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <| show ∀ᶠ ξ in 𝓝 (R.N a + s • B.H), R.N a ⬝ ξ < 2 * s ∧ s < ξ ⬝ ξ from
    .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [null.null, dot_comm _ B.H, null.degree, p]))
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [null.null, dot_comm _ B.H, null.degree]; positivity))
  obtain ⟨T, m, w, C, le, c, h⟩ := R.exists_ideal a p (lt_min e one_half_pos) one_pos
  obtain ⟨α, ⟨share, cls, -⟩, f, thin⟩ := (h.and (((B.v.tower.thin_fits m).filter_mono Level.thin_bot.ge).and ((tendsto_peak_thin.const_mul B.S.bound).eventually_le_const (u := η) (by simpa)))).exists
  obtain ⟨skew, big⟩ := near (mem_closedBall_iff_norm.2 (cls.trans (min_le_left ..)))
  obtain ⟨Z, z, -, -, half, deg⟩ := exists_thin R f le c (by nlinarith [min_le_right ε (1 / 2), exc_nonneg T.space (T.K B.v.pt α)])
  refine ⟨Z, z.mono (by linarith) thin, (deg a).trans skew.le, ?_⟩
  have a := half Z; have b := (nef_cls (sys C (T.K B.v.pt α))).dot_le half
  rw [smul_dot] at a; rw [dot_smul] at b
  linarith

theorem exists_line (a) (e : 0 < ε) : ∃ Z, B.V.Finite Z ∧ 0 < B.V.cls Z ⬝ B.V.cls Z ∧ R.N a ⬝ B.V.cls Z ≤ ε ∧ ∃ γ > 0, ∀ Y, Thin B Y 10 γ → R.N a ⬝ B.V.cls Y ≤ γ →
    ∀ {u : ℕ → ℕ} (top : Tendsto u (hyperfilter ℕ) atTop), ∀ m > (0 : ℕ), ∀ Λ ≥ 0,
      (scaled B top).hull (fun n => (Z ^ m) ^ u n * R.flow.sys (Real.log (u n)) (Y ^ m)) Λ ≤ (1 + ε) * (B.V.cls (Z ^ m) ⬝ B.V.cls (Z ^ m)) := by
  obtain ⟨C, c0, bound⟩ := exists_dot_le B (R.N (1 - a))
  obtain ⟨D, d⟩ : ∃ D, D = 16 * C + 5 := ⟨_, rfl⟩
  obtain ⟨A, a0, large⟩ : ∃ A > 0, ε * A = 4 * (29 * D ^ 2 + 644) := ⟨_, by positivity, mul_div_cancel₀ _ e.ne'⟩
  obtain ⟨x, x0, s1, skew⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat A).eventually_le_const one_pos).and
    ((tendsto_const_div_atTop_nhds_zero_nat (2 * A ^ 2)).eventually_le_const e))).exists
  have x1 : (1 : ℝ) ≤ x := mod_cast x0
  obtain ⟨s, s0, rfl⟩ : ∃ s > 0, s * x = A := ⟨A / x, by positivity, by field⟩
  rw [mul_div_cancel_right₀ _ (by positivity)] at s1
  have s2 : s ^ 2 ≤ 1 := pow_le_one₀ s0.le s1
  obtain ⟨Z, z, deg, vol⟩ := exists_skew R a (η := s ^ 2 / x) (by positivity) s2 (by positivity)
  have fin := z.finite
  have v0 := vol.trans_lt' (show 0 < s ^ 2 / 4 by positivity)
  refine ⟨Z ^ x, fin.pow x, by simp only [cls_pow fin, dot_smul, smul_dot]; positivity, ?_, s ^ 2, by positivity, fun Y y low u top m m0 Λ l => ?_⟩
  · grw [cls_pow fin, dot_smul, deg, ← skew]; exact le_of_eq (by field)
  have fm := (fin.pow x).pow m
  have ym := y.finite.pow m
  have v : B.V.cls ((Z ^ x) ^ m) ⬝ B.V.cls ((Z ^ x) ^ m) = (x * m) ^ 2 * (B.V.cls Z ⬝ B.V.cls Z) := by
    simp only [← pow_mul, cls_pow fin, dot_smul, smul_dot]; push_cast; ring
  have p : 0 < B.V.cls ((Z ^ x) ^ m) ⬝ B.V.cls ((Z ^ x) ^ m) := v ▸ by positivity
  refine (hull_le (η := 2 * s ^ 2 * m) (w := 14 * x * m - 2 * s ^ 2 * m) (L := 28 / s) (b := x * (s * D * m) ^ 2) (by positivity) p
    ((one_le_div s0).2 (by linarith)) l ?_ ?_ ?_).trans ?_
  · grw [v, ← vol]; exact le_of_eq (by field)
  · exact ((hull_powers top fm p.le).trans (min_self _)).ge.trans
      (Family.hull_le_mul (.of_forall fun _ => (fm.pow _).over) (.of_forall fun _ => R.flow.over_sys ym.over _) p.le)
  · filter_upwards [scaled_unit (B := B) top, top.eventually_gt_atTop 0] with n unit u0
    have exp := Real.exp_log (x := u n) (mod_cast u0)
    have fy := R.flow.finite_sys ym (Real.log (u n))
    have dot (i) := dot_flow R ym i (Real.log (u n))
    rw [unit]
    constructor
    · refine ((((z.pow x).pow m).pow _).mul ((y.pow m).flow _ _)).mono ?_ (le_of_eq ?_) <;> rw [exp]
      · linear_combination (m * u n : ℝ) * (12 * x1 + 2 * s2)
      · field
    have nef := (Nef.smul (V := B.V) B.v.tower.nef_H (t := 2 * s ^ 2 * m * u n) (by positivity)).add (nef_cls (R.flow.sys (Real.log (u n)) (Y ^ m)))
    have unit (i) : R.N i ⬝ B.v.tower.H = 1 := (dot_comm ..).trans (R.isNull i).degree
    have sq := sq_le_of_skew R (a := a) (s := s ^ 2) (C := D) (t := m * u n) (((nef_cls Z).smul (t := m * u n) (by positivity)).add nef) (by positivity)
      (by simp only [dot_add, dot_smul, dot, exp, cls_pow y.finite, unit, d]; linear_combination (m * u n : ℝ) * (deg + low + 16 * s ^ 2 * c0))
      (by simp only [dot_add, dot_smul, dot, exp, cls_pow y.finite, unit, d]
          linear_combination (m * u n : ℝ) * (bound (z.mono le_rfl ((div_le_self (sq_nonneg s) x1).trans s2)) (R.isNull _).nef +
            bound (y.mono le_rfl s2) (R.isNull _).nef + 5 * s2 + 3 * sq_nonneg s))
    rw [cls_mul (fm.pow _) fy, add_left_comm, v]
    simp only [← pow_mul, cls_pow fin, Nat.cast_mul]
    have key {ξ : B.SurfaceClass} {t c : ℝ} (n : Nef ξ) (h : (t • B.V.cls Z + ξ) ⬝ (t • B.V.cls Z + ξ) ≤ c) :
        ((x * t) • B.V.cls Z + ξ) ⬝ ((x * t) • B.V.cls Z + ξ) ≤ (x * t) ^ 2 * (B.V.cls Z ⬝ B.V.cls Z) + x * c := by
      simp only [dot_add, add_dot, dot_smul, smul_dot] at h ⊢
      linear_combination (x : ℝ) * h + mul_le_mul_of_nonneg_right x1 (n.dot_nonneg n) + x * t ^ 2 * v0.le
    rw [mul_assoc (x : ℝ)]
    exact (key nef sq).trans_eq (by ring)
  · rw [v, show (28 / s + 1) * (x * (s * D * m) ^ 2) = (28 + s) * s * x * (D * m) ^ 2 by field]
    linear_combination ε * (x * m) ^ 2 * vol + s * x * m ^ 2 * ((D ^ 2 + 644) * s1 - large / 4)

end SteinbergRankThree.Descent.Count
