import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.StarCount
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.WideVolume

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P ι J : Type} [MulAction G P] [Fintype ι] {S : Surface Ω G P}
  {v : S.Var} [v.Pointed] {A : Pair Ω G P} {c η ε Λ : ℝ} {k : G → ℝ} {l : Filter J} {α : ι → J → Profile G}

theorem expected_copies (m : ℕ) (s : ι → ℤˣ) (u : ι → G) :
    expected c k (η * m) (fun j : ι × Fin m => s j.1) (u ·.1) = m ^ 2 * expected c k η s u := by
  simp only [expected, Fintype.sum_prod_type, sum_const, nsmul_eq_mul, ← mul_sum, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

variable (v A c k) in
structure Pair.IsExact : Prop where
  mem : A.T ∈ v.frames
  const (s) : v.const (A.N s)
  expects : Expects c k fun _ _ r s u α I => ∃ x ∈ A.counts v.frames r s u α, x ∈ I

namespace Pair.IsExact

variable (h : A.IsExact v c k)
include h

theorem eventually_level (t : ∀ i, Tendsto (α i) l (⊥ : Level G).thin) (big : Fintype.card ι < η) (e : 0 < ε) (s : ι → ℤˣ) (u : ι → G) :
    ∀ᶠ j in l, ∀ Λ ≥ (η + Fintype.card ι * A.T.width) ^ 2, ∀ m : ℕ, 0 < m → ∃ᶠ p in v.variety.pads (η * m),
      |(∑ e : ℤˣ, (∏ i, A.share v (e * s i) (u i) (α i j)) ^ m * Power.level v.variety ((∏ i, A.sys v (e * s i) (u i) (α i j)) ^ m) m Λ p) / 2 -
        expected c k η s u| ≤ ε := by
  classical
  have pos : 0 < η := big.trans_le' (by positivity)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (η ^ 2 + 2)
  obtain ⟨T, mem, near⟩ := h.expects (univ.image u) δ d
  have lim : Tendsto (fun j => S.bound * ∑ i, (α i j).peak) l (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun i _ => (Level.tendsto_peak _).comp (t i)).const_mul S.bound
  rw [← Level.thin_bot] at mem
  filter_upwards [eventually_all.2 fun i => (t i).eventually (((S.level_fits v.tower.small (v.subset h.mem)).and (Level.thin_ne_zero _)).and mem),
    lim.eventually_le_const pos, (lim.const_mul (17 * (η + Fintype.card ι * A.T.width))).eventually_le_const (u := δ) (by simpa)]
    with j f wide thin Λ price m m0
  obtain ⟨x, count, dx⟩ := near (ι × Fin m) (η * m) (s ·.1) (u ·.1) (α ·.1 j) (by simpa [m0]) fun i => ⟨by simp, (f _).2⟩
  obtain ⟨R, r, width, late⟩ := exists_root (h := count) h.mem h.const (fun _ => (f _).1.1) (fun _ => (f _).1.2)
    (w := m * (η + Fintype.card ι * A.T.width)) (p := (S.bound * ∑ i, (α i j).peak) * m) (Λ := m ^ 2 * Λ) (ε := δ * m ^ 2) (by simp; ring)
    (by simp [Fintype.sum_prod_type, ← mul_sum]; ring) (by gcongr) (by rw [mul_pow]; gcongr) (by positivity)
  intro no
  obtain ⟨β, b, no⟩ := (late.and (v.tower.eventually_pads.1 no R r width)).exists
  refine no (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < m ^ 2 by positivity))
  simp only [Fintype.prod_prod_type, prod_const, prod_pow, card_univ, Fintype.card_fin] at b
  rw [Metric.mem_closedBall, Real.dist_eq, expected_copies] at dx
  rw [← abs_of_nonneg (sq_nonneg (m : ℝ)), ← abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ))]
  refine (((abs_sub_le ..).trans (add_le_add b dx)).trans ?_).trans_eq' (congrArg _ ?_)
  · nlinarith only [mul_le_mul_of_nonneg_right (add_le_add thin small.le) (sq_nonneg (m : ℝ))]
  rw [mul_sub, ← mul_div_assoc, mul_sum]; congr! 3
  simp only [Power.level, Surface.Var.Stage.variety_const, div_mul_eq_mul_div, div_div_eq_mul_div, one_mul]; field_simp

theorem eventually_share (s u) : ∀ᶠ α in (⊥ : Level G).thin, A.share v s u α = 1 := by
  obtain ⟨η, big, pos⟩ := ((eventually_gt_atTop (1 : ℝ)).and (((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_atTop_add_const_right _ (2 * c - A.T.width) tendsto_id)).eventually_gt_atTop (2 * (c - A.T.width) ^ 2 + 2 * k 1 + 3))).exists
  filter_upwards [h.eventually_level (ι := Unit) (η := η) (fun _ => tendsto_id) (by simpa) one_pos (fun _ => s) fun _ => u,
    S.level_fits v.tower.small (v.subset h.mem)] with α near f
  obtain ⟨a, b⟩ := A.share_mem v f s u
  obtain ⟨a', b'⟩ := A.share_mem v f (-s) u
  refine b.eq_or_lt.resolve_right fun lt => ?_
  obtain ⟨m, m0, small⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one a lt).mul_const ((η + A.T.width) ^ 2)).eventually_lt_const (u := 1) (by simp))).exists
  obtain ⟨p, near, o, κ⟩ := ((near ((η + A.T.width) ^ 2) (by simp) m m0).and_eventually (v.variety.pad_over (by positivity))).exists
  have le s : Power.level v.variety (A.sys v s u α ^ m) m ((η + A.T.width) ^ 2) p ≤ (η + A.T.width) ^ 2 := by
    rw [Power.level, div_le_iff₀' (by positivity)]
    exact Sys.hull_le (Sys.source_mem_mul o.1 (m.rec (Sys.Over.one (F := ⊤)).1 fun _ a => Sys.source_mem_mul a (Sys.source_mem_sys.2 (h.const s))))
      (by positivity)
  replace near := (abs_le.1 near).1
  simp [expected, ← Int.cast_mul] at near pos
  linarith [mul_le_mul_of_nonneg_left (le s) (pow_nonneg a m), mul_le_mul_of_nonneg_left (le (-s)) (pow_nonneg a' m),
    mul_le_of_le_one_left (sq_nonneg (η + A.T.width)) (pow_le_one₀ (n := m) a' b')]

theorem eventually_finite (s u) : ∀ᶠ α in (⊥ : Level G).thin, v.variety.Finite (A.sys v s u α) := by
  filter_upwards [h.eventually_share s u, v.tower.thin_fits (v.translate_mem h.mem u)] with α e f
  exact Polarised.Finite.sub f.finite (h.const s) (A.le s) ((exc_nonneg ..).lt_of_ne' fun z => by simp_all [share, sys])

theorem tendsto_volume (t : ∀ i, Tendsto (α i) l (⊥ : Level G).thin) (big : Fintype.card ι < η) (s : ι → ℤˣ) (u : ι → G) :
    letI a j e := η • v.H + ∑ i, v.variety.cls (A.sys v (e * s i) (u i) (α i j))
    Tendsto (fun j => (∑ e, a j e ⬝ a j e) / 2) l (𝓝 (expected c k η s u)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [h.eventually_level t big (half_pos e) s u, eventually_all.2 fun i => (t i).eventually (eventually_all.2 (h.eventually_share · (u i))),
    eventually_all.2 fun i => (t i).eventually (eventually_all.2 (h.eventually_finite · (u i)))] with j near one f
  simp only [← cls_prod fun i _ => f i _]
  obtain ⟨Λ, price, large⟩ := ((eventually_ge_atTop ((η + Fintype.card ι * A.T.width) ^ 2)).and (eventually_all.2 fun e : ℤˣ =>
    letI a := η • v.H + v.variety.cls (∏ i, A.sys v (e * s i) (u i) (α i j)); eventually_ge_atTop (a ⬝ a))).exists
  obtain ⟨m, wide, pos⟩ := ((frequently_hull_pads (by rw [v.tower.toPolarised_eq]; exact v.isAdditive _) v.tower.H_dot_H
    (fun _ => v.tower.tendsto_pads) (fun e => .prod (s := univ) fun i _ => f i (e * s i)) (big.trans_le' (by positivity))
    (fun _ => (sq_nonneg _).trans price) (half_pos e)).and_eventually (eventually_gt_atTop 0)).exists
  obtain ⟨p, a, b⟩ := ((near Λ price m pos).and_eventually (eventually_all.2 wide)).exists
  simp only [one, prod_const_one, one_pow, one_mul, min_eq_left (large _)] at a b
  exact ((abs_sub_le ..).trans (add_le_add ((abs_sub_comm ..).trans_le (abs_mean_le b)) a)).trans_eq (add_halves _)

end Pair.IsExact

end SteinbergRankThree.Picard.Wild
