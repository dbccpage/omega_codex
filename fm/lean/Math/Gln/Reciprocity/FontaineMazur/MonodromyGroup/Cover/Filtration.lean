import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.FunctionLattice
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.RationalIntegral
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Filtration.Grid
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Filtration.Limits
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Reduction

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open CatZeroCone EuclideanCone
open scoped NNReal

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {p : ℕ} {ε : ℝ} {y z : K → ℝ → RealFiltration G.Sub}

namespace Frobenius

private theorem norm_eq_dist (x : RealFiltration G.Sub) : ‖x‖ = dist x 0 := by first | rfl | exact dist_comm ..

theorem isCoverFilt_const {x : RealFiltration G.Sub} (h : HtLE x 0) : V.IsCoverFilt fun _ _ => x := fun a => OnCover.const (htLE_zero_iff_step.1 h a)

namespace IsCoverFilt

theorem map (hy : V.IsCoverFilt y) (e : Embedding G.toBundle G.toBundle) : V.IsCoverFilt fun κ u => e.filt (y κ u) :=
  fun a => (hy a).map e

theorem mul_right (hy : V.IsCoverFilt y) (k : K) : V.IsCoverFilt fun κ => y (κ * k) := fun a => (hy a).mul_right k

theorem smul (hy : V.IsCoverFilt y) (s : ℝ≥0) : V.IsCoverFilt fun κ u => s • y κ u := by
  rcases eq_or_ne s 0 with rfl | ne
  · have zero (x : RealFiltration G.Sub) : (0 : ℝ≥0) • x = 0 := by with_unfolding_all exact dif_pos rfl
    simpa only [zero] using isCoverFilt_const (V := V) (G := G) htLE_zero
  · intro a; simpa only [RealFiltration.step_smul ne] using hy (a / s)

theorem coneAdd (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) (hz : V.IsCoverFilt z) :
    V.IsCoverFilt fun κ u => y κ u ∔ z κ u := fun c => by
  have eq (x y : RealFiltration G.Sub) : (x ∔ y).step c = ⨅ a, x.step a ⊔ y.step (c - a) := by with_unfolding_all rfl
  simpa only [eq] using isCoverFun_iInf h fun a => (hy a).sup h (hz (c - a))

theorem dist_eq (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) (hz : V.IsCoverFilt z) (κ : K) (u : ℝ) :
    dist (y κ u) (z κ u) = dist (y 1 0) (z 1 0) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  simp only [RealFiltration.dist_sq_eq_integral, RealFiltration.levelGap, fun a b => OnCover.relVal_eq h (hy a) (hz b) κ u,
    fun a b => OnCover.relVal_eq h (hz a) (hy b) κ u]

theorem norm_eq (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) (κ : K) (u : ℝ) : ‖y κ u‖ = ‖y 1 0‖ := by
  simpa only [norm_eq_dist] using hy.dist_eq h (isCoverFilt_const htLE_zero) κ u

theorem translate (hy : V.IsCoverFilt y) (c : ℝ) : V.IsCoverFilt fun κ u => (y κ u).translate c := fun a => hy (a - c)

theorem truncate (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) (R : ℝ≥0) : V.IsCoverFilt fun κ u => (y κ u).truncate R := fun a =>
  ((hy a).inf h ((isCoverFilt_const htLE_zero).translate R a)).sup h ((isCoverFilt_const htLE_zero).translate (-R) a)

theorem indicator {A : K → ℝ → G.Sub} (hA : V.IsCoverFun A) : V.IsCoverFilt fun κ u => .indicator (A κ u) := fun a => by
  simp only [RealFiltration.step_indicator]
  split_ifs
  exacts [OnCover.top, hA, OnCover.bot]

theorem grid (h : V.Generates 𝓠) {A : ℕ → K → ℝ → G.Sub} (hA : ∀ k, V.IsCoverFun (A k)) (s : ℝ≥0) (c : ℝ) (N : ℕ) :
    V.IsCoverFilt fun κ u => gridFilt s c N (A · κ u) := by
  refine (smul ?_ s).translate c
  induction N with
  | zero => exact isCoverFilt_const htLE_zero
  | succ N ih => exact ih.coneAdd h (indicator (hA N))

theorem exists_code_of_bounded (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) {R : ℝ} (hR : 0 < R) (bd : ∀ κ u, (y κ u).IsBounded R)
    (pos : 0 < ε) : ∃ Y : K → ℝ → G.Sub, V.IsCoverFun Y ∧ ∃ C > (0 : ℝ), ∀ κ u κ' u',
      dist (y κ u) (y κ' u') ^ 2 ≤ ε + C * dist (Y κ u) (Y κ' u') ∧ ∀ δ : Λ, 0 ≤ δ →
      defect δ (y κ u) (y κ' u') ≤ ε * size δ + C / (2 * R) * dist ((Y κ u).red ((2 * R) • δ)) ((Y κ' u').red ((2 * R) • δ)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ≥0, 0 < s ∧ 8 * (s : ℝ) ^ 2 = ε :=
    ⟨(√(ε / 8)).toNNReal, by simpa, by rw [coe_toNNReal _ (sqrt_nonneg _), sq_sqrt (by positivity)]; ring⟩
  obtain ⟨N, long⟩ := exists_nat_ge (2 * R / s)
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) long
  rw [div_le_iff₀ (by positivity)] at long
  obtain ⟨Y, hY, le⟩ := OnCover.exists_sum h (Y := fun k κ u => Grid.steps s R (y κ u) k) (fun k => hy _) N
  refine ⟨Y, hY, 2 * (s * N) ^ 2 * (N + 1), by positivity, fun κ u κ' u' => ⟨?_, fun δ hδ => ?_⟩⟩
  · exact (Grid.dist_sq_le G.dim_eq (bd κ u) (bd κ' u') hs long (by positivity) fun k lt => (le k lt κ u κ' u').1).trans_eq (by ring)
  rcases hδ.eq_or_lt with rfl | lt
  · simp [defect]
  have deep : 0 < (2 * R) • δ := (smul_nonneg (by positivity) hδ).lt_of_ne' (smul_ne_zero (by positivity) lt.ne')
  have size_pos := size_pos lt
  have bd' (κ u) : ((y κ u).map (G.reduce deep)).IsBounded R := (bd κ u).map _
  have a := defect_le_dist_reduce_sq (b := -R) hδ deep (bd κ' u').1 (by rw [show -R + 2 * R = R by ring]; exact (bd κ' u').2) (y κ u)
  have b := Grid.dist_sq_le (d := (N + 1) * dist ((Y κ u).red ((2 * R) • δ)) ((Y κ' u').red ((2 * R) • δ)) / (2 * R * size δ))
    ((G.reduce deep).mass_eq.trans G.dim_eq) (bd' κ u) (bd' κ' u') hs long (by positivity) fun k lt => by
      change dist (G.reduce deep (Grid.steps s R (y κ u) k)) (G.reduce deep (Grid.steps s R (y κ' u') k)) ≤ _
      rw [dist_red, dist_eq_relVal_add_relVal, Bundle.relVal_reduce, Bundle.relVal_reduce, size_smul, ← add_div, mul_add]
      gcongr ?_ / _
      exact add_le_add ((le k lt κ u κ' u').2 _ deep.le) ((le k lt κ' u' κ u).2 _ deep.le)
  refine le_trans (by linarith [defect_nonneg hδ (y κ u) (y κ' u')]) (a.trans ((mul_le_mul_of_nonneg_left b size_pos.le).trans_eq ?_))
  field_simp

theorem exists_code (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) (pos : 0 < ε) :
    ∃ Y : K → ℝ → G.Sub, V.IsCoverFun Y ∧ ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ κ u κ' u', ∀ δ : Λ, 0 ≤ δ →
      defect δ (y κ u) (y κ' u') ≤ ε * size δ + C * dist ((Y κ u).red (r • δ)) ((Y κ' u').red (r • δ)) := by
  have cont : Continuous fun x : RealFiltration G.Sub => ‖y 1 0‖ ^ 2 - ‖x‖ ^ 2 + (‖y 1 0‖ + ‖x‖) * dist (y 1 0) x := by
    simp only [norm_eq_dist]; fun_prop
  obtain ⟨R, hR, small⟩ := ((eventually_gt_atTop 0).and (((cont.tendsto' (y 1 0) 0 (by simp)).comp
    (y 1 0).tendsto_truncate).eventually_le_const (half_pos pos))).exists
  have hz := hy.truncate h R
  obtain ⟨Y, hY, C, hC, le⟩ := hz.exists_code_of_bounded h (R := R) hR (fun _ _ => RealFiltration.isBounded_truncate ..) (half_pos pos)
  refine ⟨Y, hY, C / (2 * R), by positivity, 2 * R, by positivity, fun κ u κ' u' δ hδ => ?_⟩
  have a := (le κ u κ' u').2 δ hδ
  have b := (abs_le.1 (abs_pairing_sub_le hδ (y := y κ u) (x := y κ' u') (y' := (y κ u).truncate R) (x' := (y κ' u').truncate R))).1
  have c := mul_le_mul_of_nonneg_left small (size_nonneg hδ)
  simp only [Function.comp, defect, hy.norm_eq h κ u, hy.norm_eq h κ' u', hz.norm_eq h κ u, hz.norm_eq h κ' u', hy.dist_eq h hz κ u,
    hy.dist_eq h hz κ' u'] at a b c ⊢
  linarith

theorem exists_truncate (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) (pos : 0 < ε) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ κ u, dist ((y κ u).truncate R) (y κ u) ≤ ε :=
  ((eventually_gt_atTop 0).and (Metric.tendsto_nhds.1 (y 1 0).tendsto_truncate ε pos)).exists.imp fun R k =>
    ⟨k.1, fun κ u => ((hy.truncate h R).dist_eq h hy κ u).trans_le k.2.le⟩

theorem congruent_of (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) {q : Filter ℕ}
    (all : ∀ Y : K → ℝ → G.Sub, V.IsCoverFun Y → V.Congruent q Y) : V.FiltCongruent q y := fun ε pos => by
  obtain ⟨Y, hY, C, hC, r, hr, le⟩ := hy.exists_code h (show 0 < ε / 4 by positivity)
  obtain ⟨ρ, hρ, k⟩ := all Y hY (ε / (4 * C * r)) (by positivity)
  refine ⟨ρ, hρ, fun η hη => ?_⟩
  obtain ⟨θ, hθ, k⟩ := k (η / (2 * C * r)) (by positivity)
  refine ⟨θ / r, by positivity, k.mono fun p k u g x t ht d hd => ?_⟩
  have a := le x u (g • x) (u + log p) _ (smul_nonneg ht.1 hd.1)
  have b := le (g • x) (u + log p) x u _ (smul_nonneg ht.1 hd.1)
  have c := (mul_le_mul_of_nonneg_left (k u g x (r * t) ⟨mul_nonneg hr.le ht.1,
    (mul_le_mul_of_nonneg_left ht.2 hr.le).trans_eq (by field_simp)⟩ d hd) hC.le).trans_eq
    (show _ = t * (ε / 4 * size d + η / 2 * log p) by field_simp)
  rw [dist_comm] at b
  simp only [smul_smul, size_smul] at a b c ⊢
  linarith

theorem exists_dist_le (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) (pos : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ κ κ' u v, dist κ κ' ≤ r → |u - v| ≤ r → dist (y κ u) (y κ' v) ≤ ε := by
  obtain ⟨R, hR, near⟩ := hy.exists_truncate h (show 0 < ε / 3 by positivity)
  obtain ⟨Y, hY, C, hC, le⟩ := (hy.truncate h R).exists_code_of_bounded h (R := R) hR
    (fun _ _ => RealFiltration.isBounded_truncate ..) (show 0 < ε ^ 2 / 18 by positivity)
  refine (OnCover.exists_dist_le hY (show 0 < ε ^ 2 / 18 / C by positivity)).imp fun r k => ⟨k.1, fun κ κ' u v a b => ?_⟩
  have : dist ((y κ u).truncate R) ((y κ' v).truncate R) ≤ ε / 3 :=
    le_of_sq_le_sq (by linarith [(le κ u κ' v).1, (le_div_iff₀ hC).1 (k.2 κ κ' u v a b)]) (by positivity)
  linarith [dist_triangle4 (y κ u) ((y κ u).truncate R) ((y κ' v).truncate R) (y κ' v), near κ u, near κ' v,
    dist_comm (y κ u) ((y κ u).truncate R)]

theorem exists_htLE (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) (pos : 0 < ε) :
    ∃ k R : ℝ, ∀ κ u, ∃ x, dist x (y κ u) ≤ ε ∧ x.IsBounded R ∧ HtLE x (k * exp u) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ≥0, 0 < s ∧ 3 * (s : ℝ) = ε :=
    ⟨(ε / 3).toNNReal, by simpa, by rw [coe_toNNReal _ (by positivity)]; ring⟩
  obtain ⟨R, hR, near⟩ := hy.exists_truncate h (show (0 : ℝ) < s from hs)
  obtain ⟨N, long⟩ := exists_nat_ge (2 * R / s : ℝ)
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) long
  rw [div_le_iff₀ (by positivity)] at long
  obtain ⟨θ, tame⟩ := ((finite_Iio N).eventually_all.2 fun k _ => OnCover.uniform
    (y := fun κ u => Grid.steps s R ((y κ u).truncate R) k) (hy.truncate h R _) (show 0 < (N : ℝ)⁻¹ ^ 2 by positivity)).exists
  refine ⟨s * N / θ, |(R : ℝ)| + N * s, fun κ u => ?_⟩
  choose! T close deg using fun k lt => (tame k lt κ u).height
  refine ⟨gridFilt s (-R) N T, ?_, Grid.isBounded hs, ?_⟩
  · have a := Grid.dist_le (s := s) (c := -R) close
    rw [sqrt_sq (by positivity), mul_inv_cancel₀ hN.ne'] at a
    exact (dist_triangle4 ..).trans ((add_le_add_three a
      (Grid.dist_steps_le G.dim_eq (RealFiltration.isBounded_truncate ..) hs long) (near κ u)).trans_eq (by ring))
  · have sum (n : ℕ) (le : n ≤ N) : HtLE (runningSum (fun k => RealFiltration.indicator (T k)) n) (n * (exp u / θ)) := by
      induction n with
      | zero => simpa using htLE_zero
      | succ n ih => exact ((ih (by omega)).coneAdd (htLE_indicator.2 (deg n le))).mono (le_of_eq (by push_cast; ring))
    exact (((sum N le_rfl).smul s).translate _).mono (le_of_eq (by ring))

theorem congruent (h : V.Generates 𝓠) (hy : V.IsCoverFilt y) : V.FiltCongruent atTop y := hy.congruent_of h fun _ k => k.congruent

theorem congruent_at (base : G.HasBaseCurve P) (h : V.IsExactCover G 𝓠) (hy : V.IsCoverFilt y) (hp : p.Prime)
    (separates : V.Separates G p {1}ᶜ) : V.FiltCongruent (pure p) y := by
  obtain ⟨𝓜, moving, moves, fixed⟩ := h.marks
  exact hy.congruent_of h.1 fun Y k =>
    (k.integrates moving moves).congruent base moving (fixed p hp separates).1 (fixed p hp separates).2 k.continuous

end IsCoverFilt

theorem Separates.mono {N N' : Set K} (h : V.Separates G p N) (le : N' ⊆ N) : V.Separates G p N' := fun η pos =>
  (h η pos).imp fun _ h => ⟨h.1, fun k hk => h.2 k (le hk)⟩

theorem Separates.iUnion {ι : Type*} [Countable ι] {N : ι → Set K} (hp : p.Prime) (h : ∀ i, V.Separates G p (N i)) :
    V.Separates G p (⋃ i, N i) := fun η pos => by
  obtain ⟨ε, hε, c, sum, le⟩ := @posSumOfEncodable η pos ι (Encodable.ofCountable ι)
  choose e most apart using fun i => h i (ε i) (hε i)
  have nonneg (u i) : 0 ≤ P p - e i u := sub_nonneg.2 (most i u).1.2
  have small (u i) : ‖P p - e i u‖ ≤ ε i * log p := by
    rw [norm_eq_size (nonneg u i), size_sub, P.size_eq hp]
    linarith [(most i u).2]
  refine ⟨fun u => (P p - ∑' i, (P p - e i u)) ⊔ 0, fun u =>
    ⟨⟨le_sup_right, sup_le (sub_le_self _ (tsum_nonneg (nonneg u))) (P.nonneg p)⟩, le_trans ?_ (size_mono le_sup_left)⟩, fun k mem => ?_⟩
  · rw [size_sub, P.size_eq hp, ← norm_eq_size (tsum_nonneg (nonneg u))]
    nlinarith [tsum_of_norm_bounded (sum.mul_right (log p)) (small u), log_prime_pos hp]
  · obtain ⟨i, mem⟩ := mem_iUnion.1 mem
    obtain ⟨y, hy, c, hc, k⟩ := apart i k mem
    refine ⟨y, hy, c, hc, fun u t ht d hd => k u t ht d ⟨hd.1, hd.2.trans (sup_le (sub_le_comm.1 ?_) (most i u).1.1)⟩⟩
    exact ((sum.mul_right (log p)).summable.of_norm_bounded (small u)).le_tsum i fun j _ => nonneg u j

end Frobenius

end FontaineMazurTheory.Monodromy
