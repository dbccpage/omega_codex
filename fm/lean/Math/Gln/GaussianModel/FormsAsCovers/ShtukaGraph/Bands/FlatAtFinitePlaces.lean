import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaProfileEquations
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.ConvexFamilies
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.Majorant

namespace FormsAsCovers.Graph
open Grand Grand.Limit Real Set NumberField GraphBandOrders FormsAsCovers.Tests.Flat
open scoped ContDiff
variable {n K : ℕ} {P : Type} [Divisors P] {ψ : ℝ → ℝ} {M : ℝ}

theorem GraphBandOrders.Decays.taylor (d : Decays K M ψ) (h : ℝ) : ∃ a, |ψ h| + |a| ≤ M * exp (K - K * |h|) ∧
    ∀ s, |s| ≤ 1 → ψ h + a * s - M * exp (K - K * |h|) * s ^ 2 ≤ ψ (h + s) := by
  have pos := d.nonneg
  obtain ⟨a, b, k⟩ := d
  have l (σ) (m : |σ - h| ≤ 1) : |ψ σ| + |a σ| + |b σ| ≤ M * exp (K - K * |h|) := (k σ).2.2.trans (by
    gcongr; nlinarith [abs_sub_abs_le_abs_sub h σ, abs_sub_comm h σ, K.cast_nonneg (α := ℝ)])
  have pos : 0 ≤ M * exp (K - K * |h|) := by positivity
  generalize M * exp (K - K * |h|) = B at l pos
  refine ⟨a h, by linarith [l h (by simp), abs_nonneg (b h)], fun s m => ?_⟩
  have C := convex_closedBall h |s|
  have H := Metric.mem_closedBall_self (x := h) (abs_nonneg s)
  have one (σ) (i : |σ - h| ≤ |s|) : ‖a σ - a h‖ ≤ B * |s| := (C.norm_image_sub_le_of_norm_hasDerivWithin_le (C := B) (fun σ _ => (k σ).2.1.hasDerivWithinAt)
    (fun σ i => le_trans (le_add_of_nonneg_left (by positivity)) (l σ (le_trans i m))) H i).trans (mul_le_mul_of_nonneg_left i pos)
  have := C.norm_image_sub_le_of_norm_hasDerivWithin_le (fun σ _ => ((k σ).1.fun_sub (hasDerivAt_mul_const (a h))).hasDerivWithinAt) one H
    (show h + s ∈ Metric.closedBall h |s| by simp)
  rw [add_sub_cancel_left, norm_eq_abs s, mul_assoc, abs_mul_abs_self] at this
  linarith [(_root_.abs_le.1 this).1]

variable [HasField n]

theorem IsChains.exists_sup {c : P → Chain n} (k : IsChains c) : ∃ l C, ∀ M > 0, ∀ S : Set (Exponent n), 0 ∈ S → (∀ φ ∈ S, φ.gauge l ≤ M) →
    ∃ H, IsConvex H ∧ SizeLE H (C * M) ∧ ∀ p, IsLUB ((c p).val '' S) (H p) := by
  obtain ⟨j, C, bound⟩ := k.bound
  obtain ⟨i, -, ψ, sum, cube⟩ := Build.exists_cube n j
  obtain ⟨l, D, pos, le⟩ := Test.sobolev_le (Fin n) i
  refine ⟨l, ∑' m, D * |C| * Build.size j (ψ m), fun M M0 S zero small => ?_⟩
  have (φ : S) : ∃ a : ℕ → Metric.closedBall (0 : ℝ) 1, ∀ p, ∑' m, D * M * a m * (c p).val (ψ m) = (c p).val φ := by
    obtain ⟨a, one, s⟩ := cube ⟨(D * M)⁻¹ • φ.1, by
      rw [Build.size_smul, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]; exact (le _).trans (by gcongr; exact small _ φ.2)⟩
    refine ⟨fun m => ⟨a m, by simpa using one m⟩, fun p => ?_⟩
    simp only [mul_assoc (D * M), tsum_mul_left, (s _).tsum_eq]; simp; field_simp
  choose a e using this
  have size (m) (a : ℕ → Metric.closedBall (0 : ℝ) 1) : SizeLE (fun p => D * M * a m * (c p).val (ψ m)) (D * |C| * Build.size j (ψ m) * M) := fun p => by
    have := majorant_pos p
    have := Test.gauge_nonneg (ψ m).val j
    rw [norm_mul, norm_mul, norm_of_nonneg (by positivity), norm_eq_abs ((c p).val _), Chain.val_apply]
    grw [mem_closedBall_zero_iff.1 (a m).2, bound, ← Build.gauge_le_size, ← le_abs_self C]; linarith
  have F := Fam.tsum (Z := univ) (fun m => ((FlatFam.const ⟨.of (.of_unit (k.unit (ψ m))), .of (.of_unit (neg_mem (k.unit (ψ m))))⟩).mul (by fun_prop)).1)
    size ((sum.mul_left _).mul_right _)
  obtain ⟨H, convex, max⟩ := F.exists_sup (isClosed_closure (s := range a)).isCompact ⟨_, subset_closure ⟨⟨0, zero⟩, rfl⟩⟩
  refine ⟨H, convex, fun p => ?_, fun p => ⟨forall_mem_image.2 fun φ m => (max p trivial).2 ⟨_, subset_closure ⟨⟨φ, m⟩, rfl⟩, e _ p⟩, fun b up => ?_⟩⟩ <;>
    obtain ⟨x, m, eq⟩ := (max p trivial).1 <;> rw [← eq]
  · rw [← tsum_mul_right]; exact SizeLE.tsum (size · x) ((sum.mul_left _).mul_right _) p
  · exact closure_minimal (range_subset_iff.2 fun φ => (e φ p).trans_le (up ⟨_, φ.2, rfl⟩)) (isClosed_le (F.continuous (mem_univ p)) continuous_const) m

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]
attribute [local instance] HasField.neZero

namespace GraphBandOrders
variable {c : Chain n} {σ h : ℝ} {κ : ℝ → ℝ}

omit [IsGauss (Fld n)] in
theorem graph_apart (f : c.IsFixed) (a : graph c σ ≠ 0) (b : graph c h ≠ 0) (l : |σ - h| < 1 / 2) : σ = h := by
  obtain ⟨v, pos, -⟩ | ⟨-, k⟩ := graph_cases f b
  · have : log 2 ≤ step v := log_le_log two_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have := one_sub_inv_le_log_of_pos two_pos
    have := (graph_down f pos a).2 h; have := (graph_down f pos b).2 σ; grind
  · exact by_contra fun n => a (k σ n)

theorem nested (f : c.IsFixed) (a : graph c σ ≠ 0) (b : graph c h ≠ 0) : Nested (σ - h) ((angle (square c) σ).trans (angle (square c) h).symm) := by
  rw [← densityTime_square, densityTime_ne_zero] at a b
  have k {σ h} (a : (timesAt (square c) σ).Nonempty) (b : (timesAt (square c) h).Nonempty) (l : σ ≤ h) (v) :
      ∃ w, Tube.ι w = node (σ - h) ((angle (square c) σ).trans (angle (square c) h).symm) v :=
    (((turns f).points_eq b.some_mem).le (points_le a.some_mem b.some_mem l (((turns f).points_eq a.some_mem).ge ⟨v, rfl⟩))).imp fun w e => by
      simpa [node, smul_smul, ← exp_add, ← add_div, sub_eq_add_neg] using congrArg (exp (h / n) • (angle (square c) h).symm ·) e
  refine (le_total σ h).imp (k a b) fun l v => FormsAsCovers.Tube.mem_grid_iff.2 fun u => ?_
  obtain ⟨w, e⟩ := k b a l u
  convert FormsAsCovers.Tube.mem_grid_iff.1 (FormsAsCovers.Tube.ι_mem v) w using 2
  simp [e, node, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_eq_flip]

def Sized (l : ℕ) (M : ℝ) (φ : Exponent n) : Prop := ((squareFrame n)⁻¹ • φ.val).level ∣ 1 ∧ ((squareFrame n)⁻¹ • φ.val).seminorm l ≤ M

theorem Sized.sum {I : Type} (s : Finset I) {l} {M w : I → ℝ} {φ : I → Exponent n} (h : ∀ i, Sized l (M i) (φ i)) {B} (le : ∑ i ∈ s, |w i| * M i ≤ B) :
    Sized l B (∑ i ∈ s, w i • φ i) := by
  simp only [Sized, Exponent.val_sum, Finset.smul_sum, Exponent.val_smul, smul_comm _ (w _)]
  refine ⟨Test.level_sum_dvd fun i _ => (Test.level_smul_dvd ..).trans (h i).1,
    (Test.seminorm_sum_le ..).trans (.trans (Finset.sum_le_sum fun i _ => ?_) le)⟩
  grw [Test.seminorm_smul, (h i).2]; rfl

theorem Narrow.exists_exponent (k : Narrow κ) (l : ℕ) : ∃ C ≥ 0, ∀ (c : Chain n) h, c.IsFixed → graph c h ≠ 0 → ∃ φ, Sized l (C * exp (2 * l * |h|)) φ ∧
    c.val φ = graph c h * κ 0 ∧ ∀ c : Chain n, c.IsFixed → IsFinite c → ∃ θ : ℝ → ℝ, HasSum (fun σ => graph c σ * θ σ) (c.val φ) ∧ ∀ σ, θ σ ≤ κ (σ - h) := by
  obtain ⟨F, G, p, a, b, le⟩ := k.exists_minorant (le_two n)
  obtain ⟨F, rfl⟩ := p.schwartz
  obtain ⟨G, rfl⟩ := p.symm.schwartz
  refine ⟨_, Schwartz.size_nonneg l F, fun c h f z => ⟨p.exponent a b h (angle (square c) h), ?_, ?_, fun c f z => ⟨_, p.hasSum_val a b _ _ f z, fun _ => (le ..).1⟩⟩⟩
  · simpa [Sized, IsPair.exponent, Test.gauge, mul_comm] using gauge_moved (F := F) h (angle (square c) h) l
  refine ((p.hasSum_val a b _ _ f (isFinite_of_graph f z)).unique (hasSum_single h fun σ ne => mul_eq_zero.2 (or_iff_not_imp_left.2 fun o => ?_))).trans ?_
  · rw [(le ..).2 (nested f o z), k.zero (le_of_not_gt fun l => ne (graph_apart f o z (by linarith)))]
  · rw [(le ..).2 (nested f z z), sub_self]

theorem exists_local (l : ℕ) : ∃ C ≥ 0, ∀ M ψ, Decays (2 * l + 1) M ψ → 0 ≤ ψ → ∀ (c : Chain n) h, c.IsFixed → graph c h ≠ 0 → ∃ φ, Sized l (C * M * exp (-|h|)) φ ∧
    c.val φ = graph c h * ψ h ∧ ∀ c : Chain n, c.IsFixed → IsFinite c →
      ∃ θ : ℝ → ℝ, HasSum (fun σ => graph c σ * θ σ) (c.val φ) ∧ ∀ σ, θ σ ≤ if |σ - h| < 1 / 8 then ψ σ else 0 := by
  let cut : ContDiffBump (0 : ℝ) := ⟨1 / 9, 1 / 8, by simp, by norm_num⟩
  have zero {s : ℝ} (h : 1 / 8 ≤ |s|) : cut s = 0 := cut.zero_of_le_dist (by simpa [cut] using h)
  have N (i : Fin 4) : Narrow fun s => cut s * ![1, s, -s, -s ^ 2] i :=
    ⟨cut.contDiff.mul (by fin_cases i <;> dsimp <;> fun_prop), fun h => by rw [zero h, zero_mul]⟩
  choose C pos k using fun i => (N i).exists_exponent (n := n) l
  refine ⟨∑ i, exp (2 * l + 1) * C i, Finset.sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (pos i), fun M ψ d nn c h f z => ?_⟩
  choose φ size eq le using fun i => k i c h f z
  obtain ⟨a, bound, taylor⟩ := d.taylor h
  set B := M * exp (↑(2 * l + 1) - ↑(2 * l + 1) * |h|) with e
  let w := ![ψ h, max a 0, max (-a) 0, B]
  have W (i) : 0 ≤ w i ∧ |w i| ≤ B := by have : 0 ≤ ψ h := nn h; clear_value B; fin_cases i <;> dsimp [w] <;> grind only [= abs.eq_1, = max_def]
  refine ⟨∑ i, w i • φ i, .sum _ size ?_, ?_, fun c f z => ?_⟩
  · rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
    have := pos i
    grw [(W i).2, e, mul_mul_mul_comm, ← exp_add, mul_assoc (exp _), mul_rotate (exp _), mul_assoc (C i * M), ← exp_add]
    push_cast; ring_nf; rfl
  · simp only [Chain.val_apply] at eq; simp [eq, Fin.sum_univ_four, w, cut.eventuallyEq_one.self_of_nhds, mul_comm]
  choose θ sum le using fun i => le i c f z
  refine ⟨fun σ => ∑ i, w i * θ i σ, by simpa [Finset.mul_sum, mul_left_comm] using hasSum_sum (s := .univ) fun i _ => (sum i).mul_left (w i), fun σ => ?_⟩
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i σ) (W i).1).trans ?_
  simp only [mul_left_comm (w _), ← Finset.mul_sum]
  split_ifs with m
  · refine (mul_le_mul_of_nonneg_left ?_ cut.nonneg).trans (mul_le_of_le_one_left (nn σ) cut.le_one)
    have := taylor (σ - h) (by linarith)
    rw [add_sub_cancel, ← max_zero_sub_eq_self a] at this
    rw [Fin.sum_univ_four]; dsimp [w]; linarith
  · rw [zero (not_lt.1 m), zero_mul]

variable (n) in
omit [IsGauss (Fld n)] in
theorem exists_sum_le : ∃ C ≥ 0, ∀ c : Chain n, c.IsFixed → ∀ s : Finset {σ // graph c σ ≠ 0}, ∑ h ∈ s, exp (-|h.1|) ≤ C := by
  have geo := (summable_exp_nat_mul_iff (a := -1 / 2)).2 (by norm_num)
  have sum : Summable fun j : ℤ => exp 1 * exp (|(j : ℝ)| * (-1 / 2)) := .mul_left _ (.of_nat_of_neg (by simpa using geo) (by simpa using geo))
  refine ⟨_, tsum_nonneg fun _ => by positivity, fun c f s => le_trans ?_ (sum.sum_le_tsum (s.image fun h => ⌊2 * h.1⌋) fun _ _ => by positivity)⟩
  rw [Finset.sum_image fun a _ b _ e => Subtype.ext (graph_apart f a.2 b.2 (by have := Int.abs_sub_lt_one_of_floor_eq_floor e; grind))]
  refine Finset.sum_le_sum fun h _ => ?_
  have := Int.floor_le (2 * h.1); have := Int.lt_floor_add_one (2 * h.1)
  rw [← exp_add, exp_le_exp]; grind

end GraphBandOrders

variable {c : P → Chain n} (k : IsChains c)
include k

theorem IsChains.exists_convex : ∃ K C, ∀ M > 0, ∀ ψ, Decays K M ψ → 0 ≤ ψ → ∃ H, IsConvex H ∧ SizeLE H (C * M) ∧ ∀ p, IsFinite (c p) → HasSum (fun σ => graph (c p) σ * ψ σ) (H p) := by
  obtain ⟨l, C, sup⟩ := k.exists_sup
  obtain ⟨A, A0, loc⟩ := exists_local (n := n) l
  obtain ⟨B, B0, sum⟩ := exists_sum_le n
  obtain ⟨D, D0, act⟩ := Test.gauge_act_le (E := ℝ) (squareFrame n) l
  refine ⟨2 * l + 1, C * (D * (A * B + 1)), fun M M0 ψ d nn => ?_⟩
  obtain ⟨H, convex, size, lub⟩ := sup (D * (A * B + 1) * M) (by positivity) {φ | Sized l (A * M * B) φ ∧ ∀ p, IsFinite (c p) → (c p).val φ ≤ band (c p) ψ}
    ⟨by simp [GraphBandOrders.Sized]; positivity, fun p _ => by simpa using band_nonneg _ nn⟩ fun φ ⟨⟨a, b⟩, _⟩ => by
      have := act ((squareFrame n)⁻¹ • φ.val)
      rw [smul_inv_smul] at this
      refine this.trans ?_
      grw [Test.gauge, Nat.dvd_one.1 a, b]; simp; nlinarith
  refine ⟨H, convex, mul_assoc C _ M ▸ size, fun p z => ?_⟩
  have S (p) : HasSum _ (band (c p) ψ) := (summable_graph (k.fixed p) (C := M) fun σ => (d.abs_le σ).trans (by
    gcongr; push_cast; nlinarith [abs_nonneg σ, neg_abs_le σ, l.cast_nonneg (α := ℝ)])).hasSum
  convert S p
  refine le_antisymm ((lub p).2 (forall_mem_image.2 fun φ m => m.2 p z)) (hasSum_le_of_sum_le
    ((hasSum_subtype_iff_of_support_subset (s := {σ | graph (c p) σ ≠ 0}) (Function.support_mul_subset_left ..)).2 (S p)) fun s => ?_)
  choose φ size eq le using fun h : {σ | graph (c p) σ ≠ 0} => loc M ψ d nn (c p) h (k.fixed p) h.2
  refine (lub p).1 ⟨∑ h ∈ s, (1 : ℝ) • φ h, ⟨.sum s size ?_, fun q z => ?_⟩, by simp only [one_smul, map_sum, eq]; rfl⟩
  · simp only [abs_one, one_mul, ← Finset.mul_sum]; gcongr; exact sum _ (k.fixed p) s
  choose θ sum le using fun h => le h (c q) (k.fixed q) z
  simp only [one_smul, map_sum]
  refine hasSum_le (fun σ => ?_) (hasSum_sum fun h _ => sum h) (S q)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun h _ => le h σ).trans ?_) (graph_nonneg ..)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left (nn σ) (mod_cast Finset.card_le_one.2 fun a i b j => Subtype.ext (graph_apart (k.fixed p) a.2 b.2 (by
    linarith [(Finset.mem_filter.1 i).2, (Finset.mem_filter.1 j).2, abs_sub_le a.1 σ b, abs_sub_comm σ a])))

theorem IsChains.exists_bandOrder_translate_eq (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) : ∃ C, ∀ t, ∃ H K : P → ℝ,
    IsConvex H ∧ IsConvex K ∧ SizeLE H (C * exp (C * |t|)) ∧ SizeLE K (C * exp (C * |t|)) ∧
    ∀ p, IsFinite (c p) → band (c p) (fun σ => ψ (σ - t)) = H p ∧ band (c p) (fun σ => ψ (σ - t)) = -K p := by
  have one {ψ} (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) : ∀ᶠ C in Filter.atTop, ∀ t, ∃ H : P → ℝ, IsConvex H ∧ SizeLE H (C * exp (C * |t|)) ∧
      ∀ p, IsFinite (c p) → band (c p) (fun σ => ψ (σ - t)) = H p := by
    obtain ⟨K, C, convex⟩ := k.exists_convex
    obtain ⟨A, A0, le⟩ := exists_le_profile (le_two n) d.continuous s
    obtain ⟨M, M0, dec⟩ : ∃ M > 0, Decays K M fun σ => ψ σ + A * profile n σ :=
      have h@⟨a, b, k⟩ := (exists_decays d s K).choose_spec.add ((decays_profile n K).choose_spec.mul A)
      ⟨_, add_pos_of_nonneg_of_pos (Decays.nonneg h) one_pos, a, b, fun σ => ⟨(k σ).1, (k σ).2.1, (k σ).2.2.trans (by gcongr ?_ * _; simp)⟩⟩
    obtain ⟨j, D, bound⟩ := k.bound
    obtain ⟨E, E0, gauge : ∀ t O, _ ≤ _⟩ := IsPair.gauge_le (F := seedMap n) (G := seedMap n) (by simpa using isPair_seed) (by simp) (by simp) j
    filter_upwards [Filter.eventually_ge_atTop (K : ℝ), Filter.eventually_ge_atTop (2 * j : ℝ), Filter.eventually_ge_atTop (|C| * M + A * |D| * E)] with B a b e t
    obtain ⟨H, con, size, sum⟩ := convex _ (by positivity) _ (dec.translate t) fun σ => by have := (abs_le.1 (le (σ - t))).1; dsimp; linarith
    have unit : SizeLE (fun p => (c p).G (thetaUnit n t)) (|D| * (E * exp (B * |t|))) := fun p => (bound _ p).trans (by
      have := majorant_pos p
      have := Test.gauge_nonneg (thetaUnit n t).val j
      gcongr; exacts [le_abs_self _, (gauge t _).trans (by gcongr)])
    refine ⟨_, con.sub_unit (Submodule.smul_mem _ A (k.unit (thetaUnit n t))), (size.sub (unit.const_mul A0)).mono ?_, fun p z =>
      (((sum p z).sub ((hasSum_thetaUnit (k.fixed p) z t).mul_left A)).congr_fun fun σ => by ring).tsum_eq⟩
    grw [le_abs_self C, a]; nlinarith [exp_pos (B * |t|)]
  obtain ⟨C, a, b⟩ := ((one d s).and (one d.neg s.neg)).exists
  refine ⟨C, fun t => ?_⟩
  obtain ⟨H, p, q, e⟩ := a t
  obtain ⟨K, p', q', e'⟩ := b t
  exact ⟨H, K, p, p', q, q', fun p z => ⟨e p z, by simp [← e' p z, band, tsum_neg]⟩⟩

theorem IsChains.flatOn_finite_band (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) : FlatOn {p | IsFinite (c p)} fun p => band (c p) ψ :=
  have ⟨H, K, a, b, _, _, e⟩ := (k.exists_bandOrder_translate_eq d s).choose_spec 0
  ⟨H, K, a, b, by simpa using e⟩

end FormsAsCovers.Graph
