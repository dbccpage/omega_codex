import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Filter Topology Asymptotics Metric MvPolynomial

theorem exists_poly_diag {n m : ℕ} (L : (Fin n → ℂ) [×m]→L[ℂ] ℂ) :
    ∃ T : MvPolynomial (Fin n) ℂ, T.totalDegree ≤ m ∧ ∀ y, eval y T = L fun _ => y := by
  refine ⟨∑ σ : Fin m → Fin n, C (L fun j => Pi.single (σ j) 1) * ∏ j, X (σ j), ?_, fun y => ?_⟩
  · refine IsHomogeneous.totalDegree_le (IsHomogeneous.sum _ _ _ fun σ _ => IsHomogeneous.C_mul ?_ _)
    simpa using IsHomogeneous.prod Finset.univ (fun j => (X (σ j) : MvPolynomial (Fin n) ℂ)) (fun _ => 1)
      fun j _ => isHomogeneous_X ℂ _
  · have h : (fun _ : Fin m => y) = fun _ : Fin m => ∑ i, y i • (Pi.single i 1 : Fin n → ℂ) := by
      funext j k; simp [Pi.single_apply]
    rw [h, L.map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [L.map_smul_univ]
    simp [mul_comm]

theorem exists_taylor {n : ℕ} {f : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ} (hf : AnalyticAt ℂ f p) (k : ℕ) :
    ∃ T : MvPolynomial (Fin n) ℂ, T.totalDegree ≤ k ∧
      (fun y => f (p + y) - eval y T) =O[𝓝 0] fun y => ‖y‖ ^ (k + 1) := by
  obtain ⟨P, hP⟩ := hf
  choose T hT hT' using fun m => exists_poly_diag (P m)
  refine ⟨∑ m ∈ Finset.range (k + 1), T m, totalDegree_finsetSum_le fun m hm =>
    (hT m).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)), ?_⟩
  simpa only [FormalMultilinearSeries.partialSum, map_sum, hT'] using hP.isBigO_sub_partialSum_pow (k + 1)

theorem exists_poly_relation {n k : ℕ} {ι t : Type} [Fintype ι] [Fintype t] (T : t → ι → MvPolynomial (Fin n) ℂ)
    (hT : ∀ p i, (T p i).totalDegree ≤ k) (h : Fintype.card t * (k + 1) ^ n < Fintype.card ι) :
    ∃ a : ι → ℂ, a ≠ 0 ∧ ∀ p, ∑ i, a i • T p i = 0 := by
  classical
  let M : Matrix (t × (Fin n → Fin (k + 1))) ι ℂ := .of fun z i => eval (fun j => ((z.2 j : ℕ) : ℂ)) (T z.1 i)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.toLin' M) (by simpa using h))
  refine ⟨a, ha0, fun p => ?_⟩
  refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ => (Finset.range (k + 1)).image ((↑) : ℕ → ℂ)) (fun j => ?_)
    fun x hx => ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree _ _).trans
      (totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (hT p i))
  · choose u hu hu' using fun j => Finset.mem_image.1 (hx j)
    have := congrFun (LinearMap.mem_ker.1 ha) (p, fun j => ⟨u j, Finset.mem_range.1 (hu j)⟩)
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply, hu', Pi.zero_apply] at this
    rw [map_sum, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eval, mul_comm]

theorem schwarz_order {n k : ℕ} {f : (Fin n → ℂ) → ℂ} {p z : Fin n → ℂ} {δ S : ℝ} (hd : DifferentiableOn ℂ f (ball p δ))
    (hS : ∀ x ∈ ball p δ, ‖f x‖ ≤ S) (hO : (fun y => f (p + y)) =O[𝓝 0] fun y => ‖y‖ ^ (k + 1)) (hz : z ∈ ball p δ) :
    ‖f z‖ ≤ S * (dist z p / δ) ^ (k + 1) := by
  have h0 : f p = 0 := by
    obtain ⟨c, hc⟩ := hO.bound
    simpa using hc.self_of_nhds
  have ht : Tendsto (fun w => w - p) (𝓝 p) (𝓝 0) := by
    have := (continuous_sub_right p).tendsto p
    rwa [sub_self] at this
  have h1 := (hO.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self k))).comp_tendsto ht
  have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (R₂ := S) (n := k) hd
    (fun x hx => by simpa [h0] using hS x hx) (by simpa [h0, Function.comp_def] using h1) hz
  simpa [h0] using this

theorem stDim : StDim := by
  intro n B K ν hB hK hKB hν hpos
  obtain ⟨δ, hδ, hδB⟩ := hK.exists_cthickening_subset_open hB hKB
  have hK' : IsCompact (cthickening δ K) := hK.cthickening
  have c1 : ContinuousOn (fun z : (Fin n → ℂ) × (Fin n → ℂ) => ν z.1) (cthickening δ K ×ˢ K) :=
    hν.comp continuousOn_fst fun z hz => hδB (Set.mem_prod.1 hz).1
  have c2 : ContinuousOn (fun z : (Fin n → ℂ) × (Fin n → ℂ) => ν z.2) (cthickening δ K ×ˢ K) :=
    hν.comp continuousOn_snd fun z hz => hKB (Set.mem_prod.1 hz).2
  obtain ⟨L₀, hL₀⟩ := (hK'.prod hK).bddAbove_image (c1.div c2 fun z hz => (hpos _ (hKB hz.2)).ne')
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ cthickening δ K, ∀ x' ∈ K, ν x / ν x' ≤ L :=
    ⟨max 1 L₀, le_max_left _ _, fun x hx x' hx' => (hL₀ ⟨(x, x'), ⟨hx, hx'⟩, rfl⟩).trans (le_max_right _ _)⟩
  have hL0 : 0 < L := by linarith
  obtain ⟨t, htK, ht, hcov⟩ := hK.finite_cover_balls (e := δ / (2 * L)) (by positivity)
  have := ht.fintype
  refine ⟨Fintype.card t, fun k ι _ F hF hR hcard => ?_⟩
  choose T hT hT' using fun (p : t) i => exists_taylor (hF i p (hKB (htK p.2))) k
  obtain ⟨a, ha0, ha⟩ := exists_poly_relation T hT hcard
  refine ⟨a, ha0, fun x hx => ?_⟩
  set f : (Fin n → ℂ) → ℂ := fun x => ∑ i, a i * F i x with hf
  have hfd : DifferentiableOn ℂ f B :=
    DifferentiableOn.fun_sum fun i _ => (hF i).differentiableOn.const_mul _
  have hmove : ∀ x ∈ B, ∃ x' ∈ K, ∃ c : ℂ, ν x = ‖c‖ * ν x' ∧ f x = c ^ k * f x' := fun x hx => by
    obtain ⟨x', hx', c, hc, h⟩ := hR x hx
    refine ⟨x', hx', c, hc, ?_⟩
    simp only [hf, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨x', hx', c, -, hc⟩ := hmove x hx
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨x', hx'⟩ (hfd.continuousOn.mono hKB).norm
  obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 (hcov hz)
  have hball : ball p δ ⊆ cthickening δ K := ball_subset_closedBall.trans (closedBall_subset_cthickening (htK hp) δ)
  have hO : (fun y => f (p + y)) =O[𝓝 0] fun y => ‖y‖ ^ (k + 1) := by
    refine (IsBigO.sum (s := Finset.univ) fun i _ => (hT' ⟨p, hp⟩ i).const_mul_left (a i)).congr_left fun y => ?_
    have := congrArg (eval y) (ha ⟨p, hp⟩)
    simp only [map_sum, smul_eval, map_zero] at this
    simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, this, sub_zero, hf]
  have hρ : dist z p / δ ≤ 1 / (2 * L) := by
    rw [div_le_iff₀ hδ]
    calc dist z p ≤ δ / (2 * L) := (mem_ball.1 hzp).le
      _ = 1 / (2 * L) * δ := by ring
  have hhalf : 1 / (2 * L) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hS := schwarz_order (S := L ^ k * ‖f z‖) (z := z) (hfd.mono (hball.trans hδB)) (fun y hy => by
    obtain ⟨y', hy', d, hd, h⟩ := hmove y (hδB (hball hy))
    have h1 := hL y (hball hy) y' hy'
    rw [hd, mul_div_assoc, div_self (hpos _ (hKB hy')).ne', mul_one] at h1
    rw [h, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 k) (hmax hy') (norm_nonneg _) (by positivity)) hO
    (mem_ball.2 ((div_lt_one hδ).1 (by linarith)))
  have h2 : L ^ k * (dist z p / δ) ^ (k + 1) ≤ 1 / 2 :=
    calc L ^ k * (dist z p / δ) ^ (k + 1) ≤ L ^ k * (1 / (2 * L)) ^ (k + 1) := by gcongr
      _ = (1 / 2) ^ k * (1 / (2 * L)) := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; congr 2; field_simp
      _ ≤ 1 * (1 / 2) := mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) hhalf (by positivity) (by norm_num)
      _ = 1 / 2 := one_mul _
  have h3 : ‖f z‖ ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (f z))]
  have h4 : f x' = 0 := norm_le_zero_iff.1 (le_trans (hmax hx') h3)
  change f x = 0
  rw [hc, h4, mul_zero]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
