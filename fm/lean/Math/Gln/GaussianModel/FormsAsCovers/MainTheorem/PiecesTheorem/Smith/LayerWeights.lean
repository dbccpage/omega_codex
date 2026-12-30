import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Smith.Ranks

noncomputable section

namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {B : Banded k Z G} {r ε : ℝ} {m : ℕ}
variable {M : B.Rep L} {δ : ℝ≥0} {n : ℕ}

def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

@[fun_prop] theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop
theorem clamp_mem (x) : clamp x ∈ Set.Icc 0 1 := by simp [clamp]

theorem sum_clamp (x : ℝ) (N : ℕ) : ∑ j ∈ range N, clamp (x - j) = max 0 (min (N : ℝ) x) := by
  induction N with
  | zero => simp
  | succ N ih => have := N.cast_nonneg (α := ℝ); rw [sum_range_succ, ih, clamp, Nat.cast_succ]; grind

theorem abs_conjugate {w : ℕ → ℝ} (anti : Antitone w) {N i : ℕ} (mem : w i ∈ Set.Icc 0 (N : ℝ)) (l : i < n) :
    |∑ j ∈ range N, clamp (∑ s ∈ range n, clamp (w s - j) - i) - w i| ≤ 1 := by
  have key (j : ℕ) : clamp (∑ s ∈ range n, clamp (w s - j) - i) ∈ Set.Icc (clamp (w i - 1 - j)) (clamp (w i + 1 - j)) := by
    have cmp (s : ℕ) : (s + 1 : ℝ) ≤ i ∧ w i ≤ w s ∨ (s : ℝ) = i ∧ w s = w i ∨ (i + 1 : ℝ) ≤ s ∧ w s ≤ w i :=
      (lt_trichotomy s i).imp (fun h => ⟨mod_cast h, anti (Nat.le_of_lt h)⟩) (.imp (by simp +contextual) fun h => ⟨mod_cast h, anti (Nat.le_of_lt h)⟩)
    have a (h : j + 1 ≤ w i) := (sum_clamp (i + 1) n).ge.trans (sum_le_sum (g := fun s => clamp (w s - j)) fun s _ => by have := cmp s; clear * - this h; grind [clamp])
    have b (h : w i ≤ j) := (sum_le_sum (f := fun s => clamp (w s - j)) fun s _ => by have := cmp s; clear * - this h; grind [clamp]).trans (sum_clamp i n).le
    have : (i + 1 : ℝ) ≤ n := mod_cast l
    have z := i.cast_nonneg (α := ℝ)
    generalize ∑ s ∈ range n, clamp (w s - j) = x at a b; clear * - a b this z; grind [clamp]
  have a := sum_le_sum (s := range N) fun j _ => (key j).1; have b := sum_le_sum (s := range N) fun j _ => (key j).2
  rw [sum_clamp] at a b; clear * - a b mem; grind

theorem exists_weight {ν ν' : Measure Z} [IsFiniteMeasure ν'] (l : ν ≤ ν') (p : 0 < ε) : ∃ u : C(Z, ℝ), (∀ σ, u σ ∈ Set.Icc 0 1) ∧
    ∀ F : C(Z, ℝ), (∀ σ, |F σ| ≤ 1) → |integral ν F - integral ν' (u * F : C(Z, ℝ))| ≤ ε := by
  have := isFiniteMeasure_of_le ν' l
  have int := ν.integrable_toReal_rnDeriv (ν := ν')
  obtain ⟨g, near, i⟩ := int.exists_boundedContinuous_integral_sub_le p
  refine ⟨⟨(clamp <| g ·), by fun_prop⟩, fun _ => clamp_mem _, fun F b => ?_⟩
  rw [← integral_toReal_rnDeriv_mul l.absolutelyContinuous, ← integral_sub (int.mul_bdd (by fun_prop) (.of_forall b)) (integrable (map_continuous _))]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (G := ℝ) (int.sub i).norm ((Measure.rnDeriv_le_one_of_le l).mono fun σ le => ?_)).trans near
  have x : (ν.rnDeriv ν' σ).toReal ∈ Set.Icc 0 1 := ⟨by simp, ENNReal.toReal_mono ENNReal.one_ne_top le⟩
  dsimp; grw [← sub_mul, abs_mul, b]; clear * - x; grind [clamp]

theorem Below.layer_le' (h : B.Below r m (‖M.ρ ·‖)) (le : δ ≤ m + 1) (t) : M.layer t δ ≤ (r * δ / (m + 1)).toNNReal • B.μ := Measure.le_iff.2 fun E meas => by
  have r0 := zero_le_one.trans h.one_le
  have c0 : 0 ≤ r * δ / (m + 1) := by positivity
  suffices (M.layer t δ).real E ≤ r * δ / (m + 1) * B.μ.real E from (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (by simpa [c0] using! this)
  refine le_of_forall_pos_le_add fun _ p => ?_
  obtain ⟨ε, p, less⟩ := exists_pos_mul_lt p (1 + r * δ / (m + 1) + r)
  obtain ⟨⟨C, sub, c, lo⟩, D, out, d, hi⟩ := And.intro (exists_closed (M.layer t δ) meas p) (exists_closed B.μ meas.compl p)
  obtain ⟨n, x, y, X, a, b, u, v, keeps, into, kills⟩ := B.apart m c d (disjoint_compl_right.mono sub out) (half_pos p)
  obtain ⟨⟨x, a⟩, y, b⟩ := And.intro a.exists_square b.exists_square
  have small := rk_le_rk_add_excess (img ((B.box m).ρ y) (img ((B.box m).ρ x) ⊤)) (img ((B.box m).ρ y) X)
  have s := b.excess_img_le_mul_of_squares (Y := ⊥) keeps (by simp [Keeps])
  simp only [excess_bot₂] at s
  grw [Stable.exc_img_img_le, a.excess_img_le_mul_of_squares (X := ⊤) (fun _ => le_top) keeps, s, img_top, img_top, into, kills, img_range, ← map_mul, add_halves, Op.rk_range] at small
  replace small := (h (y * x)).1.trans (mul_le_mul_of_nonneg_left small r0)
  have real (ν : Measure Z) [IsFiniteMeasure ν] {x C} (l : ∀ σ ∈ C, 1 ≤ ‖B.res σ x‖) : ν.real C ≤ integral ν (‖B.res · x‖) :=
    (measureReal_mono l).trans (by simpa using! mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := (‖B.res · x‖)) (.of_forall fun _ => norm_nonneg _) (by fun_prop) 1)
  have syl := Stable.exc_img_img_le (M.ρ y) (tail M.ρ t) (img (M.ρ x) (tail M.ρ t) ⊔ tail M.ρ (t + δ))
  grw [img_sup, ← img_mul, ← map_mul, img_le_range (a := M.ρ (y * x)), show img (M.ρ y) (tail M.ρ (t + δ)) ≤ _ from h.keeps ..] at syl
  have tri := excess_triangle₄ (img (M.ρ y) (tail M.ρ t)) ((M.ρ (y * x)).range ⊔ tail M.ρ (t + δ)) (tail M.ρ (t + δ))
  grw [syl, excess_sup_le₂, excess_self₃, excess_le_rk₂ (M.ρ _).range, Op.rk_range] at tri
  have top := h.corankAt_le t y le
  grw [lack_eq, probReal_univ, ← real B.μ (x := y) (C := D) (by simpa only [b.norm])] at top
  rw [probReal_compl_eq_one_sub meas] at hi
  change rankAt M.ρ t δ y ≤ corankAt M.ρ t δ x + _ at tri
  linear_combination lo + real (M.layer t δ) (x := x) (C := C) (by simpa only [a.norm]) + (h.isPart_layer t δ).le x + h.rank_add_corank t δ x - h.rank_add_corank t δ y + tri + small + top +
    r * δ / (m + 1) * hi + less

structure Rep.IsBox (M : B.Rep L) (m : ℕ) (φ : Z → ℝ) : Prop where
  below : 0 < integral B.μ φ → B.Below (integral B.μ φ)⁻¹ m (‖M.ρ ·‖)
  layer (t δ : ℝ≥0) (F : C(Z, ℝ)) : integral B.μ φ * integral (M.layer t δ) F = integral B.μ fun σ => (min (φ σ) ((t + δ) / (m + 1)) - min (φ σ) (t / (m + 1))) * F σ

variable [ContinuousSMul G Z] [IsTopologicalGroup G] (U : Subgroup G) [CompactSpace U]

theorem exists_weights {ℓ : ℕ → Measure Z} (anti : ∀ i, ℓ (i + 1) ≤ ℓ i) {c : ℝ≥0} (le : ∀ i, ℓ i ≤ c • B.μ) (n) (p : 0 < ε) :
    ∃ w : ℕ → C(Z, ℝ), Antitone w ∧ (∀ i σ, w i σ ∈ Set.Icc 0 1 ∧ ∀ g ∈ U, w i (g • σ) = w i σ) ∧ ∀ (F : ℕ → C(Z, ℝ)) (a e), (∀ i σ, |F i σ| ≤ 1) →
      (∀ g ∈ U, |a - ∑ i ∈ range n, integral (ℓ i) (F i <| g⁻¹ • ·)| ≤ e) → |a - c * ∑ i ∈ range n, integral B.μ (w i * F i : C(Z, ℝ))| ≤ e + ε := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (∑ i ∈ range n, (i + 1 : ℝ))
  have finite i := isFiniteMeasure_of_le _ (le i)
  obtain ⟨u₀, first⟩ := exists_weight (le 0) q
  choose u mem near using fun i => exists_weight (anti i) q
  let w (i : ℕ) : C(Z, ℝ) := i.rec u₀ fun i w => w * u i
  have good i : (∀ σ, w i σ ∈ Set.Icc 0 1) ∧ ∀ F : C(Z, ℝ), (∀ σ, |F σ| ≤ 1) → |integral (ℓ i) F - c * integral B.μ (w i * F : C(Z, ℝ))| ≤ (i + 1) * η := by
    induction i with
    | zero => simpa [w, NNReal.smul_def] using! first
    | succ i ih =>
      refine ⟨fun σ => unitInterval.mul_mem (ih.1 σ) (mem i σ), fun F b => ?_⟩
      grw [abs_sub_le _ (integral (ℓ i) (u i * F : C(Z, ℝ))), near i F b, show w (i + 1) * F = w i * (u i * F) from mul_assoc ..,
        ih.2 _ fun σ => by dsimp; grw [abs_mul, b, abs_of_nonneg (mem i σ).1, (mem i σ).2, mul_one]]
      push_cast; linarith
  borelize ↥U
  let ν : Measure U := .haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let W i := ContinuousMap.curry (⟨fun p : U × Z => w i (p.1.1⁻¹ • p.2), by fun_prop⟩)
  have int {E : Type} [NormedAddCommGroup E] {f : U → E} (k : Continuous f) : Integrable f ν := k.integrable_of_hasCompactSupport (.of_compactSpace _)
  have val i σ := ContinuousMap.integral_apply (int (W i).continuous) σ
  refine ⟨fun i => integral ν (W i), antitone_nat_of_succ_le fun i σ => ?_, fun i σ => ⟨?_, fun g m => ?_⟩, fun F a e b h => ?_⟩
  · simp only [ContinuousMap.toFun_eq_coe, val]; exact integral_mono (int (by fun_prop)) (int (by fun_prop)) fun _ => mul_le_of_le_one_right ((good i).1 _).1 (mem i _).2
  · rw [val]; exact (convex_Icc ..).integral_mem isClosed_Icc (.of_forall fun _ => (good i).1 _) (int (by fun_prop))
  · rw [val, val, ← integral_mul_left_eq_self _ (⟨g, m⟩ : U)]; simp [W, mul_smul]
  have both i : Continuous fun p : U × Z => W i p.1 p.2 * F i p.2 := by fun_prop
  have cont i := continuousOn_univ.1 (continuousOn_integral_of_compact_support (μ := B.μ) (f := fun g σ => W i g σ * F i σ) isCompact_univ (both i).continuousOn (by simp))
  have swap i : integral B.μ (integral ν (W i) * F i : C(Z, ℝ)) = integral ν fun g => integral B.μ fun σ => W i g σ * F i σ := by
    rw [integral_integral_swap_of_hasCompactSupport (both i) (.of_compactSpace _)]; congr 1 with σ; simp [val, integral_mul_const]
  simp only [swap]; rw [← integral_finsetSum _ fun i _ => int (cont i), ← integral_const_mul, abs_sub_comm]
  refine (convex_closedBall ..).integral_mem Metric.isClosed_closedBall (.of_forall fun g => ?_) (int (continuous_const.mul (continuous_finsetSum _ fun i _ => cont i)))
  refine (dist_comm ..).trans_le ((abs_sub_le ..).trans (add_le_add (h g⁻¹ (inv_mem g.2)) (le_trans ?_ small.le)))
  grw [Pi.mul_apply, mul_sum, ← sum_sub_distrib, abs_sum_le_sum_abs, sum_mul]; gcongr with i
  rw [← integral_act g.1]
  simpa [W] using! (good i).2 ⟨(F i <| g.1 • ·), by fun_prop⟩ fun _ => b ..

end FormsAsCovers.Summit.Prime.Banded
