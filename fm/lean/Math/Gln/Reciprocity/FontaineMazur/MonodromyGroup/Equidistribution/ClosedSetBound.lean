import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Equidistribution.Semistable
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Equidistribution.Means
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Main
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ConstantSubspaces

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric Frobenius

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {𝓜 : Filter (Set K → ℝ → G.Sub)} {Ω C : Set K} {ε : ℝ}

namespace HeckeEquidistribution

theorem val_below {s : ℝ} (h : s ∈ Icc 0 1) : val (G.uniform.below s) = s := by
  rw [G.uniform.val_below, min_eq_right h.2, max_eq_right h.1]

theorem relAt_weighted_le {p : ℕ} {t s : ℝ} {S T : G.Sub} (hp : p.Prime) (ht : 0 < t) (m : MeasurableSet C) (hs : s ∈ Icc 0 1)
    (le : lengthMod (t • V.above p C) S T ≤ ε * (t * log p)) :
    relAt P p t (G.tensor.left S) (G.tensor.left T ⊓ G.tensor.right (G.uniform.below s)) ≤ ε + val S * (1 - s * (V.law p).real C) := by
  have := V.isProbabilityMeasure hp
  have hδ := smul_nonneg ht.le (V.above_nonneg p m)
  have inside := G.tensor.lengthMod_inf_inf_le (S := S) (S' := T) (T := ⊤) (T' := G.uniform.below s) hδ
  have top : val (⊤ : G.Sub) = 1 := by simp
  rw [TopHomClass.map_top, inf_top_eq, lengthMod_of_ge hδ le_top, top, val_below hs, size_smul, V.size_above p m] at inside
  rw [relAt_le_iff hp ht]
  refine (lengthMod_le_above_add V p m ht.le ..).trans ?_
  rw [probReal_compl_eq_one_sub m, show val (G.tensor.left S) = val S by simp]
  linarith

theorem exists_dist_weighted_le {A : ℝ → G.Sub} {s : ℝ → ℝ} (hA : Invariant P ⊤ ∅ ε A) (pos : 0 < ε) (hs : Continuous s)
    (mem : ∀ u, s u ∈ Icc 0 1) (a b : ℝ) : ∃ r > (0 : ℝ), ∀ u ∈ Icc a b, ∀ v ∈ Icc u (u + r),
      dist (G.tensor.left (A u) ⊓ G.tensor.right (G.uniform.below (s u)))
        (G.tensor.left (A v) ⊓ G.tensor.right (G.uniform.below (s v))) ≤ 2 * ε := by
  obtain ⟨θ, hθ, hA⟩ := hA
  obtain ⟨r, hr, near⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := a) (b := b + θ)).uniformContinuousOn_of_continuous hs.continuousOn) ε pos
  refine ⟨_, lt_min hθ hr, fun u ⟨_, _⟩ v ⟨le, _⟩ => (dist_inf_inf_le_add ..).trans ?_⟩
  have h₁ := min_le_left θ r
  have h₂ := min_le_right θ r
  rw [G.tensor.dist_left, G.tensor.dist_right, G.dim_eq, mul_one, one_mul, two_mul,
    dist_eq_dist_val ((le_total (s u) (s v)).imp (G.uniform.mono ·) (G.uniform.mono ·)), val_below (mem u), val_below (mem v)]
  exact add_le_add ((eventually_top.1 hA u).dist_le v ⟨le, by linarith⟩)
    (near u ⟨‹_›, by linarith⟩ v ⟨by linarith, by linarith⟩ (abs_le.2 ⟨by linarith, by linarith⟩))

theorem low_of_isClosed (base : G.HasBaseCurve P) (h : V.IsCover G 𝓠) (closed : IsClosed C) :
    Low fun p => (V.law p).real C - volume.real C := by
  obtain ⟨𝓜, moving, moves⟩ := h.marks
  have := moving.neBot
  refine .of_approx fun η hη => ?_
  obtain ⟨U, sub, isOpen, small⟩ := exists_isOpen_real_diff_lt volume closed.measurableSet hη
  rw [measureReal_diff sub closed.measurableSet] at small
  have mU := isOpen.inv.measurableSet
  refine ⟨fun p => (V.law p).real C - volume.real U⁻¹, fun ε pos => ?_, fun p _ => by
    rw [show volume.real U⁻¹ = volume.real U by simp [Measure.real]]; linarith⟩
  obtain ⟨ρ, hρ, thick⟩ := closed.isCompact.exists_thickening_subset_open isOpen sub
  have mO : MeasurableSet (ball (1 : K) ρ) := measurableSet_ball
  have hw : 0 < volume.real (ball (1 : K) ρ) := ENNReal.toReal_pos (measure_ball_pos volume _ hρ).ne' (measure_ne_top _ _)
  have w₁ : volume.real (ball (1 : K) ρ) ≤ 1 := measureReal_le_one
  obtain ⟨e, he, small⟩ := exists_pos_mul_lt (mul_pos hw pos) 50
  have into := lengthMod_le_of_modLE (V := V) (F := 𝓜) (q := atTop) (a := fun m => m.index (ball 1 ρ) m.next) (b := fun m => m.index U⁻¹ m.u)
    closed le_rfl he fun g hg => (moves.modSame moving tendsto_id g mO).2.trans_zero <| .of_relVal <| .of_tendsto <|
      (moving.onPieces tendsto_id V atTop g (·.u)).mono (measurable_const_mul g mO) mU fun k hk =>
        thick (mem_thickening_iff.2 ⟨g, hg, by rw [← dist_mul_right _ _ k, inv_mul_cancel, dist_comm]; exact hk⟩)
  obtain ⟨Z, into, semistable, valO, valU, ⟨α, -, tameO⟩, tameU⟩ := (into.and
    ((val_inf_le h.1 moving moves ((G.rename IndexRelabelling.even).trans (G.rename IndexRelabelling.even)) mO he).and
    ((moving.eventually_abs_val_sub_le mO he).and ((moving.eventually_abs_val_sub_le mU he).and
    (((moving.tame mO).left.tame (mul_pos two_pos he)).and ((moving.tame mU).tame he)))))).exists
  obtain ⟨θ, (hθ : 0 < θ), into⟩ := (eventually_mem_nhdsWithin.and into).exists
  simp only [Embedding.trans_sub, ← G.left_eq] at semistable
  generalize volume.real (ball (1 : K) ρ) = w at *
  filter_upwards [exists_barycentre base hθ (mul_pos two_pos he) α⁻¹, eventually_gt_atTop 0] with L barycentre hL a s hs mem
  let T (u : ℝ) := G.tensor.left (Z U⁻¹ u) ⊓ G.tensor.right (G.uniform.below (s u))
  obtain ⟨R, hR, barycentre⟩ := barycentre a T (exists_dist_weighted_le tameU he hs mem ..)
  have each : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ u, relAt P p (θ * exp u) (G.tensor.left (Z (ball 1 ρ) (u + log p))) (T u) +
      w * (val (T u) + s u * ((V.law p).real C - volume.real U⁻¹)) ≤ w + 3 * e := into.mono fun p into hp u => by
    have h₁ : relAt P p _ (G.tensor.left (Z (ball 1 ρ) (u + log p))) (T u) ≤ e + val (Z (ball 1 ρ) (u + log p)) * _ :=
      relAt_weighted_le hp (by positivity) closed.measurableSet (mem u) (into u)
    have l₀ : 0 ≤ s u * (V.law p).real C := mul_nonneg (mem u).1 measureReal_nonneg
    have l₁ : s u * (V.law p).real C ≤ 1 := mul_le_one₀ (mem u).2 measureReal_nonneg measureReal_le_one
    have h₂ := mul_le_mul (abs_le.1 (valO (u + log p))).2 (sub_le_self 1 l₀) (sub_nonneg.2 l₁) he.le
    have h₃ := mul_le_mul (abs_le.1 (valU u)).2 (mul_le_one₀ w₁ (mem u).1 (mem u).2) (mul_nonneg hw.le (mem u).1) he.le
    rw [G.tensor.val_inf, val_below (mem u)]
    linarith
  filter_upwards [barycentre, semistable R hR, eventually_mean_le a hL each (lt_add_of_pos_right _ he)] with x ⟨rank, test⟩ semistable mean
  have test := test _ ((eventually_top.1 tameO x).height.mono le_rfl (div_eq_inv_mul ..).le)
  rw [mean_add, mean_mul, mean_add, show primeMean x a L (fun p u => relAt P p (θ * exp u) (G.tensor.left (Z (ball 1 ρ) (u + log p))) (T u)) =
    primeMean x a L fun p u => relAt P p (θ * exp u) (G.tensor.left (Z (ball 1 ρ) x)) (T u) by simp only [primeMean, sub_add_cancel]] at mean
  rw [relVal, show val (G.tensor.left (G.tensor.left (Z (ball 1 ρ) x))) = val (Z (ball 1 ρ) x) by simp] at test
  refine le_of_mul_le_mul_left ?_ hw
  linarith [(abs_le.1 (valO x)).1, mul_le_mul_of_nonneg_left rank hw.le, mul_le_of_le_one_left he.le w₁]

end HeckeEquidistribution

end FontaineMazurTheory.Monodromy
