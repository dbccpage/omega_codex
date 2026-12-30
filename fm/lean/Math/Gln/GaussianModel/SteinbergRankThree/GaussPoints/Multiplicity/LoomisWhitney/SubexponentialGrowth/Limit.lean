import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.SubexponentialGrowth.HullBound

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {W : Sys Ω} {N A B : Ω.Sub Unit} {Λ ε : ℝ}

theorem raw_sys_mul_le_add_of_near_kernel (n : k N) (w : k W.source) (l : 0 ≤ Λ) (e : exc B A ≤ ε) :
    (sys N A * W).raw k Λ ≤ W.raw k (ε * Λ) + (sys N B * W).raw k Λ := by
  obtain ⟨K, s, h, -⟩ := Sys.exists_minimiser w (mul_nonneg ((exc_nonneg ..).trans e) l)
  have := K.rank_nonneg
  grw [(s.mul_left (Sys.source_mem_sys.2 n)).unnormalizedHull_le_add l, Sys.mul_le_add_inf n s.source l A B, (s.mul_left (Sys.source_mem_sys.2 n)).raw_le_raw l,
    inf_le_right, e, h, Sys.size_mul, Sys.size_mul]
  linarith [mul_le_mul_of_nonneg_right (sys N A).size_le_one (sub_nonneg.2 s.size_le)]

theorem slow_of_near (n : k N) (p : 0 < exc N A) (h : ∀ ε > 0, ∃ B, dist A B < ε ∧ (0 < exc N B → HasSubexponentialMultiplicity k (sys N B))) : Slow k (sys N A) := by
  intro q q1 σ σ0
  obtain ⟨s, s1, rfl⟩ : ∃ s > 1, s ^ 2 = q := ⟨√q, Real.lt_sqrt_of_sq_lt (by simpa), Real.sq_sqrt (by linarith)⟩
  obtain ⟨η, e, small, lt⟩ : ∃ η > (0 : ℝ), η ^ 2 < exc N A ∧ (1 + η) * (exc N A + η ^ 2) + η < s * exc N A :=
    ((ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using lt_mul_of_one_lt_left p s1))).exists_gt
  obtain ⟨B, d, few⟩ := h _ (pow_pos e 2)
  have ab := (excess_le_dist₂ A B).trans d.le
  have ba := (excess_le_dist₂ B A).trans (dist_comm A B ▸ d.le)
  obtain ⟨C, few⟩ := few (by linarith [excess_triangle₄ N B A]) (1 + η) (by simpa)
  set ρ := (1 + η) * (exc N A + η ^ 2) with eρ
  have src (A) (a : ℕ) : k (sys N A ^ a).source := ((Sys.isSub_sys n le_rfl A).pow (Sys.source_mem_sys.2 n) a).source
  have key (a : ℕ) : ∀ (b : ℕ), ∀ L ≥ 0, (sys N A ^ a * sys N B ^ b).raw k (L ^ 2) ≤ max C 1 * L * (ρ + η) ^ a * ρ ^ b := by
    induction a with intro b L l
    | zero =>
      have : (sys N B ^ b).hull k (L ^ 2) ≤ max C 1 * L * (1 + η) ^ b := by
        obtain o | o := le_total L 1
        · grw [Sys.hull_le (src ..) (sq_nonneg L), ← one_le_pow₀ (a := 1 + η) (by linarith), ← le_max_right]; nlinarith
        · grw [few b _ (sq_nonneg L), ← o, ← le_max_left, mul_one]
      have r : exc N B ≤ exc N A + η ^ 2 := by linarith [excess_triangle₄ N A B]
      have z := exc_nonneg N B
      grw [pow_zero, one_mul, ← Sys.rank_mul_hull (src ..) (sq_nonneg L), Sys.rank_pow, Sys.rank_sys, this, r, eρ, mul_pow]
      exact le_of_eq (by ring)
    | succ a i =>
      grw [pow_succ', mul_assoc, raw_sys_mul_le_add_of_near_kernel n (Sys.source_mem_mul (src ..) (src ..)) (sq_nonneg L) ba, ← mul_pow, mul_left_comm, ← pow_succ',
        i _ _ (mul_nonneg e.le l), i _ _ l]
      exact le_of_eq (by ring)
  obtain ⟨a, a0, le⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one (by positivity)).2 lt)).const_mul (max C 1)).eventually_le_const (u := σ) (by simpa))).exists
  refine ⟨a, a0, ?_⟩
  grw [Sys.hull_eq_div, Sys.rank_pow, Sys.rank_sys, pow_right_comm, ← mul_one (sys N A ^ a), ← pow_zero (sys N B), key _ _ _ (by positivity), ← le,
    div_pow, mul_pow s]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.Gauss
