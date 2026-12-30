import Gln.GaussianModel.Ramanujan.Gaussian.CentralLimit
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.GradingAlongMesh
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Flag Maass Maass.HardSubspace₂.Charges Lin.Sub MeasureTheory ProbabilityTheory Filter Topology Finset

variable {L : Lin} [Tensor L] [Complete L] [IsRich L] {c η : ℝ}

theorem exists_view {M : GaussianFoundations.Flag (L.Sub Unit)} {n} (h : Mesh M c η n) : ∃ V, IsView M c η n V := by
  have le (k : ℕ) : M (c - η * k) ≤ M (c - η * ↑(k + 1)) := h.mono k.le_succ
  have sum := sum_range_sub (fun k : ℕ => rk (M (c - η * k))) n
  rw [Finset.sum_range, sum_sub_distrib, ← rk_pi, ← rk_pi, h.top] at sum
  obtain ⟨R, -, i⟩ := (rich_top (Ω := L)).exists_graphIso (F' := (⊥ : L.Sub Unit)) (F := ⊤) trivial trivial trivial trivial
    (pi_mono fun k : Fin n => le k.1) bot_le (sum.trans (by simp [h.bot]))
  let Y (y : GaussianFoundations.Flag (L.Sub Unit)) a := R.relImage (.pi fun k : Fin n => y (a + (c - η * k.1)))
  have e y z a b : rk (Y y a ⊓ Y z b) = ∑ k ∈ range n, rk (piece M c η k (y (a + (c - η * k))) ⊓ piece M c η k (z (b + (c - η * k)))) := by
    have := i.symm.rk_relImage (Y y a ⊓ Y z b)
    have p X : R.relSymm.relImage (R.relImage X) = _ := Eq.trans (by simp) (i.relPreimage_relImage X)
    rw [i.symm.relImage_inf bot_le, p, p] at this
    simp only [← pi_inf, ← pi_sup, rk_pi, inf_top_eq, excess_bot₂] at this
    simp only [Finset.sum_range, Between.rk_def, Between.val_inf, val_induce, inf_eq_left.2 (le _), sum_sub_distrib]; linarith
  exact ⟨fun y => ofVar (Y y) (fun _ _ l => relImage_mono le_rfl (pi_mono fun _ => by gcongr)) (h.memLp y) (by simp)
    fun t => (h.tail y t).trans (by simpa only [inf_idem] using (e y y t t).symm), h, e⟩

theorem exists_rounded {M : GaussianFoundations.Flag (L.Sub Unit)} {a b : ℝ} (h : M.LawSupportedIn (.Icc a b)) {J : Type} (s : Finset J) (y z : J → GaussianFoundations.Flag (L.Sub Unit))
    (pos : 0 < η) (l : ∑ j ∈ s, gap (y j) (z j) M ≤ η ^ 2) :
    ∃ c n V, IsView M c η n V ∧ ∀ j ∈ s, ∀ a b, (a + b) * rk (V (y j) a ⊓ V (z j) b) ≤ η := by
  obtain ⟨n, k⟩ := exists_nat_ge ((b + η - a) / η)
  obtain ⟨c, m, e⟩ := exists_shift (Integrates.sum s fun j => integrates_defect (y j) (z j) M) (fun _ => sum_nonneg fun _ _ => defect_nonneg ..) pos b n
  rw [lawSupportedIn_Icc_iff] at h; rw [div_le_iff₀ pos] at k
  obtain ⟨V, v⟩ := exists_view (M := M) (n := n) ⟨pos, h.2 c m.1, top_unique (h.1.ge.trans (M.step_le (by linarith [m.2])))⟩
  refine ⟨c, n, V, v, fun j m a b => (v.meet _ _ a b).trans (le_trans (sum_le_sum fun k _ => ?_) (e.trans ((div_le_iff₀ pos).2 (by linarith))))⟩
  exact single_le_sum (f := fun j => defect (y j) (z j) M _) (fun _ _ => defect_nonneg ..) m

omit [Complete L] [IsRich L] in
theorem sqTail_view {m : GaussianFoundations.Flag (L.Sub Unit)} {φ s n V} (v : IsView (m.comp φ s) c η n V) (l : η ≤ 1) (y : GaussianFoundations.Flag (L.Sub Unit)) (R : ℝ) :
    (V y).sqTail (3 * R + 3) ≤ 3 * ∫ x, max (x ^ 2 - R) 0 ∂diff y m + 3 * d2 (m.comp φ s) m ^ 2 := by
  have mφ := s.mono.measurable
  have i : Integrable (fun p : ℝ × ℝ => 3 * max ((p.1 - p.2) ^ 2 - R) 0) (joint y m) :=
    ((memLp_sub y m).integrable_sq.sub (integrable_const R)).pos_part.const_mul 3
  have j : Integrable (fun p : ℝ × ℝ => 3 * (φ p.2 - p.2) ^ 2) (joint y m) :=
    ((joint_snd y m ▸ ((s.memLp m).sub m.memLp).integrable_sq).comp_measurable measurable_snd).const_mul 3
  rw [sqTail, v.integral y fun x => max (x ^ 2 - _) 0, integral_diff y m fun x => max (x ^ 2 - R) 0, d2_comp_sq, ← integral_snd y m fun x => (φ x - x) ^ 2,
    ← integral_const_mul, ← integral_const_mul, ← integral_add i j]
  conv_lhs => rw [← y.comp_id .id, integral_joint_comp _ _ _ _ fun p => max ((p.1 - up c η p.2) ^ 2 - _) 0]
  refine integral_mono_of_nonneg (.of_forall (by simp)) (i.add j) (.of_forall fun p => max_le ?_ (by dsimp only; positivity))
  obtain ⟨a, b⟩ := up_mem (c := c) v.pos (φ p.2)
  have k (a b c : ℝ) : (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
  have : (up c η (φ p.2) - φ p.2) ^ 2 ≤ 1 := by nlinarith
  dsimp only; linarith [le_max_left ((p.1 - p.2) ^ 2 - R) 0, k (p.1 - p.2) (φ p.2 - p.2) (up c η (φ p.2) - φ p.2)]

abbrev Star (L : Lin) [Tensor L] : Lin := FieldUltrapower (hyperfilter ℕ) L

theorem exists_centred {I : Type} [Fintype I] {y : ℕ → I → GaussianFoundations.Flag (L.Sub Unit)} (mean : ∀ n i, (y n i).mean = 0) {D : I → I → ℝ}
    (h : ∀ i j, Tendsto (fun n => d2 (y n i) (y n j)) (hyperfilter ℕ) (𝓝 (D i j))) (o : I) :
    ∃ z : I → GaussianFoundations.Flag ((Star (Star L)).Sub Unit), (∀ i, 0 ≤ (z i).mean ∧ D i o ^ 2 ≤ ‖z i‖ ^ 2) ∧
      ∀ i j, d2 (z i) (z j) ^ 2 ≤ D i j ^ 2 ∧ (2 * (D i o ^ 2 + D j o ^ 2) ≤ D i j ^ 2 → z i + z j = 0) := by
  have (n : ℕ) : ∃ g : I → GaussianFoundations.Flag ((Star L).Sub Unit), (∀ i, (g i).mean = 0) ∧ ∀ i j, diff (g i) (g j) = gaussianReal 0 (d2 (y n i) (y n j) ^ 2).toNNReal := by
    obtain ⟨S, c, s⟩ := exists_sites (y n)
    obtain ⟨G, zero, e⟩ := exists_gaussian L c
    exact ⟨(G <| y n ·), fun i => by simpa [zero] using (moments_of_diff (d2_nonneg ..) (e _ 0 (s i) (isLat_class _).zero (mean ..) mean_zero)).1,
      fun i j => e _ _ (s i) (s j) (mean ..) (mean ..)⟩
  choose g m law using this
  have d n i j := (moments_of_diff (d2_nonneg ..) (law n i j)).2
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  choose φ s fin near using fun n : ℕ => (g n o).exists_finite (Nat.one_div_pos_of_nat (n := n))
  let M n := (g n o).comp (φ n) (s n)
  have near : Tendsto (fun n => d2 (M n) (g n o)) (hyperfilter ℕ) (𝓝 0) := squeeze_zero (by simp) near small
  have far i : Tendsto (fun n => d2 (g n i) (M n)) (hyperfilter ℕ) (𝓝 (D i o)) :=
    (h i o).congr_dist (squeeze_zero (by simp) (fun n => by simpa [← d, d2_comm (g n i), Real.dist_eq, abs_sub_comm] using abs_d2_sub_le (M n) (g n o) (g n i)) near)
  have mM : Tendsto (fun n => (M n).mean) (hyperfilter ℕ) (𝓝 0) := squeeze_zero_norm (fun n => by
    simpa [m] using (abs_mean_sub_le (M n) (g n o)).trans (le_of_sq_le_sq (by simpa using dist_sq_le (M n) (g n o)) (d2_nonneg (M n) (g n o)))) near
  let J : Finset (I × I) := {p | 2 * (D p.1 o ^ 2 + D p.2 o ^ 2) ≤ D p.1 p.2 ^ 2}
  let γ n := ∑ p ∈ J, gap (g n p.1) (g n p.2) (M n)
  have γ0 n : 0 ≤ γ n := sum_nonneg fun _ _ => gap_nonneg ..
  have tγ : Tendsto γ (hyperfilter ℕ) (𝓝 (∑ _ ∈ J, 0)) := tendsto_finsetSum _ fun p k => by
    have t : Tendsto (fun n => gap (g n p.1) (g n p.2) (M n)) (hyperfilter ℕ) (𝓝 ((D p.1 o ^ 2 + D p.2 o ^ 2) / 2 - D p.1 p.2 ^ 2 / 4)) := by
      simp only [gap, d]; exact ((((far _).pow 2).add ((far _).pow 2)).div_const 2).sub (((h _ _).pow 2).div_const 4)
    convert t; exact (ge_of_tendsto' t fun _ => gap_nonneg ..).antisymm (by linarith [(mem_filter.1 k).2])
  let η (n : ℕ) := √(γ n + 1 / (n + 1))
  have tη : Tendsto η (hyperfilter ℕ) (𝓝 0) := by simpa only [sum_const_zero, add_zero, Real.sqrt_zero] using (tγ.add small).sqrt
  have (n : ℕ) : ∃ a b, (M n).LawSupportedIn (.Icc a b) :=
    let ⟨a, b, k⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨(fin n).bddBelow, (fin n).bddAbove⟩; ⟨a, b, lawSupportedIn_comp _ _ measurableSet_Icc fun x => k ⟨x, rfl⟩⟩
  choose _ _ bdd using this
  choose c k V v meet using fun n => exists_rounded (η := η n) (bdd n) J (g n ·.1) (g n ·.2) (by have := γ0 n; positivity)
    (by rw [Real.sq_sqrt (by have := γ0 n; positivity)]; exact le_add_of_nonneg_right (by positivity))
  have U i : UnifSq (hyperfilter ℕ) fun n => V n (g n i) := fun ε pos => by
    obtain ⟨R, -, l⟩ := exists_tail (D i o ^ 2 + 1) (show 0 < ε / 6 by positivity)
    refine ⟨3 * R + 3, ?_⟩
    filter_upwards [tη.eventually_le_const one_pos, ((h i o).pow 2).eventually_le_const (lt_add_one _),
      (near.pow 2).eventually_le_const (show (0 : ℝ) ^ 2 < ε / 6 by simpa)] with n a b e
    have := sqTail_view (v n) a (g n i) R
    rw [law] at this; linarith [l _ b]
  choose z t using fun i => exists_tends (K := fun _ => Star L) (U i)
  have mz i : 0 ≤ (z i).mean := by
    simpa using le_of_tendsto_of_tendsto' (mM.neg.sub tη) ((t i).mean (U i)) fun n => by simpa [m] using (v n).le_mean (g n i)
  refine ⟨z, fun i => ⟨mz i, ?_⟩, fun i j => ⟨?_, fun l => ?_⟩⟩
  · simpa using le_of_tendsto_of_tendsto' (((tη.const_sub 1).mul ((far i).pow 2)).sub tη) (((t i).norm (U i)).pow 2) fun n => by
      simpa using (v n).le_norm (g n i)
  · rw [d2_sq]
    exact le_of_tendsto_of_tendsto' (((((t i).norm (U i)).pow 2).sub (((t i).pair (t j) (U i) (U j)).const_mul 2)).add (((t j).norm (U j)).pow 2))
      ((h i j).pow 2) fun n => by rw [← d2_sq, ← d]; exact (v n).d2_sq_le ..
  · refine eq_of_le_of_mean_le (add_nonpos_iff.2 fun a b pos => ?_) (by simpa using add_nonneg (mz i) (mz j))
    obtain ⟨Y, rY, nY⟩ := t i; obtain ⟨Z, rZ, nZ⟩ := t j
    have := le_of_tendsto_of_tendsto' (((flagLim ..).tendsto ((flagLim ..).inf (rY (a - (a + b) / 3)) (rZ (b - (a + b) / 3)))).const_mul _) tη
      fun n => meet n (i, j) (by simpa [J]) _ _
    refine rk_eq_zero.1 (le_antisymm (le_trans (rk_mono (inf_le_inf (nY (by linarith)).1 (nZ (by linarith)).1))
      (nonpos_of_mul_nonpos_right this (by linarith))) (rk_nonneg _))

end RamanujanBound.Gauss
