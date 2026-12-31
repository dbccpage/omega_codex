import Gln.GaussianModel.RankTwo.Lattices.NeighbourEquidistribution
import Gln.GaussianModel.RankTwo.Planes.Degree.CongruentDirections
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace RankTwoForms.Degree
open Lattices Planes Filter Topology MeasureTheory
variable {φ : Lattices.Lat → ℝ} {ε δ : ℝ}

theorem eventually_hecke (c : Continuous φ) (s : HasCompactSupport φ) (o : 0 < ε) (Λ : Lattices.Lat) :
    ∀ᶠ p : RayPrime in cofinite, (p + 1) * ((∫ x, φ x) - 2 * ε) ≤ hecke p φ Λ := by
  have a : ∀ᶠ u : G in 𝓝 1, ∀ x ∈ tsupport φ, |φ (u • x) - φ x| < ε :=
    s.eventually_forall_of_forall_eventually fun x _ => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨U, H, u, one⟩ := eventually_nhds_iff.1 (a.and ((continuous_inv.tendsto' 1 1 inv_one).eventually a))
  replace H u (m : u ∈ U) x : φ (u • x) ≤ φ x + ε := by
    have := (H u m).2 (u • x)
    rw [inv_smul_smul] at this
    by_cases i : x ∈ tsupport φ; · linarith [lt_of_abs_lt ((H u m).1 x i)]
    by_cases j : u • x ∈ tsupport φ; · linarith [neg_lt_of_abs_lt (this j)]
    simp [image_eq_zero_of_notMem_tsupport i, image_eq_zero_of_notMem_tsupport j, o.le]
  have w := isOpenMap_smul_of_sigmaCompact Λ U u
  have pos : 0 < volume.real ((· • Λ) '' U) := ENNReal.toReal_pos (w.measure_ne_zero _ ⟨_, 1, one, rfl⟩) (by simp)
  have f : MemLp φ 2 := c.memLp_of_hasCompactSupport s
  filter_upwards [((((tendsto_rpow_neg_atTop (y := 1 / 20) (by simp)).comp tendsto_prime).const_mul 4).mul_const (∫ x, φ x ^ 2)).eventually_lt_const
    (u := ε ^ 2 * volume.real ((· • Λ) '' U)) (by simp [o, pos])] with p l
  contrapose! l
  refine le_trans ?_ ((hecke_sq p f).trans (by simp [neg_div]))
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) (((memLp_hecke p f).mul_const _).sub (memLp_const _)).integrable_sq (ε ^ 2))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
  rintro _ ⟨u, m, rfl⟩
  have : hecke p φ (u • Λ) / (p + 1) ≤ (∫ x, φ x) - ε := by
    grw [div_le_iff₀ (by positivity), hecke_smul p, hecke, Finset.sum_le_sum fun i _ => H u m _, Finset.sum_add_distrib, ← hecke, l]
    simp; linarith
  rw [Set.mem_ofPred, Pi.sub_apply, ← div_eq_mul_inv]; nlinarith

theorem sum_bubbles (p : RayPrime) (B : G) (j) {C} (l : ∀ x, φ x ≤ C) :
    hecke p φ (B * hop (.unit j) : G) ≤ C + ∑ b : Fin p, φ (B * upper (b : Adele) * hop (.unit j * p.leg) : G) := by
  obtain ⟨σ, e⟩ := exists_bubbles p B j
  grw [hecke, ← (Finset.univ.map σ).sum_compl_add_sum, Finset.sum_le_card_nsmul _ᶜ _ C fun _ _ => l _]
  simp [Finset.card_compl, e]

theorem exists_lattices (c : Continuous φ) (z : ∀ x, 0 ≤ φ x) (i : Integrable φ) (o : 0 < ε) (k : 0 < δ) : ∃ (S : Finset Lattices.Lat) (ψ : Lattices.Lat → ℝ),
    (∀ y, 0 < ψ y → ∃ x ∈ S, ψ y ≤ φ x ∧ ∃ u : G, move u ≤ δ ∧ u • x = y) ∧
    ∀ (B : G) (j), ∀ᶠ p : RayPrime in cofinite, p * ((∫ x, φ x) - 5 * ε) ≤ ∑ b : Fin p, ψ (B * upper (b : Adele) * hop (.unit j * p.leg) : G) := by
  obtain ⟨g, s, near, cont, int⟩ := i.exists_hasCompactSupport_integral_sub_le o
  replace s : HasCompactSupport fun x => min (g x) (φ x) := s.mono fun x h e => h (by simp [e, z])
  replace near : (∫ x, φ x) - ∫ x, min (g x) (φ x) ≤ ε := (integral_sub i (int.inf i)).ge.trans
    ((integral_mono (i.sub (int.inf i)) (i.sub int).norm fun x => by simp only [Pi.sub_apply, Pi.inf_apply, Real.norm_eq_abs]; grind).trans near)
  obtain ⟨S, -, cover⟩ := s.elim_nhds_subcover (fun x => {y | φ y ≤ φ x + ε} ∩ (· • x) '' {u : G | move u < δ}) fun x _ =>
    inter_mem ((c.tendsto x).eventually_le_const (by simpa))
      ((isOpenMap_smul_of_sigmaCompact x _ (isOpen_lt continuous_move continuous_const)).mem_nhds ⟨1, by simpa⟩)
  refine ⟨S, fun x => min (g x) (φ x) - ε, fun y p => ?_, fun B j => ?_⟩
  · obtain ⟨x, m, l, u, h, e⟩ := Set.mem_iUnion₂.1 (cover (subset_tsupport _ (o.trans (sub_pos.1 p)).ne'))
    exact ⟨x, m, by grind, u, le_of_lt h, e⟩
  obtain ⟨C, le⟩ := s.exists_bound_of_continuous (cont.min c)
  filter_upwards [eventually_hecke (cont.min c) s o (B * hop (.unit j) : G), (tendsto_prime.atTop_mul_const o).eventually_ge_atTop (C - ((∫ x, min (g x) (φ x)) - 2 * ε))] with p h big
  grw [sum_bubbles p B j fun x => le_of_abs_le (le x)] at h
  simp only [Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul]
  linear_combination h + big + (p : ℝ) * near

end RankTwoForms.Degree
