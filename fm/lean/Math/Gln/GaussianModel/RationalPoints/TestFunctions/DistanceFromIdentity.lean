import Gln.GaussianModel.RationalPoints.TestFunctions.Defs

noncomputable section
namespace GaussianFoundations.Points.Tests
open Filter Topology MeasureTheory Set Metric
open Zeros (URep)
open scoped Matrix Matrix.Norms.Frobenius
variable {Z : Flow} (z w : Z)

theorem norm_mul_hom (σ : URep Z) (z) (M : Matrix σ.ι σ.ι ℂ) : ‖M * σ.hom z‖ = ‖M‖ := by
  rw [← norm_star, star_mul, ← σ.unitary, σ.norm_hom_mul, norm_star]

theorem norm_hom_inv_mul (σ : URep Z) : ‖σ.hom (z⁻¹ * w) - 1‖ = ‖σ.hom w - σ.hom z‖ := by
  rw [← σ.norm_hom_mul z]; simp [mul_sub, ← mul_assoc]

theorem size_nonneg : 0 ≤ size z := by unfold size; positivity
theorem abs_pos_le_size : |Z.pos z| ≤ size z := le_add_of_nonneg_right (norm_nonneg _)
theorem norm_le_size : ‖(faithful Z).hom z - 1‖ ≤ size z := le_add_of_nonneg_left (abs_nonneg _)
@[simp] theorem size_one : size (1 : Z) = 0 := by simp [size]
@[simp] theorem size_real (t : ℝ) : size (Z.real t) = |t| := by simp [size, URep.real]

@[fun_prop] theorem continuous_size : Continuous (size (Z := Z)) :=
  Z.continuous_pos.abs.add ((faithful Z).continuous.sub continuous_const).norm

theorem size_inv_mul : size (z⁻¹ * w) = |Z.pos w - Z.pos z| + ‖(faithful Z).hom w - (faithful Z).hom z‖ := by
  rw [size, norm_hom_inv_mul]; simp [neg_add_eq_sub]

@[simp] theorem size_inv : size z⁻¹ = size z := by
  rw [← mul_one z⁻¹, size_inv_mul, norm_sub_rev]; simp [size]

theorem size_mul_le : size (z * w) ≤ size z + size w := by
  rw [← size_inv z, ← inv_inv z, size_inv_mul, inv_inv, size, size, norm_sub_rev _ 1, norm_sub_rev ((faithful Z).hom w) 1]
  have := norm_sub_le (1 - (faithful Z).hom z⁻¹) (1 - (faithful Z).hom w)
  rw [sub_sub_sub_cancel_left] at this
  linarith [abs_sub (Z.pos w) (Z.pos z⁻¹)]

theorem size_comm : size (z * w) = size (w * z) := by
  rw [size, size, ← norm_mul_hom _ z, ← (faithful Z).norm_hom_mul z (_ - 1 : Matrix _ _ ℂ)]
  simp [add_comm, mul_sub, sub_mul, mul_assoc]

@[simp] theorem size_conj : size (w * z * w⁻¹) = size z := by rw [size_comm]; simp

theorem size_pow_le (n : ℕ) : size (z ^ n) ≤ n * size z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; push_cast; linarith [size_mul_le (z ^ n) z]

theorem tendsto_size : Tendsto (size (Z := Z)) (𝓝 1) (𝓝 0) := continuous_size.tendsto' _ _ size_one

theorem exists_faithful (lie : Z.Lie) : ∃ σ : URep Z, ∀ z, Z.pos z = 0 → σ.hom z = 1 → z = 1 := by
  obtain ⟨V, n, h⟩ := lie
  have : Nonempty (URep Z) := ⟨.one Z⟩
  obtain ⟨σ, s⟩ := (Z.isCompact_ker.diff (isOpen_interior (s := V))).elim_directed_cover (fun σ : URep Z => {z | σ.hom z ≠ 1})
    (fun σ => isOpen_ne.preimage σ.continuous) (fun z m => by
      by_contra c
      obtain rfl : z = 1 := congrArg Subtype.val (Zeros.eq_one_of_forall_unitaryRep (a := ⟨z, m.1⟩) (by simpa using c))
      exact m.2 (mem_interior_iff_mem_nhds.2 n))
    fun σ ρ => ⟨σ.sum ρ, fun z m e => m (Matrix.fromBlocks_inj.1 (e.trans Matrix.fromBlocks_one.symm)).1,
      fun z m e => m (Matrix.fromBlocks_inj.1 (e.trans Matrix.fromBlocks_one.symm)).2.2.2⟩
  exact ⟨σ, fun z p e => (h (Z.ker ⊓ σ.hom.ker) fun z m => interior_subset (by_contra fun c => s ⟨m.1, c⟩ m.2)).le ⟨p, e⟩⟩

theorem size_pos (lie : Z.Lie) {z : Z} (n : z ≠ 1) : 0 < size z := by
  refine lt_of_not_ge fun h => n ?_
  have e := sub_eq_zero.1 (norm_le_zero_iff.1 ((norm_le_size z).trans h))
  rw [faithful, dite_eq_left (exists_faithful lie)] at e
  exact (exists_faithful lie).choose_spec z (abs_nonpos_iff.1 ((abs_pos_le_size z).trans h)) e

theorem isCompact_abs_pos_le (r : ℝ) : IsCompact {z : Z | |Z.pos z| ≤ r} := by simpa only [abs_le] using Z.isCompact_setOf_pos_mem_Icc (-r) r

theorem exists_size_subset (lie : Z.Lie) {U : Set Z} (n : U ∈ 𝓝 1) : ∃ δ > 0, ∀ z, size z ≤ δ → z ∈ U := by
  obtain ⟨δ, p, h⟩ := ((isCompact_abs_pos_le 1).diff (isOpen_interior (s := U))).exists_forall_le' (a := 0) continuous_size.continuousOn
    fun z m => size_pos lie fun e => m.2 (e ▸ mem_interior_iff_mem_nhds.2 n)
  refine ⟨min 1 (δ / 2), by positivity, fun z l => interior_subset (by_contra fun c => ?_)⟩
  rw [le_min_iff] at l
  linarith [h z ⟨(abs_pos_le_size z).trans l.1, c⟩]

theorem exists_norm_le (lie : Z.Lie) (σ : URep Z) : ∃ C ≥ 0, ∀ z, ‖σ.hom z - 1‖ ≤ C * size z := by
  obtain ⟨δ, p, h⟩ := exists_size_subset lie ((σ.continuous.tendsto' 1 1 (map_one _)) (closedBall_mem_nhds 1 one_half_pos))
  simp only [mem_preimage, mem_closedBall_iff_norm] at h
  have b z : ‖σ.hom z - 1‖ ≤ 2 * ‖(1 : Matrix σ.ι σ.ι ℂ)‖ := by
    have := σ.norm_hom_mul z 1; rw [mul_one] at this; linarith [norm_sub_le (σ.hom z) 1]
  refine ⟨4 * ‖(1 : Matrix σ.ι σ.ι ℂ)‖ / δ, by positivity, fun z => ?_⟩
  obtain rfl | ne := eq_or_ne z 1
  · simp
  have s := size_pos lie ne
  have key (n : ℕ) (l : n ≤ ⌈δ / size z⌉₊) : ‖σ.hom (z ^ n) - 1 - (n : ℝ) • (σ.hom z - 1)‖ ≤ n * ‖σ.hom z - 1‖ / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := norm_add_le_of_le (ih (Nat.le_of_succ_le l)) (norm_mul_le_of_le
        (h (z ^ n) ((size_pow_le z n).trans ((lt_div_iff₀ s).1 (Nat.lt_ceil.1 l)).le)) (le_refl ‖σ.hom z - 1‖))
      refine le_trans (le_of_eq ?_) (this.trans (by push_cast; linarith))
      congr 1; simp only [pow_succ, map_mul, Nat.cast_succ, add_smul, one_smul]; noncomm_ring
  have := norm_sub_le_of_le (b (z ^ ⌈δ / size z⌉₊)) (key _ le_rfl)
  rw [sub_sub_cancel, norm_smul, Real.norm_natCast] at this
  have l : δ / size z * ‖σ.hom z - 1‖ ≤ 4 * ‖(1 : Matrix σ.ι σ.ι ℂ)‖ := by grw [Nat.le_ceil (δ / size z)]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ s] at l
  rwa [div_mul_eq_mul_div, le_div_iff₀' p]

variable (Z) in
abbrev Ambient : Type := ℝ × Matrix (faithful Z).ι (faithful Z).ι ℂ

def emb : Ambient Z := (Z.pos z, (faithful Z).hom z - 1)

@[simp] theorem emb_one : emb (1 : Z) = 0 := by simp [emb]
@[fun_prop] theorem continuous_emb : Continuous (emb (Z := Z)) := Z.continuous_pos.prodMk ((faithful Z).continuous.sub continuous_const)
theorem norm_emb_le : ‖emb z‖ ≤ size z := max_le (abs_pos_le_size z) (norm_le_size z)

theorem size_inv_mul_le : size (z⁻¹ * w) ≤ 2 * ‖emb w - emb z‖ := by
  rw [size_inv_mul, two_mul]
  exact add_le_add (norm_fst_le (emb w - emb z)) (le_trans (by simp [emb]) (norm_snd_le (emb w - emb z)))

theorem size_le : size z ≤ 2 * ‖emb z‖ := by simpa using size_inv_mul_le 1 z

theorem norm_emb_mul : ‖emb (z * w) - emb z - emb w‖ ≤ size z * size w := by
  refine max_le (by simpa [emb] using mul_nonneg (size_nonneg z) (size_nonneg w))
    (le_trans (le_of_eq ?_) (norm_mul_le_of_le (norm_le_size z) (norm_le_size w)))
  congr 1; simp only [emb, Prod.snd_sub, map_mul]; noncomm_ring

theorem exists_volume_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : Z → E} (c : Continuous e)
    (h : ∀ z w, size (z⁻¹ * w) ≤ 2 * ‖e w - e z‖) : ∃ C : ℝ, ∃ n : ℕ, ∀ r > 0, r ≤ 1 → r ^ n ≤ C * volume.real {z : Z | size z ≤ 4 * r} := by
  borelize E
  let μ : Measure E := .addHaar
  obtain ⟨R, b⟩ := (Z.isCompact_setOf_pos_mem_Icc 0 1).exists_bound_of_continuousOn c.continuousOn
  have p : 0 < μ.real (closedBall 0 1) := ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  refine ⟨μ.real (closedBall 0 (R + 1)) / μ.real (closedBall 0 1), Module.finrank ℝ E, fun r r0 r1 => ?_⟩
  let ν : Measure Z := volume.restrict {z | 0 ≤ Z.pos z ∧ Z.pos z ≤ 1}
  have m : MeasurableSet {p : Z × E | dist p.2 (e p.1) ≤ r} := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have key : ∫⁻ z, μ (closedBall (e z) r) ∂ν ≤ ∫⁻ v, (closedBall 0 (R + 1)).indicator (fun _ => volume {z : Z | size z ≤ 4 * r}) v ∂μ := by
    refine ((Measure.prod_apply (μ := ν) (ν := μ) m).symm.trans (Measure.prod_apply_symm m)).trans_le (lintegral_mono fun v => ?_)
    rw [Measure.restrict_apply' (Z.isCompact_setOf_pos_mem_Icc 0 1).measurableSet]
    obtain q | ⟨z, z1, z2⟩ := eq_empty_or_nonempty ({z | dist v (e z) ≤ r} ∩ {z | 0 ≤ Z.pos z ∧ Z.pos z ≤ 1})
    · simp [q]
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 (by linarith [norm_le_of_mem_closedBall z1, b z z2])),
      ← measure_preimage_mul volume z⁻¹ {z : Z | size z ≤ 4 * r}]
    refine measure_mono fun w w1 => (h z w).trans ?_
    rw [← dist_eq_norm]; linarith [dist_triangle_left (e w) (e z) v, show dist v (e w) ≤ r from w1.1, z1.out]
  simp only [μ.addHaar_closedBall' _ r0.le, lintegral_const, ν, Measure.restrict_apply_univ, Z.volume_pos_mem_Icc,
    lintegral_indicator_const measurableSet_closedBall] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ p, mul_comm (μ.real _)]
  simpa [r0.le, Measure.real] using ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top_of_subset
    (fun z (m : z ∈ {z | size z ≤ 4 * r}) => (abs_pos_le_size z).trans m) (isCompact_abs_pos_le (4 * r)).measure_ne_top) measure_closedBall_lt_top.ne) key

theorem exists_volume_ge (Z : Flow) : ∃ C : ℝ, ∃ n : ℕ, ∀ r > 0, r ≤ 1 → r ^ n ≤ C * volume.real {z : Z | size z ≤ 4 * r} :=
  exists_volume_aux continuous_emb size_inv_mul_le

end GaussianFoundations.Points.Tests
