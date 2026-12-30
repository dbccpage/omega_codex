import Gln.Reciprocity.FontaineMazur.Traces.Readings.SampleReadingsNoises
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Grading
import Gln.Reciprocity.FontaineMazur.Traces.Barycentre

noncomputable section

open Finset Function Real CatZeroCone EuclideanCone

namespace FontaineMazurTheory.Traces.Rep

variable (R : Rep) {n : ℕ} (x : R.Copy → R.Γ) (S : Digits R.ℓ n)

theorem exists_trMod_eq (n : ℕ) {x g : R.Γ} {j : R.Index} (h : R.copy g = R.copy x * R.base j) :
    ∃ μ : R.Index → ZMod (R.ℓ ^ n), ∀ y, R.trMod n (g * y) = R.trMod n (x * R.order.basis j * y) +
      R.ℓ * ∑ i, μ i * R.trMod n (x * R.order.basis i * y) := by
  obtain ⟨μ, hμ⟩ := R.exists_trMod_mul_eq n (g := x⁻¹ * g) (j := j) (by simp [h])
  refine ⟨μ, fun y => ?_⟩
  simpa only [← mul_assoc, ← R.trMod_mul_comm n x, mul_inv_cancel, one_mul] using hμ (y * x)

theorem exists_read_eq {c : R.Copy} {g : R.Γ} {j : R.Index} (h : R.copy g = R.copy (x c) * R.base j) :
    ∃ μ : R.Copy × R.Index → ZMod (R.ℓ ^ n), R.read n c g = R.read n c (x c * R.order.basis j) +
      (R.ℓ : ZMod (R.ℓ ^ n)) • ∑ i, μ i • R.read n i.1 (x i.1 * R.order.basis i.2) := by
  obtain ⟨μ, hμ⟩ := R.exists_trMod_eq n h
  refine ⟨fun i => if i.1 = c then μ i.2 else 0, Sample.hom_ext fun c' g' => ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single c fun c' ne => by simp [ne]]
  obtain rfl | ne := eq_or_ne c c'
  · simp [R.trMod_mul_comm n g', hμ]
  · simp [ne]

theorem exists_vec_eq {c : R.Copy} {g : R.Γ} {j : R.Index} (h : R.copy g = R.copy (x c) * R.base j) :
    ∃ μ : R.Copy × R.Index → ZMod (R.ℓ ^ n), R.vec n c g = R.vec n c (x c * R.order.basis j) +
      (R.ℓ : ZMod (R.ℓ ^ n)) • ∑ i, μ i • R.vec n i.1 (x i.1 * R.order.basis i.2) := by
  obtain ⟨μ, hμ⟩ := R.exists_trMod_eq n h
  refine ⟨fun i => if i.1 = c then μ i.2 else 0, Sample.ext fun c' g' => ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single c fun c' ne => by simp [ne]]
  by_cases e : c' = c <;> simp [e, hμ]

theorem sum_dual_mul_read (i j : R.Copy × R.Index) :
    ∑ k, PadicInt.toZModPow n (R.order.dual i.2 k) *
      R.read n j.1 (x j.1 * R.order.basis j.2) (R.vec n i.1 (R.order.basis k * (x i.1)⁻¹)) =
    if i = j then (R.ℓ : ZMod (R.ℓ ^ n)) ^ R.order.κ else 0 := by
  obtain e | ne := eq_or_ne i.1 j.1
  · simp [Prod.ext_iff, e, mul_assoc, sum_dual_mul_trMod]
  · simp [Prod.ext_iff, ne, ne.symm]

theorem exists_trace_eq_of_mem_tops (le : R.copyLevel ≤ S.k) (z : R.Copy × R.Index → ZMod (R.ℓ ^ n))
    (hz : ∀ i, z i ∈ S.primePowerIdeal₂) : ∃ v, ∀ i, R.read n i.1 (x i.1 * R.order.basis i.2) v = z i := by
  choose u hu using fun i =>
    (pow_dvd_pow (R.ℓ : ZMod (R.ℓ ^ n)) (Nat.le_of_succ_le le)).trans (S.mem_primePowerIdeal_iff_pow_dvd.1 (hz i))
  refine ⟨∑ i, u i • ∑ k, PadicInt.toZModPow n (R.order.dual i.2 k) •
    R.vec n i.1 (R.order.basis k * (x i.1)⁻¹), fun j => ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul, sum_dual_mul_read]
  simp [hu, mul_comm]

theorem mem_tops_of_sum_smul_vector_eq_zero (le : S.k + R.copyLevel ≤ n)
    (z : R.Copy × R.Index → ZMod (R.ℓ ^ n))
    (h : ∑ i, z i • R.vec n i.1 (x i.1 * R.order.basis i.2) = 0) (i : R.Copy × R.Index) :
    z i ∈ S.primePowerIdeal₂ := by
  let f := ∑ k, PadicInt.toZModPow n (R.order.dual i.2 k) • R.read n i.1 (R.order.basis k * (x i.1)⁻¹)
  have dual (j : R.Copy × R.Index) : f (R.vec n j.1 (x j.1 * R.order.basis j.2)) =
      if i = j then (R.ℓ : ZMod (R.ℓ ^ n)) ^ R.order.κ else 0 := by
    rw [← R.sum_dual_mul_read x, LinearMap.sum_apply]
    exact sum_congr rfl fun k _ => congrArg (_ * ·) (if_congr eq_comm (R.trMod_mul_comm ..) rfl)
  have zero : z i * (R.ℓ : ZMod (R.ℓ ^ n)) ^ R.order.κ = 0 := by simpa [dual] using congrArg f h
  obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (z i)
  rw [← hm, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at zero
  rw [S.mem_primePowerIdeal_iff_pow_dvd, ← hm, ← Nat.cast_pow]
  refine Nat.cast_dvd_cast (Nat.dvd_of_mul_dvd_mul_right (pow_pos R.prime.1.pos R.order.κ) ?_)
  rw [← pow_add]
  exact (pow_dvd_pow _ (Nat.le_of_succ_le le)).trans zero

theorem inv_base_injective : Injective fun i => (R.base i)⁻¹ := inv_injective.comp R.base_injective

variable (M : Model) (φ : ∀ p, M.Place p → R.Γ) {b X m : ℝ}

private theorem sum_sq_le
    (h : ∀ c, (M.integral (window 1 X) fun p v => if R.copy (φ p v) = c then 1 else 0) ≤ m)
    (place : R.Copy → R.Index → R.Copy) (back : R.Copy → R.Index → R.Copy)
    (inverse : ∀ c a, back (place c a) a = c) :
    ∑ i : R.Copy × R.Index, (M.integral (window 1 X) fun p v =>
      if ∃ a, (place (R.copy (φ p v)) a, a) = i then 1 else 0) ^ 2 ≤ R.dim * m ^ 2 := by
  refine (sum_le_card_nsmul _ _ (m ^ 2) fun i _ => ?_).trans (by simp [dim])
  refine pow_le_pow_left₀ (M.integral_nonneg fun _ _ _ => by positivity)
    (le_trans (M.integral_mono fun p _ v => ?_) (h (back i.1 i.2))) 2
  by_cases e : ∃ a, (place (R.copy (φ p v)) a, a) = i
  · obtain ⟨a, rfl⟩ := e
    simp [inverse]
  · rw [if_neg e]
    positivity

theorem norm_eta_info_reading_sq_le (le : R.copyLevel ≤ S.k) (hb : 0 < b) (hX : 0 < X)
    (h : ∀ c, (M.integral (window 1 X) fun p v => if R.copy (φ p v) = c then 1 else 0) ≤ m) :
    ‖M.eta (fun p v => R.right n (φ p v)) (M.info (R.reading S R.base 1)) 1 b X‖ ^ 2 ≤
      R.dim * m ^ 2 * S.logCardTops := by
  simp only [Model.eta, relabel_right_info_reading, mul_one]
  refine (M.norm_barycentre_reading_sq_le S (pos := fun p v a => (R.base a * (R.copy (φ p v))⁻¹, a))
    hb hX (fun p v => R.isDual_sampleReading (𝒞 := fun a => R.base a * (R.copy (φ p v))⁻¹)
      ((mul_left_injective _).comp R.base_injective) (φ p v))
    (fun _ _ _ _ e => congrArg Prod.snd e)
    (fun i => R.read n i.1 ((R.liftCopy i.1)⁻¹ * R.order.basis i.2))
    (R.exists_trace_eq_of_mem_tops (fun c => (R.liftCopy c)⁻¹) S le)
    fun p v a => R.exists_read_eq (fun c => (R.liftCopy c)⁻¹) (by simp)).trans ?_
  exact mul_le_mul_of_nonneg_right (R.sum_sq_le M φ h (fun c a => R.base a * c⁻¹)
    (fun c a => c⁻¹ * R.base a) (by simp)) S.logCardTops_nonneg

theorem norm_eta_noise_sq_le (le : S.k + R.copyLevel ≤ n) (hb : 0 < b) (hX : 0 < X)
    (h : ∀ c, (M.integral (window 1 X) fun p v => if R.copy (φ p v) = c then 1 else 0) ≤ m) :
    ‖M.eta (fun p v => R.left n (φ p v)) (M.noise (R.kept S (fun i => (R.base i)⁻¹) 1)) 1 b X‖ ^ 2 ≤
      R.dim * m ^ 2 * (S.k * log R.ℓ) := by
  simp only [Model.eta, relabel_left_noise, mul_one]
  refine (M.noise_norm_barycentre_infoSubWhole_sq_le S (pos := fun p v a => (R.copy (φ p v) * (R.base a)⁻¹, a))
    hb hX (fun p v => R.isDual_kept (𝒞 := fun a => R.copy (φ p v) * (R.base a)⁻¹)
      ((mul_right_injective _).comp R.inv_base_injective) (φ p v))
    (fun _ _ _ _ e => congrArg Prod.snd e)
    (fun i => R.vec n i.1 (R.liftCopy i.1 * R.order.basis i.2))
    (R.mem_tops_of_sum_smul_vector_eq_zero R.liftCopy S le)
    fun p v a => R.exists_vec_eq R.liftCopy (by simp)).trans ?_
  exact mul_le_mul_of_nonneg_right (R.sum_sq_le M φ h (fun c a => c * (R.base a)⁻¹)
    (fun c a => c * R.base a) (by simp)) (by positivity)

end FontaineMazurTheory.Traces.Rep
