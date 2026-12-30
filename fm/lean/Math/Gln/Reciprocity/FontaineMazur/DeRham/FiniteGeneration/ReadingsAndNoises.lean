import Gln.Reciprocity.FontaineMazur.Traces.Readings.ShortBarycentres
import Gln.Reciprocity.FontaineMazur.Traces.Readings.ReadingsNoisesBoxes

noncomputable section

open Finset Function Real CatZeroCone EuclideanCone
open scoped RealInnerProductSpace Pointwise

namespace FontaineMazurTheory.Traces

theorem Digits.card_le_exp_neg_mul_spread {ℓ n : ℕ} [NeZero ℓ] {V σ : Type} [AddCommGroup V]
    [Module (ZMod (ℓ ^ n)) V] [Finite V] [Fintype σ] [DecidableEq σ] (S : Digits ℓ n)
    {f e : σ → V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)} {F : σ → V} {a : ZMod (ℓ ^ n)} (h : IsDual f F)
    (he : ∀ i j, e i (F j) = if i = j then a else 0) (x : V) :
    Nat.card {y // S.kept f F y = S.kept f F x ∧ S.reading e y = S.reading e x} ≤
      exp (-(Fintype.card σ * S.spread a S)) * Nat.card {y // S.kept f F y = S.kept f F x} := by
  have few : {y | S.kept f F y = S.kept f F x ∧ S.reading e y = S.reading e x}.ncard ≤
      (Set.univ.pi fun _ : σ => {z ∈ S.diff | a * z ∈ S.diff}).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun y i => S.low (f i y) - S.low (f i x)) (fun y hy i _ => ?_)
      fun y hy y' hy' same => (S.isFrame_kept h).eq y y' (hy.1.trans hy'.1.symm)
        (funext fun i => sub_left_injective (congrFun same i))
    have kept : e i y - S.low (f i y) * a = e i x - S.low (f i x) * a := by
      simpa [Digits.kept, he] using congrArg (e i) hy.1
    have top : e i y - S.low (e i y) = e i x - S.low (e i x) := congrFun hy.2 i
    exact ⟨S.sub_mem_diff (S.low_mem _) (S.low_mem _), _, S.low_mem (e i y), _, S.low_mem (e i x),
      by linear_combination kept - top⟩
  have many : Nat.card (σ → S.set) ≤ Nat.card {y // S.kept f F y = S.kept f F x} := by
    refine Nat.card_le_card_of_surjective (fun y i => ⟨_, S.low_mem (f i y.1)⟩) fun s => ?_
    obtain ⟨y, same, low⟩ := (S.isFrame_kept h).exists_pair x (∑ i, (s i).1 • F i)
    refine ⟨⟨y, same⟩, funext fun i => Subtype.ext ?_⟩
    simpa only [h.apply_sum, S.low_of_mem (s i).2] using congrFun low i
  have := NeZero.pos ℓ
  have all : (Nat.card (σ → S.set) : ℝ) = exp (Fintype.card σ * (S.k * log ℓ)) := by
    rw [Nat.card_fun, S.card_set, exp_nat_mul, exp_nat_mul, exp_log (by positivity)]
    simp
  grw [← many, all, ← exp_add]
  refine (Nat.cast_le.2 few).trans ((le_exp_log _).trans_eq (congrArg exp ?_))
  rw [log_ncard_pi, Digits.spread]
  ring

def Points.drift (P : Points) {V : Type} [AddCommGroup V] [Finite V] (x : P.Point V) : ℝ :=
  P.move (shear id) (P.sum x (P.whole V))

namespace Rep

variable (R : Rep) (P : Points) {n : ℕ} {σ : Type} (S : Digits R.ℓ n) {𝒞 : σ → R.Copy}

theorem relabel_left_reading (a : R.Γ) (𝒞 : σ → R.Copy) (g : R.Γ) :
    P.relabel (R.left n a) (P.info (R.reading S 𝒞 g)) =
      P.info (R.reading S (fun i => R.copy a * 𝒞 i) (g * a⁻¹)) :=
  P.relabel_info_eq _ fun x y => by simp [funext_iff, sampleReading_apply, left_apply]

variable [Fintype σ]

theorem inner_le_neg_mul_spread (h : Injective 𝒞) (g : R.Γ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ⟪P.info (R.reading S 𝒞 1), P.noise (R.kept S 𝒞 g)⟫ ≤
      -(Fintype.card σ * S.spread (R.trMod n g) S) + Hash.error R.ℓ (Fintype.card σ * S.logCardTops) Λ := by
  classical
  obtain ⟨e, -, card⟩ := R.card_sample n
  rw [← R.logRange_sampleReading S h 1]
  exact P.noise_inner_info_infoSubWhole_le R.prime.1 card (R.isUniform_sampleReading S h 1) (R.isUniform_kept S h g) hΛ
    (S.card_le_exp_neg_mul_spread (R.isDual_kept h g) fun i j => by simp [h.eq_iff])

theorem drift_reading_sq_le (h : Injective 𝒞) (g : R.Γ) :
    P.drift (P.info (R.reading S 𝒞 g)) ^ 2 ≤ 4 * (Fintype.card σ * S.carry S.diff) := by
  rw [Points.drift, ← P.info_id, Digits.carry]
  refine P.move_shear_info_sq_le (R.isUniform_sampleReading S h g) isUniform_id (R.reading S 𝒞 g) id fun x y =>
    ⟨_, fun i => S.top_add_add_sub_mem (R.read n (𝒞 i) g x) (R.read n (𝒞 i) g y) S.zero_mem_diff,
      funext fun i => ?_⟩
  simp [sampleReading_apply, sub_sub]

theorem drift_kept_sq_le (h : Injective 𝒞) (g : R.Γ) :
    P.drift (P.info (R.kept S 𝒞 g)) ^ 2 ≤ 4 * (Fintype.card σ * S.carry S.diff) := by
  rw [Points.drift, ← P.info_id, Digits.carry]
  refine P.move_shear_info_sq_le (R.isUniform_kept S h g) isUniform_id (R.kept S 𝒞 g)
    (fun c => ∑ i, c i • R.vec n (𝒞 i) g) fun x y => ?_
  simpa [kept] using S.exists_kept_add (R.isDual_kept h g) x y fun _ => S.zero_mem_diff

theorem exists_read_eq_right (x : R.Copy → R.Γ) {c : R.Copy} {g : R.Γ} {j : R.Index}
    (h : R.copy g = R.base j * R.copy (x c)) :
    ∃ μ : R.Copy × R.Index → ZMod (R.ℓ ^ n), R.read n c g = R.read n c (R.order.basis j * x c) +
      (R.ℓ : ZMod (R.ℓ ^ n)) • ∑ i, μ i • R.read n i.1 (R.order.basis i.2 * x i.1) := by
  obtain ⟨μ, hμ⟩ := R.exists_trMod_mul_eq n (g := g * (x c)⁻¹) (j := j) (by simp [h])
  refine ⟨fun i => if i.1 = c then μ i.2 else 0, Sample.hom_ext fun c' g' => ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single c fun c' ne => by simp [ne]]
  obtain rfl | ne := eq_or_ne c c'
  · simpa [R.trMod_mul_comm n g', mul_assoc] using hμ (x c * g')
  · simp [ne]

theorem exists_evaluation_right_eq_of_mem (x : R.Copy → R.Γ) (le : R.copyLevel ≤ S.k)
    (z : R.Copy × R.Index → ZMod (R.ℓ ^ n)) (hz : ∀ i, z i ∈ S.primePowerIdeal₂) :
    ∃ v, ∀ i, R.read n i.1 (R.order.basis i.2 * x i.1) v = z i := by
  have dual (i j : R.Copy × R.Index) : ∑ k, PadicInt.toZModPow n (R.order.dual i.2 k) *
      R.read n j.1 (R.order.basis j.2 * x j.1) (R.vec n i.1 ((x i.1)⁻¹ * R.order.basis k)) =
      if i = j then (R.ℓ : ZMod (R.ℓ ^ n)) ^ R.order.κ else 0 := by
    obtain e | ne := eq_or_ne i.1 j.1
    · simp [Prod.ext_iff, e, mul_assoc, R.trMod_mul_comm n (x j.1)⁻¹, sum_dual_mul_trMod]
    · simp [Prod.ext_iff, ne, ne.symm]
  choose u hu using fun i =>
    (pow_dvd_pow (R.ℓ : ZMod (R.ℓ ^ n)) (Nat.le_of_succ_le le)).trans (S.mem_primePowerIdeal_iff_pow_dvd.1 (hz i))
  refine ⟨∑ i, u i • ∑ k, PadicInt.toZModPow n (R.order.dual i.2 k) •
    R.vec n i.1 ((x i.1)⁻¹ * R.order.basis k), fun j => ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul, dual]
  simp [hu, mul_comm]

variable (M : Model) (φ : ∀ p, M.Place p → R.Γ) {w b X m : ℝ}
  (h : ∀ c, (M.integral (window w X) fun p v => if R.copy (φ p v) = c then 1 else 0) ≤ m)

include h

private theorem sum_sq_le (𝒞 : R.Index → R.Copy) :
    ∑ i : R.Copy × R.Index, (M.integral (window w X) fun p v =>
      if ∃ a, (R.copy (φ p v) * 𝒞 a, a) = i then 1 else 0) ^ 2 ≤ R.dim * m ^ 2 := by
  refine (sum_le_card_nsmul _ _ (m ^ 2) fun i _ => ?_).trans (by simp [dim])
  refine pow_le_pow_left₀ (M.integral_nonneg fun _ _ _ => by positivity)
    (le_trans (M.integral_mono fun p _ v => ?_) (h (i.1 * (𝒞 i.2)⁻¹))) 2
  by_cases e : ∃ a, (R.copy (φ p v) * 𝒞 a, a) = i
  · obtain ⟨a, rfl⟩ := e
    simp
  · rw [if_neg e]
    positivity

theorem norm_eta_left_reading_sq_le (le : R.copyLevel ≤ S.k) (hb : 0 < b) (hX : 0 < X) :
    ‖M.eta (fun p v => R.left n (φ p v)) (M.info (R.reading S R.base 1)) w b X‖ ^ 2 ≤
      R.dim * m ^ 2 * S.logCardTops := by
  simp only [Model.eta, relabel_left_reading, one_mul]
  exact (M.norm_barycentre_reading_sq_le S (pos := fun p v a => (R.copy (φ p v) * R.base a, a))
    hb hX (fun p v => R.isDual_sampleReading (𝒞 := fun a => R.copy (φ p v) * R.base a)
      ((mul_right_injective _).comp R.base_injective) (φ p v)⁻¹)
    (fun _ _ _ _ e => congrArg Prod.snd e)
    (fun i => R.read n i.1 (R.order.basis i.2 * (R.liftCopy i.1)⁻¹))
    (R.exists_evaluation_right_eq_of_mem S (fun c => (R.liftCopy c)⁻¹) le)
    fun p v a => R.exists_read_eq_right (fun c => (R.liftCopy c)⁻¹) (by simp)).trans
      (mul_le_mul_of_nonneg_right (R.sum_sq_le M φ h _) S.logCardTops_nonneg)

theorem noise_norm_eta_left_fibrePoint_sq_le (le : S.k + R.copyLevel ≤ n) (hb : 0 < b) (hX : 0 < X) :
    ‖M.eta (fun p v => R.left n (φ p v)) (M.noise (R.kept S (fun i => (R.base i)⁻¹) 1)) w b X‖ ^ 2 ≤
      R.dim * m ^ 2 * (S.k * log R.ℓ) := by
  simp only [Model.eta, relabel_left_noise, mul_one]
  exact (M.noise_norm_barycentre_infoSubWhole_sq_le S (pos := fun p v a => (R.copy (φ p v) * (R.base a)⁻¹, a))
    hb hX (fun p v => R.isDual_kept (𝒞 := fun a => R.copy (φ p v) * (R.base a)⁻¹)
      ((mul_right_injective _).comp R.inv_base_injective) (φ p v))
    (fun _ _ _ _ e => congrArg Prod.snd e)
    (fun i => R.vec n i.1 (R.liftCopy i.1 * R.order.basis i.2))
    (R.mem_tops_of_sum_smul_vector_eq_zero R.liftCopy S le)
    fun p v a => R.exists_vec_eq R.liftCopy (by simp)).trans
      (mul_le_mul_of_nonneg_right (R.sum_sq_le M φ h _) (by positivity))

end Rep

end FontaineMazurTheory.Traces
