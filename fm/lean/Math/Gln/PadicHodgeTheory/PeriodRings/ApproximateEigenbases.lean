import Gln.PadicHodgeTheory.PeriodRings.NearlyVanishingEigenvectors

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

theorem smul_mat_cancel {D : Type} [CommRing D] [IsDomain D] {d : ℕ} {a : D} (h : a ≠ 0)
    {X Y : Matrix (Fin d) (Fin d) D} (e : a • X = a • Y) : X = Y := smul_right_injective _ h e

theorem mul_eq_smul_comm {D : Type} [CommRing D] [IsDomain D] {d : ℕ} {a : D} (h : a ≠ 0)
    {M M' : Matrix (Fin d) (Fin d) D} (hM : M * M' = a • 1) : M' * M = a • 1 := by
  have h0 : M.det ≠ 0 := left_ne_zero_of_mul (by
    rw [← det_mul, hM, det_smul, det_one, mul_one]
    exact pow_ne_zero _ h)
  refine smul_mat_cancel h0 ?_
  rw [← one_mul (M' * M), ← smul_mul_assoc, ← adjugate_mul, mul_assoc, ← mul_assoc M, hM,
    smul_mul_assoc, one_mul, mul_smul_comm, adjugate_mul, smul_comm]

section
variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] {d : ℕ}

@[instance_reducible]
def supRing : NormedRing (Matrix (Fin d) (Fin d) A) where
  __ := Matrix.normedAddCommGroup
  __ : Ring _ := inferInstance
  norm_mul_le X Y := by
    letI := Matrix.normedAddCommGroup (m := Fin d) (n := Fin d) (α := A)
    refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
    rw [mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg X) (norm_nonneg Y)) fun k _ => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_entry_le_entrywise_sup_norm _)
      (norm_entry_le_entrywise_sup_norm _) (norm_nonneg _) (norm_nonneg _))

attribute [local instance] supRing

theorem ultra_mat : IsUltrametricDist (Matrix (Fin d) (Fin d) A) :=
  inferInstanceAs (IsUltrametricDist (Fin d → Fin d → A))

theorem complete_mat [CompleteSpace A] :
    @CompleteSpace (Matrix (Fin d) (Fin d) A) PseudoMetricSpace.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → A))

variable [NormMulClass A]

theorem norm_smul_mat (a : A) (X : Matrix (Fin d) (Fin d) A) : ‖a • X‖ = ‖a‖ * ‖X‖ := by
  refine le_antisymm ((Matrix.norm_le_iff (by positivity)).2 fun i j => ?_) ?_
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_entry_le_entrywise_sup_norm _) (norm_nonneg _)
  rcases eq_or_ne a 0 with rfl | h
  · simp
  rw [← le_div_iff₀' (norm_pos_iff.2 h)]
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [le_div_iff₀' (norm_pos_iff.2 h), ← norm_mul]
  exact norm_entry_le_entrywise_sup_norm (a • X)

theorem exists_swap [NormOneClass A] {T : A} (hT : T ≠ 0) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) :
    ∃ δ > 0, ∀ E G : Matrix (Fin d) (Fin d) A, ‖E‖ ≤ c → ‖G‖ ≤ c → ‖G * E - T • 1‖ ≤ δ →
      ‖E * G - T • 1‖ ≤ ε := by
  have := NormOneClass.nontrivial (G := A)
  have hT' : 0 < ‖T ^ d‖ := by
    rw [norm_pow]
    positivity
  set K : ℝ := d.factorial * c ^ d
  have hK : 0 < K := by positivity
  have hdet (X : Matrix (Fin d) (Fin d) A) (h : ∀ i j, ‖X i j‖ ≤ c) : ‖X.det‖ ≤ K := by
    simpa [K] using Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : A → ℝ)) h
  have hcont : Continuous fun X : Matrix (Fin d) (Fin d) A => X.det := continuous_id.matrix_det
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcont (T • 1) _ hT'
  refine ⟨min (δ / 2) (ε * ‖T ^ d‖ / (K * K * c)), by positivity, fun E G hE hG hη => ?_⟩
  rw [le_min_iff, le_div_iff₀ (c := K * K * c) (by positivity)] at hη
  have h1 := h (G * E) (by rw [dist_eq_norm]; linarith)
  have h2 : ‖T ^ d‖ ≤ K * ‖E.det‖ := by
    rw [dist_eq_norm, det_smul, det_one, mul_one, Fintype.card_fin, det_mul] at h1
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
    rw [sub_add_cancel, max_eq_right h1.le, norm_mul] at this
    exact this.ge.trans (mul_le_mul_of_nonneg_right
      (hdet G fun _ _ => (norm_entry_le_entrywise_sup_norm _).trans hG) (norm_nonneg _))
  have h3 : ‖E.adjugate‖ ≤ K := (Matrix.norm_le_iff hK.le).2 fun i j => by
    rw [adjugate_apply]
    refine hdet _ fun k l => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · simpa
    · simpa using zero_le_one.trans hc
    · exact (norm_entry_le_entrywise_sup_norm _).trans hE
  have e : E.det • (E * G - T • 1) = E * (G * E - T • 1) * E.adjugate := by
    simp [mul_sub, sub_mul, mul_assoc, mul_adjugate, smul_sub, smul_smul, mul_comm]
  have h4 : ‖E.det‖ * ‖E * G - T • 1‖ ≤ c * ‖G * E - T • 1‖ * K := by
    rw [← norm_smul_mat, e]
    refine norm_mul₃_le.trans ?_
    gcongr
  refine le_of_mul_le_mul_right ?_ hT'
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (E * G - T • 1)),
    mul_le_mul_of_nonneg_left h4 hK.le]

end

attribute [local instance] supRing ultra_mat

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C] {d : ℕ}

local notation "B" => BB p R C
local notation "Mat" => Matrix (Fin d) (Fin d)
local notation "t" => tB p R C
local notation "σ" l:max => RingHom.comp (jB p R C) (fr ^ l)

theorem cyclotomicPeriod_spec : fil p R 1 = Ideal.span {jB p R C t} ∧ Eig 1 1 t ∧ IsCyclotomicPeriod₃ p R (jB p R C t) := by
  obtain ⟨_, _, -, -, h1, h2, h3, -⟩ := (exists_cyclotomicPeriod_associated p R C).choose_spec
  exact ⟨h2, h3, h1⟩

theorem toDeRham_t_ne_zero : jB p R C t ≠ 0 := cyclotomicPeriod_spec.2.2.ne_zero C

theorem mem_fil_iff_cyclotomicPeriod_pow_dvd {x : DeRhamPeriodRingPlus₂ p R} {n : ℕ} : x ∈ fil p R n ↔ jB p R C t ^ n ∣ x := by
  rw [fil_eq_pow C, (cyclotomicPeriod_spec (C := C)).1, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem exists_den (c : ℝ) (N : ℕ) : ∃ s, ∀ (X : Mat B), ‖X‖ ≤ c → ∀ (l : ℕ) i j,
    (p : DeRhamPeriodRingPlus₂ p R) ^ s * X.map (σ l) i j ∈ lat p R 0 N := by
  obtain ⟨s, hs⟩ := exists_pow_mul_toDeRham_mem_lattice (p := p) (R := R) (C := C) c N
  exact ⟨s, fun X hX l i j => by
    simpa [RingHom.coe_pow] using hs _ ((norm_entry_le_entrywise_sup_norm _).trans hX) l⟩

theorem mul_mem_lat_mat {X Y : Mat (DeRhamPeriodRingPlus₂ p R)} {k s N : ℕ}
    (hX : ∀ i j, (p : DeRhamPeriodRingPlus₂ p R) ^ s * X i j ∈ lat p R 0 N) (hY : ∀ i j, Y i j ∈ lat p R (k + s) N)
    (i j : Fin d) : (X * Y) i j ∈ lat p R k N ∧ (Y * X) i j ∈ lat p R k N :=
  ⟨sum_mem fun _ _ => mul_mem_lat (hX _ _) (hY _ _),
    sum_mem fun _ _ => mul_comm (X _ _) _ ▸ mul_mem_lat (hX _ _) (hY _ _)⟩

structure Col (N h : ℕ) (M : Mat (DeRhamPeriodRingPlus₂ p R)) (s : Fin d → ℤ) (c : ℝ) (k : ℕ) (E : Mat B) : Prop where
  bd : ‖E‖ ≤ c
  eig : ∀ i j, Eig h (s j) (E i j)
  mem : ∀ l < h, ∃ X : Mat (DeRhamPeriodRingPlus₂ p R), ∀ i j, (E.map (σ l) - M * X : Mat _) i j ∈ lat p R k N

variable {N h : ℕ} {M M' : Matrix (Fin d) (Fin d) (DeRhamPeriodRingPlus₂ p R)} {s : Fin d → ℤ} {c : ℝ}

theorem Col.anti {k k' : ℕ} {E : Mat B} (H : Col N h M s c k' E) (hk : k ≤ k') :
    Col N h M s c k E :=
  ⟨H.bd, H.eig, fun l hl => (H.mem l hl).imp fun _ hX i j => lat_anti hk le_rfl (hX i j)⟩

theorem Eig.sum_mul {a : Fin d → ℤ} {b : ℤ} {x y : Fin d → B} (hx : ∀ i, Eig h (a i) (x i))
    (hy : ∀ i, Eig h (b - a i) (y i)) : Eig h b (∑ i, x i * y i) := by
  have (i : Fin d) : Eig h b (x i * y i) := by simpa using (hx i).mul (hy i)
  simp only [Eig, ← RingHom.coe_pow, map_sum, Finset.mul_sum] at this ⊢
  exact Finset.sum_congr rfl fun i _ => this i

theorem exists_near_mat (hh : 0 < h) (hM : M' * M = jB p R C t ^ N • 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ E G : Mat B, Col N h M s c k E → Col N h M'ᵀ (fun i => N * h - s i) c k Gᵀ →
      ∃ γ : Mat B, (∀ i j, Eig h (s j - s i) (γ i j)) ∧ ‖G * E - t ^ N • γ‖ ≤ ε := by
  choose k hk using fun ij : Fin d × Fin d =>
    exists_near_cyclotomicPeriod_pow_mul (p := p) (R := R) (C := C) hh (N * h - s ij.1 + s ij.2) N hε
  obtain ⟨n, hn⟩ := exists_den (p := p) (R := R) (C := C) (d := d) c N
  refine ⟨Finset.univ.sup k + n, fun E G hE hG => ?_⟩
  have key (i j) := hk (i, j) ((G * E) i j) (by
    simp only [mul_apply, Eig, ← RingHom.coe_pow, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      simpa only [Eig, ← RingHom.coe_pow, transpose_apply] using (hG.eig m i).mul (hE.eig m j)) fun l hl => by
    obtain ⟨X, hX⟩ := hE.mem l hl
    obtain ⟨Y, hY⟩ := hG.mem l hl
    have hY' (i j) : (G.map (σ l) - Yᵀ * M' : Mat _) i j ∈ lat p R (Finset.univ.sup k + n) N := by
      simpa [mul_apply, mul_comm] using hY j i
    have e : (G * E).map (σ l) = jB p R C t ^ N • (Yᵀ * X) + (G.map (σ l) - Yᵀ * M') * E.map (σ l) +
        G.map (σ l) * (E.map (σ l) - M * X) - (G.map (σ l) - Yᵀ * M') * (E.map (σ l) - M * X) := by
      rw [Matrix.map_mul, ← mul_smul_comm, ← one_mul X, ← smul_mul_assoc, ← hM]
      noncomm_ring
    refine lat_anti (Finset.le_sup (f := k) (Finset.mem_univ (i, j))) le_rfl
      (?_ : (G * E).map (σ l) i j ∈ _)
    rw [e]
    refine sub_mem (add_mem (add_mem ⟨0, ?_⟩ (mul_mem_lat_mat (hn E hE.bd l) hY' i j).2)
      (mul_mem_lat_mat (hn G ((norm_transpose G).symm.trans_le hG.bd) l) hX i j).1)
      (mul_mem_lat_mat (s := 0) (fun i j => ?_) (fun i j => lat_anti (by simp) le_rfl (hX i j)) i j).1
    · simp [mem_fil_iff_cyclotomicPeriod_pow_dvd (C := C)]
    · simpa using lat_anti (Nat.zero_le _) le_rfl (hY' i j)
  choose γ h1 h2 using key
  exact ⟨γ, fun i j => by convert h1 i j using 1; ring, (Matrix.norm_le_iff hε.le).2 h2⟩

theorem Col.exists_step (hh : 0 < h) (hM : M' * M = jB p R C t ^ N • 1) (hc : 1 ≤ c)
    (H : ∀ k, ∀ δ > 0, ∃ E G : Mat B, Col N h M s c k E ∧
      Col N h M'ᵀ (fun i => N * h - s i) c k Gᵀ ∧ ‖E * G - t ^ N • 1‖ ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ F : Mat B, Col N h M s c k F → ∀ k', ∃ F', Col N h M s c k' F' ∧ ‖F - F'‖ ≤ ε := by
  have hT : 0 < ‖t ^ N‖ := norm_pos_iff.2 (pow_ne_zero _ period_tB_ne_zero)
  set δ := ‖t ^ N‖ * min ε 1 / c with hδ
  have h0 : 0 < δ := by positivity
  obtain ⟨k, hk⟩ := exists_near_mat (s := s) (c := c) hh hM h0
  obtain ⟨n, hn⟩ := exists_den (p := p) (R := R) (C := C) (d := d) (max (c * c) δ / ‖t ^ N‖) N
  refine ⟨k, fun F hF k' => ?_⟩
  obtain ⟨E, G, hE, hG, hEG⟩ := H (max k (k' + n)) δ h0
  obtain ⟨γ, hγ, hd⟩ := hk F G hF (hG.anti (le_max_left _ _))
  have hG' : ‖G‖ ≤ c := (norm_transpose G).symm.trans_le hG.bd
  have h1 : ‖F - E * γ‖ ≤ min ε 1 := by
    have e : t ^ N • (F - E * γ) = E * (G * F - t ^ N • γ) + -((E * G - t ^ N • 1) * F) := by
      simp [mul_sub, sub_mul, mul_assoc, smul_sub]
    refine le_of_mul_le_mul_left ?_ hT
    rw [← norm_smul_mat, e, ← div_mul_cancel₀ (_ * min ε 1) (one_pos.trans_le hc).ne', ← hδ]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [mul_comm δ]
      exact norm_mul_le_of_le hE.bd hd
    · rw [norm_neg]
      exact norm_mul_le_of_le hEG hF.bd
  have h2 : ‖γ‖ ≤ max (c * c) δ / ‖t ^ N‖ := by
    rw [le_div_iff₀' hT, ← norm_smul_mat, ← sub_sub_cancel (G * F) (t ^ N • γ), sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (norm_mul_le_of_le hG' hF.bd) ((norm_neg _).trans_le hd))
  refine ⟨E * γ, ⟨?_, fun i j => Eig.sum_mul (hE.eig i) (hγ · j), fun l hl => ?_⟩,
    h1.trans (min_le_left _ _)⟩
  · rw [← sub_sub_cancel F (E * γ), sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hF.bd ((norm_neg _).trans_le (h1.trans ((min_le_right _ _).trans hc))))
  · obtain ⟨X, hX⟩ := (hE.anti (le_max_right _ _)).mem l hl
    refine ⟨X * γ.map (σ l), fun i j => ?_⟩
    rw [Matrix.map_mul, ← mul_assoc, ← sub_mul]
    exact (mul_mem_lat_mat (hn γ h2 l) hX i j).2

theorem Col.exists_lim (hh : 0 < h) (hM : M' * M = jB p R C t ^ N • 1)
    (hM' : M * M' = jB p R C t ^ N • 1) (hc : 1 ≤ c)
    (H : ∀ k, ∀ δ > 0, ∃ E G : Mat B, Col N h M s c k E ∧
      Col N h M'ᵀ (fun i => N * h - s i) c k Gᵀ ∧ ‖E * G - t ^ N • 1‖ ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ F : Mat B, Col N h M s c k F → ∃ F', ‖F - F'‖ ≤ ε ∧ (∀ k', Col N h M s c k' F') ∧
      ∀ l < h, ∃ Z, F'.map (σ l) = M * Z := by
  choose k hk using fun n : ℕ => Col.exists_step hh hM hc H (ε := ε / 2 / 2 ^ n) (by positivity)
  choose! f hf hf' using hk
  refine ⟨k 0, fun F hF => ?_⟩
  let u (n : ℕ) : Mat B := n.rec F fun n X => f n X (max (k (n + 1)) (n + 1))
  have hu (n) : Col N h M s c (k n) (u n) := by
    induction n with
    | zero => exact hF
    | succ n ih => exact (hf n _ ih _).anti (le_max_left _ _)
  have hd (n) : dist (u n) (u (n + 1)) ≤ ε / 2 / 2 ^ n := (dist_eq_norm _ _).trans_le (hf' n _ (hu n) _)
  obtain ⟨F', hF'⟩ := @cauchySeq_tendsto_of_complete _ _ _ _ complete_mat _ (cauchySeq_of_le_geometric_two hd)
  have he (i j) : Tendsto (fun n => u n i j) atTop (𝓝 (F' i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hF' i) j
  have hcol (k') : Col N h M s c k' F' := by
    refine ⟨le_of_tendsto' hF'.norm fun n => (hu n).bd, fun i j => ?_, fun l hl => ?_⟩
    · exact (isClosed_eq (continuous_fr.iterate h) (continuous_const_mul _)).mem_of_tendsto (he i j)
        (.of_forall fun n => (hu n).eig i j)
    · obtain ⟨n, hn, hle⟩ := (((Metric.tendsto_nhds.1 (hF'.comp (tendsto_add_atTop_nat 1))) _
        (pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) (k' + N))).and
          (eventually_ge_atTop k')).exists
      obtain ⟨X, hX⟩ := ((hf n _ (hu n) _).anti (le_max_of_le_right (hle.trans n.le_succ))).mem l hl
      refine ⟨X, fun i j => ?_⟩
      rw [dist_comm, dist_eq_norm] at hn
      have := add_mem (toDeRham_mem_lat_of_norm_le N ((norm_fr_iterate_le l _).trans
        ((norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans hn.le))) (hX i j)
      rw [← RingHom.coe_pow, Matrix.sub_apply, map_sub, map_sub, Matrix.sub_apply] at this
      exact (congrArg (· ∈ _) (sub_add_sub_cancel _ _ _)).mp this
  refine ⟨F', (dist_eq_norm _ _).symm.trans_le (dist_le_of_le_geometric_two_of_tendsto₀ hd hF'),
    hcol, fun l hl => ?_⟩
  have key (i j) : jB p R C t ^ N ∣ (M' * F'.map (σ l) : Mat _) i j := by
    refine mem_fil_iff_cyclotomicPeriod_pow_dvd.1 (mem_fil_of_forall C fun k' => ?_)
    choose n a ha using fun ij : Fin d × Fin d => exists_iota_approx (M' ij.1 ij.2) N
    obtain ⟨X, hX⟩ := (hcol (k' + Finset.univ.sup n)).mem l hl
    have h1 := (mul_mem_lat_mat (X := M') (fun i j => by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := n) (Finset.mem_univ (i, j)))
      rw [hm, pow_add, mul_assoc, ← Nat.cast_pow, ← nsmul_eq_mul]
      exact nsmul_mem (show _ ∈ lat p R 0 N from ⟨a (i, j), by simpa using ha (i, j)⟩) _) hX i j).1
    rw [mul_sub, ← mul_assoc, hM] at h1
    have h2 : (jB p R C t ^ N • 1 * X : Mat _) i j ∈ lat p R k' N :=
      ⟨0, by simp [mem_fil_iff_cyclotomicPeriod_pow_dvd (C := C)]⟩
    exact (congrArg (· ∈ _) (sub_add_cancel _ _)).mp (add_mem h1 h2)
  choose Z hZ using key
  obtain ⟨Z, e⟩ : ∃ Z : Mat _, M' * F'.map (σ l) = jB p R C t ^ N • Z := ⟨Z, Matrix.ext hZ⟩
  have := isDomain_deRhamPlus (p := p) (R := R) C
  refine ⟨Z, smul_mat_cancel (pow_ne_zero N (toDeRham_t_ne_zero (C := C))) ?_⟩
  rw [← mul_smul_comm, ← e, ← mul_assoc, hM', smul_mul_assoc, one_mul]

theorem exists_of_col (hh : 0 < h) (hM : M * M' = jB p R C t ^ N • 1) (hc : 1 ≤ c)
    (H : ∀ k, ∃ E G : Mat B, Col N h M s c k E ∧ Col N h M'ᵀ (fun i => N * h - s i) c k Gᵀ ∧
      ‖G * E - t ^ N • 1‖ ≤ ‖(p : B)‖ ^ k) :
    ∃ E G : Mat B, (∀ i j, Eig h (s j) (E i j)) ∧ G * E = t ^ N • 1 ∧
      ∀ l < h, ∃ γ, IsUnit γ ∧ E.map (σ l) = M * γ := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  have hj := pow_ne_zero N (toDeRham_t_ne_zero (p := p) (R := R) (C := C))
  have hT : 0 < ‖t ^ N‖ := norm_pos_iff.2 (pow_ne_zero _ period_tB_ne_zero)
  have hM' := mul_eq_smul_comm hj hM
  have H1 (k) (δ : ℝ) (hδ : 0 < δ) : ∃ E G : Mat B, Col N h M s c k E ∧
      Col N h M'ᵀ (fun i => N * h - s i) c k Gᵀ ∧ ‖G * E - t ^ N • 1‖ ≤ δ := by
    obtain ⟨n, hn, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : B))
      norm_p_tiltCompletion_lt_one).eventually_le_const hδ).and (eventually_ge_atTop k)).exists
    obtain ⟨E, G, hE, hG, h⟩ := H n
    exact ⟨E, G, hE.anti hk, hG.anti hk, h.trans hn⟩
  have H2 (k) (δ : ℝ) (hδ : δ > 0) : ∃ E G : Mat B, Col N h M s c k E ∧
      Col N h M'ᵀ (fun i => N * h - s i) c k Gᵀ ∧ ‖E * G - t ^ N • 1‖ ≤ δ := by
    obtain ⟨η, h0, hη⟩ := exists_swap (d := d) (norm_pos_iff.1 hT) hc hδ
    obtain ⟨E, G, hE, hG, h⟩ := H1 k η h0
    exact ⟨E, G, hE, hG, hη E G hE.bd ((norm_transpose G).symm.trans_le hG.bd) h⟩
  have hε : 0 < ‖t ^ N‖ / 2 / c := by positivity
  obtain ⟨k, hk⟩ := Col.exists_lim hh hM' hM hc H2 hε
  obtain ⟨k', hk'⟩ := Col.exists_lim (M := M'ᵀ) (M' := Mᵀ) (s := fun i => N * h - s i) hh
    (by rw [← transpose_mul, hM', transpose_smul, transpose_one])
    (by rw [← transpose_mul, hM, transpose_smul, transpose_one]) hc (fun k δ hδ => by
      obtain ⟨E, G, hE, hG, h⟩ := H2 k δ hδ
      refine ⟨Gᵀ, Eᵀ, hG, by simpa using hE, (Eq.trans ?_ (norm_transpose _)).trans_le h⟩
      simp) hε
  obtain ⟨E₀, G₀, hE₀, hG₀, h₀⟩ := H1 (max k k') _ (half_pos hT)
  obtain ⟨E, hE, cE, lE⟩ := hk E₀ (hE₀.anti (le_max_left _ _))
  obtain ⟨G, hG, cG, lG⟩ := hk' G₀ᵀ (hG₀.anti (le_max_right _ _))
  have key (i j) : t ^ N ∣ (Gᵀ * E) i j :=
    (isClosed_dvd _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨k, hk⟩ := exists_near_mat (s := s) (c := c) hh hM' (half_pos hε)
      obtain ⟨γ, -, h⟩ := hk E Gᵀ (cE k) (cG k)
      exact ⟨_, ⟨γ i j, rfl⟩, ((dist_eq_norm _ _).trans_le ((norm_entry_le_entrywise_sup_norm
        (Gᵀ * E - t ^ N • γ)).trans h)).trans_lt (half_lt_self hε)⟩)
  choose γ hγ using key
  obtain ⟨γ, e⟩ : ∃ γ : Mat B, Gᵀ * E = t ^ N • γ := ⟨γ, Matrix.ext hγ⟩
  have h1 : ‖1 - γ‖ ≤ 1 / 2 := by
    have e' : t ^ N • (1 - γ) =
        (G₀ᵀ - G)ᵀ * E + G₀ * (E₀ - E) + -(G₀ * E₀ - t ^ N • 1) := by
      simp [smul_sub, ← e, sub_mul, mul_sub]
    refine le_of_mul_le_mul_left ?_ hT
    rw [← norm_smul_mat, e', mul_one_div]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_neg _).trans_le h₀))
    rw [← div_mul_cancel₀ (‖t ^ N‖ / 2) (one_pos.trans_le hc).ne']
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact norm_mul_le_of_le ((norm_transpose _).trans_le hG) (cE 0).bd
    · rw [mul_comm _ c]
      exact norm_mul_le_of_le ((norm_transpose G₀).symm.trans_le hG₀.bd) hE
  have := complete_mat (A := B) (d := d)
  have hu : IsUnit γ := by simpa using (Units.oneSub _ (h1.trans_lt one_half_lt_one)).isUnit
  refine ⟨E, (hu.unit⁻¹).1 * Gᵀ, (cE 0).eig, by rw [mul_assoc, e, mul_smul_comm, hu.val_inv_mul],
    fun l hl => ?_⟩
  obtain ⟨Z, hZ⟩ := lE l hl
  obtain ⟨Z', hZ'⟩ := lG l hl
  refine ⟨Z, ?_, hZ⟩
  have ht : (σ l) t = p ^ l * jB p R C t := by
    have h1 : fr t = p * t := by simpa [Eig] using (cyclotomicPeriod_spec (p := p) (R := R) (C := C)).2.1
    have (l : ℕ) : (fr ^ l : B →+* B) t = p ^ l * t := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, map_mul, map_pow, map_natCast, h1]
        ring
    rw [RingHom.comp_apply, this, map_mul, map_pow, map_natCast]
  have e2 : Z'ᵀ * Z = ((p : DeRhamPeriodRingPlus₂ p R) ^ l) ^ N • γ.map (σ l) := by
    refine smul_mat_cancel hj ?_
    have := congrArg (fun X : Mat B => X.map (σ l)) e
    simp only [Matrix.map_mul, transpose_map, hZ, hZ', transpose_mul, transpose_transpose] at this
    rw [mul_assoc, ← mul_assoc M', hM', smul_mul_assoc, one_mul, mul_smul_comm] at this
    rw [this, smul_smul, ← mul_pow, mul_comm, ← ht]
    ext i j
    simp
  have : IsUnit (Z'ᵀ * Z) := by
    rw [e2]
    exact (hu.map (σ l).mapMatrix).smul
      (((isUnit_p_deRhamPlus (p := p) (R := R)).pow l).pow N).unit
  rw [isUnit_iff_isUnit_det] at this ⊢
  exact isUnit_of_mul_isUnit_right (det_mul Z'ᵀ Z ▸ this)

end PeriodRingTheory
