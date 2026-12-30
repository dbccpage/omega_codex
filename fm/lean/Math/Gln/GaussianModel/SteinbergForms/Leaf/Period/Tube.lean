import Gln.GaussianModel.SteinbergForms.Leaf.Period.SiteLattices

noncomputable section
namespace SteinbergForms.Leaf.Shtuka
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped MatrixGroups NNReal
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n j : ℕ} [NeZero n] {z : Shtuka K n} {Q R : Fin n → Curve}

theorem IsDual.leg_eq (h : z.IsDual Q) (k : z.IsDual R) (u) : z.base.leg (u ⬝ᵥ R) = z.base.leg (u ⬝ᵥ Q) := by
  obtain ⟨c, e⟩ := h.exists_mul k.kills
  have f (j) : z.base.leg (R j) = z.base.leg (Q j) * c := by simpa using e (Pi.single j 1)
  have := k.sup; simp only [f, ← NNReal.finset_sup_mul, h.sup, one_mul] at this
  rw [e, this, mul_one]

theorem incidence_le_iff (h : z.IsDual R) {π : Fin n → Tilted} (P : ∀ i, untilt (π i) = toC (z.period i)) (j) {c} (l : z.base.blur ≤ c) :
    ‖z.incidence j‖₊ ≤ c ↔ z.base.leg (∑ i, teich (π i ^ ℓ ^ j) * R i) ≤ c := by
  obtain ⟨Q, k, d⟩ := dual_spec h.off
  have c₁ := onCircle_leg Roots.unity_ne; have c₂ := onCircle_leg h.ne
  have p (i) : ‖π i ^ ℓ ^ j‖₊ ≤ 1 := (nnnorm_pow ..).trans_le (pow_le_one' (tilt_le P i) _)
  have q (i) := Leads.lead h.ne (k.le i)
  rw [← dotProduct, k.leg_eq h, dotProduct, c₂.le_iff (c₂.sum fun i => c₂.mul (.teich (p i)) (q i)) (le_trans (by simp [Roots.blur]) l),
    ← c₁.le_iff (c₁.sum fun i => c₁.mul (.teich (p i)) (.teich (q i).1)) (le_trans (by simp [Roots.blur]) l), Roots.leg_unity_eq,
    show ‖z.incidence j‖₊ = ‖toC (z.incidence j)‖₊ by ext; simp]
  apply nn_le_iff
  simp only [incidence, map_sum, map_mul, theta_teich, map_pow toC, ← P, ← map_pow untilt, ← sum_sub_distrib, ← mul_sub]
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => (nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le ((nnnorm_untilt _).trans_le (p i)) ((d i).trans l))

theorem IsDual.frob {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : z.IsDual Q) (d : a.det = ℓ ^ j) :
    ∃ R, (a • z).IsDual R ∧ ∀ π : Fin n → Tilted, (a • z).base.leg (∑ i, teich (π i ^ ℓ ^ j) * R i) = z.base.leg (∑ i, teich (π i) * Q i) ^ ℓ ^ j := by
  obtain ⟨φ, f, t, e⟩ : ∃ φ : Curve ≃ₐ[ℚ_[ℓ]] Curve, (∀ x : Roots K, φ (fn x) = (ℓ : ℚ_[ℓ]) ^ j • fn x) ∧ (∀ a, φ (teich a) = teich (a ^ ℓ ^ j)) ∧
      ∀ f, (a • z).base.leg (φ f) = z.base.leg f ^ ℓ ^ j := by
    rw [base_smul, d]; clear d
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j i =>
      obtain ⟨φ, f, t, e⟩ := i
      refine ⟨Curve.frob * φ, fun x => by simp [f, pow_succ, Algebra.smul_def, mul_assoc], fun a => by simp [t, pow_succ', pow_mul], fun f => ?_⟩
      rw [pow_succ', mul_smul, AlgEquiv.mul_apply, Roots.leg_frob _ (by simp [h.ne]), e, pow_succ, pow_mul]
  refine ⟨(φ <| Q ·), ⟨by simp [base_smul, d, h.off], fun i => ?_, fun i => e _ ▸ pow_le_one' (h.le i) _, h.unit.imp fun i m => by simp [e, m]⟩,
    fun π => by simp only [← e, map_sum, map_mul, t]⟩
  have := e (∑ k, fn (z.site (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • a i) k) * Q k)
  rw [h.site] at this; simpa [f, mat, entry_smul] using this

theorem exists_transverse (big : (10 * n) ^ 6 ≤ ℓ) (m : z ∈ tube K n j) : ∃ (μ η θ : ℝ) (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]), ‖a.det‖ = ℓ ^ j ∧
    (a • z).Transverse μ η ∧ 50 * n ^ 2 * η ≤ μ ∧ μ ≤ θ ∧ 2 * θ ≤ 3 * μ ∧ max ‖(unity : Roots ℂ_[ℓ])‖ ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j • z.base‖ = pw θ := by
  obtain ⟨o, L, I⟩ := m
  obtain ⟨a, d⟩ : ∃ a : Matrix (Fin n) (Fin n) ℚ_[ℓ], a.det = (ℓ : ℚ_[ℓ])⁻¹ ^ j := ⟨_, det_update 0 fun _ => _⟩
  obtain ⟨Q, h⟩ := exists_isDual (z := a • z) (by simp [base_smul, d, o])
  obtain ⟨R, k, e⟩ := h.frob (a := a⁻¹) (j := j) (by simp [d])
  rw [smul_smul, nonsing_inv_mul _ (by simp [d]), one_smul] at k e
  have s : z.base.size = ℓ ^ j * (a • z).base.size := by simp [base_smul, Roots.size_smul, d]
  have p := Roots.size_pos h.ne; have v := Roots.nnnorm_eq h.ne
  generalize T : (a • z).base.size = t at s p v
  have l0 := ell_gt_zero; have l1 := ell_gt
  rw [s, Real.logb_mul (by positivity) p.ne', Real.logb_pow, Real.logb_self_eq_one l1, mul_one, add_sub_cancel_left, abs_le,
    Real.le_logb_iff_rpow_le l1 p, Real.logb_le_iff_le_rpow l1 p] at L
  have N : 100 * n ^ 2 * max 1 t ≤ ℓ * min 1 t := by
    have : (100 * n ^ 2 : ℝ) ≤ ℓ ^ (3⁻¹ : ℝ) := (Real.le_rpow_inv_iff_of_pos (by positivity) l0.le three_pos).2 (by rify at big; norm_num; linarith)
    grw [this]; obtain l | l := le_total 1 t
    · grw [max_eq_right l, min_eq_left l, L.2, ← Real.rpow_add l0]; norm_num
    · grw [max_eq_left l, min_eq_right l, ← L.1, ← Real.rpow_one_add' l0.le] <;> norm_num
  have n1 : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ (mod_cast NeZero.one_le)
  have := le_max_left 1 t; have := le_max_right 1 t; have := min_le_left 1 t; have := min_le_right 1 t
  obtain ⟨η, E⟩ : ∃ η : ℝ, η * ℓ = 2 * max 1 t := ⟨_, div_mul_cancel₀ _ l0.ne'⟩
  have q : 0 < η := by nlinarith
  have M : 50 * n ^ 2 * η ≤ min 1 t := le_of_mul_le_mul_right (by linear_combination N + 50 * n ^ 2 * E) l0
  have : 50 * η ≤ min 1 t := by nlinarith
  have i : (ℓ : ℝ)⁻¹ ≤ η := by rw [inv_le_iff_one_le_mul₀ l0]; linarith
  have : (3 : ℝ) ≤ ℓ := by nlinarith
  choose π P using fun i => untilt_surjective (toC (z.period i))
  refine ⟨min 1 t, η, min 1 t * ℓ / (ℓ - 1), a, by simp [d], ⟨q, ‹_›, ⟨‹_›, by linarith⟩, ⟨by linarith, by linarith⟩, π, Q,
    by rwa [period_smul _ (by simp [d])], h, ?_⟩, M, by rw [le_div_iff₀] <;> linarith, by rw [← mul_div_assoc, div_le_iff₀] <;> nlinarith, ?_⟩
  · have := le_trans (a := pw (ℓ : ℝ)⁻¹) I ((incidence_le_iff k P j le_sup_left).2 le_sup_right)
    rw [le_max_iff, e, Roots.blur, negPower_le_negPower, s] at this
    refine (negPower_anti i).trans <| (this.resolve_left fun l => by grw [← one_le_pow₀ l1.le, one_mul] at l; linarith).trans <| pow_le_of_le_one zero_le ?_ (by simp)
    exact Valuation.map_sum_le _ fun i _ => by simpa using mul_le_one' (tilt_le P i) (h.le i)
  · rw [← d, ← base_smul, ← coe_nnnorm, ← coe_nnnorm, v, Roots.nnnorm_eq Roots.unity_ne, Roots.size_unity, ← NNReal.coe_max, ← pw_strictAnti.antitone.map_min,
      min_div_div_right (by linarith), min_mul_of_nonneg _ _ l0.le]

theorem exists_lattice (big : (10 * n) ^ 6 ≤ ℓ) (m : z ∈ tube K n j) :
    ∃ a : Matrix (Fin n) (Fin n) ℚ_[ℓ], ‖a.det‖ = ℓ ^ j ∧ ∀ s, s ᵥ* a ∈ z.lattice j ↔ ‖s‖ ≤ 1 := by
  obtain ⟨μ, η, θ, a, d, h, N, _, _, e⟩ := exists_transverse big m
  have ⟨p, _, _, _, _, _, _, k, _⟩ := h
  obtain ⟨b, B⟩ := exists_basis k.ne (r := pw (2 * η)) (negPower_pos _) (powNeg_lt_one_iff.2 (by linarith))
  refine ⟨b * a, by simp [d, h.volume N B], fun s => ?_⟩
  rw [← B, lattice, Set.mem_ofPred_eq, e, ← vecMul_vecMul, ← site_smul]; change ‖(a • z).site _‖₊ ^ 2 ≤ pw θ ↔ ‖(a • z).site _‖₊ ≤ pw _
  exact ⟨fun l => le_of_pow_le_pow_left₀ two_ne_zero zero_le (l.trans (by simp [negPower_pow]; linarith)), fun l => by grw [h.gap l]; simp [negPower_pow]; linarith⟩

theorem mem_lattice (big : (10 * n) ^ 6 ≤ ℓ) (m : z ∈ tube K n j) {s}
    (h : ‖z.site s‖ ^ 4 ≤ max ‖(unity : Roots ℂ_[ℓ])‖ ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j • z.base‖) : s ∈ z.lattice j := by
  obtain ⟨μ, η, θ, a, d, k, N, _, _, e⟩ := exists_transverse big m
  have := k.pos; have := k.small
  have g := k.gap (s := s ᵥ* a⁻¹)
  rw [site_smul, vecMul_vecMul, nonsing_inv_mul _ (norm_ne_zero_iff.1 (by simp [d])).isUnit, vecMul_one] at g
  rw [lattice, Set.mem_ofPred_eq]; rw [e] at h ⊢; change ‖z.site s‖₊ ^ 2 ≤ pw θ
  grw [g (le_of_pow_le_pow_left₀ four_ne_zero zero_le (le_trans (b := pw θ) h (by simp [negPower_pow]; linarith)))]; simp [negPower_pow]; linarith

end SteinbergForms.Leaf.Shtuka
