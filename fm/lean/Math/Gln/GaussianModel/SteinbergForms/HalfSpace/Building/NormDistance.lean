import Gln.GaussianModel.SteinbergForms.HalfSpace.Defs

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [SteinbergRankThree.Datum] {m : ℕ} {x y z : Hs m} (γ : GL (Fin (m + 1)) ℚ_[ℓ]) {K : ℝ≥0} {a : Fin (m + 1) → ℚ_[ℓ]}


@[simp] theorem _root_.SteinbergForms.Hs.form_single (z : Hs m) (i) : z.form (Pi.single i 1) = z.vec i := by simp [form]
@[simp] theorem _root_.SteinbergForms.Hs.vec_ne_zero (z : Hs m) (i) : z.vec i ≠ 0 := z.indep.ne_zero i
@[simp] theorem _root_.SteinbergForms.Hs.row_ne_zero (i) : γ i ≠ 0 := (Matrix.linearIndependent_rows_of_isUnit γ.isUnit).ne_zero i
theorem _root_.SteinbergForms.Hs.vec_pos (z : Hs m) (i) : 0 < ‖z.vec i‖₊ := by simp
theorem _root_.SteinbergForms.Hs.row_pos (z : Hs m) (i) : 0 < ‖z.form (γ i)‖₊ := by simp
theorem _root_.SteinbergForms.Hs.factor_pos (z : Hs m) : 0 < ‖z.factor γ‖₊ := by simp

theorem _root_.SteinbergForms.Hs.nnnorm_form_le (h : ∀ i, ‖a i‖₊ * ‖z.vec i‖₊ ≤ K) : ‖z.form a‖₊ ≤ K := by
  rw [form_apply]; exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => by rw [nnnorm_smul]; exact h i

theorem _root_.SteinbergForms.Hs.nnnorm_form_smul (z : Hs m) (a) : ‖(γ • z).form a‖₊ = ‖z.form (a ᵥ* γ.1)‖₊ / ‖z.factor γ‖₊ := by simp [form_smul, inv_mul_eq_div]
theorem _root_.SteinbergForms.Hs.nnnorm_vec_smul (z : Hs m) (i) : ‖(γ • z).vec i‖₊ = ‖z.form (γ i)‖₊ / ‖z.factor γ‖₊ := by simp [vec_smul, inv_mul_eq_div]

theorem _root_.SteinbergForms.Hs.vec_le_height (z : Hs m) (i) : ‖z.vec i‖₊ ≤ height z := by
  exact i.lastCases (by simp) (coord_le_height z)

theorem _root_.SteinbergForms.Hs.form_le_height (z : Hs m) (a) : ‖z.form a‖₊ ≤ height z * ‖a‖₊ :=
  nnnorm_form_le fun i => by grw [mul_comm, vec_le_height, nnnorm_le_pi_nnnorm a i]

theorem _root_.SteinbergForms.Hs.le_height_mul_form (z : Hs m) (a) : ‖a‖₊ ≤ height z * ‖z.form a‖₊ := by
  obtain rfl | n := eq_or_ne a 0
  · simp
  obtain ⟨c, p, e⟩ := exists_norm_smul n
  have h := le_height (P := (Hs m)) (.inr ⟨wall (c • a), ⟨c • a, e, rfl⟩, rfl⟩) z
  simp only [wall_coord', map_smul, nnnorm_inv, nnnorm_smul] at h
  rw [inv_le_iff_one_le_mul₀ (by simp [p, n]), ← show ‖c • a‖₊ = 1 from NNReal.eq e, nnnorm_smul, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by simpa)

theorem _root_.SteinbergForms.Hs.height_le_iff : height z ≤ K ↔ (∀ i, ‖z.vec i‖₊ ≤ K) ∧ ∀ a, ‖a‖₊ ≤ K * ‖z.form a‖₊ := by
  refine ⟨fun h => ⟨fun i => (z.vec_le_height i).trans h, fun a => by grw [← h, ← le_height_mul_form]⟩, fun h => ?_⟩
  refine height_le.2 ⟨by simpa using h.1 (.last m), ?_⟩
  rintro _ (⟨i, rfl⟩ | ⟨_, ⟨a, e, rfl⟩, rfl⟩)
  · exact h.1 _
  · simpa [show ‖a‖₊ = 1 from NNReal.eq e] using NNReal.div_le_of_le_mul (h.2 a)

theorem _root_.SteinbergForms.Hs.form_div_le (y z : Hs m) (a) : ‖y.form a / z.form a‖₊ ≤ height y * height z := by
  rw [nnnorm_div]; exact NNReal.div_le_of_le_mul (by grw [y.form_le_height, z.le_height_mul_form a, mul_assoc])



theorem mem_region_zero : z ∈ region (Hs m) 0 ↔ ∀ a, ‖z.form a‖₊ = ‖a‖₊ := by
  rw [mem_region_iff_height, pow_zero]
  refine ⟨fun h a => le_antisymm (by grw [form_le_height, h, one_mul]) (by grw [z.le_height_mul_form a, h, one_mul]), fun h => ?_⟩
  exact height_le_iff.2 ⟨fun i => by rw [← form_single, h, Pi.nnnorm_single, nnnorm_one], by simp [h]⟩

theorem _root_.SteinbergForms.Hs.nnnorm_vec_eq_one (h : z ∈ region (Hs m) 0) (i) : ‖z.vec i‖₊ = 1 := by
  rw [← form_single, mem_region_zero.1 h, Pi.nnnorm_single, nnnorm_one]

theorem le_spread (y z : Hs m) (a b) : ‖y.form a / z.form a‖₊ * ‖z.form b / y.form b‖₊ ≤ spread y z :=
  have h (y z : Hs m) := le_ciSup ⟨_, forall_mem_range.2 (form_div_le y z)⟩
  mul_le_mul' (h y z a) (h z y b)

theorem spread_le_iff : spread y z ≤ K ↔ ∀ a b, ‖y.form a‖₊ * ‖z.form b‖₊ ≤ K * (‖z.form a‖₊ * ‖y.form b‖₊) := by
  refine ⟨fun h a b => ?_, fun h => NNReal.iSup_mul_iSup_le fun a b => by simpa [div_mul_div_comm] using NNReal.div_le_of_le_mul (h a b)⟩
  by_cases! n : a = 0 ∨ b = 0
  · obtain rfl | rfl := n <;> simp
  · rw [← div_le_iff₀ (by simp [n])]; simpa [div_mul_div_comm] using (le_spread y z a b).trans h

@[simp] theorem one_le_spread (y z : Hs m) : 1 ≤ spread y z := by simpa using le_spread y z (Pi.single (.last m) 1) (Pi.single (.last m) 1)
@[simp] theorem spread_pos (y z : Hs m) : 0 < spread y z := one_pos.trans_le (one_le_spread y z)
@[simp] theorem spread_self (z : Hs m) : spread z z = 1 := (spread_le_iff.2 (by simp)).antisymm (one_le_spread ..)
theorem spread_comm (y z : Hs m) : spread y z = spread z y := mul_comm ..

theorem _root_.SteinbergForms.Hs.form_le_spread (y z : Hs m) (a) : ‖y.form a‖₊ ≤ spread y z * ‖z.form a‖₊ := by
  simpa using spread_le_iff.1 (le_refl (spread y z)) a (Pi.single (.last m) 1)

theorem spread_eq_one : spread y z = 1 ↔ ∀ a, ‖y.form a‖₊ = ‖z.form a‖₊ :=
  ⟨fun h a => le_antisymm (by simpa [h] using form_le_spread y z a) (by simpa [spread_comm z, h] using form_le_spread z y a),
    fun h => (spread_le_iff.2 (by simp [h])).antisymm (one_le_spread ..)⟩

theorem spread_triangle (x y z : Hs m) : spread x z ≤ spread x y * spread y z := by
  have e (x z : Hs m) (a) : x.form a / z.form a = x.form a / y.form a * (y.form a / z.form a) := by
    obtain rfl | n := eq_or_ne a 0
    exacts [by simp, (div_mul_div_cancel₀ (by simpa)).symm]
  refine NNReal.iSup_mul_iSup_le fun a b => le_of_eq_of_le ?_ (mul_le_mul' (le_spread x y a b) (le_spread y z a b))
  rw [e x z, e z x, nnnorm_mul, nnnorm_mul]; ring

@[simp] theorem spread_smul (y z : Hs m) : spread (γ • y) (γ • z) = spread y z := by
  have h (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (y z : Hs m) : spread (γ • y) (γ • z) ≤ spread y z := spread_le_iff.2 fun a b => by
    simp only [nnnorm_form_smul, div_mul_div_comm]
    grw [spread_le_iff.1 (le_refl (spread y z)), mul_div_assoc, mul_comm ‖y.factor γ‖₊]
  exact (h γ y z).antisymm (by simpa using h γ⁻¹ (γ • y) (γ • z))

@[simp] theorem spread_sl_smul (γ : SL(m + 1, ℚ_[ℓ])) (y z : Hs m) : spread (γ • y) (γ • z) = spread y z := spread_smul ..

theorem height_le_spread (y z : Hs m) : height z ≤ spread y z * height y :=
  height_le_iff.2 ⟨fun i => by grw [← form_single, form_le_spread z y, form_single, vec_le_height, spread_comm],
    fun a => by grw [y.le_height_mul_form a, form_le_spread y z, mul_left_comm, mul_assoc]⟩

theorem spread_le_height (y z : Hs m) : spread y z ≤ (height y * height z) ^ 2 :=
  NNReal.iSup_mul_iSup_le fun a b => by grw [form_div_le, form_div_le, sq, mul_comm (height z)]

theorem height_congr (h : spread y z = 1) : height y = height z :=
  le_antisymm (by simpa [spread_comm z, h] using height_le_spread z y) (by simpa [h] using height_le_spread y z)

theorem _root_.SteinbergForms.Hs.nnnorm_vecMul_le {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} (h : ∀ i j, ‖M i j‖₊ ≤ K) (a) : ‖a ᵥ* M‖₊ ≤ ‖a‖₊ * K :=
  pi_nnnorm_le_iff.2 fun j => by
    rw [Matrix.vecMul, dotProduct]
    exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => by grw [nnnorm_mul, h, nnnorm_le_pi_nnnorm a i]

theorem spread_smul_le {γ : GL (Fin (m + 1)) ℚ_[ℓ]} {L} (h : ∀ i j, ‖γ i j‖₊ ≤ K) (k : ∀ i j, ‖γ⁻¹ i j‖₊ ≤ L) (z : Hs m) :
    spread z (γ • z) ≤ K * L * height z ^ 4 := by
  have e {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} {K} (h : ∀ i j, ‖M i j‖₊ ≤ K) (a) : ‖z.form (a ᵥ* M)‖₊ ≤ height z * (height z * ‖z.form a‖₊ * K) := by
    grw [z.form_le_height (a ᵥ* M), nnnorm_vecMul_le h, z.le_height_mul_form a]
  refine spread_le_iff.2 fun a b => ?_
  have l := e k (a ᵥ* γ.1)
  rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one] at l
  simp only [nnnorm_form_smul]
  exact (mul_le_mul' l (div_le_div_of_nonneg_right (e h b) zero_le)).trans_eq (by ring)

theorem exists_spread_le {S : Set (GL (Fin (m + 1)) ℚ_[ℓ])} (h : IsCompact S) (R) : ∃ K, ∀ γ ∈ S, ∀ z ∈ region (Hs m) R, spread z (γ • z) ≤ K := by
  have b {f : GL (Fin (m + 1)) ℚ_[ℓ] → Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} (c : Continuous f) : ∃ K, ∀ γ ∈ S, ∀ i j, ‖f γ i j‖₊ ≤ K := by
    simpa only [bddAbove_def, forall_mem_image, pi_nnnorm_le_iff] using (h.image (Continuous.nnnorm (f := fun γ i j => f γ i j) c)).bddAbove
  obtain ⟨⟨K, k⟩, L, l⟩ := And.intro (b Units.continuous_val) (b Units.continuous_coe_inv)
  exact ⟨K * L * (ℓ ^ R) ^ 4, fun γ M z r => by grw [spread_smul_le (k γ M) (l γ M), mem_region_iff_height.1 r]⟩

end SteinbergForms.Lam
