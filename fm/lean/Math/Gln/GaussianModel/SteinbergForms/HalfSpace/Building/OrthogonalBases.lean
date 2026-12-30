import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.NormDistance
import Mathlib.Topology.Algebra.Group.Matrix

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [SteinbergRankThree.Datum] {m : ℕ} {𝕜 : Coef} {x y z : Hs m} (γ : GL (Fin (m + 1)) ℚ_[ℓ]) {f : Hs m → Cl} {K : ℝ≥0}


@[fun_prop] theorem isFn_logForm : IsFn 𝕜 (logForm γ) := (isFn_algebraMap _).mul (.prod fun _ _ => isFn_form_inv isFn_id _)
@[fun_prop] theorem isFn_slash (h : IsFn 𝕜 f) (n γ) : IsFn 𝕜 (slash n γ f) := by unfold slash; is_fn

@[fun_prop] theorem isInv_slash (h : IsInv 𝕜 f) (n γ) : IsInv 𝕜 (slash n γ f) :=
  .mul (by is_fn) (h.isFn.comp (isFn_smul isFn_id γ))

theorem slash_mul (n γ δ) (f : Hs m → Cl) : slash n (γ * δ) f = slash n δ (slash n γ f) := by
  ext z; simp only [slash, factor_mul, mul_smul, Units.val_mul, Matrix.det_mul, map_mul]; ring

@[simp] theorem slash_one (n) (f : Hs m → Cl) : slash n 1 f = f := by ext; simp [slash]
@[simp] theorem slash_inv_slash (n) (f : Hs m → Cl) : slash n γ⁻¹ (slash n γ f) = f := by simp [← slash_mul]
@[simp] theorem slash_slash_inv (n) (f : Hs m → Cl) : slash n γ (slash n γ⁻¹ f) = f := by simp [← slash_mul]

@[simps] def slashLin (n : ℕ) (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : (Hs m → Cl) ≃ₗ[Cl] Hs m → Cl where
  toFun := slash n γ
  invFun := slash n γ⁻¹
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
  left_inv := slash_inv_slash γ n
  right_inv := slash_slash_inv γ n

@[simp] theorem slash_zero (n) (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : slash n γ 0 = 0 := (slashLin n γ).map_zero
theorem slash_add (n γ) (f g : Hs m → Cl) : slash n γ (f + g) = slash n γ f + slash n γ g := (slashLin n γ).map_add f g
theorem slash_sub (n γ) (f g : Hs m → Cl) : slash n γ (f - g) = slash n γ f - slash n γ g := map_sub (slashLin n γ) f g
theorem slash_neg (n γ) (f : Hs m → Cl) : slash n γ (-f) = -slash n γ f := map_neg (slashLin n γ) f
theorem slash_sum {α : Type*} (n γ) (s : Finset α) (f : α → Hs m → Cl) : slash n γ (∑ i ∈ s, f i) = ∑ i ∈ s, slash n γ (f i) := map_sum (slashLin n γ) f s
theorem slash_smul {R : Type*} [SMul R Cl] [SMulCommClass R Cl Cl] (n γ) (c : R) (f : Hs m → Cl) : slash n γ (c • f) = c • slash n γ f :=
  funext fun _ => mul_smul_comm ..

@[simp] theorem zero_slash (f) : slash 0 γ f = fun z => f (γ • z) := by ext; simp [slash]
theorem slash_mul_slash (M n γ) (f g : Hs m → Cl) : slash M γ f * slash n γ g = slash (M + n) γ (f * g) := by ext; simp only [slash, Pi.mul_apply]; ring
theorem slash_pow (n γ) (f : Hs m → Cl) (k) : slash n γ f ^ k = slash (n * k) γ (f ^ k) := by ext; simp only [slash, Pi.pow_apply, mul_pow, pow_mul]
theorem prod_slash {α : Type*} (n : α → ℕ) (γ) (s : Finset α) (f : α → Hs m → Cl) :
    ∏ i ∈ s, slash (n i) γ (f i) = slash (∑ i ∈ s, n i) γ (∏ i ∈ s, f i) := by
  ext; simp only [slash, Finset.prod_apply, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem slash_logForm (δ) : slash 1 γ (logForm δ) = logForm (δ * γ) := by
  ext z
  have := factor_ne_zero γ z
  simp only [slash, logForm, form_smul, mul_inv, inv_inv, Finset.prod_mul_distrib, Fin.prod_const, Units.val_mul, Matrix.det_mul, map_mul, Matrix.mul_apply_eq_vecMul]; field_simp

theorem _root_.SteinbergForms.Hs.det_pos : 0 < ‖γ.1.det‖₊ := nnnorm_pos.2 γ.det_ne_zero
theorem _root_.SteinbergForms.Hs.prod_row_pos (z : Hs m) : 0 < ∏ i, ‖z.form (γ i)‖₊ := Finset.prod_pos fun i _ => row_pos γ z i
theorem nnnorm_logForm (z : Hs m) : ‖logForm γ z‖₊ = ‖γ.1.det‖₊ / ∏ i, ‖z.form (γ i)‖₊ := by simp [logForm, div_eq_mul_inv]
theorem logForm_pos (z : Hs m) : 0 < ‖logForm γ z‖₊ := nnnorm_logForm γ z ▸ div_pos (det_pos γ) (prod_row_pos γ z)
@[simp] theorem logForm_ne_zero (z : Hs m) : logForm γ z ≠ 0 := nnnorm_pos.1 (logForm_pos γ z)
theorem logForm_one (z : Hs m) : logForm 1 z = (∏ i, z.vec i)⁻¹ := by simp [logForm]
@[fun_prop] theorem isInv_logForm : IsInv 𝕜 (logForm γ) := by unfold logForm; is_fn

theorem _root_.SteinbergForms.Hs.det_mul_le {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} {w r : Fin (m + 1) → ℝ≥0} (h : ∀ i j, ‖M i j‖₊ * w j ≤ r i) : ‖M.det‖₊ * ∏ j, w j ≤ ∏ i, r i := by
  obtain ⟨σ, -, l⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty fun σ : Equiv.Perm (Fin (m + 1)) => σ.sign • ∏ i, M (σ i) i
  rw [← Matrix.det_apply, norm_units_zsmul] at l
  grw [show ‖M.det‖₊ ≤ ‖∏ i, M (σ i) i‖₊ from l, nnnorm_prod, ← Finset.prod_mul_distrib, ← Equiv.prod_comp σ r]
  exact Finset.prod_le_prod fun i _ => h _ i

theorem logForm_le_height (z : Hs m) : ‖logForm γ z‖₊ ≤ height z ^ (m + 1) := by
  rw [nnnorm_logForm]
  refine NNReal.div_le_of_le_mul ?_
  simpa [Finset.prod_mul_distrib] using det_mul_le (M := γ.1) (w := 1) fun i j =>
    (mul_one _).trans_le ((nnnorm_le_pi_nnnorm (γ i) j).trans (z.le_height_mul_form _))

theorem logForm_le (z : Hs m) : ‖logForm γ z‖₊ ≤ canon z := le_ciSup ⟨_, forall_mem_range.2 (logForm_le_height · z)⟩ γ
@[simp] theorem canon_pos (z : Hs m) : 0 < canon z := (logForm_pos 1 z).trans_le (logForm_le 1 z)
@[simp] theorem canon_ne_zero (z : Hs m) : canon z ≠ 0 := (canon_pos z).ne'
theorem canon_le (z : Hs m) : canon z ≤ height z ^ (m + 1) := ciSup_le (logForm_le_height · z)

theorem det_le_canon (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) (z) : ‖M.det‖₊ ≤ canon z * ∏ i, ‖z.form (M i)‖₊ := by
  by_cases h : M.det = 0
  · simp [h]
  · obtain ⟨γ, rfl⟩ := M.isUnit_iff_isUnit_det.2 (Ne.isUnit h)
    rw [← div_le_iff₀ (prod_row_pos ..), ← nnnorm_logForm]; exact logForm_le ..

theorem inv_canon_le (z : Hs m) : (canon z)⁻¹ ≤ height z ^ (m + 1) := by
  have h : 1 ≤ canon z * ∏ i, ‖z.vec i‖₊ := by simpa using det_le_canon 1 z
  grw [inv_le_iff_one_le_mul₀' (canon_pos z), h, Finset.prod_le_pow_card _ _ _ fun i _ => z.vec_le_height i]; simp

theorem canon_smul (z : Hs m) : canon (γ • z) = ‖z.factor γ‖₊ ^ (m + 1) / ‖γ.1.det‖₊ * canon z := by
  rw [canon, canon, NNReal.mul_iSup]
  refine (Equiv.mulRight γ).iSup_congr fun δ => ?_
  have := det_pos γ; have := factor_pos γ z
  simp only [Equiv.coe_mulRight, ← slash_logForm, slash, nnnorm_mul, nnnorm_pow, nnnorm_div, nnnorm_algebraMap']; field_simp

theorem canon_sl_smul (γ : SL(m + 1, ℚ_[ℓ])) (z) : canon (γ • z) = ‖z.factor γ.toGL‖₊ ^ (m + 1) * canon z := by simp [sl_smul, canon_smul]
theorem canon_congr (h : spread y z = 1) : canon y = canon z := by simp only [canon, nnnorm_logForm, spread_eq_one.1 h]

theorem nnnorm_slash (n f z) : ‖slash n γ f z‖₊ = ‖f (γ • z)‖₊ / canon (γ • z) ^ n * canon z ^ n := by
  have := det_pos γ; have := factor_pos γ z; have := canon_pos z
  simp only [slash, canon_smul, nnnorm_mul, nnnorm_pow, nnnorm_div, nnnorm_algebraMap', mul_pow, div_pow]; field_simp

theorem nnnorm_slash_div (n f z) : ‖slash n γ f z‖₊ / canon z ^ n = ‖f (γ • z)‖₊ / canon (γ • z) ^ n := by simp [nnnorm_slash]

theorem factor_le_height (γ : SL(m + 1, ℚ_[ℓ])) (z : Hs m) : ‖z.factor γ.toGL‖₊ ≤ height z * height (γ • z) := by
  refine le_of_pow_le_pow_left₀ m.succ_ne_zero zero_le ?_
  grw [mul_pow, ← inv_canon_le z, ← canon_le, canon_sl_smul, mul_comm, mul_inv_cancel_right₀ (canon_ne_zero z)]

theorem entry_le_height (γ : SL(m + 1, ℚ_[ℓ])) (z : Hs m) (i j) : ‖γ i j‖₊ ≤ (height z * height (γ • z)) ^ 2 := by
  have h : ‖z.form (γ i)‖₊ ≤ height (γ • z) * ‖z.factor γ.toGL‖₊ :=
    (div_le_iff₀ (factor_pos _ z)).1 (nnnorm_vec_smul γ.toGL z i ▸ vec_le_height (γ.toGL • z) i)
  grw [nnnorm_le_pi_nnnorm (γ i) j, z.le_height_mul_form (γ i), h, factor_le_height, ← mul_assoc, sq]

theorem exists_entry_le : ∃ C : ℕ, ∀ (γ : SL(m + 1, ℚ_[ℓ])) (z : Hs m) (i j), ‖γ i j‖₊ ≤ (height z * height (γ • z)) ^ C := ⟨2, entry_le_height⟩

theorem exists_isCompact (R) : ∃ S : Set SL(m + 1, ℚ_[ℓ]), IsCompact S ∧ ∀ γ, ∀ z ∈ region (Hs m) R, γ • z ∈ region (Hs m) R → γ ∈ S := by
  refine ⟨_, Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
    (isCompact_closedBall (0 : ℚ_[ℓ]) ((ℓ ^ R * ℓ ^ R) ^ 2 : ℝ≥0)).matrix, fun γ z a b i j => mem_closedBall_zero_iff.2 ?_⟩
  change ‖γ i j‖₊ ≤ _
  grw [entry_le_height γ z, mem_region_iff_height.1 a, mem_region_iff_height.1 b]

theorem det_updateRow_one (i) (a : Fin (m + 1) → ℚ_[ℓ]) : (Matrix.updateRow 1 i a).det = a i := by
  rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one, Module.End.one_apply]

theorem prod_updateRow_one (z : Hs m) (i : Fin (m + 1)) (a) : ∏ j, ‖z.form (Matrix.updateRow 1 i a j)‖₊ = ‖z.form a‖₊ / (‖logForm 1 z‖₊ * ‖z.vec i‖₊) := by
  have := z.vec_pos i
  rw [logForm_one, Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]; simp

theorem logForm_mul_le (z : Hs m) (a i) : ‖logForm 1 z‖₊ / canon z * (‖a i‖₊ * ‖z.vec i‖₊) ≤ ‖z.form a‖₊ := by
  have h := det_le_canon (.updateRow 1 i a) z
  rw [det_updateRow_one, prod_updateRow_one] at h
  have := canon_pos z; have := z.vec_pos i; have := logForm_pos 1 z
  grw [h]; apply le_of_eq; field_simp

def _root_.SteinbergForms.Hs.Orth (z : Hs m) : Prop := ∀ a i, ‖a i‖₊ * ‖z.vec i‖₊ ≤ ‖z.form a‖₊

theorem _root_.SteinbergForms.Hs.orth_iff : z.Orth ↔ ‖logForm 1 z‖₊ = canon z := by
  refine ⟨fun h => (logForm_le 1 z).antisymm (ciSup_le fun γ => ?_), fun h a i => by simpa [h] using logForm_mul_le z a i⟩
  rw [nnnorm_logForm, nnnorm_logForm, div_le_div_iff₀ (prod_row_pos ..) (prod_row_pos ..)]
  simpa using det_mul_le (M := γ.1) fun i => h (γ i)

theorem _root_.SteinbergForms.Hs.orth_smul : (γ • z).Orth ↔ ‖logForm γ z‖₊ = canon z := by
  have h := nnnorm_slash_div γ 1 (logForm 1) z
  rw [slash_logForm, one_mul, pow_one, pow_one] at h
  rw [orth_iff, ← div_eq_one_iff_eq (canon_ne_zero _), ← h, div_eq_one_iff_eq (canon_ne_zero _)]

theorem _root_.SteinbergForms.Hs.Orth.canon_eq (h : z.Orth) : canon z = (∏ i, ‖z.vec i‖₊)⁻¹ := by rw [← orth_iff.1 h, logForm_one, nnnorm_inv, nnnorm_prod]

theorem exists_rows (σ : Equiv.Perm (Fin (m + 1))) {c : Fin (m + 1) → ℚ_[ℓ]} (h : ∀ i, c i ≠ 0) :
    ∃ δ : GL (Fin (m + 1)) ℚ_[ℓ], (∀ i, δ i = c i • γ (σ i)) ∧ ∀ z, ‖logForm δ z‖₊ = ‖logForm γ z‖₊ := by
  have p : 0 < ∏ i, ‖c i‖₊ := Finset.prod_pos fun i _ => nnnorm_pos.2 (h i)
  have e : ‖(Matrix.of fun i => c i • γ (σ i)).det‖₊ = (∏ i, ‖c i‖₊) * ‖γ.1.det‖₊ := by
    refine (congrArg _ (Matrix.det_mul_column c (γ.1.submatrix σ id))).trans ?_
    obtain e | e := Int.units_eq_one_or σ.sign <;> simp [Matrix.det_permute, e]
  have n := nnnorm_pos.1 ((mul_pos p (det_pos γ)).trans_eq e.symm)
  refine ⟨.mkOfDetNeZero _ n, fun _ => rfl, fun z => ?_⟩
  rw [nnnorm_logForm, nnnorm_logForm, ← mul_div_mul_left ‖γ.1.det‖₊ _ p.ne', ← e, ← Equiv.prod_comp σ fun i => ‖z.form (γ i)‖₊, ← Finset.prod_mul_distrib]
  simp only [← nnnorm_smul, ← map_smul]; rfl

theorem exists_unit_rows : ∃ δ : GL (Fin (m + 1)) ℚ_[ℓ], (∀ i, ‖δ i‖ = 1) ∧ ∀ z, ‖logForm δ z‖₊ = ‖logForm γ z‖₊ := by
  choose c n e using fun i => exists_norm_smul (row_ne_zero γ i)
  obtain ⟨δ, h, k⟩ := exists_rows γ 1 n
  exact ⟨δ, fun i => h i ▸ e i, k⟩

theorem exists_logForm_eq (z : Hs m) : ∃ γ, ‖logForm γ z‖₊ = canon z := by
  let S : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) := univ.pi fun _ => Metric.sphere 0 1
  have s (γ) : ∃ M ∈ S, ‖M.det‖₊ / ∏ i, ‖z.form (M i)‖₊ = ‖logForm γ z‖₊ :=
    let ⟨δ, a, b⟩ := exists_unit_rows γ
    ⟨δ, fun i _ => mem_sphere_zero_iff_norm.2 (a i), nnnorm_logForm δ z ▸ b z⟩
  have c : ContinuousOn (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ] => ‖M.det‖₊ / ∏ i, ‖z.form (M i)‖₊) S :=
    .div₀ continuous_id.matrix_det.nnnorm.continuousOn
      (continuous_finsetProd _ fun i _ => (z.form.continuous_of_finiteDimensional.comp (continuous_apply i)).nnnorm).continuousOn
      fun M h => Finset.prod_ne_zero_iff.2 fun i _ => by simpa using Metric.ne_of_mem_sphere (h i trivial) one_ne_zero
  obtain ⟨M, -, h⟩ := IsCompact.exists_isMaxOn (s := S) (isCompact_univ_pi fun _ => isCompact_sphere ..) ((s 1).imp fun _ h => h.1) c
  have l : canon z ≤ ‖M.det‖₊ / ∏ i, ‖z.form (M i)‖₊ := ciSup_le fun γ => let ⟨_, a, b⟩ := s γ; b ▸ h a
  exact ⟨.mkOfDetNeZero M fun e => by simp [e] at l, (logForm_le ..).antisymm (by rwa [nnnorm_logForm])⟩

end SteinbergForms.Lam
