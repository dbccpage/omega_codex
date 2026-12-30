import Gln.GaussianModel.MaassForms.Lamination.Tree.Defs
noncomputable section
namespace Maass.Lamination
open Adelic Set Lamination.Tree IsUltrametricDist
variable {ℓ : ℕ} [Fact ℓ.Prime] {x z z' : ℂ_[ℓ]} {α γ δ : RationalGLUnitDet ℓ} {p q : Bool} {k : ℤ} {f : ℂ_[ℓ] → ℂ_[ℓ]}

theorem mem_𝔥 : z ∈ 𝔥 ℓ ↔ 0 < im z := .rfl
theorem Tree.im_eq_zero (h : z ∉ 𝔥 ℓ) : im z = 0 := (not_lt.1 h).antisymm (im_nonneg z)
theorem Tree.im_le_norm (z : ℂ_[ℓ]) : im z ≤ ‖z‖ := by simpa using im_le z 0
theorem Tree.im_lt {r} : im z < r ↔ ∃ q : ℚ, ‖z - q‖ < r := by simpa using le_im.not

theorem mem_𝔥_iff : z ∈ 𝔥 ℓ ↔ z ∉ range (algebraMap ℚ_[ℓ] ℂ_[ℓ]) := by
  rw [mem_𝔥, im, ← Metric.infDist_pos_iff_notMem_closure (range_nonempty _), ← image_univ (f := algebraMap _ _), ← (Padic.denseRange_ratCast ℓ).closure_range,
    ← (algebraMap_isometry ℚ_[ℓ] ℂ_[ℓ]).isClosedEmbedding.closure_image_eq, ← range_comp]
  simp only [Function.comp_def, map_ratCast]

theorem exists_im_eq (h : z ∈ 𝔥 ℓ) : ∃ q : ℚ, ‖z - q‖ = im z := by
  by_contra! n
  have k (a : ℚ) : ∃ b : ℚ, ‖z - b‖ < ‖z - a‖ ∧ ‖((b - a : ℚ) : ℂ_[ℓ])‖ = ‖z - a‖ :=
    (im_lt.1 ((im_le z a).lt_of_ne' (n a))).imp fun b l => ⟨l, by simpa using sub_eq l⟩
  obtain ⟨a, l⟩ := im_lt.1 (lt_mul_left h (one_lt_ell (ℓ := ℓ)))
  obtain ⟨b, m, e⟩ := k a
  obtain ⟨c, -, e'⟩ := k b
  have := discrete (e'.trans_lt (m.trans_eq e.symm))
  grw [e, e', ← im_le z b] at this
  exact l.not_ge this

theorem im_eq_of_lt (h : ‖z - x‖ < im x) : im z = im x := eq_of_forall_le_iff fun r => by
  have (q : ℚ) : ‖z - q‖ = ‖x - q‖ := norm_eq (by simpa using h.trans_le (im_le x q))
  simp only [le_im, this]

theorem isOpen_𝔥 : IsOpen (𝔥 ℓ) := isOpen_lt continuous_const (Metric.continuous_infDist_pt _)

theorem smul_def (h : z ∈ 𝔥 ℓ) : γ • z = num γ z / denom γ z := by change moebius γ z = _; simp [moebius, h]
theorem Tree.smul_of_notMem (h : z ∉ 𝔥 ℓ) : γ • z = z := by change moebius γ z = _; simp [moebius, h]

@[simp] theorem smul_mem_𝔥 : γ • z ∈ 𝔥 ℓ ↔ z ∈ 𝔥 ℓ := by by_cases h : z ∈ 𝔥 ℓ <;> simp [smul_def, smul_of_notMem, h, Tree.div_mem]
@[simp] theorem denom_one : denom 1 z = 1 := by simp [denom]

theorem denom_mul (h : z ∈ 𝔥 ℓ) : denom (γ * δ) z = denom γ (δ • z) * denom δ z := by
  have := denom_ne_zero δ h
  rw [denom_mul', smul_def h, denom.eq_1 γ]; field_simp

theorem im_smul (γ : RationalGLUnitDet ℓ) (z : ℂ_[ℓ]) : im (γ • z) = im z / ‖denom γ z‖ ^ 2 := by
  by_cases h : z ∈ 𝔥 ℓ
  swap; · simp [smul_of_notMem h, im_eq_zero h]
  have m := (smul_mem_𝔥 (γ := γ)).2 h
  have n := denom_ne_zero γ h
  refine le_antisymm ((le_div_iff₀ (by positivity)).2 ?_) (smul_def h ▸ le_im_div γ h)
  have e : denom γ⁻¹ (γ • z) = (denom γ z)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← denom_mul h])
  have := le_im_div γ⁻¹ m
  rw [← smul_def m] at this
  simpa [e] using this

theorem smul_sub_smul (h : z ∈ 𝔥 ℓ) (h' : x ∈ 𝔥 ℓ) : γ • z - γ • x = (γ.1.1.det : ℚ) * (z - x) / (denom γ z * denom γ x) := by
  rw [smul_def h, smul_def h', div_sub_div _ _ (denom_ne_zero γ h) (denom_ne_zero γ h'), Matrix.det_fin_two]
  congr 1; push_cast [num, denom]; ring

theorem Tree.exists_scalar (h : rat γ = rat δ) : ∃ c : ℚ, ‖(c : ℂ_[ℓ])‖ = 1 ∧ δ.1.1 = c • γ.1.1 := by
  obtain ⟨c, e⟩ := (rat_eq_one (γ := γ⁻¹ * δ)).1 (by simp [h])
  have := det_unit (γ⁻¹ * δ)
  rw [e] at this
  refine ⟨c, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa [sq] using this), ?_⟩
  rw [← mul_inv_cancel_left γ δ, Subgroup.coe_mul, Units.val_mul, e, mul_smul_one]

theorem smul_eq_of_rat_eq (h : rat γ = rat δ) (z : ℂ_[ℓ]) : γ • z = δ • z := by
  by_cases m : z ∈ 𝔥 ℓ
  swap; · simp [smul_of_notMem m]
  obtain ⟨c, -, e⟩ := exists_scalar h
  rw [smul_def m, smul_def m, div_eq_div_iff (denom_ne_zero γ m) (denom_ne_zero δ m)]
  simp [num, denom, e]; ring

theorem field_eq (h : z ∈ 𝔥 ℓ) : field α z = (z - α • z) * denom α z := by rw [smul_def h, sub_mul, div_mul_cancel₀ _ (denom_ne_zero α h), field]

@[simp] theorem slash_one : slash k f 1 = f := by ext; simp [slash]
theorem slash_mul (h : z ∈ 𝔥 ℓ) : slash k f (γ * δ) z = slash k (slash k f γ) δ z := by simp only [slash, denom_mul h, mul_smul, mul_zpow, mul_assoc]
theorem size_nonneg : 0 ≤ size k f z := by unfold size; positivity

theorem size_slash (h : z ∈ 𝔥 ℓ) : size k (slash k f γ) z = size k f (γ • z) := by
  simp [size, slash, im_smul, Real.sqrt_div (le_of_lt h), div_zpow]; ring

theorem above_subset : above ℓ p ⊆ 𝔥 ℓ := fun _ h => (pow_pos ell_pos _).trans_eq h.2.symm

theorem normAt_slash : normAt k (slash k f γ) p δ = normAt k f p (γ * δ) :=
  iSup_congr fun z => by rw [size_slash (smul_mem_𝔥.2 (above_subset z.2)), mul_smul]

theorem Tree.mem_K : γ ∈ K ℓ p ↔ ‖(γ.1 0 0 : ℂ_[ℓ])‖ ≤ 1 ∧ ‖(γ.1 0 1 : ℂ_[ℓ])‖ ≤ ℓ ^ p.toNat ∧ ‖(γ.1 1 0 : ℂ_[ℓ])‖ * ℓ ^ p.toNat ≤ 1 ∧ ‖(γ.1 1 1 : ℂ_[ℓ])‖ ≤ 1 := by
  change _ ∧ _ ↔ _
  cases p <;> simp [norm_ratCast, -Padic.eq_padicNorm, inv_mul_le_one₀ (ell_pos (ℓ := ℓ))]

theorem Tree.mem_K_congr (h : rat γ = rat δ) : γ ∈ K ℓ p ↔ δ ∈ K ℓ p := by
  obtain ⟨c, n, e⟩ := exists_scalar h
  simp [mem_K, e, n]

theorem rat_mem_Γv : rat γ ∈ Γv ℓ p.toInt ↔ γ ∈ K ℓ p := ⟨fun ⟨_, m, e⟩ => (mem_K_congr e).1 m, fun h => ⟨γ, h, rfl⟩⟩

theorem rat_mem_Γe : rat γ ∈ Γe ℓ ↔ ∀ p, γ ∈ K ℓ p :=
  ⟨fun ⟨_, m, e⟩ => Bool.forall_bool.2 ⟨(mem_K_congr e).1 m.1, (mem_K_congr e).1 m.2⟩, fun h => ⟨γ, ⟨h false, h true⟩, rfl⟩⟩

theorem turn_mem (p e) : turn p e ∈ K ℓ p := adjacentEdgeMatrix_mem p e

theorem existsUnique_turn (h : γ ∈ K ℓ p) : ∃! e, (turn p e)⁻¹ * γ ∈ K ℓ (!p) := by
  refine (existsUnique_congr fun e => ?_).1 (existsUnique_adjacentEdgeMatrix (rat_mem_Γv.2 h))
  rw [← map_inv, ← map_mul, rat_mem_Γe, Bool.forall_bool' p]
  exact and_iff_right (mul_mem (inv_mem (turn_mem p e)) h)

theorem sum_turn {A : Type*} [AddCommMonoid A] {c : RationalGLUnitDet ℓ → A} (h : ∀ γ δ, (∀ q, δ ∈ K ℓ q) → c (γ * δ) = c γ) (m : γ ∈ K ℓ p) :
    ∑ e, c (γ * turn p e) = ∑ e, c (turn p e) := by
  choose σ s using fun e => (existsUnique_turn (mul_mem m (turn_mem p e))).exists
  refine Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 fun a b e => ?_) _ _ fun e => ?_
  · exact (existsUnique_turn (turn_mem p b)).unique (by simpa [e, mul_assoc] using mul_mem (inv_mem (s a)) (s b)) (by simp)
  · simpa using h (turn p (σ e)) _ ((Bool.forall_bool' p).2 ⟨mul_mem (inv_mem (turn_mem ..)) (mul_mem m (turn_mem ..)), s e⟩)

theorem Tree.norm_linear (h : ‖z‖ = im z) (a b : ℚ) : ‖a * z + b‖ = max (‖(a : ℂ_[ℓ])‖ * ‖z‖) ‖(b : ℂ_[ℓ])‖ := by
  have l : ‖a * z‖ ≤ ‖a * z + b‖ := by simpa [h] using mul_im_le z a b
  rw [← norm_mul]
  exact (norm_add_le_max ..).antisymm (max_le l (by simpa using sub_le le_rfl l))

theorem Tree.norm_above (h : z ∈ above ℓ p) (a b : ℚ) : ‖a * z + b‖ = max (‖(a : ℂ_[ℓ])‖ * ℓ ^ p.toNat) ‖(b : ℂ_[ℓ])‖ :=
  h.1 ▸ norm_linear (h.1.trans h.2.symm) a b

theorem Tree.exists_norm_denom (h : z ∈ above ℓ p) (γ) : ∃ n : ℤ, ‖denom γ z‖ = ℓ ^ n ∧ im (γ • z) = ℓ ^ (p.toNat - n * 2) := by
  have ⟨c, e⟩ : ∃ c : ℚ, ‖denom γ z‖ = ‖(c : ℂ_[ℓ])‖ := by
    rw [denom, norm_above h, max_def]
    split_ifs; exacts [⟨_, rfl⟩, ⟨γ.1 1 0 / ℓ ^ p.toNat, by simp [norm_ell]⟩]
  obtain ⟨n, k⟩ := exists_zpow (norm_pos_iff.1 (e ▸ norm_pos_iff.2 (denom_ne_zero γ (above_subset h))))
  exact ⟨n, e.trans k, by rw [im_smul, h.2, e, k, zpow_sub₀ ell_pos.ne', zpow_mul]; simp⟩

theorem smul_mem_above (h : z ∈ above ℓ p) : γ • z ∈ above ℓ q ↔ p = q ∧ γ ∈ K ℓ p := by
  have r : (0 : ℝ) < ℓ ^ p.toNat := pow_pos ell_pos _
  have k : γ ∈ K ℓ p ↔ ‖num γ z‖ ≤ ℓ ^ p.toNat ∧ ‖denom γ z‖ ≤ 1 := by simp [mem_K, num, denom, norm_above h, r, and_assoc]
  rw [k]
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨n, d, e⟩ := exists_norm_denom h γ
    rw [b, ← zpow_natCast, zpow_right_inj₀ ell_pos one_lt_ell.ne'] at e
    obtain ⟨rfl, rfl⟩ : p = q ∧ n = 0 := by cases p <;> cases q <;> simp at e ⊢ <;> omega
    simp [← a, smul_def (above_subset h), d]
  · rintro ⟨rfl, a, b⟩
    have := det_mul_im_le z (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1)
    rw [det_unit, ← num, ← denom, h.2] at this
    have d : ‖denom γ z‖ = 1 := by nlinarith [norm_nonneg (denom γ z)]
    exact ⟨by simpa [smul_def (above_subset h), d] using a.antisymm (by simpa [d] using this), by simp [im_smul, d, h.2]⟩

theorem mem_above_of_lt (h : x ∈ above ℓ p) (l : ‖z - x‖ < ℓ ^ p.toNat) : z ∈ above ℓ p :=
  ⟨(norm_eq (h.1 ▸ l)).trans h.1, (im_eq_of_lt (h.2 ▸ l)).trans h.2⟩

theorem Tree.mem_above : z ∈ above ℓ p ↔ ‖z‖ ≤ ℓ ^ p.toNat ∧ ∀ q : ℚ, ℓ ^ p.toNat ≤ ‖z - q‖ := by
  rw [← le_im]; have := im_le_norm z
  change _ ∧ _ ↔ _; grind

theorem Tree.mem_above_digits (h : ‖z‖ ≤ 1) : z ∈ above ℓ false ↔ ∀ j : Fin ℓ, 1 ≤ ‖z - j‖ := by
  simp only [mem_above, Bool.toNat_false, pow_zero, h, true_and]
  refine ⟨fun k j => by simpa using k j, fun k q => le_of_not_gt fun l => ?_⟩
  obtain ⟨j, e⟩ := exists_digit (ℓ := ℓ) (q := q) (by simpa using sub_le h l.le)
  exact (k j).not_gt (by simpa using add_lt l (show ‖(q - j : ℂ_[ℓ])‖ < 1 by nlinarith [one_lt_ell (ℓ := ℓ)]))

theorem mem_above_false : z ∈ above ℓ false ↔ ‖z ^ ℓ - z‖ = 1 := by
  obtain h | h := le_or_gt ‖z‖ 1
  · have l (j : Fin ℓ) : ‖z - j‖ ≤ 1 := sub_le h (norm_natCast_le_one ..)
    have k := norm_frobenius_sub h
    trans ‖∏ j : Fin ℓ, (z - j)‖ = 1
    · rw [mem_above_digits h, norm_prod_eq_one fun j _ => l j]; simp [(l _).ge_iff_eq]
    exact ⟨fun e => (norm_eq (e ▸ k)).trans e, fun e => (norm_eq (by rwa [e, norm_sub_rev])).trans e⟩
  · have : ‖z‖ < ‖z ^ ℓ‖ := by simpa using lt_self_pow₀ h (Fact.out : ℓ.Prime).one_lt
    exact iff_of_false (fun m => h.ne' (by simpa using m.1)) (sub_eq this ▸ (h.trans this).ne')

theorem Tree.im_affine (a b : ℚ) (z : ℂ_[ℓ]) : im (a * z + b : ℂ_[ℓ]) = ‖(a : ℂ_[ℓ])‖ * im z := by
  have k (a b : ℚ) (z : ℂ_[ℓ]) : ‖(a : ℂ_[ℓ])‖ * im z ≤ im (a * z + b : ℂ_[ℓ]) := le_im.2 fun q => by simpa [add_sub] using mul_im_le z a (b - q)
  refine le_antisymm ?_ (k ..)
  obtain e | n := eq_or_ne (a : ℂ_[ℓ]) 0
  · simpa [e] using im_le (b : ℂ_[ℓ]) b
  rw [← inv_mul_le_iff₀ (norm_pos_iff.2 n)]
  simpa [mul_add, n] using k a⁻¹ (-a⁻¹ * b) (a * z + b)

theorem mem_above_true : z ∈ above ℓ true ↔ ℓ * z ∈ above ℓ false := by
  have : im (ℓ * z : ℂ_[ℓ]) = (ℓ : ℝ)⁻¹ * im z := by simpa [norm_ell] using im_affine ℓ 0 z
  simp [above, this, norm_ell, inv_mul_eq_iff_eq_mul₀ (ell_pos (ℓ := ℓ)).ne']

theorem exists_above (p) (S : Finset ℂ_[ℓ]) : ∃ z ∈ above ℓ p, ∀ x ∈ S, ℓ ^ p.toNat ≤ ‖z - x‖ := by
  classical
  have k (S : Finset ℂ_[ℓ]) : ∃ z ∈ above ℓ false, ∀ x ∈ S, 1 ≤ ‖z - x‖ :=
    (exists_far (S ∪ Finset.univ.image fun j : Fin ℓ => (j : ℂ_[ℓ]))).imp fun z ⟨a, b⟩ =>
      ⟨(mem_above_digits a).2 fun j => b _ (by simp), fun x m => b x (by simp [m])⟩
  cases p; · simpa using k S
  obtain ⟨z, a, b⟩ := k (S.image (ℓ * ·))
  obtain ⟨z, rfl⟩ := mul_left_surjective₀ (NeZero.ne (ℓ : ℂ_[ℓ])) z
  exact ⟨z, mem_above_true.2 a, fun x m => by simpa [← mul_sub, norm_ell, one_le_inv_mul₀ (ell_pos (ℓ := ℓ))] using b _ (Finset.mem_image_of_mem _ m)⟩

theorem Tree.nonempty_above (ℓ) [Fact ℓ.Prime] (p) : (above ℓ p).Nonempty := (exists_above p ∅).imp fun _ h => h.1

theorem normAt_mul (h : δ ∈ K ℓ p) : normAt k f p (γ * δ) = normAt k f p γ :=
  Function.Surjective.iSup_congr (fun z => ⟨δ • z.1, (smul_mem_above z.2).2 ⟨rfl, h⟩⟩)
    (fun z => ⟨⟨δ⁻¹ • z.1, (smul_mem_above z.2).2 ⟨rfl, inv_mem h⟩⟩, by simp⟩) fun z => by rw [mul_smul]

namespace Tree

variable (ℓ) in
def weyl (p : Bool) : RationalGLUnitDet ℓ := RationalGLUnitDet.mk !![0, -(ℓ ^ p.toNat : ℚ)⁻¹; ℓ ^ p.toNat, 0] (by simp [NeZero.ne ℓ])

theorem weyl_mem (p) : weyl ℓ p ∈ K ℓ p := by simp [mem_K, weyl, norm_ell, NeZero.ne ℓ]

theorem weyl_smul (h : z ∈ 𝔥 ℓ) (e : ‖z‖ = im z) (p) : ‖weyl ℓ p • z‖ = im (weyl ℓ p • z) ∧ im (weyl ℓ p • z) = (ℓ ^ 2) ^ p.toNat / im z := by
  have := mem_𝔥.1 h
  rw [im_smul, smul_def h]
  cases p <;> simp [num, denom, weyl, norm_ell, e] <;> constructor <;> field_simp

theorem exists_translate (q : ℚ) : ∃ γ ∈ K ℓ false ⊔ K ℓ true, γ.1.1 = !![1, q; 0, 1] := by
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ‖(q : ℂ_[ℓ])‖ (one_lt_pow₀ (one_lt_ell (ℓ := ℓ)) two_ne_zero)
  induction n generalizing q with
  | zero => exact ⟨slToRationalGL (upper q), Subgroup.mem_sup_left (by simpa [mem_K] using l.le), rfl⟩
  | succ n ih =>
    have z := NeZero.ne (ℓ : ℚ)
    obtain ⟨γ, m, e⟩ := ih (q * ℓ ^ 2) (by simpa [norm_ell, mul_inv_lt_iff₀ (pow_pos (ell_pos (ℓ := ℓ)) 2), pow_succ _ n] using l)
    have a := Subgroup.mem_sup_left (T := K ℓ true) (weyl_mem false)
    have b := Subgroup.mem_sup_right (S := K ℓ false) (weyl_mem true)
    exact ⟨_, mul_mem (mul_mem (mul_mem (mul_mem b a) m) a) b, by simp [weyl, e, z]; field_simp⟩

theorem exists_axis (h : z ∈ 𝔥 ℓ) (n : ℤ) : ∃ γ ∈ K ℓ false ⊔ K ℓ true, ‖γ • z‖ = im (γ • z) ∧ im (γ • z) = im z / (ℓ ^ 2) ^ n := by
  have w (p) : weyl ℓ p ∈ K ℓ false ⊔ K ℓ true := by cases p; exacts [Subgroup.mem_sup_left (weyl_mem _), Subgroup.mem_sup_right (weyl_mem _)]
  have step (p q : Bool) {n m : ℤ} (e : m = n + q.toNat - p.toNat) : (∃ γ ∈ K ℓ false ⊔ K ℓ true, ‖γ • z‖ = im (γ • z) ∧ im (γ • z) = im z / (ℓ ^ 2) ^ n) →
      ∃ γ ∈ K ℓ false ⊔ K ℓ true, ‖γ • z‖ = im (γ • z) ∧ im (γ • z) = im z / (ℓ ^ 2) ^ m := fun ⟨γ, m, a, b⟩ => by
    obtain ⟨a, c⟩ := weyl_smul (by simpa) a q
    obtain ⟨a, d⟩ := weyl_smul (by simpa) a p
    have z := (pow_pos (ell_pos (ℓ := ℓ)) 2).ne'
    refine ⟨_, mul_mem (w p) (mul_mem (w q) m), by simpa only [mul_smul], ?_⟩
    rw [mul_smul, mul_smul, d, c, b, e, zpow_sub₀ z, zpow_add₀ z, zpow_natCast, zpow_natCast]
    field_simp
  induction n with
  | zero =>
    obtain ⟨q, k⟩ := exists_im_eq h
    obtain ⟨γ, m, e⟩ := exists_translate (ℓ := ℓ) (-q)
    exact ⟨γ, m, by rw [im_smul]; simpa [smul_def h, num, denom, e, ← sub_eq_add_neg]⟩
  | succ n ih => exact step false true (by simp) ih
  | pred n ih => exact step true false (by simp) ih

theorem exists_sup_above {n : ℤ} (e : im z = ℓ ^ n) : ∃ p, ∃ γ ∈ K ℓ false ⊔ K ℓ true, γ • z ∈ above ℓ p := by
  obtain ⟨γ, m, a, b⟩ := exists_axis (z := z) ((zpow_pos ell_pos n).trans_eq e.symm) (n / 2)
  have ⟨p, k⟩ : ∃ p : Bool, n - 2 * (n / 2) = p.toNat := by simp; omega
  rw [e, ← zpow_ofNat, ← zpow_mul, ← zpow_sub₀ ell_pos.ne', k, zpow_natCast] at b
  exact ⟨p, γ, m, a.trans b, b⟩

end Tree

theorem exists_smul_mem_above : (∃ p, ∃ γ : RationalGLUnitDet ℓ, γ • z ∈ above ℓ p) ↔ ∃ n : ℤ, im z = ℓ ^ n :=
  ⟨fun ⟨_, γ, h⟩ => let ⟨_, _, e⟩ := exists_norm_denom h γ⁻¹; ⟨_, inv_smul_smul γ z ▸ e⟩, fun ⟨_, e⟩ => let ⟨p, γ, _, h⟩ := exists_sup_above e; ⟨p, γ, h⟩⟩

theorem exists_affine (p) (γ : RationalGLUnitDet ℓ) : ∃ δ ∈ K ℓ p, (γ * δ).1 1 0 = 0 := by
  have r : (0 : ℝ) < ℓ ^ p.toNat := pow_pos ell_pos _
  wlog h : ‖(γ.1 1 0 : ℂ_[ℓ])‖ * ℓ ^ p.toNat ≤ ‖(γ.1 1 1 : ℂ_[ℓ])‖ generalizing γ
  · obtain ⟨δ, m, e⟩ := this (γ * weyl ℓ p) (by simpa [weyl, Matrix.mul_apply, norm_ell, r.ne'] using le_of_not_ge h)
    exact ⟨_, mul_mem (weyl_mem p) m, by rwa [← mul_assoc]⟩
  obtain e | n := eq_or_ne (γ.1 1 1) 0
  · exact ⟨1, one_mem _, by simpa [e, ← le_div_iff₀ r] using h⟩
  refine ⟨slToRationalGL (lower (-γ.1 1 0 / γ.1 1 1)), ?_, by simp [Matrix.mul_apply, mul_div_cancel₀ _ n]⟩
  simpa [mem_K, div_mul_eq_mul_div] using div_le_one_of_le₀ h (norm_nonneg _)

theorem K_sup : K ℓ false ⊔ K ℓ true = ⊤ := eq_top_iff.2 fun γ _ => by
  obtain ⟨z, h⟩ := nonempty_above ℓ false
  obtain ⟨n, -, e⟩ := exists_norm_denom h γ
  obtain ⟨p, δ, m, k⟩ := exists_sup_above e
  rw [smul_smul, smul_mem_above h] at k
  exact (Subgroup.mul_mem_cancel_left _ m).1 (Subgroup.mem_sup_left k.2)

theorem Tree.turn_zero (p) : turn p (some 0) = (1 : RationalGLUnitDet ℓ) := by cases p <;> simp [turn, adjacentEdgeMatrix]

theorem vertex_induction {P : Bool → RationalGLUnitDet ℓ → Prop} (same : ∀ p γ, ∀ δ ∈ K ℓ p, P p γ → P p (γ * δ)) (step : ∀ p γ e, P p γ → P (!p) (γ * turn p e))
    (h : P p γ) (q δ) : P q δ := by
  have both {p γ} (h : P p γ) : ∀ q, P q γ := (Bool.forall_bool' p).2 ⟨h, by simpa [turn_zero] using step p γ (some 0) h⟩
  have : γ⁻¹ * δ ∈ ⨆ p, K ℓ p := by rw [iSup_bool_eq, sup_comm, K_sup]; trivial
  simpa using Subgroup.iSup_induction _ (C := fun δ => ∀ γ, (∀ q, P q γ) → ∀ q, P q (γ * δ)) this (fun p δ m γ h => both (same p γ δ m (h p)))
    (fun γ h => by rwa [mul_one]) (fun a b A B γ h => mul_assoc γ a b ▸ B _ (A _ h)) γ (both h) q

end Maass.Lamination
