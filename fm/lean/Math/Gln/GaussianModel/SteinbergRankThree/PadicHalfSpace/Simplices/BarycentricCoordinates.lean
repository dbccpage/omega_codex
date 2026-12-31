import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Simplices.Vertices
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Pointwise Matrix
open Function Set Filter Hs

variable [Datum]

namespace Vertex

def hat (v : Vertex) (z : Hs) : ℝ := max 0 (1 - Real.logb ℓ (spread v.pt z))

def affine (m : Vertex → ℝ) (z : Hs) : ℝ := ∑ᶠ v, m v * hat v z

variable {u v w : Vertex} {y z : Hs} {s t : GL (Fin 3) ℚ_[ℓ]} (γ : GL (Fin 3) ℚ_[ℓ]) {m n : Vertex → ℝ}

theorem one_lt_real : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
theorem real_pos : (0 : ℝ) < ℓ := one_pos.trans one_lt_real
@[simp] theorem logb_ell : Real.logb ℓ ℓ = 1 := Real.logb_self_eq_one one_lt_real

theorem hat_nonneg (v z) : 0 ≤ hat v z := le_max_left ..

theorem hat_le_one (v z) : hat v z ≤ 1 := max_le zero_le_one (sub_le_self _ (Real.logb_nonneg one_lt_real (one_le_spread ..)))

theorem hat_ne_zero_iff : hat v z ≠ 0 ↔ 0 < hat v z := (hat_nonneg v z).lt_iff_ne'.symm

theorem hat_pos_iff : 0 < hat v z ↔ spread (pt v) z < ℓ := by
  rw [hat, lt_max_iff, or_iff_right (lt_irrefl _), sub_pos, Real.logb_lt_iff_lt_rpow one_lt_real (NNReal.coe_pos.2 (spread_pos ..)), Real.rpow_one]; norm_cast

@[simp] theorem hat_smul (v z) : hat (γ • v) (γ • z) = hat v z := by rw [hat, spread_congr_left (spread_pt_smul ..), spread_smul, hat]

theorem hat_congr (h : spread y z = 1) (v) : hat v y = hat v z := by rw [hat, spread_congr_right h, hat]

theorem hat_pt (u v) : hat u (pt v) = if u = v then 1 else 0 := by
  split_ifs with h
  · simp [h, hat]
  · exact by_contra fun n => h (spread_pt_eq_one.1 ((isVertex_pt u).spread_eq_one (isVertex_pt v) (hat_pos_iff.1 (hat_ne_zero_iff.1 n))))

theorem pt_mem_region {R} (m : z ∈ region Hs R) (h : hat v z ≠ 0) : pt v ∈ region Hs (R + 1) := by
  rw [mem_region_iff_height] at *
  grw [height_le_spread z, spread_comm, hat_pos_iff.1 (hat_ne_zero_iff.1 h), m, pow_succ']

theorem finite_hat (R) : {v | ∃ z ∈ region Hs R, hat v z ≠ 0}.Finite := (finite_pt_mem _).subset fun _ ⟨_, m, h⟩ => pt_mem_region m h

theorem spread_origin (h : z ∈ chamber) : spread (pt origin) z = ‖z.vec 0‖₊⁻¹ := by
  have e := nnnorm_vec_eq_one pt_origin_mem
  refine le_antisymm ((orth_of_mem (region_zero_subset pt_origin_mem)).spread_le (orth_of_mem h) fun i j => ?_)
    (by simpa [e] using le_spread (pt origin) z (Pi.single 0 1) (Pi.single 2 1))
  refine le_trans (b := 1) (by simpa [e] using vec_mono h (show j ≤ 2 from Fin.le_last j)) ?_
  rw [e, mul_one, one_le_inv_mul₀ (vec_pos ..)]; exact vec_mono h (Fin.zero_le i)

theorem hat_corner (h : z ∈ chamber) (k) : hat (corner 1 k) z =
    ![1 + Real.logb ℓ ‖z.vec 0‖, Real.logb ℓ ‖z.vec 1‖ - Real.logb ℓ ‖z.vec 0‖, -Real.logb ℓ ‖z.vec 1‖] k := by
  have o {z} (h : z ∈ chamber) : hat (corner 1 0) z = 1 + Real.logb ℓ (‖z.vec 0‖₊ : ℝ) := by
    have := Real.logb_le_logb_of_le one_lt_real (inv_pos.2 real_pos) (show (ℓ : ℝ)⁻¹ ≤ ‖z.vec 0‖ from h.2.1)
    simp [hat, corner_zero, spread_origin h] at this ⊢; linarith
  have r (k z) : hat (corner 1 k) z = hat (corner 1 (k + 1)) (rot • z) := by
    rw [← corner_rotation, one_mul, corner_eq_smul (rotationAt ℓ), rotationAt_eq_rot, hat_smul]
  have m := rot_smul_mem_chamber.2 h
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · simp [o h]
  · rw [r, r, show (1 + 1 + 1 : Fin 3) = 0 from rfl, o (rot_smul_mem_chamber.2 m), rot_vec_zero, rot_vec_one]
    simp [Real.logb_div, NeZero.ne ℓ]; ring
  · rw [r, show (2 + 1 : Fin 3) = 0 from rfl, o m, rot_vec_zero]; simp [Real.logb_div, NeZero.ne ℓ]; ring

theorem hat_corner_eq (s k z) : hat (corner s k) z = hat (corner 1 k) (s⁻¹ • z) := by rw [← hat_smul s⁻¹, smul_corner, inv_mul_cancel]

theorem pt_corner_mem (s k) : s⁻¹ • pt (corner s k) ∈ chamber := by
  rw [corner, mem_chamber_congr ((spread_smul s⁻¹ ..).trans (spread_pt_smul ..)), mul_smul, inv_smul_smul]
  exact rot_pow_smul_mem_chamber.2 (region_zero_subset pt_origin_mem)

theorem form_mul_ell_le {a b} (h : ‖(pt v).form a‖₊ < ‖(pt v).form b‖₊) : ‖(pt v).form a‖₊ * ℓ ≤ ‖(pt v).form b‖₊ := by
  choose c e using (isVertex_pt v).exists_nnnorm
  simp only [e] at *; exact mul_ell_le h

theorem form_le_of_hat {a b} (h : hat v z ≠ 0) (l : ‖z.form a‖₊ ≤ ‖z.form b‖₊) : ‖(pt v).form a‖₊ ≤ ‖(pt v).form b‖₊ := by
  rcases eq_or_ne b 0 with rfl | n
  · simp_all
  refine not_lt.1 fun k => (hat_pos_iff.1 (hat_ne_zero_iff.1 h)).not_ge ?_
  have := spread_le_iff.1 (le_refl (spread (pt v) z)) a b
  grw [l, ← form_mul_ell_le k] at this
  exact le_of_mul_le_mul_right (le_trans (le_of_eq (by ring)) this) (by simp [pos_iff_ne_zero, n])

theorem mem_chamber_of_forms (h : ∀ a b, (∀ y ∈ chamber, ‖y.form a‖₊ ≤ ‖y.form b‖₊) → ‖z.form a‖₊ ≤ ‖z.form b‖₊) : z ∈ chamber := by
  have k (c : ℚ_[ℓ]) (i b) := h (c • Pi.single i 1) b
  simp only [map_smul, form_single, nnnorm_smul] at k
  have a := k ℓ 2 (Pi.single 0 1)
  have b := k 1 0 (Pi.single 1 1)
  have c := k 1 1 (Pi.single 2 1)
  simp only [form_single, vec_two, nnnorm_one, one_mul, mul_one, nnnorm_ell_padic] at a b c
  exact mem_chamber.2 ⟨fun a i => k _ _ _ fun y m => orth_of_mem m a i, a fun _ m => m.2.1, b fun _ m => m.2.2.1, c fun _ m => m.2.2.2⟩

theorem support_hat_subset (h : s⁻¹ • z ∈ chamber) : support (hat · z) ⊆ range (corner s) := fun v n => by
  obtain ⟨k, e⟩ := (isVertex_pt (s⁻¹ • v)).exists_rot (mem_chamber_of_forms fun a b l => form_le_of_hat (by simpa using n) (l _ h)) pt_origin_mem
  rw [← spread_congr_right (spread_pt_smul ..), spread_pt_eq_one, inv_smul_eq_iff, ← mul_smul] at e
  exact ⟨k, e.symm⟩

theorem exists_inv_smul_mem (z : Hs) : ∃ s : GL (Fin 3) ℚ_[ℓ], s⁻¹ • z ∈ chamber :=
  let ⟨s, h⟩ := exists_smul_mem_chamber z; ⟨s.toGL⁻¹, by rwa [inv_inv]⟩

theorem exists_logb_eq (q : ℚ) : ∃ r : Cl, r ≠ 0 ∧ Real.logb ℓ ‖r‖ = q := by
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq ((ℓ : Cl)⁻¹ ^ q.num) q.den_pos
  refine ⟨r, ne_zero_pow q.den_ne_zero (e ▸ zpow_ne_zero _ (by simp [NeZero.ne ℓ])), ?_⟩
  rw [Rat.cast_def, eq_div_iff (by simp), mul_comm, ← Real.logb_pow, ← norm_pow, e, norm_zpow, norm_inv, norm_ell, inv_inv,
    ← Real.rpow_intCast, Real.logb_rpow real_pos one_lt_real.ne']

theorem exists_hat_eq (s) {a : Fin 3 → ℚ} (p : 0 ≤ a) (e : ∑ k, a k = 1) : ∃ z, ∀ k, hat (corner s k) z = a k := by
  choose r n l using exists_logb_eq
  obtain ⟨z, o, b, c, -⟩ := exists_orth 0 (n (a 0 - 1)) (n (-a 2))
  have b : Real.logb ℓ ‖z.vec 0‖ = a 0 - 1 := by rw [← coe_nnnorm, b]; simp [l]
  have c : Real.logb ℓ ‖z.vec 1‖ = -a 2 := by rw [← coe_nnnorm, c]; simp [l]
  have e : (a 0 + a 1 + a 2 : ℝ) = 1 := by rw [Fin.sum_univ_three] at e; exact_mod_cast e
  have p (k) : (0 : ℝ) ≤ a k := mod_cast p k
  have k {x y : ℝ≥0} (a : 0 < x) (b : 0 < y) : Real.logb ℓ x ≤ Real.logb ℓ y → x ≤ y := (Real.logb_le_logb one_lt_real a b).1
  have m : z ∈ chamber := by
    refine mem_chamber.2 ⟨o, k (inv_pos.2 ell_pos) (vec_pos ..) ?_, k (vec_pos ..) (vec_pos ..) ?_, k (vec_pos ..) one_pos ?_⟩ <;>
      simp only [coe_nnnorm, b, c, NNReal.coe_inv, NNReal.coe_natCast, Real.logb_inv, logb_ell, NNReal.coe_one, Real.logb_one] <;>
      linarith [p 0, p 1, p 2]
  refine ⟨s • z, fun k => ?_⟩
  rw [hat_corner_eq, inv_smul_smul, hat_corner m, b, c]
  fin_cases k <;> simp; linarith

theorem affine_eq (h : s⁻¹ • z ∈ chamber) (m) : affine m z = ∑ k, m (corner s k) * hat (corner s k) z := by
  rw [affine, finsum_eq_sum_of_support_subset (s := Finset.univ.image (corner s)), Finset.sum_image (corner_injective s).injOn]
  exact (support_mul_subset_right ..).trans (by simpa using support_hat_subset h)

@[simp] theorem affine_pt (m v) : affine m (pt v) = m v := by
  rw [affine, finsum_eq_single _ v] <;> simp +contextual [hat_pt]

@[simp] theorem affine_const (c z) : affine (fun _ => c) z = c := by
  obtain ⟨s, h⟩ := exists_inv_smul_mem z
  simp [affine_eq h, hat_corner_eq s, hat_corner h, Fin.sum_univ_three]; ring

theorem affine_add (m n z) : affine (m + n) z = affine m z + affine n z := by
  obtain ⟨s, h⟩ := exists_inv_smul_mem z
  simp [affine_eq h, add_mul, Finset.sum_add_distrib]

theorem affine_mul (c m z) : affine (c * m ·) z = c * affine m z := by simp only [affine, mul_finsum, mul_assoc]

theorem affine_neg (m z) : affine (-m) z = -affine m z := by simpa using! affine_mul (-1) m z

theorem affine_sub (m n z) : affine (m - n) z = affine m z - affine n z := by simp only [sub_eq_add_neg, affine_add, affine_neg]

@[simps] def affineLin : (Vertex → ℝ) →ₗ[ℝ] Hs → ℝ where
  toFun := affine
  map_add' m n := funext (affine_add m n)
  map_smul' c m := funext (affine_mul c m)

theorem affine_le_affine (l : ∀ v, hat v z ≠ 0 → m v ≤ n v) : affine m z ≤ affine n z := by
  obtain ⟨s, h⟩ := exists_inv_smul_mem z
  simp only [affine_eq h]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases e : hat (corner s k) z = 0
  exacts [by simp [e], mul_le_mul_of_nonneg_right (l _ e) (hat_nonneg ..)]

theorem affine_congr (e : ∀ v, hat v z ≠ 0 → m v = n v) : affine m z = affine n z :=
  le_antisymm (affine_le_affine fun v h => (e v h).le) (affine_le_affine fun v h => (e v h).ge)

theorem affine_mono (l : m ≤ n) (z) : affine m z ≤ affine n z := affine_le_affine fun v _ => l v

theorem affine_smul (m z) : affine m (γ • z) = affine (fun v => m (γ • v)) z := by
  rw [affine, ← finsum_comp_equiv (MulAction.toPerm γ)]; simp [affine]

theorem affine_form (a z) : affine (fun v => Real.logb ℓ ‖(pt v).form a‖) z = Real.logb ℓ ‖z.form a‖ := by
  rcases eq_or_ne a 0 with rfl | n
  · simp
  have this (a) : ∃ n : Fin 3 → ℝ, ∀ z ∈ chamber, Real.logb ℓ ‖z.form a‖ = ∑ k, n k * hat (corner 1 k) z := by
    obtain ⟨i, e⟩ := exists_form_eq_term a
    by_cases n : a i = 0
    · exact ⟨0, fun z m => by rw [← coe_nnnorm, e z m]; simp [n]⟩
    refine ⟨fun k => Real.logb ℓ ‖a i‖ - if i < k then 1 else 0, fun z m => ?_⟩
    rw [← coe_nnnorm, e z m, NNReal.coe_mul, Real.logb_mul (by simpa) (by simp)]
    fin_cases i <;> simp [Fin.sum_univ_three, hat_corner m] <;> ring
  choose c e using this
  obtain ⟨s, h⟩ := exists_inv_smul_mem z
  have e (z : Hs) (h : s⁻¹ • z ∈ chamber) : Real.logb ℓ ‖z.form a‖ = ∑ k, (c (a ᵥ* s.1) k - c (s 2) k) * hat (corner s k) z := by
    have q := form_smul s (s⁻¹ • z) a
    rw [smul_inv_smul, inv_mul_eq_div] at q
    have := div_ne_zero_iff.1 (q ▸ form_eq_zero.not.2 n)
    rw [q, norm_div, Real.logb_div (norm_ne_zero_iff.2 this.1) (by simp), factor, e _ _ h, e _ _ h]
    simp [hat_corner_eq s, sub_mul]
  simp [affine_eq h, e z h, e _ (pt_corner_mem ..), hat_pt, (corner_injective s).eq_iff]

theorem form_le_iff_hat {a b} : ‖z.form a‖₊ ≤ ‖z.form b‖₊ ↔ ∀ v, hat v z ≠ 0 → ‖(pt v).form a‖₊ ≤ ‖(pt v).form b‖₊ := by
  refine ⟨fun l v h => form_le_of_hat h l, fun h => ?_⟩
  rcases eq_or_ne a 0 with rfl | m
  · simp
  rcases eq_or_ne b 0 with rfl | n
  · simpa using affine_congr (z := z) (m := fun _ => 0) (n := fun _ => 1) fun v k => by simpa [m] using h v k
  have e (y : Hs) : Real.logb ℓ ‖y.form a‖ ≤ Real.logb ℓ ‖y.form b‖ ↔ ‖y.form a‖₊ ≤ ‖y.form b‖₊ :=
    Real.logb_le_logb one_lt_real (by simpa) (by simpa)
  rw [← e, ← affine_form a, ← affine_form b]
  exact affine_le_affine fun v k => (e _).2 (h v k)

theorem smul_mem_chamber_iff : s⁻¹ • z ∈ chamber ↔ support (hat · z) ⊆ range (corner s) := by
  refine ⟨support_hat_subset, fun h => mem_chamber_of_forms fun a b l => form_le_iff_hat.2 fun v n => l _ ?_⟩
  rw [← hat_smul s, smul_inv_smul] at n
  obtain ⟨k, e⟩ := h n
  rw [corner_eq_smul, smul_left_cancel_iff] at e
  simpa [e] using pt_corner_mem 1 k

theorem spread_eq_one_iff_hat : spread y z = 1 ↔ ∀ v, hat v y = hat v z := by
  refine ⟨hat_congr, fun h => spread_eq_one.2 fun a => NNReal.eq ?_⟩
  rcases eq_or_ne a 0 with rfl | n
  · simp
  refine Real.logb_injOn_pos one_lt_real (by simpa) (by simpa) ?_
  rw [coe_nnnorm, coe_nnnorm, ← affine_form a y, ← affine_form a z]; simp only [affine, h]

end Vertex
end SteinbergRankThree.Half
