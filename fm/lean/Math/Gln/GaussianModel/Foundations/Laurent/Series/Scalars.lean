import Gln.GaussianModel.Foundations.Laurent.Series.SmithForm

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology
open HahnSeries (single)
variable {F : Type} [OpField F] {X : Ser F} {s u : Scalar (Ser F)} {c : Scalar F} {a : ℝ} {n : ℤ}

@[simp] theorem rank_scalar_smul (h : c ≠ 0) (x : F) : ‖c • x‖ = ‖x‖ := by rw [Algebra.smul_def, rank_unit_mul (h.isUnit.map _)]

theorem scalar_smul_apart {γ : Type*} [MulAction Sym γ] {x : F} {z : γ} (h : x ⫫ z) : c • x ⫫ z := h.of fun g e => by rw [smul_comm, e]

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply scalar_smul_apart)

@[simp] theorem scalar_mem_series : algebraMap _ (Ser F) s ∈ series F := by
  obtain ⟨X, h, l⟩ := exists_series (algebraMap _ (Ser F) s) one_pos
  obtain ⟨Y, r, -, -, m⟩ := exists_quasi_inverse (algebraMap _ _ s - X)
  obtain ⟨E, e⟩ : ∃ E, 1 - Y * (algebraMap _ _ s - X) = E := ⟨_, rfl⟩
  have k : s • E = X * E := by rw [← e, Algebra.smul_def]; linear_combination (norm := noncomm_ring) -r
  have p : 0 < ‖E‖ := by grw [← e, ← norm_sub_norm_le, rank_mul_le_right]; simpa
  replace m := e ▸ sub_mem Val.one m
  obtain ⟨n, l⟩ := exists_lt_nsmul p 1
  obtain ⟨A, B, o, -, -, u, -, v⟩ := exists_compress (n := n) (X := E) (Apart.zero (R := F)).symm (by simpa using l)
  simp only [Algebra.algebraMap_eq_smul_one, ← o, Finset.smul_sum, ← smul_mul_assoc s (_ * E), ← mul_smul_comm s _ E, k]
  is_series

theorem ofScalar_surjective : Surjective (ofScalar (F := F)) := fun s => by
  obtain ⟨P, e⟩ := scalar_mem_series (s := s)
  choose f k using fun n => exists_scalar (x := P.coeff n) fun g => by rw [← coeff_of, e, ← coeff_smul scalar_mem_series, smul_scalar]
  refine ⟨⟨f, P.isPWO_support.mono fun n => by simp [← k]⟩, (algebraMap _ (Ser F)).injective ?_⟩
  rw [algebraMap_ofScalar, ← e]; congr 1; ext; simp [k]

def scalarEquiv : Scalar (Ser F) ≃+* LaurentSeries (Scalar F) := (RingEquiv.ofBijective ofScalar ⟨RingHom.injective _, ofScalar_surjective⟩).symm

@[simp] theorem scalarEquiv_ofScalar (P : LaurentSeries (Scalar F)) : scalarEquiv (ofScalar P) = P := scalarEquiv.apply_symm_apply P
@[simp] theorem ofScalar_scalarEquiv (s : Scalar (Ser F)) : ofScalar (scalarEquiv s) = s := scalarEquiv.symm_apply_apply s
@[simp] theorem scalarEquiv_symm (P : LaurentSeries (Scalar F)) : scalarEquiv.symm P = ofScalar P := rfl
@[simp] theorem scalarEquiv_t : scalarEquiv (t F) = single 1 1 := by rw [← zpow_one (t F), t_zpow, scalarEquiv_ofScalar]

theorem C_scalar (c : Scalar F) : C.scalar c = ofScalar (single 0 c) := (algebraMap _ (Ser F)).injective (by simp [algebraMap_ofScalar, C_def])
@[simp] theorem scalarEquiv_C : scalarEquiv (C.scalar c) = single 0 c := by simp [C_scalar]
theorem ofScalar_single (n) (c : Scalar F) : ofScalar (single n c) = C.scalar c * t F ^ n := by rw [C_scalar, t_zpow, ← map_mul, HahnSeries.single_mul_single]; simp

theorem coeff_scalar (n) (s : Scalar (Ser F)) : coeff n (algebraMap _ (Ser F) s) = algebraMap _ F ((scalarEquiv s).coeff n) := by
  obtain ⟨P, rfl⟩ := ofScalar_surjective s; simp [algebraMap_ofScalar]

@[simp] theorem coeff_C_smul : coeff n (C.scalar c • X) = c • coeff n X := by simp [C_scalar, coeff_single_smul]
@[simp] theorem coeff_t : coeff n (algebraMap _ (Ser F) (t F)) = if n = 1 then 1 else 0 := by simp [Algebra.algebraMap_eq_smul_one, sub_eq_zero]

instance {p : ℕ} [CharP (Scalar F) p] : CharP (Scalar (Ser F)) p := (C.scalar.charP_iff_charP p).1 ‹_›
instance [CharZero (Scalar F)] : CharZero (Scalar (Ser F)) := CharP.charP_to_charZero _
@[simp] theorem ringChar_scalar : ringChar (Scalar (Ser F)) = ringChar (Scalar F) := ringChar.eq _ _

def ord (s : Scalar (Ser F)) : ℤ := (scalarEquiv s).order

@[simp] theorem ord_zero : ord (0 : Scalar (Ser F)) = 0 := by simp [ord]
@[simp] theorem ord_one : ord (1 : Scalar (Ser F)) = 0 := by simp [ord]
@[simp] theorem ord_t : ord (t F) = 1 := by simp [ord]
@[simp] theorem ord_C : ord (C.scalar c) = 0 := by simpa [ord] using HahnSeries.order_C (Γ := ℤ) (r := c)
@[simp] theorem ord_mul (h : s ≠ 0) (k : u ≠ 0) : ord (s * u) = ord s + ord u := by simp [ord, h, k]
@[simp] theorem ord_pow {n : ℕ} : ord (s ^ n) = n * ord s := by simp [ord]
theorem ne_zero_of_ord (h : 0 < ord s) : s ≠ 0 := by rintro rfl; simp at h

@[simp] theorem ord_inv : ord s⁻¹ = -ord s := by
  obtain rfl | h := eq_or_ne s 0
  · simp
  · have := ord_mul h (inv_ne_zero h); rw [mul_inv_cancel₀ h, ord_one] at this; omega

@[simp] theorem ord_zpow : ord (s ^ n) = n * ord s := by obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

theorem scalar_mem_val_iff (h : s ≠ 0) : algebraMap _ (Ser F) s ∈ Val a ↔ a ≤ ord s := by
  rw [← Int.ceil_le, ord, HahnSeries.le_order_iff_forall (by simpa)]; simp [mem_val, coeff_scalar, Int.lt_ceil]

protected theorem Val.scalar : algebraMap _ (Ser F) s ∈ Val (ord s) := by by_cases h : s = 0 <;> simp [scalar_mem_val_iff, h]

theorem ord_eq_of_sub (z : u ≠ 0) (h : algebraMap _ (Ser F) (s - u) ∈ Val a) (l : ord u < a) : s ≠ 0 ∧ ord s = ord u := by
  rw [map_sub] at h
  have k {b} (l : b ≤ a) : algebraMap _ (Ser F) s ∈ Val b ↔ b ≤ ord u := by
    rw [← scalar_mem_val_iff z, ← add_mem_cancel_left (y := algebraMap _ _ u) (Val.mono h l), sub_add_cancel]
  have n : s ≠ 0 := by rintro rfl; exact l.not_ge ((k le_rfl).1 (by simp))
  simp only [scalar_mem_val_iff n] at k
  exact ⟨n, Int.cast_injective (α := ℝ) (by have := k l.le; have := k (min_le_left a (ord s)); grind)⟩

attribute [irreducible] ord scalarEquiv

protected theorem Val.smul (h : X ∈ Val a) : s • X ∈ Val (ord s + a) := Algebra.smul_def s X ▸ Val.mul Val.scalar h
@[simp] theorem smul_mem_series (h : X ∈ series F) : s • X ∈ series F := Algebra.smul_def s X ▸ mul_mem scalar_mem_series h

@[simp] theorem rk_smul (h : s ≠ 0) : rk a (s • X) = rk (a - ord s) X :=
  have k (a) (s : Scalar (Ser F)) (X : Ser F) : rk a (s • X) ≤ rk (a - ord s) X := Algebra.smul_def s X ▸ rk_val_mul Val.scalar
  (k ..).antisymm (by simpa [h] using k (a - ord s) s⁻¹ (s • X))

@[simp] theorem smul_mem_val_iff (h : s ≠ 0) : s • X ∈ Val a ↔ X ∈ Val (a - ord s) := by rw [← rk_eq_zero, rk_smul h, rk_eq_zero]

macro_rules | `(tactic| val_bound) => `(tactic| with_reducible first | assumption | exact Val.scalar | (apply Val.smul; val_bound))
macro_rules | `(tactic| is_series) => `(tactic| with_reducible (apply smul_mem_series; is_series))

end GaussianFoundations.Laurent.Ser
