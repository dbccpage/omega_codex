import Gln.GaussianModel.Foundations.Zeros.AnalyticHypotheses
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Haar

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set ComplexConjugate Matrix
open scoped Kronecker
variable {Z : Flow}

section
variable {X ι κ ν : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Matrix ι κ ℂ}

def matrixIntegral₂ (μ : Measure X) (f : X → Matrix ι κ ℂ) : Matrix ι κ ℂ := .of fun i j => ∫ x, f x i j ∂μ

theorem matrixIntegral_apply (i j) : matrixIntegral₂ μ f i j = ∫ x, f x i j ∂μ := rfl

theorem mul_matrixIntegral [Fintype ι] (h : ∀ i j, Integrable (f · i j) μ) (M : Matrix ν ι ℂ) : M * matrixIntegral₂ μ f = matrixIntegral₂ μ (M * f ·) := by
  ext i j; simp only [mul_apply, matrixIntegral_apply, ← integral_const_mul]; rw [integral_finsetSum _ fun _ _ => (h ..).const_mul _]

theorem matrixIntegral_mul [Fintype κ] (h : ∀ i j, Integrable (f · i j) μ) (M : Matrix κ ν ℂ) : matrixIntegral₂ μ f * M = matrixIntegral₂ μ (f · * M) := by
  ext i j; simp only [mul_apply, matrixIntegral_apply, ← integral_mul_const]; rw [integral_finsetSum _ fun _ _ => (h ..).mul_const _]

theorem trace_matrixIntegral [Fintype ι] {f : X → Matrix ι ι ℂ} (h : ∀ i j, Integrable (f · i j) μ) : (matrixIntegral₂ μ f).trace = ∫ x, (f x).trace ∂μ :=
  (integral_finsetSum _ fun _ _ => h ..).symm

theorem integrable_entries {f : Z.ker → Matrix ι κ ℂ} (c : Continuous f) (i j) : Integrable (f · i j) (haar Z) :=
  integrable_haar (c.matrix_elem i j)

end

namespace URep
variable (σ ρ : URep Z) (z w : Z) (t : ℝ)

abbrev dim : ℕ := Fintype.card σ.ι

def coeff (M : Matrix σ.ι σ.ι ℂ) (z : Z) : ℂ := (M * σ.hom z).trace

attribute [fun_prop] URep.continuous
attribute [simp] URep.real

@[fun_prop] theorem continuous_entry (i j) : Continuous fun z => σ.hom z i j := σ.continuous.matrix_elem i j
@[fun_prop] theorem continuous_char : Continuous σ.char := σ.continuous.matrix_trace
@[fun_prop] theorem continuous_coeff (M) : Continuous (σ.coeff M) := (continuous_const.mul σ.continuous).matrix_trace
@[simp] theorem coeff_one : σ.coeff 1 = σ.char := by ext; simp [coeff, char]
@[simp] theorem hom_phase : σ.hom (Z.phase z) = σ.hom z := by simp [Z.phase_apply]
@[simp] theorem hom_toKer : σ.hom (toKer Z z) = σ.hom z := σ.hom_phase z
@[simp] theorem inv_mul : σ.hom z⁻¹ * σ.hom z = 1 := by simp [← map_mul]
@[simp] theorem mul_inv : σ.hom z * σ.hom z⁻¹ = 1 := by simp [← map_mul]
theorem conjTranspose_hom : (σ.hom z)ᴴ = σ.hom z⁻¹ := (σ.unitary z).symm
theorem inv_apply (i j) : σ.hom z⁻¹ i j = conj (σ.hom z j i) := by rw [σ.unitary]; rfl
theorem mem_unitary : σ.hom z ∈ unitaryGroup σ.ι ℂ := by simp [mem_unitaryGroup_iff, ← σ.unitary]
theorem norm_entry_le (i j) : ‖σ.hom z i j‖ ≤ 1 := entry_norm_bound_of_unitary (σ.mem_unitary z) i j

theorem norm_char_le : ‖σ.char z‖ ≤ σ.dim := (norm_sum_le_of_le _ fun i _ => σ.norm_entry_le z i i).trans (by simp)
@[simp] theorem char_one : σ.char 1 = σ.dim := by simp [char]
@[simp] theorem char_real : σ.char (Z.real t) = σ.dim := by simp [char]
@[simp] theorem char_real_mul : σ.char (Z.real t * z) = σ.char z := by simp [char]
@[simp] theorem char_mul_real : σ.char (z * Z.real t) = σ.char z := by simp [char]
@[simp] theorem char_phase : σ.char (Z.phase z) = σ.char z := by simp [char]
theorem char_inv : σ.char z⁻¹ = conj (σ.char z) := by simp [char, ← conjTranspose_hom]
theorem char_comm : σ.char (z * w) = σ.char (w * z) := by simp [char, trace_mul_comm (σ.hom z)]

variable (Z) in
abbrev one : URep Z := ⟨Unit, 1, continuous_const, by simp, by simp⟩

abbrev bar : URep Z := ⟨σ.ι, (starRingEnd ℂ).mapMatrix.toMonoidHom.comp σ.hom, σ.continuous.matrix_map Complex.continuous_conj,
  fun z => by ext; simp [inv_apply], by simp⟩

abbrev sum : URep Z := ⟨σ.ι ⊕ ρ.ι, ⟨⟨fun z => fromBlocks (σ.hom z) 0 0 (ρ.hom z), by simp⟩, by simp [fromBlocks_multiply]⟩,
  σ.continuous.matrix_fromBlocks continuous_const continuous_const ρ.continuous,
  by simp [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_hom], by simp⟩

abbrev prod : URep Z := ⟨σ.ι × ρ.ι, ⟨⟨fun z => σ.hom z ⊗ₖ ρ.hom z, by simp⟩, by simp [mul_kronecker_mul]⟩,
  continuous_matrix fun _ _ => (σ.continuous_entry ..).mul (ρ.continuous_entry ..),
  by simp [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_hom], by simp⟩

theorem bar_apply (i j) : σ.bar.hom z i j = conj (σ.hom z i j) := rfl
@[simp] theorem one_char : (one Z).char = 1 := by ext; simp [char]
@[simp] theorem bar_char : σ.bar.char = star σ.char := by ext; simp [char, Matrix.trace]
@[simp] theorem sum_char : (σ.sum ρ).char = σ.char + ρ.char := by ext; simp [char, Matrix.trace]
@[simp] theorem prod_char : (σ.prod ρ).char = σ.char * ρ.char := by ext; simp [char, trace_kronecker]

theorem one_irreducible : (one Z).Irreducible := ⟨⟨()⟩, fun M _ => ⟨M () (), by ext; simp⟩⟩

def average (X : Matrix σ.ι ρ.ι ℂ) : Matrix σ.ι ρ.ι ℂ := matrixIntegral₂ (haar Z) fun g => σ.hom g * X * ρ.hom (g : Z)⁻¹

theorem mul_average (X) : σ.hom z * σ.average ρ X = σ.average ρ X * ρ.hom z := by
  rw [average, mul_matrixIntegral (integrable_entries (by fun_prop)), matrixIntegral_mul (integrable_entries (by fun_prop)), ← σ.hom_toKer, ← ρ.hom_toKer z]
  generalize toKer Z z = h
  ext i j
  rw [eq_comm, matrixIntegral_apply, ← integral_mul_left_eq_self _ h]; simp [matrixIntegral_apply, Matrix.mul_assoc]

theorem average_single (i j k l) : σ.average ρ (single j l 1) i k = ∫ g, σ.hom g i j * conj (ρ.hom g k l) ∂haar Z := by
  simp [average, matrixIntegral_apply, mul_apply, single_apply, ite_and, inv_apply]

namespace Irreducible
variable {σ ρ} (h : σ.Irreducible) (k : ρ.Irreducible)
include h

theorem dim_pos : 0 < σ.dim := Fintype.card_pos_iff.2 h.1

theorem bar : σ.bar.Irreducible := ⟨h.1, fun M c => by
  obtain ⟨a, e⟩ := h.2 (M.map conj) fun z => by
    ext i j; simpa [mul_apply] using congr(conj ($((c z).eq) i j))
  exact ⟨conj a, by ext i j; simpa [one_apply, apply_ite] using congr(conj ($e i j))⟩⟩

theorem eq_smul_one {M} (c : ∀ z, Commute M (σ.hom z)) : M = (M.trace / σ.dim) • 1 := by
  obtain ⟨a, rfl⟩ := h.2 M c
  simp [h.dim_pos.ne']

theorem average (X) : σ.average σ X = (X.trace / σ.dim) • 1 := by
  rw [h.eq_smul_one fun z => (σ.mul_average σ z X).symm, URep.average, trace_matrixIntegral (integrable_entries (by fun_prop))]
  simp [trace_mul_cycle _ X]

theorem schur (i j k l) : ∫ g, σ.hom g i j * conj (σ.hom g k l) ∂haar Z = if i = k ∧ j = l then (σ.dim : ℂ)⁻¹ else 0 := by
  rw [← average_single, h.average]
  by_cases e : j = l <;> simp [e, one_apply]

include k

theorem unitary_of_ne_zero {T : Matrix σ.ι ρ.ι ℂ} (c : ∀ z, σ.hom z * T = T * ρ.hom z) (n : T ≠ 0) :
    ∃ U : Matrix σ.ι ρ.ι ℂ, Uᴴ * U = 1 ∧ ∀ z, σ.hom z = U * ρ.hom z * Uᴴ := by
  open ComplexOrder in
  have d (z) : Tᴴ * σ.hom z = ρ.hom z * Tᴴ := by simpa [conjTranspose_hom] using congr($(c z⁻¹)ᴴ)
  obtain ⟨a, e⟩ := k.2 (Tᴴ * T) fun z => by rw [commute_iff_eq, Matrix.mul_assoc, ← c, ← Matrix.mul_assoc, d, Matrix.mul_assoc]
  obtain ⟨b, f⟩ := h.2 (T * Tᴴ) fun z => by rw [commute_iff_eq, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc]
  obtain rfl : b = a := smul_left_injective ℂ n (by simpa [e, f] using Matrix.mul_assoc T Tᴴ T)
  obtain ⟨r, rfl⟩ : ∃ r : ℂ, b = star r * r := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 <| by
    simpa [e] using (posSemidef_conjTranspose_mul_self T).diag_nonneg (i := k.1.some)
  have p : r ≠ 0 := fun z => n (by simpa [z] using e)
  have p' : conj r ≠ 0 := by simpa
  refine ⟨r⁻¹ • T, ?_, fun z => ?_⟩
  · simp [e, smul_smul]; field_simp; simp
  · simp [← c]; simp [Matrix.mul_assoc, f, smul_smul]; field_simp; simp

theorem schur_ne (n : σ.char ≠ ρ.char) (i j i' j') : ∫ g, σ.hom g i j * conj (ρ.hom g i' j') ∂haar Z = 0 := by
  rw [← average_single]
  contrapose! n
  obtain ⟨U, u, e⟩ := h.unitary_of_ne_zero k (σ.mul_average ρ · (single j j' 1)) fun e => n (by simp [e])
  ext z; simp [char, e, trace_mul_cycle U, u]

omit k in
theorem integral_entry_char (i j) : ∫ g, σ.hom g i j * conj (σ.char g) ∂haar Z = if i = j then (σ.dim : ℂ)⁻¹ else 0 := by
  simp only [char, Matrix.trace, diag, map_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  simp [h.schur, ite_and, eq_comm]

theorem integral_entry_char_ne (n : σ.char ≠ ρ.char) (i j) : ∫ g, σ.hom g i j * conj (ρ.char g) ∂haar Z = 0 := by
  simp only [char, Matrix.trace, diag, map_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  simp [h.schur_ne k n]

open scoped Classical in
theorem integral_char : ∫ g, σ.char g * conj (ρ.char g) ∂haar Z = if σ.char = ρ.char then 1 else 0 := by
  change ∫ g, (∑ i, σ.hom g i i) * _ ∂haar Z = _
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  split_ifs with e
  · simp [← e, h.integral_entry_char, h.dim_pos.ne']
  · simp [h.integral_entry_char_ne k e]

theorem exists_unitary (e : σ.char = ρ.char) : ∃ U : Matrix σ.ι ρ.ι ℂ, Uᴴ * U = 1 ∧ ∀ z, σ.hom z = U * ρ.hom z * Uᴴ := by
  obtain ⟨i⟩ := h.1
  have : ∫ g, σ.hom g i i * conj (ρ.char g) ∂haar Z ≠ 0 := by simp [← e, h.integral_entry_char, h.dim_pos.ne']
  simp only [char, Matrix.trace, diag, map_sum, Finset.mul_sum] at this
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)] at this
  obtain ⟨j, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  exact h.unitary_of_ne_zero k (σ.mul_average ρ · (single i j 1)) fun e => n (by simp [← average_single, e])

end Irreducible
end URep

theorem one_mem_irr : 1 ∈ Irr Z := ⟨_, URep.one_irreducible, URep.one_char⟩

namespace Irr
variable {χ ψ : Z → ℂ} (h : χ ∈ Irr Z)
include h

protected theorem star : star χ ∈ Irr Z := by obtain ⟨σ, h, rfl⟩ := h; exact ⟨_, URep.Irreducible.bar h, σ.bar_char⟩
protected theorem continuous : Continuous χ := by obtain ⟨σ, -, rfl⟩ := h; fun_prop
theorem real_mul (t z) : χ (Z.real t * z) = χ z := by obtain ⟨σ, -, rfl⟩ := h; simp
protected theorem inv (z) : χ z⁻¹ = conj (χ z) := by obtain ⟨σ, -, rfl⟩ := h; exact σ.char_inv z
protected theorem comm (z w) : χ (z * w) = χ (w * z) := by obtain ⟨σ, -, rfl⟩ := h; exact σ.char_comm z w

open scoped Classical in
theorem orthonormal (k : ψ ∈ Irr Z) : ∫ g, χ g * conj (ψ g) ∂haar Z = if χ = ψ then 1 else 0 := by
  obtain ⟨σ, h, rfl⟩ := h
  obtain ⟨ρ, k, rfl⟩ := k
  exact URep.Irreducible.integral_char h k

theorem integral_eq_zero (n : χ ≠ 1) : ∫ g, χ g ∂haar Z = 0 := by simpa [n] using orthonormal h one_mem_irr

end Irr
end GaussianFoundations.Zeros
