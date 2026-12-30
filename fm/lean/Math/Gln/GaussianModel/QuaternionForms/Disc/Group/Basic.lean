import Gln.GaussianModel.QuaternionForms.Disc.Group.Defs

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

@[fun_prop] theorem measurable_pos : Measurable (pos : D → ℝ) := continuous_pos.measurable
@[fun_prop] theorem measurable_discExp : Measurable (expo : D → ℝ) := continuous_expMap₂.measurable
@[fun_prop] theorem ScaledHom.measurable (π : ScaledHom D D') : Measurable π := π.continuous.measurable

def ScaledHom.index (π : ScaledHom D D') : ℕ := (π : D →* D').range.relIndex (inertia D')

namespace Profile

@[fun_prop] theorem measurable (P : Profile D) : Measurable P := P.continuous.measurable
theorem isCompact_tsupport (P : Profile D) : IsCompact (tsupport P) := P.compact
theorem pos_iff : 0 < P σ ↔ P σ ≠ 0 := (P.nonneg σ).lt_iff_ne'
theorem mem_tsupport (h : 0 < P σ) : σ ∈ tsupport P := subset_tsupport _ h.ne'
theorem eq_zero_of_notMem (h : σ ∉ tsupport P) : P σ = 0 := image_eq_zero_of_notMem_tsupport h
theorem ne_zero_iff : P ≠ 0 ↔ ∃ σ, 0 < P σ := by simp [Profile.ext_iff, pos_iff]
@[simp] theorem coe_zero : ⇑(0 : Profile D) = 0 := rfl

instance : OrderBot (Profile D) where
  bot := 0
  bot_le P := P.nonneg

instance : DistribLattice (Profile D) := ⟨fun P Q A σ => le_sup_inf (x := P σ) (y := Q σ) (z := A σ)⟩

instance : IsOrderedCancelAddMonoid (Profile D) where
  le_of_add_le_add_left _ _ _ h σ := by simpa using h σ

instance : CanonicallyOrderedAdd (Profile D) where
  exists_add_of_le {P Q} h := ⟨Q - P, ext fun σ => by simp [h σ]⟩
  le_add_self _ _ σ := by simp
  le_self_add _ _ σ := by simp

instance instOrderedSub : OrderedSub (Profile D) := ⟨fun _ _ _ => by simp [le_def]⟩

instance : DistribSMul ℝ (Profile D) where
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (P : ι → Profile D) (σ : D) : (∑ i ∈ s, P i) σ = ∑ i ∈ s, P i σ :=
  map_sum (⟨⟨fun P => P σ, rfl⟩, fun _ _ => rfl⟩ : Profile D →+ ℝ) P s

theorem smul_apply_of_nonneg (h : 0 ≤ c) : (c • P) σ = c * P σ := by simp [h]
theorem smul_of_nonpos (h : c ≤ 0) (P : Profile D) : c • P = 0 := by ext; simp [h]
@[simp] protected theorem one_smul (P : Profile D) : (1 : ℝ) • P = P := by ext; simp
@[simp] protected theorem zero_smul (P : Profile D) : (0 : ℝ) • P = 0 := by ext; simp

protected theorem smul_smul (h : 0 ≤ a) (b : ℝ) (P : Profile D) : a • b • P = (a * b) • P := by
  ext; simp [h, ← mul_assoc, mul_max_of_nonneg]

protected theorem add_smul (h : 0 ≤ a) (k : 0 ≤ b) (P : Profile D) : (a + b) • P = a • P + b • P := by
  ext; simp [h, k, add_nonneg, add_mul]

theorem natCast_smul (n : ℕ) (P : Profile D) : (n : ℝ) • P = n • P := by
  induction n <;> simp [Profile.add_smul, succ_nsmul, *]

@[gcongr] theorem smul_mono (h : a ≤ b) (k : P ≤ Q) : a • P ≤ b • Q := fun σ => by
  simp only [smul_apply]; gcongr; exacts [by simp, k σ]

theorem smul_le_self (h : c ≤ 1) (P : Profile D) : c • P ≤ P := by simpa using smul_mono h (le_refl P)
protected theorem smul_ne_zero (h : 0 < c) (k : P ≠ 0) : c • P ≠ 0 := by simpa [Profile.ext_iff, h.le, h.ne'] using k
protected theorem smul_sup : c • (P ⊔ Q) = c • P ⊔ c • Q := by ext; simp [mul_max_of_nonneg]
protected theorem smul_inf : c • (P ⊓ Q) = c • P ⊓ c • Q := by ext; simp [mul_min_of_nonneg]
protected theorem smul_sub : c • (P - Q) = c • P - c • Q := by ext; simp [mul_max_of_nonneg, mul_sub]

@[simp] theorem shift_one : P.shift 1 = P := by ext; simp
@[simp] theorem shift_shift : (P.shift σ).shift τ = P.shift (σ * τ) := by ext; simp [mul_assoc]
@[simp] theorem shift_zero : (0 : Profile D).shift τ = 0 := rfl
@[simp] theorem shift_add : (P + Q).shift τ = P.shift τ + Q.shift τ := rfl
@[simp] theorem shift_sub : (P - Q).shift τ = P.shift τ - Q.shift τ := rfl
@[simp] theorem shift_sup : (P ⊔ Q).shift τ = P.shift τ ⊔ Q.shift τ := rfl
@[simp] theorem shift_inf : (P ⊓ Q).shift τ = P.shift τ ⊓ Q.shift τ := rfl
@[simp] theorem shift_smul : (c • P).shift τ = c • P.shift τ := rfl
@[gcongr] theorem shift_mono (h : P ≤ Q) (τ : D) : P.shift τ ≤ Q.shift τ := fun _ => h _
@[simp] theorem shift_le_shift : P.shift τ ≤ Q.shift τ ↔ P ≤ Q := ⟨fun h => by simpa using shift_mono h τ⁻¹, (shift_mono · τ)⟩
@[simp] theorem shift_eq_zero : P.shift τ = 0 ↔ P = 0 := by simpa using shift_le_shift (P := P) (Q := 0) (τ := τ)

@[simp] theorem sharp_one : P.sharp 1 = P := by ext; simp
@[simp] theorem sharp_sharp : (P.sharp σ).sharp τ = P.sharp (σ * τ) := by ext; simp [mul_assoc, mul_left_comm]
@[simp] theorem sharp_zero : (0 : Profile D).sharp τ = 0 := by ext; simp
@[simp] theorem sharp_add : (P + Q).sharp τ = P.sharp τ + Q.sharp τ := by ext; simp [mul_add]
@[simp] theorem sharp_sub : (P - Q).sharp τ = P.sharp τ - Q.sharp τ := by ext; simp [mul_max_of_nonneg, mul_sub]
@[simp] theorem sharp_sup : (P ⊔ Q).sharp τ = P.sharp τ ⊔ Q.sharp τ := by ext; simp [mul_max_of_nonneg]
@[simp] theorem sharp_inf : (P ⊓ Q).sharp τ = P.sharp τ ⊓ Q.sharp τ := by ext; simp [mul_min_of_nonneg]
@[simp] theorem sharp_smul : (c • P).sharp τ = c • P.sharp τ := by ext; simp [mul_left_comm]
theorem sharp_shift : (P.shift σ).sharp τ = (P.sharp τ).shift σ := by ext; simp [mul_assoc]
@[gcongr] theorem sharp_mono (h : P ≤ Q) (τ : D) : P.sharp τ ≤ Q.sharp τ := fun σ => by simpa using h (τ * σ)
@[simp] theorem sharp_le_sharp : P.sharp τ ≤ Q.sharp τ ↔ P ≤ Q := ⟨fun h => by simpa using sharp_mono h τ⁻¹, (sharp_mono · τ)⟩
@[simp] theorem sharp_eq_zero : P.sharp τ = 0 ↔ P = 0 := by simpa using sharp_le_sharp (P := P) (Q := 0) (τ := τ)

@[simp] theorem adj_sharp : (P.sharp τ).adj = P.adj.shift τ := by ext; simp; ring
@[simp] theorem adj_shift : (P.shift τ).adj = P.adj.sharp τ := by rw [← adj_adj (P.adj.sharp τ), adj_sharp, adj_adj]
@[simp] theorem adj_sub : (P - Q).adj = P.adj - Q.adj := by ext; simp [mul_max_of_nonneg, mul_sub]
@[simp] theorem adj_sup : (P ⊔ Q).adj = P.adj ⊔ Q.adj := by ext; simp [mul_max_of_nonneg]
@[simp] theorem adj_inf : (P ⊓ Q).adj = P.adj ⊓ Q.adj := by ext; simp [mul_min_of_nonneg]
@[gcongr] theorem adj_mono (h : P ≤ Q) : P.adj ≤ Q.adj := fun σ => by simpa using h σ⁻¹
@[simp] theorem adj_le_adj : P.adj ≤ Q.adj ↔ P ≤ Q := ⟨fun h => by simpa using adj_mono h, adj_mono⟩
@[simp] theorem adj_eq_zero : P.adj = 0 ↔ P = 0 := by simpa using adj_le_adj (P := P) (Q := 0)

section
variable (π : ScaledHom D' D)

@[simp] theorem comap_id : P.comap (.id D) = P := rfl
@[simp] theorem comap_zero : (0 : Profile D).comap π = 0 := rfl
@[simp] theorem comap_add : (P + Q).comap π = P.comap π + Q.comap π := rfl
@[simp] theorem comap_sub : (P - Q).comap π = P.comap π - Q.comap π := rfl
@[simp] theorem comap_sup : (P ⊔ Q).comap π = P.comap π ⊔ Q.comap π := rfl
@[simp] theorem comap_inf : (P ⊓ Q).comap π = P.comap π ⊓ Q.comap π := rfl
@[simp] theorem comap_smul : (c • P).comap π = c • P.comap π := rfl
@[simp] theorem comap_adj : P.adj.comap π = (P.comap π).adj := by ext; simp
@[simp] theorem comap_shift (τ : D') : (P.shift (π τ)).comap π = (P.comap π).shift τ := by ext; simp
@[simp] theorem comap_sharp (τ : D') : (P.sharp (π τ)).comap π = (P.comap π).sharp τ := by ext; simp
@[gcongr] theorem comap_mono (h : P ≤ Q) : P.comap π ≤ Q.comap π := fun _ => h _
theorem tsupport_comap : tsupport (P.comap π) ⊆ π ⁻¹' tsupport P := π.continuous.closure_preimage_subset (support P)

end

theorem tsupport_mono (h : P ≤ Q) : tsupport P ⊆ tsupport Q := closure_mono fun σ k => ((pos_iff.2 k).trans_le (h σ)).ne'
@[simp] theorem tsupport_eq_empty : tsupport P = ∅ ↔ P = 0 := by rw [tsupport_eq_empty_iff, ← coe_zero, DFunLike.coe_fn_eq]
theorem tsupport_smul_subset : tsupport ⇑(c • P) ⊆ tsupport P := closure_mono fun _ => right_ne_zero_of_mul
theorem tsupport_smul (h : 0 < c) : tsupport ⇑(c • P) = tsupport P := congrArg closure (by ext; simp [h.le, h.ne'])

@[simp] theorem tsupport_add : tsupport ⇑(P + Q) = tsupport P ∪ tsupport Q :=
  (congrArg closure (by ext; simp [add_eq_zero_iff_of_nonneg, imp_iff_not_or])).trans closure_union

@[simp] theorem tsupport_sup : tsupport ⇑(P ⊔ Q) = tsupport P ∪ tsupport Q :=
  ((tsupport_mono (sup_le le_self_add le_add_self)).trans tsupport_add.le).antisymm
    (union_subset (tsupport_mono le_sup_left) (tsupport_mono le_sup_right))

@[simp] theorem tsupport_shift : tsupport (P.shift τ) = (· * τ⁻¹) ⁻¹' tsupport P := ((Homeomorph.mulRight τ⁻¹).preimage_closure (support P)).symm

@[simp] theorem tsupport_sharp : tsupport (P.sharp τ) = (τ * ·) ⁻¹' tsupport P :=
  (congrArg closure (by ext; simp)).trans ((Homeomorph.mulLeft τ).preimage_closure (support P)).symm

@[simp] theorem tsupport_adj : tsupport P.adj = (tsupport P)⁻¹ :=
  (congrArg closure (by ext; simp)).trans (inv_closure (support P)).symm

instance instTopologicalSpace : TopologicalSpace (Profile D) :=
  .generateFrom ({s | ∃ U, IsOpen U ∧ s = {Q : Profile D | tsupport Q ⊆ U}}) ⊓
    .induced (fun P : Profile D => UniformFun.ofFun ⇑P) inferInstance

def extend (P : Profile D) (π : ScaledHom D D') : Profile D' := of (Function.extend π P 0)

end Profile
end QuaternionForms
