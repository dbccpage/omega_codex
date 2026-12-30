import Gln.Reciprocity.FontaineMazur.WeilPairing.ZeroTerm

noncomputable section

open MeasureTheory Real Set

namespace FontaineMazurTheory.Fibres

open Weil

variable {θ T T' u v : ℝ} {N : ℝ → ℝ}

structure NearlyNull (θ T : ℝ) (N : ℝ → ℝ) : Prop where
  pos : 0 < θ
  isTest : IsTest N
  nonneg : 0 ≤ N
  deg_eq : deg N = 1
  mul_le : ∀ u, θ * N u ≤ 1
  zeroTerm_le : ∀ u, zeroTerm N u ≤ θ * exp u + T
  Q_le : Q N ≤ T

def cellStart (θ u : ℝ) : ℝ := θ ^ 2 * ⌊u / θ ^ 2⌋

theorem cellStart_le (pos : 0 < θ) (u : ℝ) : cellStart θ u ≤ u :=
  (le_div_iff₀' (by positivity)).1 (Int.floor_le _)

theorem lt_cellStart_add (pos : 0 < θ) (u : ℝ) : u < cellStart θ u + θ ^ 2 := by
  have := (div_lt_iff₀' (by positivity)).1 (Int.lt_floor_add_one (u / θ ^ 2))
  rw [cellStart]; linarith

theorem abs_sub_cellStart_le (pos : 0 < θ) (u : ℝ) : |u - cellStart θ u| ≤ θ ^ 2 := by
  rw [abs_of_nonneg (sub_nonneg.2 (cellStart_le pos u))]; linarith [lt_cellStart_add pos u]

theorem measurable_cellStart (θ : ℝ) : Measurable (cellStart θ) :=
  (measurable_of_countable fun k : ℤ => θ ^ 2 * k).comp (measurable_id.div_const _).floor

def cellPart (θ : ℝ) (N : ℝ → ℝ) (v u : ℝ) : ℝ := if cellStart θ u = v then N u else 0

namespace NearlyNull

variable (h : NearlyNull θ T N)
include h

theorem bound_nonneg : 0 ≤ T := (Q_nonneg N).trans h.Q_le

theorem mono (le : T ≤ T') : NearlyNull θ T' N :=
  { h with zeroTerm_le := fun u => by linarith [h.zeroTerm_le u], Q_le := h.Q_le.trans le }

protected theorem translate (x : ℝ) : NearlyNull θ (exp x * T) (translate x N) where
  pos := h.pos
  isTest := h.isTest.translate x
  nonneg u := h.nonneg (u - x)
  deg_eq := by rw [deg_translate, h.deg_eq]
  mul_le u := h.mul_le (u - x)
  zeroTerm_le u := by
    grw [zeroTerm_translate, h.zeroTerm_le, exp_sub]
    exact le_of_eq (by field_simp)
  Q_le := by grw [Q_translate, h.Q_le]

theorem finite_cells : (cellStart θ '' Function.support N).Finite := by
  obtain ⟨R, -, zero⟩ := h.isTest.exists_eq_zero
  refine ((finite_Icc ⌊-R / θ ^ 2⌋ ⌊R / θ ^ 2⌋).image fun k : ℤ => θ ^ 2 * k).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨l, r⟩ := abs_le.1 (le_of_not_ge (mt (zero u) hu))
  exact ⟨⌊u / θ ^ 2⌋, ⟨by gcongr, by gcongr⟩, rfl⟩

def cells : Finset ℝ := h.finite_cells.toFinset

theorem mem_cells : v ∈ h.cells ↔ ∃ u, N u ≠ 0 ∧ cellStart θ u = v := h.finite_cells.mem_toFinset

theorem cellPart_nonneg (v : ℝ) : 0 ≤ cellPart θ N v := fun u => ite_nonneg (h.nonneg u) le_rfl

theorem integrable_cellPart (v : ℝ) : Integrable (cellPart θ N v) := (h.isTest.integrable.indicator (measurable_cellStart θ (measurableSet_singleton v))).congr
    (.of_forall fun u => by simp [cellPart, indicator])

theorem sum_deg_cellPart (s : Finset ℝ) :
    ∑ v ∈ s, deg (cellPart θ N v) = ∫ u in cellStart θ ⁻¹' s, N u := by
  unfold deg
  rw [← integral_finsetSum _ fun v _ => h.integrable_cellPart v,
    ← integral_indicator (measurable_cellStart θ s.measurableSet)]
  simp [cellPart, indicator]

theorem sum_cells : ∑ v ∈ h.cells, deg (cellPart θ N v) = 1 := by
  rw [h.sum_deg_cellPart, ← h.deg_eq]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu =>
    by_contra fun ne => hu (h.mem_cells.2 ⟨u, ne, rfl⟩)

theorem mul_le_sum_cells {c x r : ℝ} (hc : 0 < c) (hr : θ ^ 2 ≤ r) (le : ∀ u ∈ Icc x (x + r), c ≤ N u) :
    c * r ≤ ∑ v ∈ h.cells with |v - x| ≤ r, deg (cellPart θ N v) := by
  rw [h.sum_deg_cellPart]
  have int := h.isTest.integrable
  calc c * r = ∫ _ in Icc x (x + r), c := by simp [(sq_nonneg θ).trans hr, mul_comm]
    _ ≤ ∫ u in Icc x (x + r), N u := setIntegral_mono_on (by simp) int.integrableOn measurableSet_Icc le
    _ ≤ _ := by
      refine setIntegral_mono_set int.integrableOn (.of_forall h.nonneg) (HasSubset.Subset.eventuallyLE fun u hu => ?_)
      rw [mem_preimage, Finset.mem_coe, Finset.mem_filter, abs_le]
      exact ⟨h.mem_cells.2 ⟨u, (hc.trans_le (le u hu)).ne', rfl⟩, by linarith [lt_cellStart_add h.pos u, hu.1],
        by linarith [cellStart_le h.pos u, hu.2]⟩

end NearlyNull

end FontaineMazurTheory.Fibres
