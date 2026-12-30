import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index

set_option autoImplicit false

noncomputable section

open Matrix

namespace MainClauses.ArithmeticGeometry.Name

namespace Induce
variable {G : Type} [Group G] [TopologicalSpace G] {W : Subgroup G} (ξ : W →ₜ* Circle)

open Classical in
def ext (g : G) : ℂ := if h : g ∈ W then ξ ⟨g, h⟩ else 0

theorem ext_of_mem (u : W) : ext ξ u = ξ u := dite_eq_left u.2

theorem ext_of_notMem {g : G} (h : g ∉ W) : ext ξ g = 0 := dite_eq_right h

theorem ext_mul {a : G} (h : a ∈ W) (b : G) : ext ξ (a * b) = ext ξ a * ext ξ b := by
  by_cases h' : b ∈ W
  · exact (ext_of_mem ξ (⟨a, h⟩ * ⟨b, h'⟩)).trans (by rw [map_mul, Circle.coe_mul, ← ext_of_mem, ← ext_of_mem])
  · rw [ext_of_notMem ξ h', mul_zero, ext_of_notMem ξ (mt (W.mul_mem_cancel_left h).1 h')]

theorem ext_inv (a : G) : ext ξ a⁻¹ = star (ext ξ a) := by
  by_cases h : a ∈ W
  · exact (ext_of_mem ξ (⟨a, h⟩ : W)⁻¹).trans (by rw [map_inv, Circle.coe_inv_eq_conj, ← ext_of_mem]; rfl)
  · rw [ext_of_notMem ξ h, star_zero, ext_of_notMem ξ (mt W.inv_mem_iff.1 h)]

variable [IsTopologicalGroup G]

theorem continuous_ext (op : IsOpen (W : Set G)) : Continuous (ext ξ) := continuous_iff_continuousAt.2 fun g => by
  by_cases h : g ∈ W
  · refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (op.mem_nhds h)
    exact (continuous_subtype_val.comp ξ.continuous).congr fun u => (ext_of_mem ξ u).symm
  · exact (continuousOn_const.congr fun _ h => ext_of_notMem ξ h).continuousAt ((W.isClosed_of_isOpen op).isOpen_compl.mem_nhds h)

theorem exists_induced (op : IsOpen (W : Set G)) [W.FiniteIndex] : ∃ (m : ℕ) (τ : G →ₜ* unitaryGroup (Fin m) ℂ) (s : Fin m → G), (∀ y, ∃! i, s i * y⁻¹ ∈ W) ∧
    ∀ (z : G) (u : Fin m → W), (∀ i, (u i).val = s i * z * (s i)⁻¹) → (τ z).val = diagonal fun i => (ξ (u i) : ℂ) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (G ⧸ W)
  obtain ⟨s, hs⟩ : ∃ s : Fin m → G, ∀ y, ∃! i, s i * y⁻¹ ∈ W := ⟨fun i => (e.symm i).out⁻¹, fun y => by
    simp only [← QuotientGroup.eq, QuotientGroup.out_eq', Equiv.symm_apply_eq, existsUnique_eq]⟩
  have hs' (y) : ∃! i, y * (s i)⁻¹ ∈ W := (existsUnique_congr fun i => by rw [← W.inv_mem_iff, _root_.mul_inv_rev, inv_inv]).1 (hs y)
  let T (z : G) : Matrix (Fin m) (Fin m) ℂ := of fun i j => ext ξ (s i * z * (s j)⁻¹)
  have diag (z : G) (u : Fin m → W) (h : ∀ i, (u i).val = s i * z * (s i)⁻¹) : T z = diagonal fun i => (ξ (u i) : ℂ) := Matrix.ext fun i j => by
    by_cases c : i = j
    · subst c
      rw [diagonal_apply_eq, ← ext_of_mem, h]
      rfl
    · rw [diagonal_apply_ne _ c]
      exact ext_of_notMem ξ fun k => c ((hs' _).unique (h i ▸ (u i).2) k)
  have one : T 1 = 1 := (diag 1 1 fun i => by simp).trans (by simp)
  have mul (z z' : G) : T (z * z') = T z * T z' := Matrix.ext fun i j => by
    obtain ⟨l, mem, uniq⟩ := hs' (s i * z)
    show ext ξ (s i * (z * z') * (s j)⁻¹) = ∑ l, ext ξ (s i * z * (s l)⁻¹) * ext ξ (s l * z' * (s j)⁻¹)
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun l' _ ne => mul_eq_zero_of_left (ext_of_notMem ξ fun k => ne (uniq _ k)) _, ← ext_mul ξ mem]
    congr 1
    group
  have inv (z : G) : star (T z) = T z⁻¹ := Matrix.ext fun i j => (ext_inv ξ _).symm.trans (congrArg (ext ξ) (by group))
  refine ⟨m, ⟨MonoidHom.codRestrict (⟨⟨T, one⟩, mul⟩ : G →* _) (unitaryGroup (Fin m) ℂ) fun z => mem_unitaryGroup_iff.2 ?_, Continuous.subtype_mk ?_ _⟩, s, hs, diag⟩
  · show T z * star (T z) = 1
    rw [inv, ← mul, mul_inv_cancel, one]
  · exact continuous_matrix fun i j => (continuous_ext ξ op).comp ((continuous_const.mul continuous_id).mul continuous_const)

theorem neg_one_pow_eq {a w : ℤ} (h : Even (a - w)) : (((-1 : ℂˣ) : ℂ) / (‖((-1 : ℂˣ) : ℂ)‖ : ℝ)) ^ a = (-1) ^ w := by
  have := h.neg_one_zpow (α := ℂ)
  rw [zpow_sub₀ (by simp), div_eq_one_iff_eq (zpow_ne_zero _ (by simp))] at this
  simpa using this

end Induce

end MainClauses.ArithmeticGeometry.Name
