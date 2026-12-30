import Gln.GaussianModel.QuaternionForms.ValuedField.Splitting.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Main

noncomputable section
namespace QuaternionForms.Valued.Row
open GaussianFoundations.Laurent Set Function Generic

variable {E : Type} [VField E] {X : Submodule Eᵐᵒᵖ (E × E)} {A : Set E} {γ : 𝒪 E}

def reduce (X : Submodule Eᵐᵒᵖ (E × E)) : Submodule (Res E)ᵐᵒᵖ (Res E × Res E) where
  carrier := {x | ∃ a b : 𝒪 E, ((a : E), (b : E)) ∈ X ∧ (red a, red b) = x}
  zero_mem' := ⟨0, 0, X.zero_mem, by simp⟩
  add_mem' := by rintro _ _ ⟨a, b, h, rfl⟩ ⟨c, d, k, rfl⟩; exact ⟨a + c, b + d, X.add_mem h k, by simp⟩
  smul_mem' := by
    rintro r _ ⟨a, b, h, rfl⟩
    obtain ⟨c, e⟩ := red_surjective r.unop
    exact ⟨a * c, b * c, X.smul_mem (.op c) h, by simp [e]⟩

theorem fg_reduce (f : X.FG) : (reduce X).FG := by
  obtain ⟨e, mul, one, st⟩ : ∃ e : Fin 2 → Fin 2 → 𝒪 E, (∀ i j k l, (e i j : E) * e k l = if j = k then (e i l : E) else 0) ∧
      (e 0 0 : E) + e 1 1 = 1 ∧ ∀ i j, ∀ x ∈ X, (e i j * x.1, e i j * x.2) ∈ X := by
    obtain ⟨e, m, s, -⟩ := exists_matrix_units (Const E) (Fin 2)
    obtain ⟨d, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
    obtain ⟨g, a⟩ := exists_apart_copy e x
    refine ⟨fun i j => 𝒪.ofConst E (g • e i j), fun i j k l => ?_, by simpa using congr(g • Const.val $s),
      fun i j => mul_mem_span (Const.coe_apart ((a.apply i).apply j))⟩
    have := m i j k l
    split_ifs at this ⊢ <;> simpa using congr(g • Const.val $this)
  obtain ⟨p, m, gen⟩ := exists_generator f (rowMap (e 0 0 : E) (e 1 0))
  obtain ⟨Q, int, -, fix, ⟨r, q⟩, -⟩ := exists_idem_image (rowMap (e 0 0 : E) (e 1 0) p)
  lift Q to 𝒪 E using int
  refine Submodule.fg_iff_exists_fin_generating_family.2 ⟨2, fun i => (red (e i 0 * Q), red (e i 1 * Q)), le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 (range_subset_iff.2 fun i => ⟨_, _, ?_, rfl⟩)
    simpa [q, rowMap_apply, ← mul_assoc, mul_add, mul] using X.smul_mem (.op r) (st i 0 p m)
  · rintro _ ⟨a, b, h, rfl⟩
    have w i : Q * (e 0 i * a + e 1 i * b) = e 0 i * a + e 1 i * b := by
      have := gen _ (st 0 i _ h)
      rw [← fix, mul_assoc, gen _ (st 0 i _ h)] at this
      ext; simpa [rowMap_apply, ← mul_assoc, mul] using this
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => .op (red (e 0 i * a + e 1 i * b)), ?_⟩
    simp only [Fin.sum_univ_two, Prod.smul_mk, op_smul_eq_mul, ← map_mul, mul_assoc, w, Prod.mk_add_mk, ← map_add]
    congr 2 <;> ext <;> simp [mul_add, ← mul_assoc, mul, ← add_mul, one]

theorem across_int (s : Steady (𝒪.incl E) A (𝒪.incl E) X) (h : IsGeneric (𝒪.incl E) A γ) :
    (∀ x ∈ X, 0 ≤ v (x.2 - γ * x.1) → 0 ≤ v x.1) ∨ ∃ x ∈ X, 0 ≤ v x.1 ∧ x.2 - γ * x.1 = 1 := by
  have t : Steady (𝒪.incl E) A red (reduce X) := ⟨fg_reduce s.fg, by
    rintro p m _ ⟨a, b, h, rfl⟩
    exact ⟨p.1⁻¹ • (p.2 * a), p.1⁻¹ • (p.2 * b), s.mem p m _ h, by simp [twist]⟩⟩
  refine (t.across h).imp (fun h x m i => (le_v_iff_rks (s := 0)).2 fun r l => ?_) fun h => ?_
  · obtain ⟨b, S⟩ := exists_splits r x.1
    have p : 0 < v b := lt_of_lt_of_le (by exact_mod_cast neg_pos.2 l) S.inv
    have p := p.trans_le (v_le_mul_left i b)
    have := h (red (.mk _ S.left)) ⟨.mk _ S.left, .mk _ p.le + γ * .mk _ S.left,
      by convert X.smul_mem (.op b) m using 1; ext <;> simp [sub_mul, mul_assoc], by simp [red_eq_zero_of_pos (a := .mk _ p.le) p]⟩
    rwa [red_eq_zero, 𝒪.coe_mk, rks_idem S.idem_left le_rfl, S.rank_left] at this
  · obtain ⟨_, ⟨a, b, m, rfl⟩, e⟩ := h 1
    obtain ⟨w, e⟩ := (isUnit_red.1 (show IsUnit (red (b - γ * a)) by convert isUnit_one; simpa using e)).exists_right_inv
    exact ⟨_, X.smul_mem (.op w) m, (a * w).v_nonneg, by simpa [sub_mul, mul_assoc] using congr(𝒪.val $e)⟩

end QuaternionForms.Valued.Row
