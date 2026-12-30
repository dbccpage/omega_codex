import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CompactModuloCentre

set_option autoImplicit false

open Matrix
open Multiplicative (ofAdd)

noncomputable section
namespace SectionsAndComplements.Close.WeilForm.Pieces
open GeneralLinearForms.WeilForms.Unb (Line unitary_on)

theorem base {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} (L : Line Γ) (r : Γ →ₜ* GL (Fin n) ℂ) (hn : n ≠ 0) (h : ∀ t, ∃ c : ℂ, (r (L.z t)).val = c • 1) :
    ∃ (x : ℝ) (u : Γ →ₜ* unitaryGroup (Fin n) ℂ) (P : GL (Fin n) ℂ), ∀ g, (u g).val = (Real.exp (x * (L.π g).toAdd) : ℂ) • (P * r g * P⁻¹).val := by
  obtain ⟨P, e⟩ := unitary_on r _ L.cpt
  have d0 : ∀ g, ‖(r g).val.det‖ ≠ 0 := fun g => norm_ne_zero_iff.2 (r g).det_ne_zero
  let l : ℝ →+ ℝ := .mk' (fun t => Real.log ‖(r (L.z (ofAdd t))).val.det‖) fun s t => by simp [Real.log_mul (d0 _) (d0 _)]
  have cl : Continuous l := ((Units.continuous_val.comp (r.continuous.comp (L.z.continuous.comp continuous_ofAdd))).matrix_det.norm).log fun _ => d0 _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ∀ t, l t = n * (-x * t) := ⟨-(l 1 / n), fun t => by
    have := map_real_smul l cl t 1
    rw [smul_eq_mul, mul_one] at this
    rw [this, smul_eq_mul]; field_simp⟩
  have un : ∀ g, (Real.exp (x * (L.π g).toAdd) : ℂ) • (P * r g * P⁻¹).val ∈ unitaryGroup (Fin n) ℂ := fun g => by
    obtain ⟨c, hc⟩ := h (L.π g)
    have k : Real.log ‖(r (L.z (L.π g))).val.det‖ = _ := hx (L.π g).toAdd
    have c0 := d0 (L.z (L.π g))
    simp only [hc, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin, Real.log_pow, ne_eq, pow_eq_zero_iff hn] at k c0
    have nc : ‖(Real.exp (x * (L.π g).toAdd) : ℂ) * c‖ = 1 := by
      rw [_root_.norm_mul, ← Real.exp_log ((_root_.norm_nonneg c).lt_of_ne' c0), mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) k, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      simp
    have := e ((L.z (L.π g))⁻¹ * g) (by simp [L.sec])
    have e' : (P * r g * P⁻¹).val = c • (P * r ((L.z (L.π g))⁻¹ * g) * P⁻¹).val := by
      conv_lhs => rw [← mul_inv_cancel_left (L.z (L.π g)) g, map_mul]
      simp only [Units.val_mul, hc, smul_mul_assoc, mul_smul_comm, one_mul]
    rw [e', smul_smul, mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 this, Complex.star_def, Complex.mul_conj', nc]
    simp
  exact ⟨x, ⟨.mk' (fun g => ⟨_, un g⟩) fun g g' => Subtype.ext (by
      rw [Submonoid.coe_mul, smul_mul_smul_comm, ← Units.val_mul]; simp [mul_add, Complex.exp_add, mul_assoc]),
    Continuous.subtype_mk (Continuous.smul (f := fun g => (Real.exp (x * (L.π g).toAdd) : ℂ)) (by fun_prop) (Units.continuous_val.comp (f := fun g => P * r g * P⁻¹) (by fun_prop))) _⟩, P, fun _ => rfl⟩

theorem pieces {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} (L : Line Γ) (r : Γ →ₜ* GL (Fin n) ℂ) : ∃ (c : ℕ) (d : Fin c → ℕ) (y : Fin c → ℝ) (T : ∀ j, Γ →ₜ* unitaryGroup (Fin (d j)) ℂ),
    ∑ j, d j = n ∧ ∀ g, (r g).val.trace = ∑ j, Complex.exp (y j * ((L.π g).toAdd : ℝ)) * (T j g).val.trace := by
  obtain ⟨s, hs⟩ := GeneralLinearForms.WeilForms.Unb.pieces L r
  obtain ⟨c, f, rfl⟩ : ∃ (c : ℕ) (f : Fin c → _), s = Finset.univ.val.map f := ⟨_, s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  refine ⟨c, fun j => (f j).2.1, fun j => -(f j).1, fun j => (f j).2.2, ?_, fun g => ?_⟩
  · have := congrArg Multiset.card (hs 1)
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin, Multiset.card_bind, Multiset.map_map] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => ((Multiset.card_map ..).trans (GeneralLinearForms.LanglandsGroupStatements.uni_card _)).symm
  · rw [trace_eq_sum_roots_charpoly, hs, Multiset.sum_bind, Multiset.map_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.comp_apply, Multiset.sum_map_mul_right, Multiset.map_id', trace_eq_sum_roots_charpoly, mul_comm, Complex.ofReal_exp, Complex.ofReal_mul]

end SectionsAndComplements.Close.WeilForm.Pieces
