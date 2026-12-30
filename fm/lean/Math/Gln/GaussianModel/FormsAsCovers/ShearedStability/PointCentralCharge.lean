import Gln.GaussianModel.Ramanujan.Module.Defs

noncomputable section
namespace FormsAsCovers.Shear
open RamanujanBound RamanujanBound.Axes RamanujanBound.Symmetric RamanujanBound.Lines MvPolynomial

variable {r : ℕ} [NeZero r] {e e' : Fin r → ℤ}

theorem comb_injective (he : ∀ i, e i = 0 ∨ e i = 1) {s} (h : comb e s = 0) (b : Descent e) : s b = 0 := by
  let c (m : ℤ) := weightedHomogeneousComponent (R := ℤ) (fun _ : Fin (r + 1) => (1 : ℤ)) m
  let c' (m : ℤ) := weightedHomogeneousComponent (R := ℤ) (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (m • 1 - e)
  have key m (b : Descent e) x : psi r (c (m - b.deg) x) * b.val = c' m (psi r x * b.val) := by
    induction x using induction_on' with
    | add _ _ p q => simp only [map_add, add_mul, p, q]
    | monomial d a =>
      obtain ⟨n, k⟩ : ∃ n, monomial d a ∈ spaceDeg r (n - b.deg) := ⟨_ + b.deg, isWeightedHomogeneous_monomial _ _ _ (add_sub_cancel_right ..).symm⟩
      have : (m • 1 - e = n • 1 - e) ↔ m = n := ⟨fun h => by simpa using congrFun h 0, fun h => by rw [h]⟩
      simp only [c, c', weightedHomogeneousComponent_of_mem k, weightedHomogeneousComponent_of_mem (mul_val_mem b k), this, sub_left_inj]
      split_ifs <;> simp only [map_zero, zero_mul]
  have z m : c (m - b.deg) (s b) = 0 := by
    have := (injective_iff_map_eq_zero _).1 (comb_bijective he m).1
      ⟨fun b => c (m - b.deg) (s b), (mem_coeffs e).2 fun _ => weightedHomogeneousComponent_mem ..⟩ (Subtype.ext (by
        change ∑ b : Descent e, psi r (c (m - b.deg) (s b)) * b.val = 0
        simp only [key, ← map_sum, ← comb_apply, h, map_zero]))
    exact congrFun (congrArg Subtype.val this) b
  ext d
  classical
  simpa [c, coeff_weightedHomogeneousComponent] using congrArg (·.coeff d) (z (Finsupp.weight (fun _ => (1 : ℤ)) d + b.deg))

theorem card_descent_le (he : ∀ i, e i = 0 ∨ e i = 1) (he' : ∀ i, e' i = 0 ∨ e' i = 1) : Fintype.card (Descent e) ≤ Fintype.card (Descent e') := by
  classical
  let _ := (psi r).toAlgebra
  let d : Exp r := Finsupp.equivFunOnFinite.symm fun s => if s.2 = 0 then (1 + e s.1 - e' s.1).toNat else 0
  have ind : LinearIndependent (MvPolynomial (Fin (r + 1)) ℤ) fun b : Descent e => b.val * monomial d 1 :=
    Fintype.linearIndependent_iff.2 fun s h => comb_injective he <| by
      simp only [Algebra.smul_def, ← mul_assoc, ← Finset.sum_mul] at h
      exact (mul_eq_zero.1 h).resolve_right (by simp)
  refine (linearIndependent_le_span_aux' _ ind (.range fun b : Descent e' => b.val) ?_).trans (Fintype.card_range_le _)
  rintro _ ⟨b, rfl⟩
  have v : Valid e' (b.deg + 1) (b.exp + d) := fun i => by have := b.valid i; have := he i; have := he' i; simp [d]; omega
  obtain ⟨s, -, k⟩ := le_map_comb he' _ (v.mem (1 * 1))
  simp only [Descent.val, monomial_mul_monomial, ← k]
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨s, rfl⟩

theorem sum_coef (s : Scale r) : ∑ n, s.coef n = Fintype.card (Descent (0 : Fin r → ℤ)) := by
  have c a (m : a ∈ box r 0) : ∑ n : Fin (r + 1), ((upDegs a).count (n : ℤ) : ℂ) = Fintype.card (Descent (0 : Fin r → ℤ)) := by
    have h : ∀ i, a i = 0 ∨ a i = 1 := mem_box.1 m
    have k : (upDegs a).card = Fintype.card (Descent a) := by unfold upDegs; simp
    rw [← (card_descent_le h (e' := 0) (by simp)).antisymm (card_descent_le (by simp) h), ← k, ← Nat.cast_sum,
      ← Multiset.sum_count_eq_card (s := .image (fun n : Fin (r + 1) => (n : ℤ)) .univ), Finset.sum_image fun _ _ _ _ h => by omega]
    intro n l
    have := upDegs_bound m l
    exact Finset.mem_image.2 ⟨⟨n.toNat, by omega⟩, by simp, by simp [this.1]⟩
  have w : ∑ a ∈ box r 0, weight (fun _ => s.point) a = 1 :=
    (Finset.prod_univ_sum (fun _ : Fin r => {0, 0 + 1}) fun _ (a : ℤ) => if a = 0 then 1 - (s.point : ℂ) else s.point).symm.trans (by simp)
  simp only [Scale.coef]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a m => by rw [← Finset.mul_sum, c a m], ← Finset.sum_mul, w, one_mul]

theorem sum_re_coef_pos (s : Scale r) : 0 < ∑ n, (s.coef n).re := by
  have : Nonempty (Descent (0 : Fin r → ℤ)) := ⟨.one⟩
  rw [← Complex.re_sum, sum_coef]; simp [Fintype.card_pos]

end FormsAsCovers.Shear
