import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.Cartier

namespace RamanujanBound.Formal.Trace
open Function MvPowerSeries Finset
variable {k : Type} [Field k] {d p : ℕ}
local notation "S" => MvPowerSeries (Fin d) k

noncomputable def jacobi (y : Fin d → S) : S := (Matrix.of fun i j => pderiv j (y i)).det

theorem isJac_jacobi : IsJac (.id S) (jacobi (k := k) (d := d)) where
  der y i := by
    have e (f) : jacobi (update y i f) = ((Matrix.of fun i j => pderiv j (y i)).updateRow i fun j => pderiv j f).det := by
      rw [jacobi]; congr 1; ext a b : 1
      by_cases h : a = i <;> simp [h]
    constructor <;> intro f g <;> simp only [e, RingHom.id_apply, ← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add] <;>
      congr 2 <;> funext j <;> simp
  alt y i j e n := Matrix.det_zero_of_row_eq n (by funext l; simp [e])

theorem jacobi_X : jacobi (X : Fin d → S) = 1 := by
  rw [jacobi, ← Matrix.det_one (n := Fin d)]
  congr 1; ext i j : 1
  simp [pderiv_X, Matrix.one_apply, Pi.single_apply]

theorem constantCoeff_jacobi {y : Fin d → S} (h : ∀ i j, coeff (.single j 1) (y i) = coeff (.single j 1) (X i : S)) :
    constantCoeff (jacobi y) = 1 := by
  rw [← map_one (constantCoeff (σ := Fin d) (R := k)), ← jacobi_X, jacobi, jacobi, RingHom.map_det, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, h]

theorem coeff_X_mul_pderiv (f : S) (i : Fin d) (β : Fin d →₀ ℕ) : coeff β (X i * pderiv i f) = β i * coeff β f := by
  rw [X, coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_pderiv, tsub_add_cancel_of_le h]
    simp [Nat.cast_sub (Finsupp.single_le_iff.1 h), mul_comm]
  · simp [show β i = 0 by simpa using h]

variable [Fact p.Prime] [CharP k p]

theorem jacobi_pow_mul (u : S) (y : Fin d → S) : jacobi (fun i => u ^ p * y i) = (u ^ d) ^ p * jacobi y := by
  simpa [jacobi, pow_right_comm u p] using Matrix.det_mul_column (fun _ => u ^ p) (Matrix.of fun i j => pderiv j (y i))

variable [PerfectRing k p]

theorem cartier_jacobi (i₀ : Fin d) (y : Fin d → S) : cartier p (jacobi y) = 0 := by
  refine update_induction (P := fun y => cartier p (jacobi y) = 0) {g | ∀ j, ∃ a : k, X j * pderiv j g = C a * g} (fun y m => ?_) (fun y i m a => ?_) y
  · choose a e using m
    have J : (∏ j, X j ^ 1) * jacobi y = C (Matrix.of a).det * ∏ i, y i := by
      rw [jacobi, ← Matrix.det_mul_row, mul_comm, RingHom.map_det, ← Matrix.det_mul_column]
      congr 1; ext i j : 1
      simp [e, mul_comm (y i)]
    have G (j) (s : Finset (Fin d)) : X j * pderiv j (∏ i ∈ s, y i) = C (∑ i ∈ s, a i j) * ∏ i ∈ s, y i := by
      induction s using Finset.induction with
      | empty => simp
      | insert i s n ih =>
        simp only [prod_insert n, sum_insert n, Derivation.leibniz, smul_eq_mul, map_add]
        linear_combination y i * ih + (∏ i ∈ s, y i) * e i j
    refine cartier_eq_zero fun β h => ?_
    have := congrArg (coeff (ex (fun _ => 1) + β)) J
    rw [prod_X_pow, coeff_add_monomial_mul, one_mul, coeff_C_mul] at this
    rw [this, mul_eq_zero, or_iff_not_imp_right]
    refine fun n => Matrix.exists_vecMul_eq_zero_iff.1 ⟨1, fun z => one_ne_zero (congrFun z i₀), funext fun j => ?_⟩
    have := congrArg (coeff (ex (fun _ => 1) + β)) (G j univ)
    rw [coeff_X_mul_pderiv, coeff_C_mul] at this
    simpa [Matrix.vecMul, dotProduct, add_comm (1 : k), h, n] using this
  · rw [← sum_part (p := p) a, (isJac_jacobi.der y i).sum, map_sum]
    refine sum_eq_zero fun α _ => m _ fun j => ⟨(α j : ℕ), ?_⟩
    have : X j * pderiv j (mono X α : S) = C ((α j : ℕ) : k) * mono X α := by
      ext β
      rw [coeff_X_mul_pderiv, coeff_C_mul, mono, prod_X_pow, coeff_monomial]
      split_ifs with h <;> simp [h]
    rw [Derivation.leibniz, pderiv_pow, CharP.cast_eq_zero, smul_eq_mul, smul_eq_mul]
    linear_combination part a α ^ p * this

theorem cartier_exact (y : Fin d → S) (i : Fin d) (n : Fin d → ℕ) (w : S) :
    cartier p ((∏ j ∈ univ.erase i, y j ^ n j) * jacobi (update y i w)) = 0 := by
  have D := isJac_jacobi.der y i
  have := cartier_jacobi (p := p) i (update y i ((∏ j ∈ univ.erase i, y j ^ n j) * w))
  rw [D.mul, D.prod fun j m => isJac_jacobi.alt _ j i (by simp [ne_of_mem_erase m]) (ne_of_mem_erase m)] at this
  simpa using this

theorem cartier_top_mul (y : Fin d → S) : cartier p ((∏ i, y i ^ (p - 1)) * jacobi y) = jacobi y := by
  have hp : p.Prime := Fact.out
  suffices h : IsJac (.id S) fun y : Fin d → S => cartier p ((∏ i, y i ^ (p - 1)) * jacobi y) by
    simpa only [jacobi_X, mul_one, cartier_top] using h.mul_eq isJac_jacobi (isPBasis_X (p := p)) y
  refine ⟨fun y i => ?_, fun y i j e n => by simp [isJac_jacobi.alt y i j e n]⟩
  have D := (isJac_jacobi.der y i).const_mul (∏ j ∈ univ.erase i, y j ^ (p - 1))
  have z := cartier_exact (p := p) y i fun _ => p - 1
  have e (f) : ∏ j, update y i f j ^ (p - 1) = f ^ (p - 1) * ∏ j ∈ univ.erase i, y j ^ (p - 1) := by
    rw [← mul_prod_erase _ _ (mem_univ i), update_self, prod_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_erase m)]]
  simp only [e, mul_assoc]
  constructor <;> intro f g
  · obtain ⟨w, h⟩ := D.exists_add hp f g
    simpa [z] using congrArg (cartier p) h
  · simp only [RingHom.id_apply, ← cartier_pow_mul, D.mul]
    rw [← pow_sub_one_mul hp.ne_zero f, ← pow_sub_one_mul hp.ne_zero g, ← map_add]
    congr 1; ring

theorem cartier_mono (y : Fin d → S) (α β : Fin d → Fin p) :
    cartier p (mono y α * (mono y (Fin.rev ∘ β) * jacobi y)) = if α = β then jacobi y else 0 := by
  simp only [← mul_assoc, mono, ← prod_mul_distrib, ← pow_add, comp_apply, Fin.val_rev]
  split_ifs with h
  · convert cartier_top_mul (p := p) y using 5 with i
    have := (β i).2
    rw [h]; omega
  obtain ⟨i, n⟩ := ne_iff.1 h
  have z := cartier_exact (p := p) y i (fun j => α j + (p - (β j + 1))) (y i ^ (α i + (p - (β i + 1)) + 1))
  rw [(isJac_jacobi.der y i).pow, update_eq_self, mul_assoc, mul_left_comm, ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul k,
    ← mul_assoc, RingHom.id_apply, Nat.add_sub_cancel, prod_erase_mul _ _ (mem_univ i)] at z
  refine (smul_eq_zero.1 z).resolve_left fun e => n (Fin.ext (CharP.natCast_injOn_Iio k p (α i).2 (β i).2 ?_))
  push_cast [Nat.cast_sub (show (β i : ℕ) + 1 ≤ p from (β i).2), CharP.cast_eq_zero] at e
  linear_combination e

noncomputable def coord (y : Fin d → S) (β : Fin d → Fin p) (f : S) : S := cartier p (f * (mono y (Fin.rev ∘ β) * jacobi y))

theorem coord_sum (y : Fin d → S) (β : Fin d → Fin p) (f : (Fin d → Fin p) → S) : coord y β (∑ α, f α ^ p * mono y α) = f β * jacobi y := by
  simp [coord, sum_mul, mul_assoc, cartier_pow_mul, cartier_mono]

theorem eq_zero_of_sum {y : Fin d → S} (n : jacobi y ≠ 0) {f : (Fin d → Fin p) → S} (h : ∑ α, f α ^ p * mono y α = 0) (β : Fin d → Fin p) : f β = 0 := by
  simpa [h, coord, n] using coord_sum y β f

theorem sum_coord {y : Fin d → S} (n : jacobi y ≠ 0) (f : S) : ∑ β : Fin d → Fin p, coord y β f ^ p * mono y β = jacobi y ^ p * f := by
  let v (o : Option (Fin d → Fin p)) : S := o.elim (-f) (mono y)
  obtain ⟨c, e, o, ne⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent S fun o => part (p := p) (v o) => by
    simpa using h.fintype_card_le_finrank
  have E : ∑ o, c o ^ p * v o = 0 := by
    let P : S →+ (Fin d → Fin p) → S := .mk' part part_add
    refine (injective_iff_map_eq_zero P).1 (LeftInverse.injective (g := fun f : (Fin d → Fin p) → S => ∑ α, f α ^ p * mono X α) sum_part) _ ?_
    rw [map_sum, ← e]
    exact sum_congr rfl fun o _ => part_pow_mul ..
  replace E : c none ^ p * f = ∑ α, c (some α) ^ p * mono y α := by simpa [v, neg_add_eq_zero] using E
  have c0 : c none ≠ 0 := fun z => by
    cases o with
    | none => exact ne z
    | some α => exact ne (eq_zero_of_sum n (f := fun α => c (some α)) (by simp [← E, z, NeZero.ne p]) α)
  have C (β) : c none * coord y β f = c (some β) * jacobi y := by
    rw [← coord_sum y β fun α => c (some α), ← E, coord, coord, mul_assoc, cartier_pow_mul]
  refine mul_left_cancel₀ (pow_ne_zero p c0) ?_
  rw [mul_left_comm, E, mul_sum, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [← mul_assoc, ← mul_pow, C]; ring

end RamanujanBound.Formal.Trace
