import Gln.GaussianModel.SteinbergForms.Legs.Congruences.PolydiscBounds

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries
open scoped NNReal

variable {ι κ : Type} [Fintype κ] {R : Type} [CommRing R]

theorem sub_trunc_mem (f : MvPowerSeries κ R) (n) : f - (truncTotal n f : MvPolynomial κ R) ∈ deep κ R n :=
  mem_deep.2 fun d h => by simp [coeff_truncTotal _ h]

theorem pderiv_mem_deep {f : MvPowerSeries ι R} {n} (h : f ∈ deep ι R (n + 1)) (i) : pderiv i f ∈ deep ι R n :=
  mem_deep.2 fun d l => by rw [coeff_pderiv, mem_deep.1 h _ (by simpa using l), zero_mul]

theorem constantCoeff_pderiv (f : MvPowerSeries ι R) (i) : constantCoeff (pderiv i f) = coeff (.single i 1) f := by simpa using coeff_pderiv (i := i) f 0

theorem pderiv_pull (x : Germ ι κ R) (f j) : pderiv j (x.pull f) = ∑ i, x.pull (pderiv i f) * pderiv j (x i) := by
  classical
  have P (f : MvPolynomial κ R) : pderiv j (x.pull f) = ∑ i, x.pull (pderiv i (f : MvPowerSeries κ R)) * pderiv j (x i) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g a b => simp only [MvPolynomial.coe_add, map_add, a, b, add_mul, Finset.sum_add_distrib]
    | mul_X f k a =>
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, Derivation.leibniz, smul_eq_mul, a, map_add, add_mul, Finset.sum_add_distrib,
        Germ.pull_X, Finset.mul_sum, mul_assoc, pderiv_X]
      simp [Pi.single_apply]
  refine eq_of_deep fun n => ?_
  have m := sub_trunc_mem f (n + 1)
  simpa only [map_sub, sub_mul, Finset.sum_sub_distrib, P, sub_sub_sub_cancel_right] using sub_mem (pderiv_mem_deep (x.pull_deep m) j)
    (sum_mem (t := .univ) fun i _ => Ideal.mul_mem_right (pderiv j (x i)) _ (x.pull_deep (pderiv_mem_deep m i)))

variable [Fintype ι] {K : Type} [Field K] {v : Valuation K ℝ≥0} {c : ℝ≥0} {f : MvPowerSeries ι K}

protected theorem IsBoundedOnPolydisc.pderiv (h : IsBoundedOnPolydisc v 1 c f) (i) : IsBoundedOnPolydisc v 1 c (pderiv i f) := le_one_iff.2 fun d => by
  rw [coeff_pderiv, map_mul]
  exact (mul_le_of_le_one_right' (by exact_mod_cast natCast_mem v.integer (d i + 1))).trans (h.coeff_le _)

variable [DecidableEq ι]

variable (v) in
structure IsIntegralGeneralLinear (A : Matrix ι ι K) : Prop where
  le (i j) : v (A i j) ≤ 1
  det : v A.det = 1

theorem det_le {A : Matrix ι ι K} (h : ∀ i j, v (A i j) ≤ 1) : v A.det ≤ 1 := by
  have := v.integer.subtype.map_det (.of fun i j => ⟨A i j, h i j⟩)
  exact (congrArg v this).ge.trans (Subtype.prop (p := (· ∈ v.integer)) _)

omit [DecidableEq ι] in
theorem mul_le {A B : Matrix ι ι K} {a b i j} (h : ∀ k, v (A i k) ≤ a) (h' : ∀ k, v (B k j) ≤ b) : v ((A * B) i j) ≤ a * b :=
  v.map_sum_le fun k _ => (map_mul ..).trans_le (mul_le_mul' (h k) (h' k))

namespace IsIntegralGeneralLinear
variable {A B : Matrix ι ι K}

theorem isUnit_det (h : IsIntegralGeneralLinear v A) : IsUnit A.det := Ne.isUnit fun e => by simpa [e] using h.det
theorem isUnit (h : IsIntegralGeneralLinear v A) : IsUnit A := (A.isUnit_iff_isUnit_det).2 h.isUnit_det
protected theorem one : IsIntegralGeneralLinear v (1 : Matrix ι ι K) := ⟨fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, by simp⟩
protected theorem mul (h : IsIntegralGeneralLinear v A) (h' : IsIntegralGeneralLinear v B) : IsIntegralGeneralLinear v (A * B) := ⟨fun i j => by simpa using mul_le (h.le i) (h'.le · j), by simp [h.det, h'.det]⟩

protected theorem inv (h : IsIntegralGeneralLinear v A) : IsIntegralGeneralLinear v A⁻¹ := by
  refine ⟨fun i j => ?_, by simp [h.det]⟩
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, h.det, inv_one, one_mul, Matrix.adjugate_apply]
  refine det_le fun k l => ?_
  rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs <;> simp [h.le]

theorem of_mul (a : ∀ i j, v (A i j) ≤ 1) (b : ∀ i j, v (B i j) ≤ 1) (e : v (B * A).det = 1) : IsIntegralGeneralLinear v A :=
  ⟨a, (det_le a).antisymm (by rw [← e, Matrix.det_mul, map_mul]; exact mul_le_of_le_one_left' (det_le b))⟩

theorem of_near (h : IsIntegralGeneralLinear v A) (n : ∀ i j, v (B i j - A i j) < 1) : IsIntegralGeneralLinear v B := by
  have b (i j) : v (B i j) ≤ 1 := by simpa using v.map_add_le (n i j).le (h.le i j)
  let A' : Matrix ι ι v.integer := .of fun i j => ⟨_, h.le i j⟩
  let B' : Matrix ι ι v.integer := .of fun i j => ⟨_, b i j⟩
  have : B'.det - A'.det ∈ v.ltIdeal 1 := Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, RingHom.map_det]; congr 1; ext i j; exact Ideal.Quotient.eq.2 (n i j))
  have : v (v.integer.subtype (B'.det - A'.det)) < 1 := this
  rw [map_sub, RingHom.map_det, RingHom.map_det, ← h.det] at this
  exact ⟨b, (v.map_eq_of_sub_lt this).trans h.det⟩

end IsIntegralGeneralLinear

variable {ψ χ L : Germ ι ι K}

omit [DecidableEq ι] in
theorem Maps.jacobian_le (h : Maps v 1 1 ψ) (i j) : v (jacobian ψ i j) ≤ 1 := (h i).coeff_le _

variable (v) in
structure IsAut (ψ : Germ ι ι K) : Prop where
  maps : Maps v 1 1 ψ
  det : v (jacobian ψ).det = 1

theorem IsIntegralGeneralLinear.isAut {A : Matrix ι ι K} (h : IsIntegralGeneralLinear v A) : IsAut v (.ofMatrix A) := ⟨.ofMatrix (by simpa using h.le), by simpa using h.det⟩

namespace IsAut

theorem isIntegralGeneralLinear_jacobian (h : IsAut v ψ) : IsIntegralGeneralLinear v (jacobian ψ) := ⟨h.maps.jacobian_le, h.det⟩
theorem isUnit (h : IsAut v ψ) : IsUnit (jacobian ψ) := h.isIntegralGeneralLinear_jacobian.isUnit
protected theorem id : IsAut v (.id : Germ ι ι K) := ⟨.id, by simp⟩
theorem comp (h : IsAut v ψ) (h' : IsAut v χ) : IsAut v (ψ.comp χ) := ⟨h.maps.comp h'.maps, by simp [h.det, h'.det]⟩

theorem inv (h : IsAut v ψ) : IsAut v ψ.inv :=
  ⟨h.maps.inv (Matrix.nonsing_inv_mul _ h.isIntegralGeneralLinear_jacobian.isUnit_det) h.isIntegralGeneralLinear_jacobian.inv.isAut.maps, by simpa [h.det] using congr(v (jacobian $(Germ.inv_comp h.isUnit)).det)⟩

theorem inv_pull (h : IsAut v ψ) (f) : ψ.inv.pull (ψ.pull f) = f := by rw [← Germ.comp_pull, Germ.comp_inv h.isUnit, Germ.id_pull]
theorem pull_inv (h : IsAut v ψ) (f) : ψ.pull (ψ.inv.pull f) = f := by rw [← Germ.comp_pull, Germ.inv_comp h.isUnit, Germ.id_pull]
theorem le_iff (h : IsAut v ψ) : IsBoundedOnPolydisc v 1 c (ψ.pull f) ↔ IsBoundedOnPolydisc v 1 c f := ⟨fun l => h.inv_pull f ▸ h.inv.maps.pull l, h.maps.pull⟩

end IsAut

variable (v) in
def IsLog (L : Germ ι ι K) : Prop :=
  ∀ (a : ι → K) c, (∀ j, v (Matrix.vecMul a (jacobian L) j) ≤ c) → ∀ j, IsBoundedOnPolydisc v 1 c (pderiv j (∑ i, a i • L i))

namespace IsLog

omit [DecidableEq ι] in
theorem le (h : IsLog v L) {i} (l : ∀ j, v (jacobian L i j) ≤ c) (j) : IsBoundedOnPolydisc v 1 c (pderiv j (L i)) := by
  classical
  simpa [Pi.single_apply] using h (Pi.single i 1) c (by simpa using l) j

omit [DecidableEq ι] in
theorem linear (h : IsLog v L) (A : Matrix ι ι K) : IsLog v ((Germ.ofMatrix A).comp L) := fun a c l j => by
  convert h (Matrix.vecMul a A) c (by simpa using l) j using 2
  simp only [Germ.ofMatrix_comp_apply, Finset.smul_sum, Matrix.vecMul, dotProduct, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem comp (h : IsLog v L) (u : IsAut v ψ) : IsLog v (L.comp ψ) := fun a c l j => by
  have e : ∑ i, a i • L.comp ψ i = ψ.pull (∑ i, a i • L i) := by simp
  rw [e, pderiv_pull]
  refine .sum fun i _ => (u.maps.pull (h a c (fun k => ?_) i)).mul_one ((u.maps i).pderiv j)
  rw [← Matrix.mul_nonsing_inv_cancel_right _ (jacobian L) u.isIntegralGeneralLinear_jacobian.isUnit_det, ← Germ.jacobian_comp, ← Matrix.vecMul_vecMul]
  exact v.map_sum_le fun m _ => (map_mul ..).trans_le ((mul_le_of_le_one_right' (u.isIntegralGeneralLinear_jacobian.inv.le m k)).trans (l m))

theorem of_law (G : Law ι K) (m : Maps v 1 1 G.add) (e : ∀ i, G.add.pull (L i) = (Germ.proj .inl).pull (L i) + (Germ.proj .inr).pull (L i)) :
    IsLog v L := fun a c l => by
  set f := ∑ i, a i • L i with hf
  have e : G.add.pull f = (Germ.proj .inl).pull f + (Germ.proj .inr).pull f := by simp [hf, e, Finset.sum_add_distrib]
  let z : Germ ι (ι ⊕ ι) K := .pair .id 0
  have z0 : G.add.comp z = .id := congrArg Law.Pt.germ (add_zero (⟨.id⟩ : G.Pt ι))
  have mz : Maps v 1 1 z := by rintro (i | i); exacts [.X i, .zero]
  refine IsBoundedOnPolydisc.of_mulVec (A := fun j i => z.pull (pderiv (.inr j) (G.add i))) (fun j i => mz.pull ((m i).pderiv _)) (fun j i => ?_) fun j => .inr ?_
  · simpa [constantCoeff_pderiv, Matrix.mul_apply, Germ.jacobian_apply G.add, Germ.jacobian_apply (Germ.pair _ _), coeff_X, Finsupp.single_left_inj,
      Matrix.one_apply, eq_comm (a := i)] using congr(jacobian $G.zero i j)
  · have := congr(z.pull (pderiv (.inr j) $e))
    rw [map_add, pderiv_pull, pderiv_pull, pderiv_pull] at this
    simp only [map_add, map_sum, map_mul, ← Germ.comp_pull, z0, Germ.id_pull] at this
    simp only [mul_comm _ (pderiv _ f), this]
    refine ((IsBoundedOnPolydisc.C _).mono (l j)).congr ?_
    simp [z, pderiv_X, Pi.single_apply, constantCoeff_pderiv, hf, Matrix.vecMul, dotProduct, Germ.jacobian_apply, smul_eq_C_mul]

end IsLog
end SteinbergForms.Legs.Congr
