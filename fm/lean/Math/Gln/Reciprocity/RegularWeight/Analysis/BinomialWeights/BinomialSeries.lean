import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.AdicLimits
section

noncomputable section
namespace ChangeOfWeight.BinomialWeightLine
open Polynomial Finset

variable {O : Type*} [CommRing O]

def BinSetting (p e : ℕ) (ϖ u : O) : Prop :=
  p.Prime ∧ (p : O) = ϖ ^ e * u ∧ IsUnit u ∧ (∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) ∧ AdicCompl ϖ

open Classical in
def quotOf (c : ℕ) (ϖ z : O) : O := if h : ϖ ^ c ∣ z then h.choose else 0

lemma quotOf_spec (c : ℕ) (ϖ z : O) (h : ϖ ^ c ∣ z) : z = ϖ ^ c * quotOf c ϖ z := by
  rw [quotOf, dif_pos h]; exact h.choose_spec

def coef (p e c1 d : ℕ) (ϖ u z : O) : ℕ → O := binCoef p e d ϖ u (quotOf (c1 + 1 + d) ϖ z)

def pow (p e c1 d : ℕ) (ϖ u z : O) : PowerSeries O := seriesLim ϖ (ϖ ^ c1) (coef p e c1 d ϖ u z)

theorem coef_spec (p e c1 d : ℕ) (ϖ u z : O) (hS : BinSetting p e ϖ u) (hd : e ≤ d * (p - 1))
    (hz : ϖ ^ (c1 + 1 + d) ∣ z) (k : ℕ) :
    (k.factorial : O) * (ϖ ^ c1) ^ k * coef p e c1 d ϖ u z k = z ^ k ∧
      ϖ ^ k ∣ coef p e c1 d ϖ u z k := by
  refine ⟨?_, binCoef_dvd _ _ _ _ _ _ k⟩
  rw [coef, binCoef_spec p e d c1 hS.1 ϖ u _ hS.2.1 hS.2.2.1 hS.2.2.2.1 hd k,
    ← quotOf_spec _ _ _ hz]

theorem pow_coeff_congr (p e c1 d : ℕ) (ϖ u z : O) (hS : BinSetting p e ϖ u) (n N : ℕ) :
    ϖ ^ N ∣ (trunc (ϖ ^ c1) (coef p e c1 d ϖ u z) N).coeff n
      - PowerSeries.coeff n (pow p e c1 d ϖ u z) :=
  seriesLim_spec ϖ _ _ hS.2.2.2.2 (fun k => binCoef_dvd _ _ _ _ _ _ k) n N

theorem pow_mul_pow [IsDomain O] [CharZero O] (p e c1 d : ℕ) (ϖ u z z' : O)
    (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0) (hd : e ≤ d * (p - 1))
    (hz : ϖ ^ (c1 + 1 + d) ∣ z) (hz' : ϖ ^ (c1 + 1 + d) ∣ z') :
    pow p e c1 d ϖ u z * pow p e c1 d ϖ u z' = pow p e c1 d ϖ u (z + z' + z * z') := by
  have hw : ϖ ^ (c1 + 1 + d) ∣ z + z' + z * z' :=
    dvd_add (dvd_add hz hz') (dvd_mul_of_dvd_left hz _)
  have he : coef p e c1 d ϖ u (z + z' + z * z')
      = prodSeq (ϖ ^ c1) (coef p e c1 d ϖ u z) (coef p e c1 d ϖ u z') := funext (fun m =>
    prodSeq_eq (ϖ ^ c1) z z' (pow_ne_zero c1 hϖ) _ _ _
      (fun k => (coef_spec p e c1 d ϖ u z hS hd hz k).1)
      (fun k => (coef_spec p e c1 d ϖ u z' hS hd hz' k).1)
      (fun k => (coef_spec p e c1 d ϖ u _ hS hd hw k).1) m)
  refine seriesLim_mul_of_congr ϖ _ hS.2.2.2.2 _ _ _ (fun k => binCoef_dvd _ _ _ _ _ _ k)
    (fun k => binCoef_dvd _ _ _ _ _ _ k) (fun k => binCoef_dvd _ _ _ _ _ _ k) (fun N => ?_)
  rw [he]
  exact trunc_mul_congr ϖ _ _ _ (fun k => binCoef_dvd _ _ _ _ _ _ k)
    (fun k => binCoef_dvd _ _ _ _ _ _ k) N

theorem evalAt_pow_nat (p e c1 d : ℕ) (ϖ u z : O) (hS : BinSetting p e ϖ u)
    (hd : e ≤ d * (p - 1)) (hc1 : 1 ≤ c1) (hz : ϖ ^ (c1 + 1 + d) ∣ z) (j : ℕ) :
    evalAt ϖ (pow p e c1 d ϖ u z) (ϖ ^ (c1 - 1) * j) = (1 + z) ^ j := by
  refine evalAt_seriesLim ϖ _ _ hS.2.2.2.2 (fun k => binCoef_dvd _ _ _ _ _ _ k) _ _ j
    (fun N hN => ?_)
  have e1 : ϖ * (ϖ ^ (c1 - 1) * (j : O)) = ϖ ^ c1 * j := by
    rw [← mul_assoc, ← pow_succ']; congr 2; omega
  have e2 : N + 1 = j + 1 + (N - j) := by omega
  rw [e1, e2]
  exact eval_trunc_binom _ z _ (fun k => (coef_spec p e c1 d ϖ u z hS hd hz k).1) j (N - j)

end ChangeOfWeight.BinomialWeightLine

end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation
open ChangeOfWeight.BinomialWeightLine

variable {G O : Type*} [CommGroup G] [CommRing O] {J : Type*} [Fintype J]

def algChar (ε : J → G →* Oˣ) (ν : J → ℤ) : G →* Oˣ where
  toFun t := ∏ i, (ε i t) ^ ν i
  map_one' := by simp
  map_mul' s t := by simp [mul_zpow, Finset.prod_mul_distrib]

theorem algChar_apply (ε : J → G →* Oˣ) (ν : J → ℤ) (t : G) :
    algChar ε ν t = ∏ i, (ε i t) ^ ν i := rfl

theorem algChar_add (ε : J → G →* Oˣ) (ν ν' : J → ℤ) (t : G) :
    algChar ε (ν + ν') t = algChar ε ν t * algChar ε ν' t := by
  simp [algChar_apply, zpow_add, Finset.prod_mul_distrib]

theorem algChar_nsmul (ε : J → G →* Oˣ) (ν : J → ℤ) (j : ℕ) (t : G) :
    algChar ε (j • ν) t = algChar ε ν t ^ j := by
  induction j with
  | zero => simp [algChar_apply]
  | succ j ih => rw [succ_nsmul, algChar_add, ih, pow_succ]

theorem algChar_dvd (ε : J → G →* Oˣ) (δ : J → ℤ) (ϖ : O) (c : ℕ)
    (t : G) (h : ∀ i, ϖ ^ c ∣ ((ε i t ^ δ i : Oˣ) : O) - 1) :
    ϖ ^ c ∣ ((algChar ε δ t : Oˣ) : O) - 1 := by
  classical
  rw [algChar_apply]
  induction (Finset.univ : Finset (J)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Units.val_mul]
    have e : ((ε i t ^ δ i : Oˣ) : O) * ((∏ x ∈ s, ε x t ^ δ x : Oˣ) : O) - 1 =
        (((ε i t ^ δ i : Oˣ) : O) - 1) * ((∏ x ∈ s, ε x t ^ δ x : Oˣ) : O) +
          (((∏ x ∈ s, ε x t ^ δ x : Oˣ) : O) - 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (h i) _) ih

variable [IsDomain O] [CharZero O]

theorem coef_zero_val (p e c1 d : ℕ) (ϖ u : O) (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0)
    (hd : e ≤ d * (p - 1)) (k : ℕ) : coef p e c1 d ϖ u 0 k = if k = 0 then 1 else 0 := by
  have h := (coef_spec p e c1 d ϖ u 0 hS hd (dvd_zero _) k).1
  have hne : ((k.factorial : O) * (ϖ ^ c1) ^ k) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hϖ))
  split_ifs with hk
  · subst hk; simpa using h
  · rw [zero_pow hk] at h
    exact (mul_eq_zero.mp h).resolve_left hne

theorem trunc_coef_zero (p e c1 d : ℕ) (ϖ u : O) (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0)
    (hd : e ≤ d * (p - 1)) (N : ℕ) : trunc (ϖ ^ c1) (coef p e c1 d ϖ u 0) (N + 1) = 1 := by
  rw [trunc, Finset.sum_eq_single 0]
  · simp [coef_zero_val p e c1 d ϖ u hS hϖ hd]
  · intro k _ hk
    simp [coef_zero_val p e c1 d ϖ u hS hϖ hd, hk]
  · intro h; simp at h

theorem pow_zero_eq (p e c1 d : ℕ) (ϖ u : O) (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0)
    (hd : e ≤ d * (p - 1)) : pow p e c1 d ϖ u 0 = 1 := by
  ext n
  refine sub_eq_zero.mp (hS.2.2.2.2.2 _ (fun N => ?_))
  have h := pow_coeff_congr p e c1 d ϖ u 0 hS n (N + 1)
  rw [trunc_coef_zero p e c1 d ϖ u hS hϖ hd] at h
  have h2 : ϖ ^ N ∣ (1 : Polynomial O).coeff n - PowerSeries.coeff n (pow p e c1 d ϖ u 0) :=
    (pow_dvd_pow ϖ (Nat.le_succ N)).trans h
  rw [← dvd_neg, neg_sub]
  convert h2 using 2
  rw [Polynomial.coeff_one, PowerSeries.coeff_one]

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation
open ChangeOfWeight.BinomialWeightLine

variable {G O : Type*} [CommGroup G] [CommRing O] {J : Type*} [Fintype J]

def kapVal (p e c1 d : ℕ) (ϖ u : O) (ε : J → G →* Oˣ) (ν0 δ : J → ℤ) (t : G) : PowerSeries O :=
  PowerSeries.C ((algChar ε ν0 t : Oˣ) : O) * pow p e c1 d ϖ u ((algChar ε δ t : Oˣ) - 1)

variable [IsDomain O] [CharZero O]

theorem kapVal_one (p e c1 d : ℕ) (ϖ u : O) (ε : J → G →* Oˣ) (ν0 δ : J → ℤ)
    (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0) (hd : e ≤ d * (p - 1)) :
    kapVal p e c1 d ϖ u ε ν0 δ 1 = 1 := by
  simp [kapVal, pow_zero_eq p e c1 d ϖ u hS hϖ hd]

theorem kapVal_mul (p e c1 d : ℕ) (ϖ u : O) (ε : J → G →* Oˣ) (ν0 δ : J → ℤ)
    (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0) (hd : e ≤ d * (p - 1))
    (hδ : ∀ t, ϖ ^ (c1 + 1 + d) ∣ ((algChar ε δ t : Oˣ) : O) - 1) (s t : G) :
    kapVal p e c1 d ϖ u ε ν0 δ (s * t) =
      kapVal p e c1 d ϖ u ε ν0 δ s * kapVal p e c1 d ϖ u ε ν0 δ t := by
  have h := pow_mul_pow p e c1 d ϖ u _ _ hS hϖ hd (hδ s) (hδ t)
  have e1 : ((algChar ε δ (s * t) : Oˣ) : O) - 1 =
      (((algChar ε δ s : Oˣ) : O) - 1) + (((algChar ε δ t : Oˣ) : O) - 1) +
        (((algChar ε δ s : Oˣ) : O) - 1) * (((algChar ε δ t : Oˣ) : O) - 1) := by
    rw [map_mul, Units.val_mul]; ring
  rw [kapVal, kapVal, kapVal, e1, ← h, map_mul, Units.val_mul, map_mul]
  ring

def kapBin (p e c1 d : ℕ) (ϖ u : O) (ε : J → G →* Oˣ) (ν0 δ : J → ℤ)
    (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0) (hd : e ≤ d * (p - 1))
    (hδ : ∀ t, ϖ ^ (c1 + 1 + d) ∣ ((algChar ε δ t : Oˣ) : O) - 1) : G →* (PowerSeries O)ˣ where
  toFun t := ⟨kapVal p e c1 d ϖ u ε ν0 δ t, kapVal p e c1 d ϖ u ε ν0 δ t⁻¹,
    by rw [← kapVal_mul p e c1 d ϖ u ε ν0 δ hS hϖ hd hδ, mul_inv_cancel,
      kapVal_one p e c1 d ϖ u ε ν0 δ hS hϖ hd],
    by rw [← kapVal_mul p e c1 d ϖ u ε ν0 δ hS hϖ hd hδ, inv_mul_cancel,
      kapVal_one p e c1 d ϖ u ε ν0 δ hS hϖ hd]⟩
  map_one' := Units.ext (kapVal_one p e c1 d ϖ u ε ν0 δ hS hϖ hd)
  map_mul' s t := Units.ext (kapVal_mul p e c1 d ϖ u ε ν0 δ hS hϖ hd hδ s t)

theorem kap_val (p e c1 d : ℕ) (ϖ u : O) (ε : J → G →* Oˣ) (ν0 δ : J → ℤ)
    (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0) (hd : e ≤ d * (p - 1))
    (hδ : ∀ t, ϖ ^ (c1 + 1 + d) ∣ ((algChar ε δ t : Oˣ) : O) - 1) (t : G) :
    ((kapBin p e c1 d ϖ u ε ν0 δ hS hϖ hd hδ t : (PowerSeries O)ˣ) : PowerSeries O) =
      kapVal p e c1 d ϖ u ε ν0 δ t := rfl

omit [IsDomain O] [CharZero O] in
theorem evalAt_C_mul (ϖ : O) (hC : AdicCompl ϖ) (a : O) (f : PowerSeries O) (y : O) :
    evalAt ϖ (PowerSeries.C a * f) y = a * evalAt ϖ f y := by
  refine sub_eq_zero.mp (hC.2 _ (fun N => ?_))
  have h1 := evalAt_spec ϖ hC (PowerSeries.C a * f) y N
  have h2 := dvd_mul_of_dvd_right (evalAt_spec ϖ hC f y N) a
  have e : (∑ n ∈ Finset.range N, PowerSeries.coeff n (PowerSeries.C a * f) * (ϖ * y) ^ n) =
      a * ∑ n ∈ Finset.range N, PowerSeries.coeff n f * (ϖ * y) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [PowerSeries.coeff_C_mul, mul_assoc]
  rw [e] at h1
  have := dvd_sub h2 h1
  convert this using 1
  ring

theorem kap_special (p e c1 d : ℕ) (ϖ u : O) (ε : J → G →* Oˣ) (ν0 δ : J → ℤ)
    (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0) (hd : e ≤ d * (p - 1)) (hc1 : 1 ≤ c1)
    (hδ : ∀ t, ϖ ^ (c1 + 1 + d) ∣ ((algChar ε δ t : Oˣ) : O) - 1) (t : G) (j : ℕ) :
    evalAt ϖ ((kapBin p e c1 d ϖ u ε ν0 δ hS hϖ hd hδ t : (PowerSeries O)ˣ) : PowerSeries O)
        (ϖ ^ (c1 - 1) * j) = ((algChar ε (ν0 + j • δ) t : Oˣ) : O) := by
  rw [kap_val, kapVal, evalAt_C_mul ϖ hS.2.2.2.2, evalAt_pow_nat p e c1 d ϖ u _ hS hd hc1 (hδ t) j,
    algChar_add, algChar_nsmul, Units.val_mul, Units.val_pow_eq_pow_val]
  congr 1
  ring

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
