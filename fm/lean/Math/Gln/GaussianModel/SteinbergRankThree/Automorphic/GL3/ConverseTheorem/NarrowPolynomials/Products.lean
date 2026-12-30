import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick

noncomputable section
namespace AutomorphicGLn.Converse.Narrow
open AutomorphicGLn.Statement MvPolynomial Finset ComplexConjugate

variable {k : Type} [Field k] {ι ι' μ : Type} {J K : ℕ} {T W A R : ℝ} {s : Finset ι} {g : ι → Poly k} {f : Poly k}

def IsLin (J : ℕ) (T : ℝ) (f : Poly k) : Prop := ∃ I u, (∀ n ∈ I, n.2 ≤ J) ∧ len I u ≤ T ∧ f = lin I u

open Classical in
theorem pderiv_lin (I : Finset (Power k)) (u : Power k → ℂ) (n) : pderiv n (lin I u) = C (if n ∈ I then u n else 0) := by
  simp [lin, pderiv_X, Pi.single_apply, apply_ite C]

theorem norm_deriv_prod_le [DecidableEq ι] (d : Derivation ℂ (Poly k) (Poly k)) (φ : Poly k →ₗ[ℂ] ℂ)
    (h : ∀ i ∈ s, ∃ a, ‖a‖ ≤ A ∧ d (g i) = C a) (hR : ∀ i ∈ s, ‖φ (∏ j ∈ s.erase i, g j)‖ ≤ R) :
    ‖φ (d (∏ i ∈ s, g i))‖ ≤ #s * A * R := by
  have (s : Finset ι) : d (∏ i ∈ s, g i) = ∑ i ∈ s, d (g i) * ∏ j ∈ s.erase i, g j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, erase_insert hi, d.leibniz, ih, smul_eq_mul, smul_eq_mul, add_comm, mul_comm, mul_sum]
      refine congrArg _ (sum_congr rfl fun j hj => ?_)
      rw [erase_insert_of_ne (by grind), prod_insert (by grind), mul_left_comm]
  rw [this, map_sum, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine norm_sum_le_of_le _ fun i hi => ?_
  obtain ⟨a, ha, e⟩ := h i hi
  rw [e, C_mul', map_smul]
  exact norm_mul_le_of_le ha (hR i hi)

theorem coeff_prod_le (hT : 0 ≤ T) (hW : K * T ≤ W) (hs : #s ≤ K) (h : ∀ i ∈ s, IsLin J T (g i)) (m) :
    ‖(∏ i ∈ s, g i).coeff m‖ ≤ W ^ #s := by
  classical
  have W0 : 0 ≤ W := le_trans (by positivity) hW
  induction s using Finset.strongInduction generalizing m with | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp only [prod_empty, coeff_one]; split_ifs <;> simp
  rcases m.support.eq_empty_or_nonempty with e | ⟨n, hn⟩
  · obtain ⟨I, u, -, -, e'⟩ := h i hi
    rw [Finsupp.support_eq_empty.1 e, show (∏ i ∈ s, g i).coeff 0 = constantCoeff (∏ i ∈ s, g i) from rfl,
      map_prod, prod_eq_zero hi (by simp [e', lin]), norm_zero]
    positivity
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hn)))
  have := norm_deriv_prod_le (s := s) (g := g) (A := T) (R := W ^ (#s - 1)) (pderiv n) (lcoeff ℂ m) (fun i hi => by
      obtain ⟨I, u, -, le, e⟩ := h i hi
      refine ⟨_, ?_, e ▸ pderiv_lin I u n⟩
      split_ifs with hn; exacts [(norm_le_len u hn).trans le, by simpa])
    fun i hi => card_erase_of_mem hi ▸ ih _ (erase_ssubset hi) (card_erase_le.trans hs) (fun j hj => h j (mem_of_mem_erase hj)) m
  rw [lcoeff_apply, coeff_pderiv, norm_mul] at this
  refine (le_mul_of_one_le_right (norm_nonneg _) (by norm_cast; omega)).trans (this.trans ?_)
  rw [← mul_pow_sub_one (card_ne_zero_of_mem hi)]
  gcongr; grw [hs, hW]

variable [NumberField k] [IsImaginaryQuadratic k]

theorem IsLin.isLin_conjPoly (h : IsLin J T f) : IsLin J T (conjPoly f) := by
  obtain ⟨I, u, hJ, hT, rfl⟩ := h
  exact ⟨I.map ⟨conjPower, conjPower_involutive.injective⟩, fun n => conj (u (conjPower n)), forall_mem_map.2 hJ,
    by simpa [len] using hT, by simp [lin]⟩

theorem normal_lin (I : Finset (Power k)) (u : Power k → ℂ) : normal (lin I u) = ∑ n ∈ I, C (u n) * (X n - C (drift n)) := by
  simp [lin, normal_C_mul]

theorem IsLin.exists_deriv (h : IsLin J T f) : ∃ d : Derivation ℂ (Poly k) (Poly k),
    (∀ b, normal (f * b) = normal f * normal b - normal (d b)) ∧
    (∀ b B, gauss (normal (f * b) * normal B) = gauss (normal b * normal (d B))) ∧
    ∀ f', IsLin J T f' → ∃ a, ‖a‖ ≤ J * T ^ 2 ∧ d f' = C a := by
  classical
  obtain ⟨I, u, hJ, hT, rfl⟩ := h
  obtain ⟨d, hd⟩ : ∃ d : Derivation ℂ (Poly k) (Poly k), ∀ b, d b = ∑ n ∈ I, C (u n) * (C ((n.2 : ℕ) : ℂ) * pderiv (conjPower n) b) :=
    ⟨∑ n ∈ I, u n • ((n.2 : ℕ) : ℂ) • pderiv (conjPower n), fun b => by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; simp only [C_mul']; rfl⟩
  refine ⟨d, fun b => ?_, fun b B => ?_, ?_⟩
  · simp only [lin, hd, sum_mul, map_sum, mul_assoc, normal_C_mul, normal_X_mul, normal_X, ← sum_sub_distrib, ← mul_sub]
  · simp only [lin, hd, sum_mul, mul_sum, map_sum, mul_assoc, normal_C_mul, gauss_C_mul, gauss_normal_X_mul, pderiv_normal,
      mul_left_comm (normal b) (C _)]
  rintro _ ⟨I', u', -, hT', rfl⟩
  let v (n) := if conjPower n ∈ I' then u' (conjPower n) else 0
  have le : len I v ≤ len I' u' := Real.sqrt_le_sqrt <| by
    rw [← sum_image (f := fun n => ‖if n ∈ I' then u' n else 0‖ ^ 2) (g := conjPower) conjPower_involutive.injective.injOn]
    simp only [apply_ite (‖·‖ ^ 2), norm_zero, zero_pow two_ne_zero, sum_ite_mem]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity
  refine ⟨∑ n ∈ I, u n * ((n.2 : ℕ) * v n), ?_, by simp only [hd, pderiv_lin, map_sum, map_mul, v]⟩
  have := len_nonneg I u
  have := len_nonneg I v
  calc _ ≤ ∑ n ∈ I, J * ‖u n * v n‖ := norm_sum_le_of_le _ fun n hn => by
        grw [mul_left_comm, norm_mul, Complex.norm_natCast, hJ n hn]
    _ ≤ _ := by grw [← mul_sum, sum_norm_mul_le_len, sq]; gcongr <;> linarith

theorem normal_prod_le (W1 : 1 ≤ W) (hW : K * (J * T ^ 2) ≤ W) (hs : #s ≤ K) (h : ∀ i ∈ s, IsLin J T (g i))
    (φ : μ → Poly k →ₗ[ℂ] ℂ) (one : ∀ m, ‖φ m 1‖ ≤ 1)
    (mul : ∀ i ∈ s, ∀ B R, (∀ m, ‖φ m B‖ ≤ R) → ∀ m, ‖φ m (normal (g i) * B)‖ ≤ W * R) (m) :
    ‖φ m (normal (∏ i ∈ s, g i))‖ ≤ (2 * W) ^ #s := by
  classical
  induction s using Finset.case_strong_induction_on generalizing m with
  | h₀ => simpa using one m
  | h₁ i s hi ih =>
    have hs : #s ≤ K := (card_le_card (subset_insert _ _)).trans hs
    rw [forall_mem_insert] at h mul
    have ih (t) (ht : t ⊆ s) := ih t ht ((card_le_card ht).trans hs) (fun j hj => h.2 j (ht hj)) fun j hj => mul.2 j (ht hj)
    obtain ⟨d, e, -, hd⟩ := h.1.exists_deriv
    have := norm_deriv_prod_le (R := (2 * W) ^ #s) d (φ m ∘ₗ normal) (fun j hj => hd _ (h.2 j hj))
      fun j _ => (ih _ (erase_subset j s) m).trans (pow_le_pow_right₀ (by linarith) card_erase_le)
    have le : #s * (J * T ^ 2) ≤ W := by grw [hs, hW]
    rw [LinearMap.comp_apply] at this
    grw [prod_insert hi, e, map_sub, norm_sub_le, this, mul.1 _ _ (ih s Subset.rfl), le, card_insert_of_notMem hi]
    exact le_of_eq (by ring)

theorem gauss_prod_le {t : Finset ι'} {g' : ι' → Poly k} (hW : K * (J * T ^ 2) ≤ W) (h : ∀ i ∈ s, IsLin J T (g i))
    (ht : #t ≤ K) (h' : ∀ i ∈ t, IsLin J T (g' i)) : ‖gauss (normal (∏ i ∈ s, g i) * normal (∏ i ∈ t, g' i))‖ ≤ W ^ #s := by
  classical
  have W0 : 0 ≤ W := le_trans (by positivity) hW
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    obtain ⟨d, -, e, -⟩ := (h' i hi).exists_deriv
    rw [mul_comm, ← mul_prod_erase _ _ hi, e]; simp
  | insert i s hi ih =>
    rw [forall_mem_insert] at h
    obtain ⟨d, -, e, hd⟩ := h.1.exists_deriv
    rw [prod_insert hi, e, card_insert_of_notMem hi, pow_succ']
    have := norm_deriv_prod_le (R := W ^ #s) d (gauss ∘ₗ LinearMap.mulLeft ℂ (normal (∏ i ∈ s, g i)) ∘ₗ normal)
      fun j hj => hd _ (h' j hj)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    grw [this fun j _ => ih h.2 (card_erase_le.trans ht) fun l hl => h' l (mem_of_mem_erase hl), ht, hW]

theorem coeff_normal_lin_mul_le {I : Finset (Power k)} {u : Power k → ℂ} {B : Poly k} (hT : len I u ≤ T)
    (h : ∀ m, ‖B.coeff m‖ ≤ R) (m) : ‖(normal (lin I u) * B).coeff m‖ ≤ #I * (T * (R + 1 * R)) := by
  classical
  rw [normal_lin, sum_mul, coeff_sum, ← nsmul_eq_mul, ← sum_const]
  refine norm_sum_le_of_le _ fun n hn => ?_
  rw [mul_assoc, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul']
  refine norm_mul_le_of_le ((norm_le_len u hn).trans hT) (norm_sub_le_of_le ?_ (norm_mul_le_of_le ?_ (h m)))
  · split_ifs; exacts [h _, by simpa using (norm_nonneg _).trans (h 0)]
  · unfold drift; split_ifs <;> simp

end AutomorphicGLn.Converse.Narrow
