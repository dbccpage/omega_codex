import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.QuotientsOfIntegers

noncomputable section

open Real Finset NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth

namespace FontaineMazurTheory.DeRham.Integral.Poles

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable (ℓ) in
def toBar : ℤ_[ℓ] →+* AlgebraicClosure ℚ_[ℓ] := (algebraMap ℚ_[ℓ] _).comp PadicInt.Coe.ringHom

theorem toBar_injective : Function.Injective (toBar ℓ) :=
  (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).injective.comp Subtype.val_injective

open Polynomial in
theorem exists_eigenvalues (A : Matrix n n ℤ_[ℓ]) : ∃ α : n → AlgebraicClosure ℚ_[ℓ],
    A.charpoly.map (toBar ℓ) = ∏ i, (X - C (α i)) ∧ ∀ j, toBar ℓ (A ^ j).trace = ∑ i, α i ^ j := by
  obtain ⟨α, h⟩ := Eigenvalues.exists_charpoly_eq_prod ((toBar ℓ).mapMatrix A)
  refine ⟨α, (A.charpoly_map _).symm.trans h, fun j => ?_⟩
  rw [← Eigenvalues.trace_pow h, ← map_pow]
  exact AddMonoidHom.map_trace ..

theorem coeff_mul_eq (A : Matrix n n ℤ_[ℓ]) {k : ℕ} (le : k ≤ Fintype.card n) :
    A.charpoly.coeff (Fintype.card n - k) * k =
      -∑ a ∈ antidiagonal k with a.1 < k, A.charpoly.coeff (Fintype.card n - a.1) * (A ^ a.2).trace := by
  obtain ⟨α, poly, trace⟩ := exists_eigenvalues A
  have coeff (k) (le : k ≤ Fintype.card n) : toBar ℓ (A.charpoly.coeff (Fintype.card n - k)) =
      (-1) ^ k * MvPolynomial.aeval α (MvPolynomial.esymm n ℤ k) := by
    have := Multiset.prod_X_sub_C_coeff (univ.val.map α) (k := Fintype.card n - k) (by simp)
    rw [Multiset.map_map, ← MvPolynomial.aeval_esymm_eq_multiset_esymm n ℤ] at this
    simpa [← Polynomial.coeff_map, poly, Nat.sub_sub_self le] using this
  have := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum n ℤ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum,
    MvPolynomial.aeval_X] at this
  apply toBar_injective
  rw [map_mul, coeff k le, map_natCast, mul_right_comm, mul_assoc, this, ← mul_assoc, ← pow_add,
    Odd.neg_one_pow ⟨k, by ring⟩, neg_one_mul, map_neg, map_sum, neg_inj]
  exact sum_congr rfl fun a ha => by rw [map_mul, coeff _ ((mem_filter.1 ha).2.le.trans le), trace]

variable {E : Type} [Field E] [NumberField E] (ι : 𝓞 E →+* ℤ_[ℓ])

def Heights (good : ℕ → Prop) (t : ℕ → ℕ → ℤ_[ℓ]) (a : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ (q j : ℕ) (x : ℝ), good q → 1 ≤ x → j * log q ≤ x →
    IsQuotient ι (t q j) (C * x ^ a) (C * x ^ a)

namespace Heights

variable {ι} {good : ℕ → Prop} {t t' : ℕ → ℕ → ℤ_[ℓ]} {a a' : ℝ}

theorem mono (h : Heights ι good t a) (le : a ≤ a') : Heights ι good t a' :=
  let ⟨C, hC, h⟩ := h; ⟨C, hC, fun q j x g one l => (h q j x g one l).enlarge (by gcongr)⟩

theorem congr (h : Heights ι good t a) (eq : ∀ q j, good q → t' q j = t q j) : Heights ι good t' a :=
  let ⟨C, hC, h⟩ := h; ⟨C, hC, fun q j x g => eq q j g ▸ h q j x g⟩

theorem neg (h : Heights ι good t a) : Heights ι good (fun q j => -t q j) a :=
  let ⟨C, hC, h⟩ := h; ⟨C, hC, fun q j x g one l => (h q j x g one l).neg⟩

theorem mul (h : Heights ι good t a) (h' : Heights ι good t' a) : Heights ι good (fun q j => t q j * t' q j) a :=
  let ⟨C, hC, h⟩ := h; let ⟨C', hC', h'⟩ := h'
  ⟨C + C', by positivity, fun q j x g one l => ((h q j x g one l).mul (h' q j x g one l)).enlarge (by linarith)⟩

theorem div (h : Heights ι good (fun q j => t q j * t' q j) a) (h' : Heights ι good t' a)
    (ne : ∀ q j, good q → t' q j ≠ 0) : Heights ι good t a :=
  let ⟨C, hC, h⟩ := h; let ⟨C', hC', h'⟩ := h'
  ⟨C + C', by positivity, fun q j x g one l =>
    ((h q j x g one l).div (h' q j x g one l) (ne q j g)).enlarge (by linarith)⟩

theorem comp_mul (h : Heights ι good t a) (k : ℕ) : Heights ι good (fun q j => t q (j * k)) a := by
  obtain ⟨C, hC, h⟩ := h
  have := k.cast_nonneg (α := ℝ)
  refine ⟨C * (k + 1) ^ a, by positivity, fun q j x g one l =>
    (h q _ ((k + 1) * x) g (by nlinarith) (by push_cast; nlinarith)).enlarge ?_⟩
  rw [mul_rpow (by positivity) (by positivity), mul_assoc]

variable (ha : 1 ≤ a)
include ha

theorem add (h : Heights ι good t a) (h' : Heights ι good t' a) : Heights ι good (fun q j => t q j + t' q j) a :=
  let ⟨C, hC, h⟩ := h; let ⟨C', hC', h'⟩ := h'
  ⟨C + C' + 1, by positivity, fun q j x g one l => ((h q j x g one l).add (h' q j x g one l)).enlarge
    (by linarith [self_le_rpow_of_one_le one ha])⟩

theorem natCast (k : ℕ) : Heights ι good (fun _ _ => k) a :=
  ⟨log k, by positivity, fun q j x _ one _ => map_natCast ι k ▸ (isQuotient_map (houseLE_natCast k)).mono
    (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_rpow one (by linarith)))⟩

theorem prime_pow (w : ℕ) : Heights ι good (fun q j => q ^ (j * w)) a :=
  comp_mul (t := fun q j => q ^ j) ⟨1, zero_le_one, fun q j x _ one l => by
    simpa using (isQuotient_map (ι := ι) (houseLE_pow (houseLE_natCast q) j)).mono (u' := x ^ a) (by positivity)
      (l.trans (self_le_rpow_of_one_le one ha))⟩ w

theorem sum {κ : Type} {s : Finset κ} {t : κ → ℕ → ℕ → ℤ_[ℓ]} (h : ∀ i ∈ s, Heights ι good (t i) a) :
    Heights ι good (fun q j => ∑ i ∈ s, t i q j) a :=
  (sum_induction t (Heights ι good · a) (fun _ _ => add ha) ((natCast ha 0).congr (by simp)) h).congr (by simp)

theorem inv {Γ : Type} [Group Γ] (ρ : Γ →* Matrix n n ℤ_[ℓ]) {φ : ℕ → Γ}
    (h : Heights ι good (fun q j => (ρ (φ q ^ j)).trace) a) :
    Heights ι good (fun q j => (ρ ((φ q)⁻¹ ^ j)).trace) a := by
  have powers (k) : Heights ι good (fun q j => (ρ (φ q ^ j) ^ k).trace) a :=
    (h.comp_mul k).congr (by simp [pow_mul])
  have key (k) (le : k ≤ Fintype.card n) :
      Heights ι good (fun q j => (ρ (φ q ^ j)).charpoly.coeff (Fintype.card n - k)) a := by
    induction k using Nat.strong_induction_on with | _ k ih =>
    obtain rfl | ne := eq_or_ne k 0
    · exact (natCast ha 1).congr fun q j _ => by simpa using (ρ (φ q ^ j)).charpoly_monic.coeff_natDegree
    refine div ?_ (natCast ha k) fun _ _ _ => mod_cast ne
    simp only [coeff_mul_eq _ le]
    exact neg (sum ha fun i hi => (ih _ (mem_filter.1 hi).2 ((mem_filter.1 hi).2.le.trans le)).mul (powers _))
  have coeff (k) (le : k ≤ Fintype.card n) : Heights ι good (fun q j => (ρ (φ q ^ j)).charpoly.coeff k) a := by
    simpa only [Nat.sub_sub_self le] using key _ (Nat.sub_le _ k)
  refine div ((sum ha fun k hk => (coeff (k + 1) (mem_range.1 hk)).mul (powers k)).neg.congr fun q j _ => ?_)
    (coeff 0 (Nat.zero_le _)) fun q j _ zero => ?_
  · rw [inv_pow]
    generalize φ q ^ j = g
    have := congrArg (fun A => (A * ρ g⁻¹).trace) (ρ g).aeval_self_charpoly
    simp only [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, sum_range_succ', add_mul, sum_mul,
      smul_mul_assoc, pow_succ, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, pow_zero, one_mul,
      Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, zero_mul, Matrix.trace_zero] at this
    linear_combination this
  · refine ((Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit (φ q ^ j)).map ρ)).ne_zero ?_
    rw [Matrix.det_eq_sign_charpoly_coeff, zero, mul_zero]

end Heights

end FontaineMazurTheory.DeRham.Integral.Poles
