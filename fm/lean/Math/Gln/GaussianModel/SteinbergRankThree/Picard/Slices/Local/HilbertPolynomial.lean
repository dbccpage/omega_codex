import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.PolynomialRanks
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Combinatorics.Nullstellensatz

namespace SteinbergRankThree.Picard
open Finset MvPolynomial

namespace Local

variable {σ : Type} {Q : MvPolynomial σ ℝ} (v w : σ →₀ ℤ)

private noncomputable def shift : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ := aeval fun j => X j + C (v j : ℝ)

private noncomputable def der : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ) := mkDerivation ℝ fun j => C (v j : ℝ)

@[local simp] private theorem shift_X (j) : shift v (X j) = X j + C (v j : ℝ) := aeval_X ..

@[local simp] private theorem der_X (j) : der v (X j) = C (v j : ℝ) := mkDerivation_X ..

private theorem eval_shift (a : σ → ℝ) : eval a (shift v Q) = eval (fun j => a j + v j) Q := by
  induction Q using induction_on <;> simp [*]

private theorem shift_add : shift (v + w) Q = shift v (shift w Q) := by
  induction Q using induction_on <;> simp [*, add_assoc]

private theorem der_shift : der v (shift w Q) = shift w (der v Q) := by
  induction Q using induction_on <;> simp [*]

private theorem degreeOf_shift (j) : (shift v Q).degreeOf j ≤ Q.degreeOf j := by
  classical
  rw [shift, aeval_def, eval₂_eq]
  refine (degreeOf_sum_le ..).trans <| Finset.sup_le fun m h => (degreeOf_C_mul_le ..).trans <| (degreeOf_prod_le ..).trans ?_
  calc _ ≤ ∑ i ∈ m.support, m i * if j = i then 1 else 0 := sum_le_sum fun i _ =>
        (degreeOf_pow_le ..).trans <| Nat.mul_le_mul_left _ <| (degreeOf_add_le ..).trans (by rw [degreeOf_C, degreeOf_X]; simp)
    _ ≤ m j := by simp only [mul_ite, mul_one, mul_zero, sum_ite_eq]; split <;> simp
    _ ≤ _ := monomial_le_degreeOf j h

private theorem der_eq_zero (h : shift v Q = Q) : der v Q = 0 := by
  refine MvPolynomial.funext fun a => ?_
  let f : MvPolynomial σ ℝ →ₐ[ℝ] Polynomial ℝ := aeval fun j => .C (a j) + .X * .C (v j : ℝ)
  have e (Q t) : (f Q).eval t = eval (fun j => a j + t * v j) Q := by
    induction Q using induction_on <;> simp_all [f]
  have d (Q) : (f Q).derivative.eval 0 = eval a (der v Q) := by
    induction Q using induction_on with
    | C => simp
    | add _ _ h k => simp [h, k]
    | mul_X Q j h => simp [h, e]; simp [f]; ring
  have c (k : ℕ) : eval (fun j => a j + k * v j) Q = eval a Q := by
    induction k with
    | zero => simp
    | succ k i => rw [← i]; conv_rhs => rw [← h, eval_shift]
                  simp [add_mul, add_assoc]
  have : f Q = .C (eval a Q) := Polynomial.eq_of_infinite_eval_eq _ _ <|
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℝ)) Nat.cast_injective fun k => by simp [e, c]
  simp [← d, this]

private theorem jet_monomial (s m) : jet s Q (monomial m 1) = s ^ m.degree * (m.prod fun _ k => (k.factorial : ℝ)) * Q.coeff m :=
  (basisMonomials σ ℝ).constr_basis ℝ _ m

private theorem jet_mul_X (s h j) : jet s Q (h * X j) = s * jet s (pderiv j Q) h := by
  classical
  suffices jet s Q ∘ₗ .mulRight ℝ (X j) = s • jet s (pderiv j Q) from congr($this h)
  refine (basisMonomials σ ℝ).ext fun m => ?_
  have : ((m + .single j 1).prod fun _ k => (k.factorial : ℝ)) = (m j + 1) * m.prod fun _ k => (k.factorial : ℝ) := by
    rw [← Finsupp.mul_prod_erase' _ j _ (by simp), ← Finsupp.mul_prod_erase' m j _ (by simp)]
    simp [Nat.factorial_succ, mul_assoc]
  simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulRight_apply, X, monomial_mul_monomial, mul_one, jet_monomial, this,
    LinearMap.smul_apply, coeff_pderiv, map_add, Finsupp.degree_single, smul_eq_mul]
  ring

private theorem jet_mul_along (s h) : jet s Q (h * along v) = s * jet s (der v Q) h := by
  classical
  let f : MvPolynomial σ ℝ →+ ℝ := .mk' (jet s · h) fun P Q =>
    congr($((basisMonomials σ ℝ).ext (f₁ := jet s (P + Q)) (f₂ := jet s P + jet s Q) fun m => by simp [jet_monomial, mul_add]) h)
  change _ = s * f _
  induction v using Finsupp.induction_linear with
  | zero => simp [show der (0 : σ →₀ ℤ) = 0 from derivation_ext (by simp)]
  | add v w a b => simp [show der (v + w) = der v + der w from derivation_ext (by simp), mul_add, a, b]
  | single j k =>
    have : der (.single j k) = k • pderiv j := derivation_ext fun i => by by_cases e : i = j <;> simp [e]
    rw [this, Derivation.smul_apply, along, Finsupp.linearCombination_single, mul_smul_comm, map_zsmul, map_zsmul, jet_mul_X, mul_smul_comm]; rfl

private theorem prod_mem {ι : Type} (d : ι → σ →₀ ℤ) (t : Finset ι) (h : ∑ I ∈ t.powerset, (-1 : ℝ) ^ #I • shift (∑ i ∈ I, d i) Q = 0) :
    ∏ i ∈ t, along (d i) ∈ ann Q := by
  classical
  induction t using Finset.induction generalizing Q with
  | empty =>
    obtain rfl : Q = 0 := by simpa [shift] using h
    intro s g
    exact congr($((basisMonomials σ ℝ).ext (f₁ := jet s 0) (f₂ := 0) fun m => by simp [jet_monomial]) _)
  | insert i t n ih =>
    intro s g
    rw [prod_insert n, mul_comm (along _), ← mul_assoc, jet_mul_along, ih, mul_zero]
    simp only [← der_shift, ← Derivation.map_smul, ← map_sum]
    refine der_eq_zero _ (sub_eq_zero.1 ?_).symm
    rw [← h, sum_powerset_insert n, sub_eq_add_neg, map_sum, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun I m => ?_)
    have : i ∉ I := fun k => n (mem_powerset.1 m k)
    simp [this, shift_add, pow_succ]

private theorem eq_zero_of_box (o : σ → ℤ) (h : ∀ a : σ → ℤ, (∀ j, o j ≤ a j ∧ a j ≤ o j + Q.degreeOf j) → eval (fun j => (a j : ℝ)) Q = 0) :
    Q = 0 := by
  classical
  obtain ⟨n, f, i, q, rfl⟩ := exists_fin_rename Q
  rw [eq_zero_of_eval_zero_at_prod_finset q fun j => (Icc (o (f j)) (o (f j) + q.degreeOf j)).image Int.cast, map_zero]
  · intro j; rw [card_image_of_injective _ Int.cast_injective, Int.card_Icc]; omega
  · intro x m
    simp only [mem_image, mem_Icc] at m
    choose a m e using m
    have := h (f.extend a o) fun j => by
      by_cases k : ∃ c, f c = j
      · obtain ⟨c, rfl⟩ := k; rw [i.extend_apply, degreeOf_rename_of_injective i]; exact m c
      · simp [Function.extend_apply' _ _ _ k]
    simpa [eval_rename, Function.comp_def, i.extend_apply, e] using this

theorem prod_mem_ann {n : ℕ} (d : Fin n → σ →₀ ℤ) (o : σ → ℤ)
    (h : ∀ a : σ → ℤ, (∀ j, o j ≤ a j ∧ a j ≤ o j + Q.degreeOf j) →
      ∑ I : Finset (Fin n), (-1) ^ #I * eval (fun j => ((a + ⇑(∑ i ∈ I, d i)) j : ℝ)) Q = 0) : ∏ i, along (d i) ∈ ann Q := by
  refine prod_mem d _ (eq_zero_of_box o fun a m => .trans (by simp [eval_shift]) (h a fun j => ⟨(m j).1, (m j).2.trans ?_⟩))
  gcongr
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun I _ => ?_)
  rw [← C_mul']; exact (degreeOf_C_mul_le ..).trans (degreeOf_shift _ j)

end Local

theorem Cox.Slice.exists_isPoly {Λ S : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S} (Y : C.Slice) : ∃ Q, Y.IsPoly Q := by
  obtain ⟨p, d, e⟩ := Y.regular.exists_poly fun j c => by simpa [Pi.single_apply] using C.net_mem j.1.isNet c
  refine ⟨rename Subtype.val p, fun j => ?_, fun a h => ?_⟩
  · split_ifs with m
    · exact (degreeOf_rename_of_injective Subtype.val_injective ⟨j, m⟩).trans_le (degreeOf_le_iff.2 fun k h => (d k h _).le)
    · refine degreeOf_le_iff.2 fun k h => ?_
      rw [support_rename_of_injective Subtype.val_injective, mem_image] at h
      obtain ⟨k, -, rfl⟩ := h
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simpa)).le
  · rw [rank, e _ fun j => Int.toNat_le.2 (h j).2, eval_rename]
    congr 2; ext j; exact congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg (h j).1)

end SteinbergRankThree.Picard
