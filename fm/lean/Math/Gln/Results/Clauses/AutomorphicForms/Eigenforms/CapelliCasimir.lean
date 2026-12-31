import Mathlib

set_option autoImplicit false

open Polynomial Finset

namespace MainClauses.ArithmeticGeometry.Eigen.CapelliCasimir

variable {A : Type} [Ring A] [Algebra ℂ A]

theorem coeff_step (d : ℂ) (x : A) (P : A[X]) (k : ℕ) :
    ((C (algebraMap ℂ A d) + C x * X) * P).coeff (k + 1) = d • P.coeff (k + 1) + x * P.coeff k := by
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul, Algebra.smul_def]

theorem coeff_step0 (d : ℂ) (x : A) (P : A[X]) :
    ((C (algebraMap ℂ A d) + C x * X) * P).coeff 0 = d • P.coeff 0 := by
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul_zero, Algebra.smul_def, mul_zero, add_zero]

theorem coeffs_prod (n : ℕ) (d : Fin n → ℂ) (x : Fin n → A) (P : A[X])
    (hP : P = (List.ofFn fun b => C (algebraMap ℂ A (d b)) + C (x b) * X).prod) :
    P.coeff 0 = (∏ c, d c) • (1 : A) ∧ P.coeff 1 = ∑ a, (∏ c, if c = a then 1 else d c) • x a ∧
      P.coeff 2 = ∑ a, ∑ b, if a < b then (∏ c, if c = a ∨ c = b then 1 else d c) • (x a * x b) else 0 := by
  induction n generalizing P with
  | zero => subst hP; simp [coeff_one]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun b => d b.succ) (fun b => x b.succ) _ rfl
    rw [List.ofFn_succ, List.prod_cons] at hP
    subst hP
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_step0, h0, Fin.prod_univ_succ, mul_smul]
    · rw [coeff_step _ _ _ 0, h0, h1]
      simp [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, smul_sum, mul_smul, add_comm]
    · rw [coeff_step _ _ _ 1, h1, h2]
      simp [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, smul_sum, mul_smul, mul_sum, add_comm]

theorem perm_two {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) (h : ∀ c, c ≠ a → c ≠ b → σ c = c) :
    σ = 1 ∨ σ = Equiv.swap a b := by
  have k : ∀ e, e = a ∨ e = b → σ e = a ∨ σ e = b := fun e he => by
    by_contra hc
    push Not at hc
    have := σ.injective (h _ hc.1 hc.2)
    rw [this] at hc
    tauto
  by_cases ha : σ a = a
  · left
    have hb : σ b = b := by
      rcases k b (Or.inr rfl) with e | e
      · have := σ.injective (e.trans ha.symm)
        rw [this]; exact ha
      · exact e
    ext1 c
    by_cases h1 : c = a
    · rw [h1]; exact ha
    by_cases h2 : c = b
    · rw [h2]; exact hb
    exact h c h1 h2
  · right
    have ha' : σ a = b := (k a (Or.inl rfl)).resolve_left ha
    have hb : σ b = a := by
      rcases k b (Or.inr rfl) with e | e
      · exact e
      · have := σ.injective (e.trans ha'.symm)
        rw [this] at ha'; exact absurd ha' ha
    ext1 c
    by_cases h1 : c = a
    · rw [h1, Equiv.swap_apply_left]; exact ha'
    by_cases h2 : c = b
    · rw [h2, Equiv.swap_apply_right]; exact hb
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact h c h1 h2

theorem weight_two {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (∏ c, if c = a ∨ c = b then 1 else if σ c = c then (1 : ℂ) else 0) = if σ = 1 ∨ σ = Equiv.swap a b then 1 else 0 := by
  split_ifs with h
  · refine prod_eq_one fun c _ => ?_
    split_ifs with h1 h2
    · rfl
    · rfl
    · exfalso
      push Not at h1
      rcases h with h | h
      · exact h2 (by simp [h])
      · exact h2 (by rw [h, Equiv.swap_apply_of_ne_of_ne h1.1 h1.2])
  · by_contra hc
    refine h (perm_two σ a b fun c h1 h2 => ?_)
    by_contra h3
    exact hc (prod_eq_zero (mem_univ c) (by simp [h1, h2, h3]))

theorem weight_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    (∏ c, if c = a then 1 else if σ c = c then (1 : ℂ) else 0) = if σ = 1 then 1 else 0 := by
  have := weight_two σ a a
  simpa [Equiv.swap_self, ← Equiv.Perm.one_def] using this

noncomputable def gen {n : ℕ} (B : Fin n → Fin n → A) : A[X] := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) •
  (List.ofFn fun b => C (algebraMap ℂ A (if σ b = b then 1 else 0)) + C (B (σ b) b) * X).prod

theorem gen_one {n : ℕ} (B : Fin n → Fin n → A) : (gen B).coeff 1 = ∑ a, B a a := by
  rw [gen, finsetSum_coeff, sum_eq_single 1]
  · rw [coeff_smul, (coeffs_prod n _ _ _ rfl).2.1]; simp
  · intro σ _ h
    rw [coeff_smul, (coeffs_prod n _ _ _ rfl).2.1]
    simp only [weight_one, ite_eq_right h, zero_smul, sum_const_zero, smul_zero]
  · simp

theorem gen_two {n : ℕ} (B : Fin n → Fin n → A) :
    (gen B).coeff 2 = ∑ a, ∑ b, if a < b then B a a * B b b - B b a * B a b else 0 := by
  rw [gen, finsetSum_coeff]
  simp only [coeff_smul, (coeffs_prod n _ _ _ rfl).2.2, weight_two, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : a < b
  · simp only [ite_eq_left h]
    have ne : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap a b := fun e => h.ne (Equiv.swap_eq_one_iff.1 e.symm)
    rw [Fintype.sum_eq_add 1 (Equiv.swap a b) ne]
    · simp [Equiv.Perm.sign_swap h.ne, sub_eq_add_neg]
    · intro σ hσ
      rw [ite_eq_right (by tauto), zero_smul, smul_zero]
  · simp only [ite_eq_right h, smul_zero, sum_const_zero]

theorem coeff_vanish {M : Type} [AddCommGroup M] [Module ℂ M] (L : A →ₗ[ℂ] M) (r : A[X])
    (h : ∀ t : ℂ, t ≠ 0 → L (r.eval (algebraMap ℂ A t)) = 0) (k : ℕ) : L (r.coeff k) = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro w
  have z : (∑ i ∈ range (r.natDegree + 1), monomial i (w (L (r.coeff i))) : ℂ[X]) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) (fun t ht => ?_) (Set.finite_singleton _).infinite_compl
    have := congrArg w (h t ht)
    rw [eval_eq_sum_range, map_sum, map_sum, map_zero] at this
    rw [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, ← this]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_monomial, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul, mul_comm]
  by_cases hk : k ∈ range (r.natDegree + 1)
  · have := congrArg (fun p => Polynomial.coeff p k) z
    simpa only [finsetSum_coeff, coeff_monomial, sum_ite_eq', ite_eq_left hk, coeff_zero] using this
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hk), map_zero, map_zero]

theorem newton (l : Multiset ℂ) (q : ℂ[X]) (hq : q = (l.map fun z => C (algebraMap ℂ ℂ 1) + C z * X).prod) :
    q.coeff 0 = 1 ∧ q.coeff 1 ^ 2 - 2 * q.coeff 2 = (l.map (· ^ 2)).sum := by
  induction l using Multiset.induction_on generalizing q with
  | empty => subst hq; simp [coeff_one]
  | cons z l ih =>
    obtain ⟨h0, h1⟩ := ih _ rfl
    rw [Multiset.map_cons, Multiset.prod_cons] at hq
    subst hq
    rw [coeff_step0, coeff_step _ _ _ 0, coeff_step _ _ _ 1, h0, Multiset.map_cons, Multiset.sum_cons, ← h1]
    simp only [one_smul, zero_add, true_and]
    ring

theorem sum_split {n : ℕ} (F : Fin n → Fin n → A) :
    ∑ a, ∑ b, F a b = ∑ a, F a a + ∑ a, ∑ b, if a < b then F a b + F b a else 0 := by
  have e : ∀ a b, F a b = (if a = b then F a b else 0) + ((if a < b then F a b else 0) + if b < a then F a b else 0) := fun a b => by
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have e' : ∀ a b, (if a < b then F a b + F b a else 0) = (if a < b then F a b else 0) + if a < b then F b a else 0 := fun a b => by
    split_ifs <;> simp
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => e a b]
  simp only [e', sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  congr 2
  exact sum_comm

theorem sum_roots {n : ℕ} (y : Fin n → A) :
    (∑ a, ∑ b, if a < b then y a - y b else 0) = ∑ a, (2 * (((n : ℂ) - 1) / 2 - a.val)) • y a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun a => y a.succ
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, this, ite_false, Fin.succ_pos, ite_true,
      Fin.not_lt_zero, zero_add, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, Fin.val_succ, Fin.val_zero]
    rw [sub_add, ← sum_sub_distrib, sub_eq_add_neg, ← sum_neg_distrib, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    · congr 1; push_cast; ring
    · refine sum_congr rfl fun a _ => ?_
      push_cast
      module

theorem sum_sq (n : ℕ) (x : ℂ) : ∑ a : Fin n, (x - a.val) ^ 2 = n * x ^ 2 - x * n * (n - 1) + (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; push_cast; ring

theorem casimir_eq {n : ℕ} (E : Fin n → Fin n → A)
    (hE : ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0))
    (B : Fin n → Fin n → A) (hB : ∀ a b, B a b = E a b + if a = b then algebraMap ℂ A (((n : ℂ) - 1) / 2 - b.val) else 0) :
    ∑ a, ∑ b, E a b * E b a = (gen B).coeff 1 * (gen B).coeff 1 - (2 : ℂ) • (gen B).coeff 2 - (((n : ℂ) ^ 3 - n) / 12) • (1 : A) := by
  have s : ((n : ℂ) ^ 3 - n) / 12 = ∑ a : Fin n, (((n : ℂ) - 1) / 2 - a.val) ^ 2 := by rw [sum_sq]; ring
  have t : ∀ a b : Fin n, (if a < b then E a b * E b a + E b a * E a b else 0) =
      (if a < b then B a a * B b b + B b b * B a a else 0) - (2 : ℂ) • (if a < b then B a a * B b b - B b a * B a b else 0)
        + if a < b then E a a - E b b else 0 := fun a b => by
    split_ifs with h
    · have h1 := hE a b b a
      have h2 := hE a a b b
      simp only [ite_true, ite_eq_right h.ne, ite_eq_right h.ne', sub_zero] at h1 h2
      rw [← h1]
      simp only [hB, ite_true, ite_eq_right h.ne, ite_eq_right h.ne', add_zero, Algebra.algebraMap_eq_smul_one, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_eq_zero.1 h2]
      module
    · simp
  have d : ∀ a : Fin n, B a a * B a a = E a a * E a a + (2 * (((n : ℂ) - 1) / 2 - a.val)) • E a a
      + (((n : ℂ) - 1) / 2 - a.val) ^ 2 • (1 : A) := fun a => by
    simp only [hB, ite_true, Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [gen_one, gen_two, sum_mul_sum, sum_split, sum_split fun a b => B a a * B b b, s, sum_smul]
  simp only [t, d, sum_add_distrib, sum_sub_distrib, ← smul_sum, sum_roots]
  abel

theorem gen_eval {n : ℕ} (E B : Fin n → Fin n → A)
    (hB : ∀ a b, B a b = E a b + if a = b then algebraMap ℂ A (((n : ℂ) - 1) / 2 - b.val) else 0) (t : ℂ) (ht : t ≠ 0) :
    (gen B).eval (algebraMap ℂ A t) = t ^ n • ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b =>
      E (σ b) b + if σ b = b then algebraMap ℂ A (t⁻¹ + ((n : ℂ) - 1) / 2 - b.val) else 0).prod := by
  let ev : A[X] →+* A := eval₂RingHom' (RingHom.id A) (algebraMap ℂ A t) fun a => (Algebra.commutes t a).symm
  have hev : ∀ p, ev p = p.eval (algebraMap ℂ A t) := fun _ => rfl
  rw [← hev, gen, map_sum, smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, smul_comm, map_list_prod]
  congr 1
  have := List.smul_prod ((List.finRange n).map fun b =>
      E (σ b) b + if σ b = b then algebraMap ℂ A (t⁻¹ + ((n : ℂ) - 1) / 2 - b.val) else 0) t
  rw [List.length_map, List.length_finRange] at this
  rw [this, List.ofFn_eq_map, List.map_map, List.map_map]
  congr 2
  funext b
  simp only [Function.comp, map_add ev, map_mul ev]
  simp only [hev, eval_C, eval_X, hB]
  rw [← Algebra.commutes, ← Algebra.smul_def]
  split_ifs
  · simp only [Algebra.algebraMap_eq_smul_one]
    match_scalars
    · field_simp; ring
    · ring
  · simp

theorem casimir_apply {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ} (E : Fin n → Fin n → Module.End ℂ W)
    (hE : ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0))
    (f : W) (l : Multiset ℂ) (hl : l.card = n)
    (h : ∀ u : ℂ, (∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b =>
      E (σ b) b + if σ b = b then algebraMap ℂ (Module.End ℂ W) (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod) f = (l.map (u + ·)).prod • f) :
    (∑ a, ∑ b, E a b * E b a) f = ((l.map (· ^ 2)).sum - ((n : ℂ) ^ 3 - n) / 12) • f := by
  obtain ⟨B, hB⟩ : ∃ B : Fin n → Fin n → Module.End ℂ W, ∀ a b,
    B a b = E a b + if a = b then algebraMap ℂ _ (((n : ℂ) - 1) / 2 - b.val) else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], q = (l.map fun z => C (algebraMap ℂ ℂ 1) + C z * X).prod := ⟨_, rfl⟩
  have k : ∀ k, (gen B).coeff k f = q.coeff k • f := fun k => by
    have := coeff_vanish (LinearMap.applyₗ (R := ℂ) (M₂ := W) f) (gen B - q.map (algebraMap ℂ (Module.End ℂ W))) (fun t ht => by
      have e : q.eval t = t ^ n * (l.map (t⁻¹ + ·)).prod := by
        rw [hq, eval_multiset_prod, ← hl, Multiset.map_map, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
        congr 2
        funext z
        simp only [Function.comp, eval_add, eval_mul, eval_C, eval_X, map_one, eval_one]
        field_simp
      rw [eval_sub, gen_eval E B hB t ht, eval_map, eval₂_at_apply, e, LinearMap.applyₗ_apply_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, h, Module.algebraMap_end_apply, mul_smul, sub_self]) k
    rwa [coeff_sub, coeff_map, LinearMap.applyₗ_apply_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
  rw [casimir_eq E hE B hB, ← (newton l q hq).2]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, k, map_smul, Module.End.one_apply]
  module

end MainClauses.ArithmeticGeometry.Eigen.CapelliCasimir
