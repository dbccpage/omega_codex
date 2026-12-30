import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.Central
open Polynomial

section ring
variable {A : Type} [Ring A]

theorem coeff_linear_prod (L : List A) : (L.map fun a => C a + X).prod.natDegree ≤ L.length ∧ (L.map fun a => C a + X).prod.coeff L.length = 1 ∧
    (X * (L.map fun a => C a + X).prod).coeff L.length = L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    refine ⟨natDegree_mul_le.trans ?_, ?_, ?_⟩
    · have : (C a + X : A[X]).natDegree ≤ 1 := natDegree_add_le_of_degree_le (by simp) natDegree_X_le
      omega
    · rw [add_mul, coeff_add, coeff_C_mul, coeff_X_mul, h₂, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h₁), mul_zero, zero_add]
    · rw [coeff_X_mul, add_mul, coeff_add, coeff_C_mul, h₂, h₃, mul_one]

variable {n : ℕ}

def entry (E : Fin n → Fin n → A) (r : Fin n → A) (a b : Fin n) : A[X] := C (E a b) + if a = b then X + C (r b) else 0

theorem natDegree_term (E : Fin n → Fin n → A) (r : Fin n → A) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ((List.finRange n).map fun b => entry E r (σ b) b).prod.natDegree + 2 ≤ n := by
  have h₁ := natDegree_list_prod_le ((List.finRange n).map fun b => entry E r (σ b) b)
  rw [List.map_map, ← Fin.sum_univ_def] at h₁
  have h₂ : ∑ b, (natDegree ∘ fun b => entry E r (σ b) b) b ≤ ∑ b, if σ b = b then 1 else 0 := Finset.sum_le_sum fun b _ => by
    by_cases h : σ b = b
    · simp only [Function.comp, entry, h, ite_true]
      exact natDegree_add_le_of_degree_le (by simp) (natDegree_add_le_of_degree_le natDegree_X_le (by simp))
    · simp [entry, h]
  have h₃ := Equiv.Perm.one_lt_card_support_of_ne_one hσ
  have h₄ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun b => σ b = b
  rw [← Finset.card_filter] at h₂
  have h₅ : σ.support = Finset.univ.filter fun b => ¬ σ b = b := rfl
  rw [← h₅, Finset.card_univ, Fintype.card_fin] at h₄
  omega

theorem coeff_column (E : Fin n → Fin n → A) (r : Fin n → A) :
    (X * ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => entry E r (σ b) b).prod).coeff n = ∑ b, (E b b + r b) := by
  rw [Finset.mul_sum, finsetSum_coeff, Finset.sum_eq_single 1]
  · have h := (coeff_linear_prod ((List.finRange n).map fun b => E b b + r b)).2.2
    rw [List.length_map, List.length_finRange, ← Fin.sum_univ_def, List.map_map] at h
    rw [← h]
    have e : (fun b => entry E r ((1 : Equiv.Perm (Fin n)) b) b) = (fun a => C a + X) ∘ fun b => E b b + r b := by
      funext b
      simp only [entry, Equiv.Perm.one_apply, ite_true, Function.comp, map_add]
      abel
    rw [e]
    simp
  · intro σ _ hσ
    have h := natDegree_term E r hσ
    rw [mul_smul_comm, coeff_smul, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by have := natDegree_X_le (R := A); omega)), smul_zero]
  · simp

variable [Algebra ℂ A]

def ev (u : ℂ) : A[X] →+* A := eval₂RingHom' (RingHom.id A) (algebraMap ℂ A u) fun a => (Algebra.commutes u a).symm

theorem ev_C (u : ℂ) (a : A) : ev u (C a) = a := eval₂_C _ _
theorem ev_X (u : ℂ) : ev u (X : A[X]) = algebraMap ℂ A u := eval₂_X _ _

theorem coeff_of_ev (f : A →ₗ[ℂ] ℂ) (P : A[X]) (Q : ℂ[X]) (h : ∀ u, f (ev u P) = Q.eval u) (i : ℕ) : f (P.coeff i) = Q.coeff i := by
  have e : ∑ k ∈ P.support, monomial k (f (P.coeff k)) = Q := Polynomial.funext fun u => by
    rw [← h, eval_finsetSum]
    change _ = f (eval₂ (RingHom.id A) (algebraMap ℂ A u) P)
    rw [eval₂_eq_sum, sum_def, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_monomial, RingHom.id_apply, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [← e, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h0
  · rfl
  · rw [notMem_support_iff.1 h0, map_zero]

end ring

variable {H : Type} {n : ℕ}

def RestrictsToLinearEnd (S : Submodule ℂ (H → ℂ)) (T : (H → ℂ) → H → ℂ) : Prop := ∃ T' : Module.End ℂ S, ∀ f : S, (T' f : H → ℂ) = T f

theorem RestrictsToLinearEnd.comb {S : Submodule ℂ (H → ℂ)} {T₁ T₂ : (H → ℂ) → H → ℂ} (h₁ : RestrictsToLinearEnd S T₁) (h₂ : RestrictsToLinearEnd S T₂) (a N : ℂ) : RestrictsToLinearEnd S fun f x => (T₁ f x - a * T₂ f x) / N := by
  obtain ⟨T, hT⟩ := h₁
  obtain ⟨T', hT'⟩ := h₂
  refine ⟨N⁻¹ • (T - a • T'), fun f => funext fun x => ?_⟩
  simp [hT, hT', div_eq_inv_mul]

theorem trace_of_column {S : Submodule ℂ (H → ℂ)} {E : Fin n → Fin n → (H → ℂ) → H → ℂ} (hE : ∀ a b, RestrictsToLinearEnd S (E a b)) (ρ : ℂ → Fin n → ℂ) (r : Fin n → ℂ)
    (hρ : ∀ u b, ρ u b = u + r b) (hr : ∑ b, r b = 0) {φ : H → ℂ} (hφ : φ ∈ S) (g : H) {l : Multiset ℂ} (hl : l.card = n)
    (h : ∀ u, ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * (List.finRange n).foldr (fun b f x => E (σ b) b f x + if σ b = b then ρ u b * f x else 0) φ g =
      (l.map (u + ·)).prod * φ g) : ∑ b, E b b φ g = l.sum * φ g := by
  choose T hT using hE
  let f : Module.End ℂ S →ₗ[ℂ] ℂ := (LinearMap.proj g).comp (S.subtype.comp (LinearMap.applyₗ ⟨φ, hφ⟩))
  have hf (a) : f a = (a ⟨φ, hφ⟩ : H → ℂ) g := rfl
  let r' : Fin n → Module.End ℂ S := fun b => algebraMap ℂ _ (r b)
  have fold (u : ℂ) (σ : Equiv.Perm (Fin n)) (L : List (Fin n)) : (ev u (L.map fun b => entry T r' (σ b) b).prod ⟨φ, hφ⟩ : H → ℂ) =
      L.foldr (fun b f x => E (σ b) b f x + if σ b = b then ρ u b * f x else 0) φ := by
    induction L with
    | nil => simp
    | cons b L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, List.foldr_cons, ← ih, Module.End.mul_apply]
      funext x
      by_cases hb : σ b = b
      · simp [entry, hb, ev_C, ev_X, hT, hρ, r', add_mul, Module.algebraMap_end_apply]
      · simp [entry, hb, ev_C, hT]
  obtain ⟨L, rfl⟩ := Quotient.exists_rep l
  have key := coeff_of_ev f (X * ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => entry T r' (σ b) b).prod)
    (X * (L.map fun a => C a + X).prod * C (φ g)) (fun u => by
      rw [map_mul, ev_X, ← Algebra.smul_def, map_smul, map_sum, map_sum, eval_mul, eval_mul, eval_X, eval_C, smul_eq_mul, mul_assoc]
      congr 1
      have e : eval u (L.map fun a => C a + X).prod = (Multiset.map (u + ·) ⟦L⟧).prod := by
        simp [eval_list_prod, Function.comp_def, add_comm]
      rw [e, ← h u]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_zsmul, map_zsmul, hf, fold, zsmul_eq_mul]) n
  have hn : L.length = n := hl
  rw [coeff_column, coeff_mul_C, map_sum] at key
  have h₃ := (coeff_linear_prod L).2.2
  rw [hn] at h₃
  rw [h₃] at key
  have e (b) : f (T b b + r' b) = E b b φ g + r b * φ g := by simp [hf, hT, r', Module.algebraMap_end_apply]
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hr, zero_mul, add_zero] at key
  simpa using key

theorem sum_rho (n : ℕ) : ∑ b : Fin n, (((n : ℂ) - 1) / 2 - b.val) = 0 := by
  have h (m : ℕ) : ∑ b ∈ Finset.range m, (b : ℂ) = m * (m - 1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun b => (b : ℂ)), h]
  simp
  ring

end MainClauses.AbelianCuspForms.Central
