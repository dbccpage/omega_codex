import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial

theorem aeval_mem_of_relations {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A] (y : σ → A) (t : A) (M : ℕ)
    (h : ∀ i, ∃ G H : MvPolynomial σ K, G.totalDegree ≤ M ∧ H.totalDegree ≤ M ∧
      y i ^ (M + 1) = MvPolynomial.aeval y G + t * MvPolynomial.aeval y H)
    (N : Submodule K A) (ht : ∀ x ∈ N, t * x ∈ N)
    (hN : ∀ s : σ →₀ ℕ, (∀ i, s i ≤ M) → MvPolynomial.aeval y (MvPolynomial.monomial s (1 : K)) ∈ N)
    (P : MvPolynomial σ K) : MvPolynomial.aeval y P ∈ N := by
  classical
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  rw [P.as_sum, map_sum]
  refine sum_mem fun s hs => ?_
  rw [← mul_one (P.coeff s), ← smul_eq_mul, map_smul, map_smul]
  refine N.smul_mem _ ?_
  by_cases hM : ∀ i, s i ≤ M
  · exact hN s hM
  obtain ⟨i, hi⟩ := not_forall.1 hM
  obtain ⟨G, H, hG, hH, e⟩ := h i
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + Finsupp.single i (M + 1) :=
    ⟨s - Finsupp.single i (M + 1), (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
  have hd := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, hn] at hd
  have key (Q : MvPolynomial σ K) (hQ : Q.totalDegree ≤ M) :
      MvPolynomial.aeval y (MvPolynomial.monomial s' (1 : K)) * MvPolynomial.aeval y Q ∈ N := by
    rw [← map_mul]
    refine ih _ ?_ _ rfl
    have a := MvPolynomial.totalDegree_mul (MvPolynomial.monomial s' (1 : K)) Q
    have b : _ ≤ s'.sum fun _ e => e := MvPolynomial.totalDegree_monomial_le s' (1 : K)
    omega
  rw [MvPolynomial.monomial_add_single, map_mul, map_pow, MvPolynomial.aeval_X, e, mul_add, mul_left_comm]
  exact add_mem (key G hG) (ht _ (key H hH))

variable (ℓ : ℕ) [Fact ℓ.Prime] (g r : ℕ)

theorem lFiniteZero : LFiniteZero ℓ g r := by
  rintro C d δ G ⟨M, h⟩
  let e := Fintype.equivFin (Fin (r + 1) → Fin (M + 1))
  let f : Fin _ → C.level 0 := fun k => ⟨∏ i, C.y i ^ (e.symm k i : ℕ), prod_mem fun i _ => pow_mem (G.y_mem i) _⟩
  let N : Submodule Qbar C.A :=
    { carrier := {u | ∃ P : Fin _ → Qbar[X], ∑ k, aeval C.t (P k) * (f k : C.A) = u}
      add_mem' := by
        rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
        exact ⟨P + Q, by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨P, rfl⟩
        exact ⟨c • P, by simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum]⟩ }
  refine ⟨_, f, fun u hu => ?_⟩
  rw [G.level_zero, Algebra.adjoin_range_eq_range_aeval] at hu
  obtain ⟨P, rfl⟩ := hu
  refine aeval_mem_of_relations C.y C.t M h N ?_ (fun s hs => ?_) P
  · rintro _ ⟨P, rfl⟩
    exact ⟨fun k => X * P k, by simp only [map_mul, aeval_X, mul_assoc, Finset.mul_sum]⟩
  · refine ⟨Pi.single (e fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩) 1, ?_⟩
    rw [Finset.sum_eq_single (e fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩)
      (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, zero_mul]) (by simp),
      MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp [f]

end AbelianMotives.ClassicalResults₂.Curves
