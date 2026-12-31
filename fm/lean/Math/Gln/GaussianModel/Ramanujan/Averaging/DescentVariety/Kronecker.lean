import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.BinaryFormSplittingFactor

namespace RamanujanBound.Average

open Polynomial Finset Function

namespace Stage

variable {ι A D K : Type} [CommRing A] [CommRing D] [Algebra A D] [Field K]

theorem isIntegral_of_valuation {x : D}
    (h : ∀ (K : Type) [Field K] (O : ValuationSubring K) (ψ : D →+* K), (∀ a, ψ (algebraMap A D a) ∈ O) → ψ x ∈ O) : IsIntegral A x := by
  by_contra n
  let S : Submonoid D := Submonoid.map (aeval x) ⟨⟨{p : A[X] | p.Monic}, .mul⟩, monic_one⟩
  obtain ⟨p, _, -, d⟩ := Ideal.exists_le_prime_disjoint ⊥ S (Set.disjoint_left.2 fun _ z ⟨p, m, e⟩ => n ⟨p, m, e.trans z⟩)
  have : IsIntegrallyClosedIn (integralClosure A p.ResidueField).toSubring p.ResidueField :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A p.ResidueField) _)
  obtain ⟨O, l, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure A p.ResidueField).toSubring)
    (x := algebraMap D _ x) fun ⟨q, m, e⟩ => Set.disjoint_left.1 d
      (Ideal.algebraMap_residueField_eq_zero.1 ((aeval_algebraMap_apply ..).symm.trans e)) ⟨q, m, rfl⟩
  exact m (h _ O _ fun a => l (isIntegral_algebraMap (x := a)))

theorem mem_of_lin (O : ValuationSubring K) {x : Fin 2 → K} {p : K[X]} (h : ∀ d, (lin x * p).coeff d ∈ O) (σ d) : x σ * p.coeff d ∈ O := by
  have step (d) : x 1 * p.coeff d ∈ O ↔ x 0 * p.coeff (d + 1) ∈ O :=
    have := coeff_lin_succ x p d ▸ h (d + 1)
    ⟨fun m => (add_mem_cancel_left m).1 this, fun m => (add_mem_cancel_right m).1 this⟩
  have le {a b c} (l : O.valuation a ≤ O.valuation b) (m : b * c ∈ O) : a * c ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul] at m ⊢
    exact le_trans (by gcongr) m
  obtain ⟨τ, l⟩ := Finite.exists_max fun σ => O.valuation (x σ)
  refine le (l σ) ?_
  obtain rfl | rfl : τ = 0 ∨ τ = 1 := by omega
  · induction d with
    | zero => exact coeff_lin_zero x p ▸ h 0
    | succ d ih => exact (step d).1 (le (l 1) ih)
  · exact Nat.decreasingInduction' (P := fun d => x 1 * p.coeff d ∈ O) (fun d _ _ m => (step d).2 (le (l 0) m)) (d.le_add_right (p.natDegree + 1))
      (by simp [p.coeff_eq_zero_of_natDegree_lt (n := d + (p.natDegree + 1)) (by omega)])

theorem isIntegral_monomial (T : Finset ι) (x : ι → Fin 2 → D) (h : ∀ d, (∏ i ∈ T, lin (x i)).coeff d ∈ Set.range (algebraMap A D))
    (σ : ι → Fin 2) : IsIntegral A (∏ i ∈ T, x i (σ i)) := isIntegral_of_valuation fun K _ O ψ m => by
  have key (y : ι → Fin 2 → K) (c) (h : ∀ d, c * (∏ i ∈ T, lin (y i)).coeff d ∈ O) : c * ∏ i ∈ T, y i (σ i) ∈ O := by
    clear * - h
    induction T using Finset.cons_induction generalizing c with
    | empty => simpa using h 0
    | cons i T _ ih =>
      rw [prod_cons, mul_left_comm, ← mul_assoc]
      refine ih _ fun d => ?_
      rw [mul_assoc, ← coeff_C_mul]
      exact mem_of_lin O (fun d => by simpa only [mul_left_comm _ (C c), coeff_C_mul, prod_cons] using h d) ..
  simpa using key (fun i σ => ψ (x i σ)) 1 fun d => by
    obtain ⟨a, e⟩ := h d
    simpa only [e, ← coeff_map, Polynomial.map_prod, map_lin, one_mul] using m a

section
variable {k κ : Type} [Field k] [Finite ι] (e : κ ≃ ι) {s : ι → MvPolynomial κ k}
  (h : ∀ i : κ, IsIntegral (Algebra.adjoin k (.range s)) (MvPolynomial.X (R := k) i))
include h

omit [Finite ι] in
theorem isIntegral_of_X : Algebra.IsIntegral (Algebra.adjoin k (.range s)) (MvPolynomial κ k) :=
  ⟨fun p => p.induction_on (fun c => (isIntegral_algebraMap (x := c)).tower_top) (fun _ _ => .add) fun _ i a => a.mul (h i)⟩

include e

theorem independent_of_integral : AlgebraicIndependent k s :=
  have := isIntegral_of_X h
  (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k s (by simp [Cardinal.mk_congr e])).1

theorem independent_iff [Algebra k K] (t : κ → K) : AlgebraicIndependent k (fun i => (s i).aeval t) ↔ AlgebraicIndependent k t := by
  have := isIntegral_of_X h
  refine ⟨fun i => (RingHom.injective_iff_ker_eq_bot _).2 <| Ideal.eq_bot_of_under_eq_bot (R := Algebra.adjoin k (.range s)) <| le_bot_iff.1 ?_,
    (independent_of_integral e h).map'⟩
  rintro ⟨p, m⟩ (z : p.aeval t = 0)
  obtain ⟨q, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k s).le m
  obtain rfl := i.eq_zero_of_aeval_eq_zero q ((MvPolynomial.comp_aeval_apply ..).symm.trans z)
  exact Subtype.ext (map_zero _)

end

end Stage

open Cardinal in
theorem exists_arcs (k : Type) [Field k] [Countable k] : ∃ a : ℕ → PowerSeries k, AlgebraicIndependent k a ∧ ∀ i, (a i).constantCoeff = 0 := by
  obtain ⟨s, h⟩ := exists_isTranscendenceBasis k (PowerSeries k)
  have : Infinite s := not_finite_iff_infinite.1 fun _ => by
    have := h.isAlgebraic
    have c : #(Algebra.adjoin k (.range (Subtype.val : s → _))) ≤ ℵ₀ :=
      (mk_congr h.1.aevalEquiv.toEquiv).ge.trans (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
    have l : #(ℕ → k) ≤ ℵ₀ := (mk_le_of_surjective (f := fun (p : PowerSeries k) n => p.coeff n) fun f => ⟨.mk f, by simp⟩).trans
      ((Algebra.IsAlgebraic.cardinalMk_le_max _ _).trans (max_le c le_rfl))
    rw [← power_def, mk_nat] at l
    exact (cantor' ℵ₀ (one_lt_iff_nontrivial.2 (inferInstance : Nontrivial k))).not_ge l
  let a := Infinite.natEmbedding s
  refine ⟨_, (h.1.comp a a.injective).polynomial_aeval_of_transcendental (f := fun i => X - C (a i).1.constantCoeff) fun i =>
    Polynomial.transcendental _ (by simp) (by simp), by simp⟩

end RamanujanBound.Average
