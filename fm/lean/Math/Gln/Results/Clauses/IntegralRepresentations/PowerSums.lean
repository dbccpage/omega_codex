import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

namespace MainClauses.IntegralRep
open Polynomial

namespace APoly
variable {k : Type} [Field k]

theorem det_aeval [IsAlgClosed k] {n : ℕ} (A : Mat n k) (f : k[X]) : (aeval A f).det = (A.charpoly.roots.map f.eval).prod := by
  have hs := IsAlgClosed.splits A.charpoly
  have hn : A.charpoly.roots.card = n := by simp [← hs.natDegree_eq_card_roots]
  have hf := IsAlgClosed.splits f
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hf
    · simp [hn, Algebra.algebraMap_eq_smul_one]
    · have h : aeval A (X + C a) = -(Matrix.scalar (Fin n) (-a) - A) := by
        rw [map_add, aeval_X, aeval_C, map_neg, neg_sub, sub_neg_eq_add]; rfl
      have h' (z : k) : (X + C a).eval z = -1 * (-a - z) := by simp
      simp only [h, h']
      rw [Matrix.det_neg, ← Matrix.eval_charpoly, hs.eval_eq_prod_roots_of_monic A.charpoly_monic, Multiset.prod_map_mul]
      simp [hn]
  | one => simp
  | mul f g _ _ hf hg => simp [hf, hg, Multiset.prod_map_mul]

theorem roots_charpoly_pow [IsAlgClosed k] {n : ℕ} (A : Mat n k) (j : ℕ) : (A ^ j).charpoly.roots = A.charpoly.roots.map (· ^ j) := by
  rw [← roots_multiset_prod_X_sub_C (A.charpoly.roots.map (· ^ j))]
  congr 1
  refine Polynomial.funext fun x => ?_
  have h : Matrix.scalar (Fin n) x - A ^ j = aeval A (C x - X ^ j) := by rw [map_sub, aeval_C, aeval_X_pow]; rfl
  rw [Matrix.eval_charpoly, h, det_aeval]
  simp [eval_multiset_prod]

theorem int_of_rat [CharZero k] {P : k[X]} {Q : ℤ[X]} (hP : P.Monic) (hQ : (Q.map (Int.castRingHom k)).Monic)
    (hd : P ∣ Q.map (Int.castRingHom k)) (h : ∃ R : ℚ[X], P = R.map (algebraMap ℚ k)) : ∃ R : ℤ[X], P = R.map (Int.castRingHom k) := by
  obtain ⟨R, rfl⟩ := h
  have e : Int.castRingHom k = (algebraMap ℚ k).comp (algebraMap ℤ ℚ) := Subsingleton.elim _ _
  rw [e, ← Polynomial.map_map, map_dvd_map'] at hd
  obtain ⟨S, hS⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ (monic_of_injective (RingHom.injective_int _) hQ) hd
  rw [(monic_of_injective (algebraMap ℚ k).injective hP).leadingCoeff, C_1, mul_one] at hS
  exact ⟨S, by rw [e, ← Polynomial.map_map, hS]⟩

theorem map_int_rat [CharZero k] (Q : ℤ[X]) : Q.map (Int.castRingHom k) = (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ k) := by
  rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _

theorem rat_root [CharZero k] {e : ℕ} (he : 0 < e) (P : k[X]) (Q : ℚ[X]) (hP : P.Monic) (h : P ^ e = Q.map (algebraMap ℚ k)) :
    ∃ R : ℚ[X], P = R.map (algebraMap ℚ k) := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P Q with
  | _ n ih =>
  by_cases hu : IsUnit Q
  · have : IsUnit (P ^ e) := h ▸ hu.map (mapRingHom (algebraMap ℚ k))
    exact ⟨1, by simpa using hP.eq_one_of_isUnit ((isUnit_pow_iff he.ne').1 this)⟩
  obtain ⟨f, hm, hi, hd⟩ := exists_monic_irreducible_factor Q hu
  have hm' := hm.map (algebraMap ℚ k)
  obtain ⟨P', rfl⟩ : f.map (algebraMap ℚ k) ∣ P :=
    (hi.separable.map.squarefree.dvd_pow_iff_dvd he.ne').1 (h ▸ Polynomial.map_dvd _ hd)
  obtain ⟨Q', rfl⟩ : f ^ e ∣ Q := by
    rw [← map_dvd_map' (algebraMap ℚ k), ← h, Polynomial.map_pow, mul_pow]; exact dvd_mul_right _ _
  have hP' := hm'.of_mul_monic_left hP
  rw [mul_pow, Polynomial.map_mul, Polynomial.map_pow] at h
  rw [hm'.natDegree_mul hP', natDegree_map] at hn
  obtain ⟨R, rfl⟩ := ih _ (by have := hi.natDegree_pos; omega) P' Q' hP' (mul_left_cancel₀ (hm'.pow e).ne_zero h) rfl
  exact ⟨f * R, by simp⟩

theorem rat_factor [CharZero k] [IsAlgClosed k] {A B : k[X]} {Q : ℚ[X]} (hA : A.Monic) (h : A * B = Q.map (algebraMap ℚ k))
    (hc : ∀ a b, A.eval a = 0 → B.eval b = 0 → aeval b (minpoly ℚ a) ≠ 0) : ∃ R : ℚ[X], A = R.map (algebraMap ℚ k) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℚ[X], M.map (algebraMap ℚ k) = (A.roots.map fun a => (minpoly ℚ a).map (algebraMap ℚ k)).prod :=
    ⟨(A.roots.map (minpoly ℚ)).prod, by simp [Polynomial.map_multiset_prod]⟩
  have h₁ : A ∣ M.map (algebraMap ℚ k) := by
    rw [hM]
    refine ((IsAlgClosed.splits A).eq_prod_roots_of_monic hA).dvd.trans (Multiset.prod_dvd_prod_of_dvd _ _ fun a _ => ?_)
    simp [dvd_iff_isRoot]
  have h₂ : IsCoprime (M.map (algebraMap ℚ k)) B := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun b => not_and_or.1 fun ⟨hb, hb'⟩ => ?_
    rw [hM, coe_aeval_eq_eval, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at hb
    obtain ⟨a, ha, hab⟩ := hb
    exact hc a b (isRoot_of_mem_roots ha) hb' (by simpa using hab)
  refine ⟨normalize (EuclideanDomain.gcd Q M), ?_⟩
  rw [Polynomial.map_normalize, ← gcd_map, ← h]
  exact hA.normalize_eq_self.symm.trans (normalize_eq_normalize (EuclideanDomain.dvd_gcd (dvd_mul_right _ _) h₁)
    ((h₂.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _)).dvd_of_dvd_mul_right (EuclideanDomain.gcd_dvd_left _ _)))

theorem weight_eq {ℓ q w w' : ℕ} [Fact ℓ.Prime] {a b : PadicAlgCl ℓ} (hq : 2 ≤ q) (ha : IsWeilInteger q w a) (hb : IsWeilInteger q w' b)
    (h : aeval b (minpoly ℚ a) = 0) : w = w' := by
  have hi : IsIntegral ℚ a := ha.1.tower_top
  have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) h (minpoly.monic hi)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ a) (minpoly.degree_pos hi).ne'
  have hz : z ∈ (minpoly ℚ a).aroots ℂ := mem_aroots.2 ⟨minpoly.ne_zero hi, hz⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hq
  simpa using (Real.rpow_right_inj (by linarith) hq.ne').1 ((ha.2 z hz).symm.trans (hb.2 z (e ▸ hz)))

end APoly

theorem newton : St_newton := by
  classical
  intro k _ _ s t h
  have hf (f : k[X]) : (s.map f.eval).sum = (t.map f.eval).sum := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp [Multiset.sum_map_add, hf, hg]
    | monomial j c => simp [Multiset.sum_map_mul_left, h j]
  ext a
  let f : k[X] := ∏ b ∈ (s + t).toFinset.erase a, (X - C b)
  have h₀ (b : k) : f.eval b = 0 ↔ b ≠ a ∧ (b ∈ s ∨ b ∈ t) := by simp [f, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have := hf f
  rw [Multiset.sum_map_eq_nsmul_single a fun b h h' => (h₀ b).2 ⟨h, .inl h'⟩,
    Multiset.sum_map_eq_nsmul_single a fun b h h' => (h₀ b).2 ⟨h, .inr h'⟩] at this
  simpa [h₀] using this

theorem trace_pow : St_trace_pow := by
  intro k _ _ n A j
  rw [Matrix.trace_eq_sum_roots_charpoly, APoly.roots_charpoly_pow]

theorem APoly.sum_roots_prod {k k' I : Type} [Field k] [Field k'] [IsAlgClosed k'] [Fintype I] (φ : k →+* k') {d : I → ℕ}
    (A : ∀ i, Mat (d i) k) (m : ℕ) : (((∏ i, (A i).charpoly).map φ).roots.map (· ^ m)).sum = φ (∑ i, (A i ^ m).trace) := by
  rw [Polynomial.map_prod, roots_prod _ _ (monic_prod_of_monic _ _ fun i _ => (A i).charpoly_monic.map φ).ne_zero, Multiset.map_bind,
    Multiset.sum_bind, Finset.sum_map_val, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.charpoly_map, ← trace_pow k', ← Matrix.map_pow, AddMonoidHom.map_trace]

theorem charpoly_of_traces : St_charpoly_of_traces := by
  intro k I J _ _ _ _ d d' A B h
  let φ := algebraMap k (AlgebraicClosure k)
  apply map_injective φ φ.injective
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((monic_prod_of_monic Finset.univ _ fun i _ => (A i).charpoly_monic).map φ),
    (IsAlgClosed.splits _).eq_prod_roots_of_monic ((monic_prod_of_monic Finset.univ _ fun i _ => (B i).charpoly_monic).map φ)]
  congr 2
  exact newton _ _ _ fun m => by rw [APoly.sum_roots_prod, APoly.sum_roots_prod, h]

theorem int_root : St_int_root := fun _ _ _ P Q e hP he h =>
  APoly.int_of_rat (Q := Q) hP (h ▸ hP.pow e) (h ▸ dvd_pow_self P he.ne') (APoly.rat_root he P _ hP (h.trans (APoly.map_int_rat Q)))

theorem weight_part : St_weight_part := by
  intro ℓ _ I _ P w Q q hq hP h hw j
  have hm (s : Finset I) := monic_prod_of_monic s P fun i _ => hP i
  have e := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => w i = j) P).trans h
  refine APoly.int_of_rat (Q := Q) (hm _) (h ▸ hm _) ⟨_, e.symm⟩
    (APoly.rat_factor (hm _) (e.trans (APoly.map_int_rat Q)) fun a b ha hb hab => ?_)
  simp only [eval_prod, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨i, rfl, ha⟩ := ha
  obtain ⟨i', hi', hb⟩ := hb
  exact hi' (APoly.weight_eq hq (hw i a ((mem_roots (hP i).ne_zero).2 ha)) (hw i' b ((mem_roots (hP i').ne_zero).2 hb)) hab).symm

end MainClauses.IntegralRep
