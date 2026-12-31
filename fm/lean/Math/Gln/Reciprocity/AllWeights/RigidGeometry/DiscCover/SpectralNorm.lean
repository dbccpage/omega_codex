import Mathlib

noncomputable section

open Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.IntegralClosureNorm

theorem exists_abs {R : Type} [NormedCommRing R] [NormMulClass R] [NormOneClass R] [IsUltrametricDist R] [IsDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ v : AbsoluteValue K ℝ, (∀ x y, v (x + y) ≤ max (v x) (v y)) ∧ ∀ r, v (algebraMap R K r) = ‖r‖ := by
  let w : Valuation R NNReal := { nnnormHom with map_add_le_max' := IsUltrametricDist.nnnorm_add_le_max }
  have hw : ∀ r, w r = ‖r‖₊ := fun _ => rfl
  have hS : nonZeroDivisors R ≤ w.supp.primeCompl := fun r hr h => by
    have h' : w r = 0 := h
    rw [hw, nnnorm_eq_zero] at h'
    exact nonZeroDivisors.ne_zero hr h'
  let v := w.extendToLocalization hS K
  have add : ∀ x y, (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y) := fun x y => by
    exact_mod_cast v.map_add x y
  refine ⟨{ toFun := fun x => v x
            map_mul' := fun x y => by simp
            nonneg' := fun x => (v x).2
            eq_zero' := fun x => by simp
            add_le' := fun x y => (add x y).trans (max_le_add_of_nonneg (v x).2 (v y).2) }, add, fun r => ?_⟩
  change (v (algebraMap R K r) : ℝ) = _
  rw [Valuation.extendToLocalization_apply_map_apply, hw, coe_nnnorm]

theorem exists_bound {K L : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [Field L] [Algebra K L]
    [IsAlgClosure K L] (x : L) : ∃ C : ℝ, ∀ P : K[X], P.degree < (minpoly K x).natDegree →
      ∀ i < (minpoly K x).natDegree, ‖P.coeff i‖ ≤ C * spectralNorm K L (aeval x P) := by
  classical
  have := IsAlgClosure.isAlgClosed K (K := L)
  have alg : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  let N := spectralAlgNorm K L
  let v : (minpoly K x).rootSet L → L := Subtype.val
  have card : (Finset.univ : Finset ((minpoly K x).rootSet L)).card = (minpoly K x).natDegree :=
    card_rootSet_eq_natDegree (minpoly.irreducible alg.isIntegral).separable (IsAlgClosed.splits _)
  refine ⟨∑ i ∈ Finset.range (minpoly K x).natDegree, ∑ j, N ((Lagrange.basis Finset.univ v j).coeff i), fun P hP i hi => ?_⟩
  have e := Lagrange.eq_interpolate (s := Finset.univ) (v := v) (f := P.map (algebraMap K L)) Subtype.val_injective.injOn
    (by rw [card, degree_map]; exact hP)
  have e2 := congrArg (fun Q : L[X] => Q.coeff i) e
  simp only [Lagrange.interpolate_apply, coeff_map, finset_sum_coeff, coeff_C_mul] at e2
  have conj : ∀ j, N (eval (v j) (P.map (algebraMap K L))) = spectralNorm K L (aeval x P) := fun j => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' alg (aeval_eq_zero_of_mem_rootSet j.2)
    rw [eval_map_algebraMap, spectralNorm_eq_of_equiv σ, ← aeval_algHom_apply σ x P, hσ]
    rfl
  calc ‖P.coeff i‖ = N (algebraMap K L (P.coeff i)) := (spectralAlgNorm_extends _).symm
    _ ≤ ∑ j, N (eval (v j) (P.map (algebraMap K L)) * (Lagrange.basis Finset.univ v j).coeff i) := by
      rw [e2]
      exact Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ ≤ (∑ j, N ((Lagrange.basis Finset.univ v j).coeff i)) * spectralNorm K L (aeval x P) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => (map_mul_le_mul N _ _).trans_eq ?_
      rw [conj, mul_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (spectralNorm_nonneg _)
      exact Finset.single_le_sum (f := fun i => ∑ j, N ((Lagrange.basis Finset.univ v j).coeff i))
        (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg N _) (Finset.mem_range.2 hi)

theorem exists_norm {R : Type} [NormedCommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (K L : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsAlgClosure K L] (ext : ∀ r, ‖algebraMap R K r‖ = ‖r‖)
    (S : Type) [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L] :
    ∃ N : RingNorm S, (∀ f g, N (f + g) ≤ max (N f) (N g)) ∧ (∀ f n, N (f ^ n) = N f ^ n) ∧
    (∀ (r : R) f, N (r • f) = ‖r‖ * N f) ∧
    (∀ f, N f ≤ 1 ↔ ∃ P : R[X], P.Monic ∧ (∀ i, ‖P.coeff i‖ ≤ 1) ∧ aeval f P = 0) ∧
    ∀ f : S, ∃ (d : ℕ) (C : ℝ), ∀ y ∈ Algebra.adjoin R {f}, ∃ r : Fin d → R,
      y = ∑ i, r i • f ^ (i : ℕ) ∧ ∀ i, ‖r i‖ ≤ C * N y := by
  have inj := IsIntegralClosure.algebraMap_injective S R L
  have alg : ∀ x : L, IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic
  have int : ∀ f : S, IsIntegral R f := IsIntegralClosure.isIntegral R L
  have mp : ∀ f : S, minpoly K (algebraMap S L f) = (minpoly R f).map (algebraMap R K) := fun f => by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K (int f).algebraMap, minpoly.algebraMap_eq inj]
  have ev : ∀ (f : S) (P : R[X]), aeval (algebraMap S L f) (P.map (algebraMap R K)) = algebraMap S L (aeval f P) := fun f P => by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply]
  let N : RingNorm S :=
    { toFun := fun f => spectralAlgNorm K L (algebraMap S L f)
      map_zero' := by simp
      add_le' := fun f g => by rw [map_add]; exact map_add_le_add _ _ _
      neg' := fun f => by rw [map_neg, map_neg_eq_map]
      mul_le' := fun f g => by
        change spectralAlgNorm K L _ ≤ spectralAlgNorm K L _ * spectralAlgNorm K L _
        rw [map_mul]; exact map_mul_le_mul _ _ _
      eq_zero_of_map_eq_zero' := fun f h => inj (by
        rw [map_zero]; exact eq_zero_of_map_spectralNorm_eq_zero h (alg _)) }
  have hN : ∀ f, N f = spectralNorm K L (algebraMap S L f) := fun _ => rfl
  refine ⟨N, fun f g => ?_, fun f n => ?_, fun r f => ?_, fun f => ⟨fun h => ?_, ?_⟩, fun f => ?_⟩
  · rw [hN, hN, hN, map_add]; exact isNonarchimedean_spectralNorm _ _
  · rw [hN, hN, map_pow]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, pow_zero, spectralNorm_one]
    · exact isPowMul_spectralNorm _ hn
  · rw [hN, hN, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L,
      ← Algebra.smul_def, spectralNorm_smul _ (alg _), coe_nnnorm, ext]
  · rw [hN, spectralNorm, spectralValue_le_one_iff (minpoly.monic (alg _).isIntegral), mp] at h
    exact ⟨_, minpoly.monic (int f), fun i => by simpa only [coeff_map, ext] using h i, minpoly.aeval R f⟩
  · rintro ⟨P, hP, hc, h0⟩
    refine (norm_root_le_spectralValue (f := spectralAlgNorm K L) spectralAlgNorm_isPowMul isNonarchimedean_spectralNorm
      (hP.map (algebraMap R K)) (by rw [ev, h0, map_zero])).trans ?_
    rw [spectralValue_le_one_iff (hP.map _)]
    simpa only [coeff_map, ext] using hc
  · obtain ⟨C, hC⟩ := exists_bound (K := K) (algebraMap S L f)
    have mon := minpoly.monic (int f)
    rw [mp, mon.natDegree_map] at hC
    refine ⟨(minpoly R f).natDegree, C, fun y hy => ?_⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    have deg : (Q %ₘ minpoly R f).degree < (minpoly R f).natDegree :=
      (degree_modByMonic_lt Q mon).trans_eq (degree_eq_natDegree mon.ne_zero)
    have e : aeval f (Q %ₘ minpoly R f) = aeval f Q := minpoly.aeval_modByMonic_minpoly Q f
    have : Nontrivial S := (algebraMap S L).domain_nontrivial
    refine ⟨fun i => (Q %ₘ minpoly R f).coeff i, ?_, fun i => ?_⟩
    · change aeval f Q = _
      rw [← e, aeval_eq_sum_range' (natDegree_modByMonic_lt Q mon (minpoly.ne_one R f)), Finset.sum_range]
    · have := hC ((Q %ₘ minpoly R f).map (algebraMap R K)) (degree_map_le.trans_lt deg) i i.2
      rw [coeff_map, ext, ev, e] at this
      exact this

theorem norm_root_le {B : Type} [NormedCommRing B] [IsUltrametricDist B] (pow : ∀ (b : B) (n : ℕ), ‖b ^ n‖ = ‖b‖ ^ n)
    {P : B[X]} (hP : P.Monic) (hc : ∀ i, ‖P.coeff i‖ ≤ 1) {b : B} (h : P.eval b = 0) : ‖b‖ ≤ 1 := by
  by_contra lt
  replace lt := not_le.1 lt
  have pos : 0 < ‖b‖ := one_pos.trans lt
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at h
  have le : ‖b ^ P.natDegree‖ ≤ ‖b‖ ^ P.natDegree / ‖b‖ := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans ?_)
    rw [pow, le_div_iff₀ pos, ← pow_succ]
    exact pow_le_pow_right₀ lt.le (Finset.mem_range.1 hi)
  rw [pow] at le
  exact absurd le (not_le.2 (div_lt_self (pow_pos pos _) lt))

theorem completeSpace_of_surj {E F : Type} [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup F] (Φ : E →+ F)
    (cont : Continuous Φ) (C : ℝ) (h : ∀ y, ∃ r, Φ r = y ∧ ‖r‖ ≤ C * ‖y‖) : CompleteSpace F := by
  choose r hr le using h
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu => ?_
  obtain ⟨a, ha⟩ : Summable fun n => r (u n) := Summable.of_norm_bounded (hu.mul_left C) fun n => le _
  have := (ha.map Φ cont).tendsto_sum_nat
  exact ⟨Φ a, by simpa only [Function.comp, hr] using this⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.IntegralClosureNorm
