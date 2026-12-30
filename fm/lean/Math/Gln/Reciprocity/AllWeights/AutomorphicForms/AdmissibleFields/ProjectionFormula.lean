import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.AutomorphicSystems

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped ComplexConjugate

namespace ReciprocityAllWeights.Setting.Within

variable {S : Setting} {𝒜 : ∀ (K : Type) [Field K] [NumberField K], Prop} (L : S.Within 𝒜) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
include L

theorem char_eq_iff {v : Place F} {p : ℕ} : S.char v = p ↔ p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
  refine ⟨fun e => e ▸ ⟨(L.field F).prime v, (L.field F).char_mem v⟩, fun ⟨hp, mem⟩ => by_contra fun ne => v.isPrime.ne_top ?_⟩
  obtain ⟨a, b, e⟩ := (((Nat.coprime_primes ((L.field F).prime v) hp).2 ne).cast (R := 𝓞 F))
  exact (Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ ((L.field F).char_mem v)) (Ideal.mul_mem_left _ _ mem))

theorem char_under [Algebra F K] (w : Place K) : S.char (w.under (𝓞 F)) = S.char w := 
  L.char_eq_iff.2 ⟨(L.field K).prime w, by
    change _ ∈ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K))
    rw [Ideal.mem_comap, map_natCast]; exact (L.field K).char_mem w⟩

theorem tendsto_char : Tendsto (fun v : Place F => S.char v) cofinite cofinite := 
  .cofinite_of_finite_preimage_singleton fun p => (S.above F p).finite_toSet.subset fun _ h => (L.field F).mem_above.2 h

theorem eventually_above {P : Place F → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ p in cofinite, ∀ v, S.char v = p → P v := 
  have _ := L
  ((eventually_cofinite.1 h).image fun v => S.char v).eventually_cofinite_notMem.mono fun _ k v e => by_contra fun no => k ⟨v, no, e⟩

theorem mem_degreeOne {v : Place F} {p : ℕ} : v ∈ S.degreeOne F p ↔ S.char v = p ∧ residueDegree v = 1 := by
  rw [degreeOne, Finset.mem_filter, (L.field F).mem_above]

omit L in
theorem residueDegree_pos (v : Place F) : 0 < residueDegree v := 
  have := v.isPrime
  Ideal.inertiaDeg_pos _ _

omit L in
theorem residueDegree_tower [Algebra F K] (w : Place K) : residueDegree w = residueDegree (w.under (𝓞 F)) * w.asIdeal.inertiaDeg (𝓞 F) := 
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  Ideal.inertiaDeg_tower ..

omit L in
theorem ramifiedPrimes_mono [Algebra F K] : ramifiedPrimes F ⊆ ramifiedPrimes K := 
  Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr F K)) (Int.natAbs_ne_zero.2 (discr_ne_zero K))

omit L in
theorem ramificationIdx_tower [Algebra F K] (w : Place K) :
    w.asIdeal.ramificationIdx ℤ = (w.under (𝓞 F)).asIdeal.ramificationIdx ℤ * w.asIdeal.ramificationIdx (𝓞 F) :=
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  Ideal.ramificationIdx_tower ..

theorem notMem_ramifiedPrimes_iff {p : ℕ} : p ∉ ramifiedPrimes F ↔ ∀ v : Place F, S.char v = p → v.asIdeal.ramificationIdx ℤ = 1 := by
  by_cases hp : p.Prime
  swap
  · exact iff_of_true (fun mem => hp (Nat.prime_of_mem_primeFactors mem)) fun v e => absurd (e ▸ (L.field F).prime v) hp
  rw [ramifiedPrimes, Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero F)), and_iff_right hp, ← Int.natCast_dvd,
    not_dvd_discr_iff_forall_mem F (𝓞 F) (Nat.prime_iff_prime_int.1 hp)]
  refine ⟨fun h v e => ?_, fun h P _ mem => ?_⟩
  · have := v.isPrime
    have := h v.asIdeal this (mod_cast (L.char_eq_iff.1 e).2)
    exact Ideal.ramificationIdx_eq_one ..
  · have mem : (p : 𝓞 F) ∈ P := mod_cast mem
    exact Algebra.isUnramifiedAt_iff_of_isDedekindDomain.2
      (h ⟨P, ‹_›, fun e => by simp [e, hp.ne_zero] at mem⟩ (L.char_eq_iff.2 ⟨hp, mem⟩))

theorem ramificationIdx_eq_one [Algebra F K] {w : Place K} (good : S.char w ∉ ramifiedPrimes K) : w.asIdeal.ramificationIdx (𝓞 F) = 1 := 
  Nat.eq_one_of_mul_eq_one_left ((ramificationIdx_tower w).symm.trans (L.notMem_ramifiedPrimes_iff.1 good w rfl))

theorem notMem_ramifiedPrimes [Algebra F K] {p : ℕ} (good : p ∉ ramifiedPrimes F)
    (h : ∀ w : Place K, S.char w = p → w.asIdeal.ramificationIdx (𝓞 F) = 1) : p ∉ ramifiedPrimes K := 
  L.notMem_ramifiedPrimes_iff.2 fun w e => by
    rw [ramificationIdx_tower (F := F), h w e, L.notMem_ramifiedPrimes_iff.1 good _ ((L.char_under w).trans e)]

theorem inducedTrace_baseChange [Algebra F K] (Z : System F) (p : ℕ) :
    S.inducedTrace (traces (baseChange K Z)) p = S.inducedTrace (fun v => traces Z v * splitCount K v) p := by
  classical
  have mem (w : Place K) : w ∈ S.degreeOne K p ↔ w.under (𝓞 F) ∈ S.degreeOne F p ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    rw [L.mem_degreeOne, L.mem_degreeOne, L.char_under, residueDegree_tower (F := F), mul_eq_one, and_assoc]
  rw [inducedTrace, inducedTrace, ← Finset.sum_fiberwise_of_maps_to (g := fun w : Place K => w.under (𝓞 F)) fun w hw => ((mem w).1 hw).1]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_congr rfl (g := fun _ => traces Z v) fun w hw => ?_, Finset.sum_const, nsmul_eq_mul', splitCount, ← Set.ncard_coe_finset]
  · congr 3
    ext w
    simp only [Finset.coe_filter, mem, Set.mem_setOf]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1 ▸ hv, h.2⟩, h.1⟩⟩
  · rw [Finset.mem_filter, mem] at hw
    simp [traces, baseChange, hw.1.2, hw.2]

theorem traces_induced (Z : System F) (u : Place ℚ) : traces (induced Z) u = S.inducedTrace (traces Z) (S.char u) := by
  refine Eq.trans (by simp [traces]) (((L.field F).sum_induced Z u 1).trans ?_)
  rw [inducedTrace, degreeOne, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases e : residueDegree v = 1 <;> simp [powerSum, e, traces]

theorem exists_degreeOne_rat {p : ℕ} (hp : p.Prime) : ∃ u : Place ℚ, S.char u = p ∧ S.degreeOne ℚ p = {u} := by
  have := Fact.mk hp
  obtain ⟨P, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 ℚ) (Ideal.span {(p : ℤ)})
  have mem : (p : 𝓞 ℚ) ∈ P := by simpa using lies.over.le (Ideal.mem_span_singleton_self _)
  let u : Place ℚ := ⟨P, max.isPrime, fun e => by simp [e, hp.ne_zero] at mem⟩
  have char : S.char u = p := L.char_eq_iff.2 ⟨hp, mem⟩
  have one : residueDegree u = 1 := by
    have := (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 ℚ)).fintype
    have sum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 ℚ)
    rw [RingOfIntegers.rank, Module.finrank_self] at sum
    have le := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨P, max.isPrime, lies⟩)).trans_eq sum
    exact le_antisymm ((Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos ..)).trans le) (residueDegree_pos u)
  have card := (L.field ℚ).card_le p
  rw [Module.finrank_self] at card
  have mem := L.mem_degreeOne.2 ⟨char, one⟩
  exact ⟨u, char, Finset.eq_singleton_iff_unique_mem.2 ⟨mem, fun v hv => Finset.card_le_one.1 card v hv u mem⟩⟩

theorem inner_induced_iff {Z : System F} {Z' : System K} {m : ℝ} : S.Inner (traces (induced Z)) (traces (induced Z')) m ↔
    S.Mean (fun p => (S.inducedTrace (traces Z) p * conj (S.inducedTrace (traces Z') p)).re) m := by
  have eq (p : ℕ) (hp : p.Prime) : (∑ v ∈ S.degreeOne ℚ p, traces (induced Z) v * conj (traces (induced Z') v)).re =
      (S.inducedTrace (traces Z) p * conj (S.inducedTrace (traces Z') p)).re := by
    obtain ⟨u, rfl, e⟩ := L.exists_degreeOne_rat hp
    rw [e, Finset.sum_singleton, L.traces_induced, L.traces_induced]
  exact ⟨fun h => L.means.congr h (.of_forall eq), fun h => L.means.congr h (.of_forall fun p hp => (eq p hp).symm)⟩

theorem mean_unique {f : ℕ → ℝ} {m m' : ℝ} (h : S.Mean f m) (h' : S.Mean f m') : m = m' := 
  (L.means.le h h' (.of_forall fun _ _ => le_rfl)).antisymm (L.means.le h' h (.of_forall fun _ _ => le_rfl))

theorem mean_sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} {m : ι → ℝ} (h : ∀ i ∈ s, S.Mean (f i) (m i)) :
    S.Mean (fun p => ∑ i ∈ s, f i p) (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using L.means.const_mul (L.field ℚ).mean_card 0
  | cons a s _ ih =>
    simpa only [Finset.sum_cons] using L.means.add (h a (Finset.mem_cons_self ..)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem inner_sum {ι : Type} [Fintype ι] {x z : Place F → ℂ} {y : ι → Place F → ℂ} {m : ι → ℝ} (h : ∀ i, S.Inner x (y i) (m i))
    (eq : ∀ᶠ v in cofinite, z v = ∑ i, y i v) : S.Inner x z (∑ i, m i) := 
  L.means.congr (L.mean_sum .univ fun i _ => h i) <| (L.eventually_above eq).mono fun p k _ => by
    rw [← Complex.re_sum, Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun v hv => by rw [k v (L.mem_degreeOne.1 hv).1, map_sum, Finset.mul_sum])

omit L in
theorem multiset_eq_of_pos {A B : Multiset ℂ} (hA : 0 ∉ A) (hB : 0 ∉ B) (h : ∀ n > 0, (A.map (· ^ n)).sum = (B.map (· ^ n)).sum) : A = B := by
  classical
  have poly (P : Polynomial ℂ) : (A.map fun x => x * P.eval x).sum = (B.map fun x => x * P.eval x).sum := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [Polynomial.eval_add, mul_add, Multiset.sum_map_add, hP, hQ]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_left_comm _ a, ← pow_succ', Multiset.sum_map_mul_left]
      rw [h _ n.succ_pos]
  ext z
  obtain rfl | ne := eq_or_ne z 0
  · simp [hA, hB]
  let P : Polynomial ℂ := ∏ x ∈ (A + B).toFinset.erase z, (Polynomial.X - Polynomial.C x)
  have zero (x) (k : x ≠ z) (mem : x ∈ A + B) : x * P.eval x = 0 := by
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k, Multiset.mem_toFinset.2 mem⟩) (by simp), mul_zero]
  have nonzero : z * P.eval z ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact mul_ne_zero ne (Finset.prod_ne_zero_iff.2 fun x hx => by simpa [sub_eq_zero] using (Finset.mem_erase.1 hx).1.symm)
  have := poly P
  rw [Multiset.sum_map_eq_nsmul_single z fun x k m => zero x k (Multiset.mem_add.2 (.inl m)),
    Multiset.sum_map_eq_nsmul_single z fun x k m => zero x k (Multiset.mem_add.2 (.inr m)), nsmul_eq_mul, nsmul_eq_mul] at this
  exact_mod_cast mul_right_cancel₀ nonzero this

end ReciprocityAllWeights.Setting.Within
