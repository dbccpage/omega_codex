import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.Clusters
import Gln.Reciprocity.FontaineMazur.Primes.Frobenius

open Finset NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F : Type} [Field F] [NumberField F] (𝔩 : HeightOneSpectrum (𝓞 F))

theorem exists_residueCard : ∃ q : ℕ, 1 < q ∧ (q : 𝓞 F) ∈ 𝔩.asIdeal ∧ ∀ (x : 𝓞 F) (m : ℕ), x ^ q ^ m - x ∈ 𝔩.asIdeal := by
  let := Ideal.Quotient.field 𝔩.asIdeal
  have := Fintype.ofFinite (𝓞 F ⧸ 𝔩.asIdeal)
  exact ⟨Fintype.card (𝓞 F ⧸ 𝔩.asIdeal), Fintype.one_lt_card, by simp [← Ideal.Quotient.eq_zero_iff_mem],
    fun x m => Ideal.Quotient.eq.1 (by rw [map_pow, FiniteField.pow_card_pow])⟩

variable {𝔩} {z : 𝓞 F} {σ : Gal(F/ℚ)} {k : ℕ}

theorem exists_sub_mem_pow {R : Subring (𝓞 F)} (onto : ∀ a, ∃ r ∈ R, a - r ∈ 𝔩.asIdeal) (mem : z ∈ R) (once : z ∈ 𝔩.asIdeal)
    (twice : z ∉ 𝔩.asIdeal ^ 2) (a : 𝓞 F) (m : ℕ) : ∃ r ∈ R, a - r ∈ 𝔩.asIdeal ^ m := by
  induction m generalizing a with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr, near⟩ := ih a
    have ne : z ≠ 0 := fun h => twice (h ▸ zero_mem _)
    obtain ⟨d, e, he, eq⟩ := Ideal.exists_mul_add_mem_pow_succ 𝔩.ne_bot _ _ (Ideal.pow_mem_pow once m) (by
      rw [← 𝔩.natCast_le_ord_algebraMap_iff (K := F) ne] at twice
      rw [← 𝔩.natCast_le_ord_algebraMap_iff (K := F) (pow_ne_zero m ne), map_pow, 𝔩.ord_pow]
      push_cast at twice ⊢
      nlinarith) near
    obtain ⟨s, hs, near⟩ := onto d
    refine ⟨r + z ^ m * s, add_mem hr (mul_mem (pow_mem mem m) hs), ?_⟩
    convert add_mem (pow_succ 𝔩.asIdeal m ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow once m) near) he using 1
    linear_combination -eq

def fixedMod (σ : Gal(F/ℚ)) (I : Ideal (𝓞 F)) : Subring (𝓞 F) :=
  (Ideal.Quotient.mk I).eqLocus ((Ideal.Quotient.mk I).comp (MulSemiringAction.toRingHom _ _ σ))

theorem mem_fixedMod {I : Ideal (𝓞 F)} : z ∈ fixedMod σ I ↔ z - σ • z ∈ I := Ideal.Quotient.eq

theorem mem_cluster_one : σ ∈ cluster 𝔩 1 ↔ ∀ a, a - σ • a ∈ 𝔩.asIdeal := by
  simp only [mem_cluster, RingHom.ext_iff, residues_eq_iff, one_smul]

theorem sub_smul_mem_of_uniformiser (inertia : σ ∈ cluster 𝔩 1) (once : z ∈ 𝔩.asIdeal) (twice : z ∉ 𝔩.asIdeal ^ 2)
    (h : z - σ • z ∈ 𝔩.asIdeal ^ k) (a : 𝓞 F) : a - σ • a ∈ 𝔩.asIdeal ^ k := by
  rw [mem_cluster_one] at inertia
  obtain ⟨q, -, mem, fermat⟩ := exists_residueCard 𝔩
  obtain ⟨r, hr, near⟩ := exists_sub_mem_pow (fun a => ⟨a ^ q ^ k, mem_fixedMod.2 (Ideal.pow_le_pow_right k.le_succ (by
    rw [smul_pow', ← SModEq.sub_mem]
    exact .pow_pow_add_one mem (SModEq.sub_mem.2 (inertia a)) k)), sub_mem_comm_iff.1 (fermat a k)⟩) (mem_fixedMod.2 h) once twice a k
  have keeps : 𝔩.asIdeal ≤ 𝔩.asIdeal.comap (MulSemiringAction.toRingHom _ _ σ) := fun x hx =>
    (Submodule.sub_mem_iff_right _ hx).1 (inertia x)
  have moved : σ • (a - r) ∈ 𝔩.asIdeal ^ k := Ideal.le_comap_pow _ k (Ideal.pow_right_mono keeps k near)
  simpa [smul_sub] using sub_mem (add_mem near (mem_fixedMod.1 hr)) moved

variable [IsGalois ℚ F]

theorem conductor_mul_different [DecidableEq Gal(F/ℚ)] (inj : Function.Injective fun γ : Gal(F/ℚ) => γ • z) :
    conductor (𝓞 ℚ) z * differentIdeal (𝓞 ℚ) (𝓞 F) = Ideal.span {∏ σ ∈ univ.erase (1 : Gal(F/ℚ)), (z - σ • z)} := by
  have integral := Algebra.IsIntegral.isIntegral (R := ℚ) (z : F)
  have card : Fintype.card Gal(F/ℚ) = Module.finrank ℚ F := by rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have eq : (minpoly ℚ (z : F)).map (algebraMap ℚ F) = Lagrange.nodal univ fun σ : Gal(F/ℚ) => σ z :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic ((minpoly.monic integral).map _)
      (Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C fun _ _ h => inj (RingOfIntegers.ext h)) fun σ =>
        Polynomial.dvd_iff_isRoot.2 (by simp [Polynomial.aeval_algHom_apply]))
      (by simpa [card] using minpoly.natDegree_le (z : F))
  rw [conductor_mul_differentIdeal (𝓞 ℚ) ℚ F z (Algebra.adjoin_eq_top_of_primitive_element integral.isAlgebraic
    ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ _).2 (by simpa [card] using congrArg Polynomial.natDegree eq)))]
  refine congrArg (Ideal.span {·}) (RingOfIntegers.coe_injective ?_)
  rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap ℚ, ← Polynomial.derivative_map,
    ← minpoly.isIntegrallyClosed_eq_field_fractions ℚ F (Algebra.IsIntegral.isIntegral z), ← Polynomial.eval_map_algebraMap,
    ← Polynomial.derivative_map, eq, map_prod]
  exact (Lagrange.eval_nodal_derivative_eval_node_eq (v := fun σ : Gal(F/ℚ) => σ z) (mem_univ 1)).trans Lagrange.eval_nodal

theorem exists_conductor_notMem (once : z ∈ 𝔩.asIdeal) (twice : z ∉ 𝔩.asIdeal ^ 2) :
    ∃ θ : 𝓞 F, (Function.Injective fun γ : Gal(F/ℚ) => γ • θ) ∧ ∃ s ∈ conductor (𝓞 ℚ) θ, s ∉ 𝔩.asIdeal := by
  classical
  let := Ideal.Quotient.field 𝔩.asIdeal
  obtain ⟨q, large, mem, fermat⟩ := exists_residueCard 𝔩
  obtain ⟨g, generates⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ 𝔩.asIdeal)ˣ)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective g.1
  obtain ⟨θ, inj, near⟩ : ∃ θ : 𝓞 F, (Function.Injective fun γ : Gal(F/ℚ) => γ • θ) ∧ ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      (q : 𝓞 F) ∈ 𝔭.asIdeal → θ - (if 𝔭 = 𝔩 then w ^ q ^ 1 - z else 0) ∈ 𝔭.asIdeal ^ 2 := by
    obtain ⟨x, hx⟩ := exists_forall_sub_mem_ideal (s := primeSupport (q : 𝓞 F)) HeightOneSpectrum.asIdeal (fun _ => 2)
      (fun 𝔭 _ => 𝔭.prime) (fun _ _ _ _ => mt HeightOneSpectrum.ext) fun 𝔭 => if 𝔭.1 = 𝔩 then w ^ q ^ 1 - z else 0
    obtain ⟨y, inj⟩ := exists_injective_conjugates x (pow_ne_zero 2 large.ne_bot)
    refine ⟨_, inj, fun 𝔭 mem => ?_⟩
    rw [add_sub_right_comm, Nat.cast_pow]
    exact add_mem (hx 𝔭 ((over_iff 𝔭 large.ne_bot).2 mem)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow mem 2))
  have here := near 𝔩 mem
  rw [if_pos rfl] at here
  have same : θ - w ∈ 𝔩.asIdeal := by
    convert sub_mem (add_mem (Ideal.pow_le_self two_ne_zero here) (fermat w 1)) once using 1
    ring
  replace hw := (Ideal.Quotient.eq.2 same).trans hw
  let R := Algebra.adjoin (𝓞 ℚ) {θ}
  have hθ : θ ∈ R := Algebra.self_mem_adjoin_singleton (𝓞 ℚ) θ
  have dense := exists_sub_mem_pow (R := R.toSubring) (fun a => by
      by_cases zero : Ideal.Quotient.mk 𝔩.asIdeal a = 0
      · exact ⟨0, zero_mem _, Ideal.Quotient.eq.1 zero⟩
      obtain ⟨k, hk⟩ := generates (.mk0 _ zero)
      exact ⟨θ ^ k, R.pow_mem hθ k, Ideal.Quotient.eq.1 (by simpa [hw] using congrArg Units.val hk.symm)⟩)
    (R.sub_mem (R.pow_mem hθ _) hθ) (fermat θ 1) fun h => twice (by
      convert sub_mem (add_mem h here) (SModEq.sub_mem.1 (.pow_pow_add_one mem (SModEq.sub_mem.2 same) 1)) using 1
      ring)
  have apart (𝔭 : HeightOneSpectrum (𝓞 F)) (ne : 𝔭 ≠ 𝔩) : ∃ s ∈ R, s ∉ 𝔩.asIdeal ∧ s ∈ 𝔭.asIdeal := by
    by_cases h : (q : 𝓞 F) ∈ 𝔭.asIdeal
    · exact ⟨θ, hθ, fun h => g.ne_zero (hw ▸ Ideal.Quotient.eq_zero_iff_mem.2 h),
        Ideal.pow_le_self two_ne_zero (by simpa [ne] using near 𝔭 h)⟩
    obtain ⟨n, large, -, fermat⟩ := exists_residueCard 𝔭
    refine ⟨q ^ (n - 1) - 1, R.sub_mem (R.pow_mem (R.natCast_mem q) _) R.one_mem,
      (Submodule.sub_mem_iff_right _ (Ideal.pow_mem_of_mem _ mem _ (by omega))).not.2 𝔩.isPrime.one_notMem,
      (𝔭.isPrime.mem_or_mem ?_).resolve_left h⟩
    simpa [mul_sub, mul_pow_sub_one large.ne_bot] using fermat q 1
  have clears (I : Ideal (𝓞 F)) : I ≠ 0 → ∃ s ∈ R, s ∉ 𝔩.asIdeal ∧ ∃ m, I ∣ Ideal.span {s} * 𝔩.asIdeal ^ m := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ I unit => exact fun _ => ⟨1, R.one_mem, 𝔩.isPrime.one_notMem, 0, unit.dvd⟩
    | h₃ I 𝔭 ne prime ih =>
      obtain ⟨s, hs, out, m, dvd⟩ := ih ne
      obtain rfl | other := eq_or_ne 𝔭 𝔩.asIdeal
      · exact fun _ => ⟨s, hs, out, m + 1, (mul_dvd_mul_left _ dvd).trans (dvd_of_eq (by ring))⟩
      obtain ⟨t, ht, out', mem⟩ := apart ⟨𝔭, Ideal.isPrime_of_prime prime, prime.ne_zero⟩ fun h => other congr(($h).asIdeal)
      refine fun _ => ⟨t * s, R.mul_mem ht hs, 𝔩.isPrime.mul_notMem out' out, m, ?_⟩
      rw [← Ideal.span_singleton_mul_span_singleton, mul_assoc]
      exact mul_dvd_mul (Ideal.dvd_span_singleton.2 mem) dvd
  obtain ⟨s, hs, out, m, dvd⟩ := clears _ (left_ne_zero_of_mul ((conductor_mul_different inj).trans_ne
    (Ideal.span_singleton_eq_bot.not.2 (prod_ne_zero_iff.2 fun σ h => by simpa [sub_eq_zero] using (inj.ne (ne_of_mem_erase h)).symm))))
  refine ⟨θ, inj, s, fun a => ?_, out⟩
  obtain ⟨r, hr, near⟩ := dense a m
  simpa [mul_sub] using R.add_mem (conductor_subset_adjoin (Ideal.le_of_dvd dvd (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self s) near)))
    (R.mul_mem hs hr)

theorem prod_inertia_mem_iff [DecidableEq Gal(F/ℚ)] (once : z ∈ 𝔩.asIdeal) (twice : z ∉ 𝔩.asIdeal ^ 2) :
    ∏ σ ∈ (cluster 𝔩 1).erase 1, (z - σ • z) ∈ 𝔩.asIdeal ^ k ↔ k ≤ 𝔩.differentExponent ℚ := by
  obtain ⟨θ, inj, s, hs, out⟩ := exists_conductor_notMem once twice
  have moves {σ : Gal(F/ℚ)} {k} (h : θ - σ • θ ∈ 𝔩.asIdeal ^ k) (a) : a - σ • a ∈ 𝔩.asIdeal ^ k := by
    have fixed (b) : s * b - σ • (s * b) ∈ 𝔩.asIdeal ^ k := mem_fixedMod.1 <|
      Algebra.adjoin_le (S := ⟨(fixedMod σ (𝔩.asIdeal ^ k)).toSubsemiring, fun r => by
        obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective r
        simp⟩) (Set.singleton_subset_iff.2 (mem_fixedMod.2 h)) (hs b)
    refine (Ideal.IsPrime.mul_mem_pow _ ?_).resolve_left out
    convert sub_mem (fixed a) (Ideal.mul_mem_right (σ • a) _ (fixed 1)) using 1
    simp only [smul_mul', mul_one]
    ring
  have total := congrArg (emultiplicity 𝔩.asIdeal) (conductor_mul_different inj)
  rw [emultiplicity_mul 𝔩.prime, emultiplicity_eq_zero.2 fun h => out (Ideal.le_of_dvd h hs), zero_add] at total
  rw [𝔩.le_differentExponent_iff, ← Ideal.dvd_span_singleton]
  refine emultiplicity_eq_emultiplicity_iff.1 ?_ k
  simp only [total, ← Ideal.prod_span_singleton, Finset.emultiplicity_prod 𝔩.prime]
  refine sum_subset_zero_on_sdiff (erase_subset_erase _ (subset_univ _)) (fun σ h => emultiplicity_eq_zero.2 fun dvd => ?_)
    fun σ h => emultiplicity_eq_emultiplicity_iff.2 fun k => ?_
  · have : σ ∈ cluster 𝔩 1 := mem_cluster_one.2 (by simpa using moves (σ := σ) (k := 1) (by simpa using Ideal.dvd_span_singleton.1 dvd))
    simp [this] at h
  simp only [Ideal.dvd_span_singleton]
  exact ⟨(sub_smul_mem_of_uniformiser (mem_of_mem_erase h) once twice · θ), (moves · z)⟩

theorem prod_cluster_mem_iff [DecidableEq Gal(F/ℚ)] {γ : Gal(F/ℚ)} (ord : 𝔩.ord ((γ • z : 𝓞 F) : F) = 1) :
    ∏ γ' ∈ (cluster 𝔩 γ).erase γ, (γ • z - γ' • z) ∈ 𝔩.asIdeal ^ k ↔ k ≤ 𝔩.differentExponent ℚ := by
  have ne : γ • z ≠ 0 := fun h => by simp [h] at ord
  rw [← prod_inertia_mem_iff ((𝔩.one_le_ord_algebraMap_iff (K := F) ne).1 ord.ge)
    ((𝔩.natCast_le_ord_algebraMap_iff (K := F) ne).not.1 (ord.trans_lt one_lt_two).not_ge),
    prod_equiv (Equiv.mulRight γ⁻¹) (t := (cluster 𝔩 1).erase 1) (g := fun σ => γ • z - σ • γ • z)]
  · simp [mem_cluster_iff_inertia, mul_inv_eq_one, -AddSubgroup.mem_inertia]
  · simp [mul_smul]

variable (F) in
def discrExponent (ℓ : ℕ) : ℝ := (∑ 𝔩 ∈ primeSupport (ℓ : 𝓞 F), 𝔩.differentExponent ℚ * 𝔩.normalizedLogNorm) / Real.log ℓ

omit [IsGalois ℚ F] in
variable (F) in
theorem discrExponent_nonneg (ℓ : ℕ) : 0 ≤ discrExponent F ℓ :=
  div_nonneg (sum_nonneg fun 𝔩 _ => mul_nonneg (Nat.cast_nonneg _) 𝔩.normalizedLogNorm_pos.le) (Real.log_natCast_nonneg ℓ)

theorem primesAbove_singleton {ℓ : ℕ} (prime : ℓ.Prime) : primesAbove F {ℓ} = primeSupport (ℓ : 𝓞 F) := by
  refine Finset.ext fun 𝔩 => mem_primesAbove.trans (mem_singleton.trans ⟨?_, fun h => (of_over prime h).1⟩)
  rintro rfl
  simpa [mem_primeSupport, 𝔩.ord_residueChar, card_cluster] using card_ne_zero_of_mem ((mem_cluster 𝔩 (γ := 1)).2 rfl)

theorem discrExponent_mul_log {ℓ : ℕ} (prime : ℓ.Prime) :
    discrExponent F ℓ * Real.log ℓ = ∑ 𝔩 ∈ primesAbove F {ℓ}, 𝔩.differentExponent ℚ * 𝔩.normalizedLogNorm := by
  rw [primesAbove_singleton prime, discrExponent, div_mul_cancel₀ _ prime.log_pos.ne']

theorem differentExponent_eq {ℓ : ℕ} (prime : ℓ.Prime) (mem : 𝔩 ∈ primeSupport (ℓ : 𝓞 F)) :
    𝔩.differentExponent ℚ = 𝔩.asIdeal.ramificationIdx ℤ * discrExponent F ℓ := by
  classical
  have := Fact.mk prime
  obtain ⟨z, -, ord⟩ := exists_coordinate F prime.ne_zero
  have under {𝔭} (mem : 𝔭 ∈ primeSupport (ℓ : 𝓞 F)) : Ideal.span {(ℓ : ℤ)} = 𝔭.asIdeal.under ℤ :=
    (Int.ideal_span_isMaximal_of_prime ℓ).eq_of_le Ideal.IsPrime.ne_top' (by simpa using (over_iff 𝔭 prime.ne_zero).1 mem)
  have same (𝔭) (h : 𝔭 ∈ primeSupport (ℓ : 𝓞 F)) :
      𝔩.differentExponent ℚ = 𝔭.differentExponent ℚ ∧ 𝔩.asIdeal.ramificationIdx ℤ = 𝔭.asIdeal.ramificationIdx ℤ := by
    obtain ⟨g, eq⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 F) Gal(F/ℚ) _ _ ((under mem).symm.trans (under h))
    have moved (γ) : γ ∈ cluster 𝔩 1 ↔ g * γ ∈ cluster 𝔭 g := by
      simp only [mem_cluster, RingHom.ext_iff, residues_eq_iff]
      simp only [eq, mul_smul, ← smul_sub, Ideal.smul_mem_pointwise_smul_iff, one_smul]
    refine ⟨eq_of_forall_le_iff fun k => ?_, by rw [← card_cluster 𝔩 1, ← card_cluster 𝔭 g, card_equiv (Equiv.mulLeft g) moved]⟩
    rw [← prod_cluster_mem_iff (ord 𝔩 mem 1), ← prod_cluster_mem_iff (ord 𝔭 h g), ← Ideal.smul_mem_pointwise_smul_iff (a := g), smul_pow',
      ← eq, smul_prod', prod_equiv (Equiv.mulLeft g) (t := (cluster 𝔭 g).erase g) (g := fun γ => g • z - γ • z)]
    · simp [moved]
    · simp [smul_sub, mul_smul]
  rw [discrExponent, ← mul_div_assoc, eq_div_iff prime.log_pos.ne', ← Primes.sum_ramificationIdx_mul F prime,
    primesAbove_singleton prime, mul_sum, mul_sum]
  refine sum_congr rfl fun 𝔭 h => ?_
  rw [(same 𝔭 h).1, (same 𝔭 h).2, mul_left_comm]

end FontaineMazurTheory.Transfer
