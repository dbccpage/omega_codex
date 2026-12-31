import Gln.ForMathlib.NumberField.Discriminant.Bounds
import Gln.Reciprocity.FontaineMazur.Traces.Galois.HenselBound

noncomputable section

open NumberField IsDedekindDomain
open scoped Pointwise

namespace FontaineMazurTheory.Witt

variable {L : Type} [Field L] [NumberField L] {ℓ B d : ℕ}

theorem exists_residue_generator (w : HeightOneSpectrum (𝓞 L)) : ∃ (x : 𝓞 L) (n : ℕ), x ^ n - 1 ∈ w.asIdeal ∧
    x ^ n - 1 ∉ w.asIdeal ^ 2 ∧ ∀ y ∉ w.asIdeal, ∃ i : ℕ, y - x ^ i ∈ w.asIdeal := by
  let _ := Ideal.Quotient.field w.asIdeal
  have : Fintype (𝓞 L ⧸ w.asIdeal) := .ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 L ⧸ w.asIdeal)ˣ)
  set n := Fintype.card (𝓞 L ⧸ w.asIdeal) - 1
  by_contra! h
  have deep (x : 𝓞 L) (hx : Ideal.Quotient.mk w.asIdeal x = g) : x ^ n - 1 ∈ w.asIdeal ^ 2 := by_contra fun out => by
    obtain ⟨y, hy, far⟩ := h x n (Ideal.Quotient.eq.1 (by simpa [hx] using FiniteField.pow_card_sub_one_eq_one _ g.ne_zero)) out
    obtain ⟨i, hi⟩ := hg (.mk0 _ (mt Ideal.Quotient.eq_zero_iff_mem.1 hy))
    exact far i (Ideal.Quotient.eq.1 (by simpa [hx] using congrArg Units.val hi.symm))
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective g.val
  obtain ⟨π, mem, out⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ w.ne_bot w.isPrime.ne_top 1
  rw [pow_one] at mem
  have card : (n + 1 : 𝓞 L) ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 (by simp [n, Nat.cast_sub Fintype.card_pos])
  have h1 := deep (x * (1 + π)) (by simp [hx, Ideal.Quotient.eq_zero_iff_mem.2 mem])
  have h2 := Ideal.mem_of_dvd _ (sq_dvd_add_pow_sub_sub π 1 n) (Ideal.pow_mem_pow mem 2)
  have h3 : (n + 1) * π ∈ w.asIdeal ^ 2 := sq w.asIdeal ▸ Ideal.mul_mem_mul card mem
  refine out ((congrArg (· ∈ w.asIdeal ^ 2) ?_).mp (add_mem (sub_mem (add_mem h3 h2) h1) (Ideal.mul_mem_left _ ((1 + π) ^ n) (deep x hx))))
  rw [mul_pow]
  ring

theorem exists_conductor_notMem (R : Type) [CommRing R] [Algebra R (𝓞 L)] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ x : 𝓞 L, ∃ c ∈ conductor R x, c ∉ w.asIdeal := by
  obtain ⟨x₀, n, mem, out, gen⟩ := exists_residue_generator w
  have hn : n ≠ 0 := by rintro rfl; simp at out
  obtain ⟨Q, coprime, eq⟩ := Ideal.eq_prime_pow_mul_coprime (I := .span {(w.residueChar : 𝓞 L)})
    (by simp [w.residueChar_prime.ne_zero]) w.asIdeal
  obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.1 ((Ideal.pow_sup_eq_top (n := 2) coprime).ge (Submodule.mem_top (x := x₀)))
  have near (i : ℕ) : (a + x) ^ i - x ^ i ∈ w.asIdeal ^ 2 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow ..) (by simpa)
  have near' (i) := Ideal.pow_le_self two_ne_zero (near i)
  let A := Algebra.adjoin R {x}
  have xA : x ∈ A := Algebra.self_mem_adjoin_singleton R x
  let 𝔪 := w.asIdeal.comap (algebraMap A (𝓞 L))
  have map {y} (hA : y ∈ A) (hw : y ∈ w.asIdeal) : y ∈ 𝔪.map (algebraMap A (𝓞 L)) := 
    Ideal.mem_map_of_mem (algebraMap A (𝓞 L)) (I := 𝔪) (x := ⟨y, hA⟩) hw
  have unif := map (sub_mem (pow_mem xA n) (one_mem _)) (by simpa using sub_mem mem (near' n))
  obtain ⟨J, hJ⟩ : w.asIdeal ∣ 𝔪.map (algebraMap A (𝓞 L)) := Ideal.dvd_iff_le.2 Ideal.map_comap_le
  obtain rfl : J = ⊤ := by_contra fun ne => by
    obtain ⟨𝔭, max, le⟩ := J.exists_le_maximal ne
    have le' : 𝔪.map (algebraMap A (𝓞 L)) ≤ 𝔭 := (Ideal.le_of_dvd (hJ ▸ dvd_mul_left ..)).trans le
    obtain h | h := max.isPrime.mul_le.1 (eq.ge.trans ((Ideal.span_singleton_le_iff_mem _).2
      (le' (map (natCast_mem ..) (w.natCast_mem_iff.2 dvd_rfl)))))
    · obtain rfl := w.isMaximal.eq_of_le max.ne_top (Ideal.IsPrime.le_of_pow_le h)
      exact out (by simpa using add_mem (near n) ((sq w.asIdeal).ge (Ideal.mul_mono_right le (hJ.le unif))))
    · exact 𝔭.one_notMem (by simpa using sub_mem (𝔭.pow_mem_of_mem (h hx) n hn.bot_lt) (le' unif))
  have : Module.Finite A (𝓞 L) := .of_restrictScalars_finite ℤ ..
  obtain ⟨c, one, le⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := 𝔪) (N := (1 : Submodule A (𝓞 L)))
    Module.Finite.fg_top le_rfl fun y _ => by
      rw [Ideal.smul_top_eq_map, hJ, Ideal.mul_top]
      by_cases hy : y ∈ w.asIdeal
      · exact Submodule.mem_sup_right hy
      obtain ⟨i, hi⟩ := gen y hy
      exact Submodule.mem_sup.2 ⟨x ^ i, Submodule.mem_one.2 ⟨⟨_, pow_mem xA i⟩, rfl⟩, _, w.asIdeal.add_mem hi (near' i), by ring⟩
  refine ⟨x, c, fun y => ?_, fun h => w.asIdeal.one_notMem (by simpa using sub_mem h (Ideal.mem_comap.1 one))⟩
  obtain ⟨z, hz : z.1 = c * y⟩ := Submodule.mem_one.1 (le (Submodule.smul_mem_pointwise_smul y c ⊤ trivial))
  exact hz ▸ z.2

open Classical Polynomial in
theorem conductor_mul_different (K : Type) [Field K] [NumberField K] [Algebra K L] [IsGalois K L] {x : 𝓞 L}
    (inj : Function.Injective fun σ : Gal(L/K) => σ • x) :
    conductor (𝓞 K) x * differentIdeal (𝓞 K) (𝓞 L) = .span {∏ σ ∈ Finset.univ.erase (1 : Gal(L/K)), (x - σ • x)} := by
  have int := Algebra.IsIntegral.isIntegral (R := K) (algebraMap (𝓞 L) L x)
  have eq : (minpoly K (algebraMap (𝓞 L) L x)).map (algebraMap K L) = ∏ σ : Gal(L/K), (X - C (σ x)) :=
    eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C ..) ((minpoly.monic int).map _)
      (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (RingOfIntegers.coe_injective.comp inj)) fun σ =>
        dvd_iff_isRoot.2 (by simp [eval_map_algebraMap, aeval_algHom_apply]))
      (by simpa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using minpoly.natDegree_le _)
  rw [conductor_mul_differentIdeal (𝓞 K) K L x (Algebra.adjoin_eq_top_of_primitive_element int.isAlgebraic
    ((Field.primitive_element_iff_minpoly_natDegree_eq ..).2
      (by simpa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using congrArg natDegree eq)))]
  refine congrArg (fun y => Ideal.span {y}) (RingOfIntegers.coe_injective ?_)
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap K, ← derivative_map,
    ← minpoly.isIntegrallyClosed_eq_field_fractions K L (Algebra.IsIntegral.isIntegral x), ← eval_map_algebraMap, ← derivative_map, eq,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), derivative_mul]
  simp [eval_prod]
  rfl

variable (L ℓ B) in
def DifferentLE : Prop := ∀ w : HeightOneSpectrum (𝓞 L), w.residueChar = ℓ → (ℓ : 𝓞 L) ^ B ∈ w.asIdeal ^ w.differentExponent ℚ

theorem DifferentLE.exists_mem (h : DifferentLE L ℓ B) (hℓ : ℓ.Prime) : ∃ m : ℕ, ¬ℓ ∣ m ∧ (ℓ : 𝓞 L) ^ B * m ∈ differentIdeal (𝓞 ℚ) (𝓞 L) := by
  have ne : differentIdeal (𝓞 ℚ) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨a, m, hm, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mt Ideal.absNorm_eq_zero_iff.1 ne) ℓ hℓ.ne_one
  have mem := (differentIdeal (𝓞 ℚ) (𝓞 L)).absNorm_mem
  rw [eq, Nat.cast_mul, Nat.cast_pow] at mem
  refine ⟨m, hm, Ideal.dvd_span_singleton.1 ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le ne).2 fun 𝔭 prime => ?_)⟩
  obtain ⟨w, rfl⟩ : ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal = 𝔭 := ⟨⟨𝔭, Ideal.isPrime_of_prime prime, prime.ne_zero⟩, rfl⟩
  rw [(FiniteMultiplicity.of_prime_left prime ne).emultiplicity_eq_multiplicity, ← pow_dvd_iff_le_emultiplicity, Ideal.dvd_span_singleton]
  obtain hw | hw := Ideal.IsPrime.mul_mem_pow w.asIdeal (Ideal.le_of_dvd (pow_multiplicity_dvd ..) mem)
  · exact Ideal.mul_mem_right _ _ (h w ((Nat.prime_dvd_prime_iff_eq w.residueChar_prime hℓ).1
      (w.natCast_mem_iff.1 (w.isPrime.mem_of_pow_mem _ hw))))
  · exact Ideal.mul_mem_left _ _ hw

theorem DifferentLE.factorization_le (h : DifferentLE L ℓ B) (hℓ : ℓ.Prime) :
    (discr L).natAbs.factorization ℓ ≤ Module.finrank ℚ L * B := by
  obtain ⟨m, hm, mem⟩ := h.exists_mem hℓ
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have l0 := hℓ.ne_zero
  rw [← differentIdeal_int_eq, ← Nat.cast_pow, ← Nat.cast_mul, ← Ideal.span_singleton_le_iff_mem] at mem
  have dvd := Ideal.absNorm_dvd_absNorm_of_le mem
  rw [absNorm_differentIdeal L, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at dvd
  simpa [Nat.factorization_mul, m0, l0, hℓ.factorization_self, Nat.factorization_eq_zero_of_not_dvd hm] using
    (Nat.factorization_le_iff_dvd (by simp [discr_ne_zero]) (by positivity)).2 dvd ℓ

theorem differentLE_of_finrank (le : Module.finrank ℚ L ≤ d) : DifferentLE L ℓ (1 + Nat.log ℓ d) := by
  rintro w rfl
  rw [← w.natCast_le_ord_algebraMap_iff (K := L) (by simp [w.residueChar_prime.ne_zero]), map_pow, map_natCast, w.ord_pow, w.ord_residueChar]
  norm_cast
  grw [differentExponent_le_ramificationIdx_int_mul, le, mul_comm]

theorem differentLE_of_index [IsGalois ℚ L] (h : ∀ τ : Gal(L/ℚ), τ ≠ 1 → ∃ H : Subgroup Gal(L/ℚ), H.index ≤ d ∧ τ ∉ H) :
    DifferentLE L ℓ ((1 + Nat.log ℓ d) * 2) := by
  classical
  rintro w rfl
  obtain ⟨x, c, hc, unit⟩ := exists_conductor_notMem (𝓞 ℚ) w
  let v := w.intValuation
  have vc : v c = 1 := HeightOneSpectrum.intValuation_eq_one_iff.2 unit
  have anti {a b : 𝓞 L} (h : a ∣ b) : v b ≤ v a := h.elim fun z eq => eq ▸ (v.map_mul ..).trans_le (mul_le_of_le_one_right' (w.intValuation_le_one z))
  have moves (τ : Gal(L/ℚ)) (y) : v (y - τ • y) ≤ v (x - τ • x) := by
    have dvd {z} (hz : z ∈ Algebra.adjoin (𝓞 ℚ) {x}) : x - τ • x ∣ z - τ • z := by
      obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ hz
      simpa [Polynomial.eval_map_algebraMap, Polynomial.aeval_smul] using Polynomial.sub_dvd_eval_sub x (τ • x) (P.map (algebraMap ..))
    refine le_of_eq_of_le ?_ (anti ((dvd (hc y)).sub ((dvd (hc 1)).mul_right (τ • y))))
    rw [← one_mul (v _), ← vc, ← v.map_mul, mul_one, smul_mul']
    exact congrArg v (by ring)
  have faithful {τ : Gal(L/ℚ)} (eq : τ • x = x) : τ = 1 := AlgEquiv.coe_ringEquiv_injective <| RingEquiv.coe_ringHom_inj_iff .. |>.2 <|
    IsFractionRing.ringHom_ext (A := 𝓞 L) fun y => congrArg (algebraMap (𝓞 L) L) (a₁ := τ • y) <| .symm <| sub_eq_zero.1 <|
      not_not.1 fun ne => w.intValuation_ne_zero _ ne (by simpa [eq] using moves τ y)
  have inj : Function.Injective fun σ : Gal(L/ℚ) => σ • x := fun σ τ eq =>
    inv_mul_eq_one.1 (faithful (by rw [mul_smul, inv_smul_eq_iff]; exact eq.symm))
  have whole := conductor_mul_different ℚ inj
  rw [← w.intValuation_le_pow_iff_mem]
  refine le_trans ?_ ((w.intValuation_le_pow_iff_mem ..).2 (Ideal.dvd_span_singleton.1 ((pow_multiplicity_dvd ..).trans (Dvd.intro_left _ whole))))
  obtain empty | ne := (Finset.univ.erase (1 : Gal(L/ℚ))).eq_empty_or_nonempty
  · exact anti (by convert one_dvd _; convert Finset.prod_empty)
  obtain ⟨τ, hτ, least⟩ := Finset.exists_min_image _ (fun σ : Gal(L/ℚ) => v (x - σ • x)) ne
  obtain ⟨H, index, out⟩ := h τ (Finset.ne_of_mem_erase hτ)
  let K := IntermediateField.fixedField H
  let e := IntermediateField.subgroupEquivAlgEquiv H
  obtain ⟨m, hm, mem⟩ := (differentLE_of_finrank (L := K) (ℓ := w.residueChar) (d := d) (by
    rwa [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField])).exists_mem w.residueChar_prime
  let f (σ : Gal(L/ℚ)) := x - σ • x
  set a := ∏ σ ∈ Finset.univ.erase 1 with σ ∈ H, f σ with ha
  set b := ∏ σ ∈ Finset.univ.erase 1 with σ ∉ H, f σ with hb
  have part : a ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    convert Ideal.dvd_span_singleton.1 (Dvd.intro_left _ (conductor_mul_different K (inj.comp (AlgEquiv.restrictScalars_injective ℚ)))) using 1
    exact Finset.prod_bij' (fun σ h => e ⟨σ, (Finset.mem_filter.1 h).2⟩) (fun σ _ => e.symm σ) (by simp +contextual) (by simp) (by simp) (by simp)
      fun _ _ => rfl
  have half : v b ≤ v a := by
    rw [ha, hb, map_prod, map_prod]
    refine (Finset.prod_le_prod_of_subset_of_le_one' (s := {σ ∈ Finset.univ.erase (1 : Gal(L/ℚ)) | σ ∈ H}.map (mulLeftEmbedding τ))
      (fun _ h => ?_) fun _ _ _ => w.intValuation_le_one _).trans ((Finset.prod_map ..).trans_le (Finset.prod_le_prod' fun σ hσ => ?_))
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.1 h
      have := mt (H.mul_mem_cancel_right (Finset.mem_filter.1 hσ).2).1 out
      simpa [this] using (ne_of_mem_of_not_mem H.one_mem this).symm
    · simpa [f, mul_smul] using v.map_add_le le_rfl ((moves τ (σ • x)).trans (least σ (Finset.mem_filter.1 hσ).1))
  have le := anti (Ideal.mem_span_singleton.1 (whole.le (Ideal.mul_mem_mul hc
    ((differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 ℚ) (𝓞 K) (𝓞 L)).ge (Ideal.mul_mem_mul part (Ideal.mem_map_of_mem _ mem))))))
  have vm : v m = 1 := HeightOneSpectrum.intValuation_eq_one_iff.2 (mt w.natCast_mem_iff.1 hm)
  have va : v a ≠ 0 := w.intValuation_ne_zero _ (Finset.prod_ne_zero_iff.2 fun σ hσ zero =>
    Finset.ne_of_mem_erase (Finset.mem_filter.1 hσ).1 (faithful (sub_eq_zero.1 zero).symm))
  rw [← Finset.prod_filter_mul_prod_filter_not _ (· ∈ H)] at le ⊢
  change v _ ≤ v (a * b) at le ⊢
  simp only [map_mul, map_pow, map_natCast, vc, vm, one_mul, mul_one, pow_mul, sq] at le ⊢
  replace le := le_of_mul_le_mul_left le (zero_lt_iff.2 va)
  exact mul_le_mul' (le.trans half) le

end FontaineMazurTheory.Witt
