import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace SecondPrimeFrobenius

open Polynomial

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem exists_root [IsAlgClosed L] {f : (𝓞 L)[X]} (hf : f.Monic) (hd : f.degree ≠ 0) : ∃ x, f.eval x = 0 := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective L (RingOfIntegers.coe_injective (K := L)) f hd
  have h1 : IsIntegral (𝓞 L) y := ⟨f, hf, by rw [← aeval_def]; exact hy⟩
  obtain ⟨x, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).1 (isIntegral_trans (R := ℤ) y h1)
  refine ⟨x, RingOfIntegers.coe_injective ?_⟩
  rw [map_zero, ← hy, aeval_algebraMap_apply, coe_aeval_eq_eval]

theorem exists_no_root (K : Type) [Field K] [NumberField K] {N : ℤ} (hN : 0 < N) :
    ∃ π : 𝓞 K, ∀ t : 𝓞 K, t * ((N : 𝓞 K) + 1 - t) ≠ N * π := by
  have hu : ¬ IsUnit (algebraMap ℤ (𝓞 K) (N + 1)) := by
    intro h
    have h2 := (isUnit_map_iff (algebraMap ℤ (𝓞 K)) (N + 1)).1 h
    rcases Int.isUnit_iff.1 h2 with h3 | h3 <;> omega
  obtain ⟨v, hv, hb⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hu)
  have hb' : (N : 𝓞 K) + 1 ∈ v := by simpa using hb
  obtain ⟨π, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ v (NeZero.ne v) hv.ne_top 1
  rw [pow_one] at h1
  rw [pow_succ, pow_one] at h2
  refine ⟨π, fun t ht => h2 ?_⟩
  have h3 : t * ((N : 𝓞 K) + 1 - t) ∈ v := ht ▸ v.mul_mem_left _ h1
  have h4 : t ∈ v := by
    rcases hv.isPrime.mem_or_mem h3 with h | h
    · exact h
    · simpa using v.sub_mem hb' h
  have h5 : π = ((N : 𝓞 K) + 1) * π - t * ((N : 𝓞 K) + 1 - t) := by rw [ht]; ring
  rw [h5]
  exact Ideal.sub_mem _ (Ideal.mul_mem_mul hb' h1) (Ideal.mul_mem_mul h4 (v.sub_mem hb' h4))

omit [NumberField K] in
theorem smul_algebraMap' (σ : Gal(L/K)) (a : 𝓞 K) : σ • algebraMap (𝓞 K) (𝓞 L) a = algebraMap (𝓞 K) (𝓞 L) a :=
  RingOfIntegers.ext (σ.commutes (a : K))

omit [NumberField K] in
theorem smulCommClass : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) :=
  ⟨fun σ a x => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul', smul_algebraMap']⟩

omit [NumberField K] in
theorem isInvariant [IsGalois K L] : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x : L)).2
    fun σ => congrArg (algebraMap (𝓞 L) L) (hx σ)
  have h1 : IsIntegral ℤ y := by
    refine (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K L).injective).1 ?_
    rw [hy]
    exact x.isIntegral_coe
  exact ⟨⟨y, h1⟩, RingOfIntegers.ext hy⟩

theorem second_prime [IsGalois K L] [IsAlgClosed L] (P : Ideal (𝓞 L)) [hP : P.IsMaximal] :
    ∃ (σ : Gal(L/K)) (θ : 𝓞 L), σ • θ ∈ P ∧ θ - 1 ∈ P := by
  have hm := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ) P
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  obtain ⟨N, hN, hNP⟩ : ∃ N : ℤ, 0 < N ∧ (N : 𝓞 L) ∈ P := by
    refine ⟨n * n, mul_self_pos.2 hn0, ?_⟩
    have h1 : (n : 𝓞 L) ∈ P := by simpa [Ideal.mem_comap] using hn
    rw [Int.cast_mul]
    exact P.mul_mem_left _ h1
  obtain ⟨π, hπ⟩ := exists_no_root K hN
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝓞 L, θ * ((N : 𝓞 L) + 1 - θ) = N * algebraMap (𝓞 K) (𝓞 L) π := by
    obtain ⟨θ, hθ⟩ := exists_root
      (f := X ^ 2 - C ((N : 𝓞 L) + 1) * X + C ((N : 𝓞 L) * algebraMap (𝓞 K) (𝓞 L) π)) (by monicity!)
      (by
        have : (X ^ 2 - C ((N : 𝓞 L) + 1) * X + C ((N : 𝓞 L) * algebraMap (𝓞 K) (𝓞 L) π)).degree = 2 := by
          compute_degree!
        rw [this]
        decide)
    refine ⟨θ, ?_⟩
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X] at hθ
    linear_combination -hθ
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(L/K), σ • θ ≠ θ := by
    by_contra h
    push Not at h
    obtain ⟨t, rfl⟩ := (isInvariant (K := K) (L := L)).isInvariant θ h
    refine hπ t (RingOfIntegers.algebraMap.injective K L ?_)
    simpa using hθ
  have hσN : σ • (N : 𝓞 L) = N := map_intCast (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) σ) N
  have h2 : σ • θ * ((N : 𝓞 L) + 1 - σ • θ) = N * algebraMap (𝓞 K) (𝓞 L) π := by
    have := congrArg (fun x => σ • x) hθ
    simpa only [smul_mul', smul_sub, smul_add, smul_one, hσN, smul_algebraMap'] using this
  have h3 : σ • θ = (N : 𝓞 L) + 1 - θ := by
    have h4 : (σ • θ - θ) * (σ • θ - ((N : 𝓞 L) + 1 - θ)) = 0 := by linear_combination hθ - h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hσ))
  have h5 : θ * ((N : 𝓞 L) + 1 - θ) ∈ P := hθ ▸ P.mul_mem_right _ hNP
  rcases hP.isPrime.mem_or_mem h5 with h | h
  · refine ⟨σ, (N : 𝓞 L) + 1 - θ, ?_, ?_⟩
    · rw [smul_sub, smul_add, smul_one, hσN, h3]
      simpa using h
    · have : (N : 𝓞 L) + 1 - θ - 1 = N - θ := by ring
      rw [this]
      exact P.sub_mem hNP h
  · refine ⟨σ, θ, h3 ▸ h, ?_⟩
    have : θ - 1 = N - ((N : 𝓞 L) + 1 - θ) := by ring
    rw [this]
    exact P.sub_mem hNP h

attribute [local instance] Ideal.Quotient.field in
theorem frobenius [IsGalois K L] (P : Ideal (𝓞 L)) [hP : P.IsMaximal] :
    ∃ g : Gal(L/K), ∀ x : 𝓞 L, g • x - x ^ Nat.card (𝓞 K ⧸ P.under (𝓞 K)) ∈ P := by
  haveI : (P.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) P
  haveI := smulCommClass (K := K) (L := L)
  haveI := isInvariant (K := K) (L := L)
  letI : TopologicalSpace (𝓞 L) := ⊥
  haveI : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  haveI : ContinuousSMul Gal(L/K) (𝓞 L) := by
    refine continuousSMul_iff_stabilizer_isOpen.2 fun x => ?_
    have h1 : MulAction.stabilizer Gal(L/K) x = MulAction.stabilizer Gal(L/K) (x : L) := by
      ext σ
      exact ⟨fun h => congrArg (algebraMap (𝓞 L) L) h, fun h => RingOfIntegers.ext h⟩
    rw [h1]
    exact stabilizer_isOpen_of_isIntegral (x : L)
  haveI : Finite (𝓞 K ⧸ P.under (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _ (NeZero.ne _)
  letI : Fintype (𝓞 K ⧸ P.under (𝓞 K)) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/K)) (P.under (𝓞 K)) P
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ P.under (𝓞 K)) (𝓞 L ⧸ P))
  refine ⟨g.1, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, Nat.card_eq_fintype_card]
  exact DFunLike.congr_fun hg (Ideal.Quotient.mk P x)

end SecondPrimeFrobenius

local notation "Qb" => AlgebraicClosure ℚ


variable (k : IntermediateField ℚ Qb) [NumberField k] (P : Ideal (𝓞 Qb)) [P.IsMaximal]

theorem exists_second_prime : ∃ (σ : Gal(Qb/ℚ)) (θ : 𝓞 Qb), (∀ x ∈ k, σ x = x) ∧ σ • θ ∈ P ∧ θ - 1 ∈ P := by
  haveI : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  haveI : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  haveI : IsAlgClosure k Qb := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois k Qb := {}
  obtain ⟨σ, θ, h1, h2⟩ := SecondPrimeFrobenius.second_prime (K := k) P
  exact ⟨σ.restrictScalars ℚ, θ, fun x hx => σ.commutes ⟨x, hx⟩, h1, h2⟩

theorem exists_frobenius : ∃ g : Gal(Qb/ℚ), (∀ x ∈ k, g x = x) ∧
    ∀ x : 𝓞 Qb, g • x - x ^ Nat.card (𝓞 k ⧸ P.comap (algebraMap (𝓞 k) (𝓞 Qb))) ∈ P := by
  haveI : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  haveI : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  haveI : IsAlgClosure k Qb := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois k Qb := {}
  obtain ⟨g, hg⟩ := SecondPrimeFrobenius.frobenius (K := k) P
  exact ⟨g.restrictScalars ℚ, fun x hx => g.commutes ⟨x, hx⟩, hg⟩

omit k in
theorem isAlgClosed_quotient : @IsAlgClosed (𝓞 Qb ⧸ P) (Ideal.Quotient.field P) := by
  letI := Ideal.Quotient.field P
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨f, rfl, hd, hf⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective p) hp
  obtain ⟨x, hx⟩ := SecondPrimeFrobenius.exists_root hf (by rw [hd]; exact (Polynomial.degree_pos_of_irreducible hi).ne')
  refine ⟨Ideal.Quotient.mk P x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
