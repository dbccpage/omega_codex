import Gln.Reciprocity.FontaineMazur.Primes.Frobenius
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open NumberField IsDedekindDomain
open scoped Pointwise

namespace FontaineMazurTheory.Primes

variable {Ω : Type*} [Field Ω] [CharZero Ω] {p : ℕ} {σ : Gal(Ω/ℚ)}

def IsFrobenius (p : ℕ) (σ : Gal(Ω/ℚ)) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ (p : 𝓞 Ω) ∈ 𝔓 ∧ ∀ x : 𝓞 Ω, σ⁻¹ • x - x ^ p ∈ 𝔓

theorem IsFrobenius.conj (h : IsFrobenius p σ) (τ : Gal(Ω/ℚ)) : IsFrobenius p (τ * σ * τ⁻¹) := by
  obtain ⟨𝔓, _, mem, acts⟩ := h
  refine ⟨𝔓.comap (MulSemiringAction.toRingEquiv _ (𝓞 Ω) τ⁻¹), inferInstance, ?_, fun x => ?_⟩
  · rwa [Ideal.mem_comap, map_natCast]
  · simpa [mul_smul, smul_sub] using acts (τ⁻¹ • x)

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω]

theorem IsFrobenius.law_pos (h : IsFrobenius p σ) (hp : p.Prime) :
    0 < law F p (AlgEquiv.restrictNormalHom F σ) := by
  obtain ⟨𝔓, _, mem, acts⟩ := h
  have mem' : (p : 𝓞 F) ∈ 𝔓.under (𝓞 F) := by simpa using mem
  let 𝔭 : HeightOneSpectrum (𝓞 F) := ⟨𝔓.under (𝓞 F), inferInstance, fun eq => by
    simp [eq, hp.ne_zero] at mem'⟩
  refine law_pos_iff.2 ⟨𝔭, (Nat.prime_dvd_prime_iff_eq 𝔭.residueChar_prime hp).1 ?_, fun x => ?_⟩
  · rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, 𝔭.liesOver_span_residueChar.over]
    simpa [𝔭] using mem
  · have eq : algebraMap (𝓞 F) (𝓞 Ω) (AlgEquiv.restrictNormalHom F σ⁻¹ • x) =
        σ⁻¹ • algebraMap (𝓞 F) (𝓞 Ω) x := RingOfIntegers.ext (σ⁻¹.restrictNormal_commutes F x)
    rw [← map_inv]
    exact Ideal.mem_comap.2 (by simpa only [map_sub, eq, map_pow] using acts (algebraMap _ _ x))

variable [IsGalois ℚ Ω]

theorem exists_inv_smul_sub_pow_mem (hp : p.Prime) (𝔓 : Ideal (𝓞 Ω)) [𝔓.IsMaximal]
    (mem : (p : 𝓞 Ω) ∈ 𝔓) : ∃ σ : Gal(Ω/ℚ), ∀ x : 𝓞 Ω, σ⁻¹ • x - x ^ p ∈ 𝔓 := by
  have := Fact.mk hp
  let P : Ideal ℤ := .span {(p : ℤ)}
  have max : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : 𝔓.LiesOver P := ⟨max.eq_of_le Ideal.IsPrime.ne_top' (by simpa [P] using mem)⟩
  let : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/ℚ) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun _ h => RingOfIntegers.ext h) (stabilizer_isOpen_of_isIntegral (x : Ω))
  have : Algebra.IsInvariant ℤ (𝓞 Ω) Gal(Ω/ℚ) := ⟨fun x fixed => by
    obtain ⟨r, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x : Ω)).2
      fun τ => congrArg RingOfIntegers.val (fixed τ)
    have int : IsIntegral ℤ r := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Ω).injective).1
      (by rw [eq]; exact x.isIntegral_coe)
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 int
    exact ⟨n, RingOfIntegers.ext (by simpa using eq)⟩⟩
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field 𝔓
  have card : Nat.card (ℤ ⧸ P) = p := Int.card_ideal_quot p
  have : Finite (ℤ ⧸ P) := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
  let := Fintype.ofFinite (ℤ ⧸ P)
  have : Algebra.IsIntegral (ℤ ⧸ P) (𝓞 Ω ⧸ 𝔓) := .tower_top ℤ
  obtain ⟨τ, eq⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(Ω/ℚ)) P 𝔓
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ P) (𝓞 Ω ⧸ 𝔓))
  refine ⟨τ.1⁻¹, fun x => ?_⟩
  rw [inv_inv, ← Ideal.Quotient.eq, map_pow, ← card, Nat.card_eq_fintype_card]
  exact congr($eq (Ideal.Quotient.mk 𝔓 x))

variable (Ω)

theorem exists_isFrobenius (hp : p.Prime) : ∃ σ : Gal(Ω/ℚ), IsFrobenius p σ := by
  have := Fact.mk hp
  obtain ⟨𝔓, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω)
    (.span {(p : ℤ)})
  have mem : (p : 𝓞 Ω) ∈ 𝔓 := by simpa using lies.over.le
  exact (exists_inv_smul_sub_pow_mem hp 𝔓 mem).imp fun _ h => ⟨𝔓, max, mem, h⟩

def frob (p : ℕ) : Gal(Ω/ℚ) := if hp : p.Prime then (exists_isFrobenius Ω hp).choose else 1

theorem isFrobenius_frob (hp : p.Prime) : IsFrobenius p (frob Ω p) := by
  rw [frob, dif_pos hp]
  exact (exists_isFrobenius Ω hp).choose_spec

theorem law_frob_pos (hp : p.Prime) : 0 < law F p (AlgEquiv.restrictNormalHom F (frob Ω p)) :=
  (isFrobenius_frob Ω hp).law_pos F hp

variable {Ω F}

theorem IsFrobenius.exists_conj_eq (h : IsFrobenius p σ) (good : p ∉ ramified F) {g : Gal(F/ℚ)}
    (pos : 0 < law F p g) : ∃ τ : Gal(Ω/ℚ), AlgEquiv.restrictNormalHom F (τ * σ * τ⁻¹) = g := by
  obtain ⟨τ, rfl⟩ := isConj_iff.1
    (isConj_of_law_pos good (h.law_pos F (prime_of_law_ne_zero pos.ne')) pos)
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω τ
  exact ⟨τ, by simp⟩

end FontaineMazurTheory.Primes
