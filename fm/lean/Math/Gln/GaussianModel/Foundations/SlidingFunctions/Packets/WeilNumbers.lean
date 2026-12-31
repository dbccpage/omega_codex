import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives NumberField Filter Polynomial ComplexConjugate
open scoped Pointwise

theorem pow_eq_of_primes {K : Type} [Field K] [NumberField K] {a b : 𝓞 K} (ne : a * b ≠ 0) (norm : ∀ φ : K →+* ℂ, ‖φ a‖ = ‖φ b‖)
    (h : ∀ P : Ideal (𝓞 K), P.IsPrime → a * b ∈ P → ∃ g : Gal(K/ℚ), g • P = P ∧ g • a = b) : a ^ Units.torsionOrder K = b ^ Units.torsionOrder K := by
  have same (P : Ideal (𝓞 K)) (p : Prime P) : emultiplicity P (.span {a}) = emultiplicity P (.span {b}) := emultiplicity_eq_emultiplicity_iff.2 fun n => by
    simp only [Ideal.dvd_span_singleton]
    by_cases m : a * b ∈ P
    · obtain ⟨g, e, rfl⟩ := h P (Ideal.isPrime_of_prime p) m
      rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), smul_pow', e]
    obtain rfl | pos := eq_or_ne n 0
    · simp
    exact iff_of_false (fun i => m (P.mul_mem_right _ (P.pow_le_self pos i))) fun i => m (P.mul_mem_left _ (P.pow_le_self pos i))
  rw [mul_ne_zero_iff] at ne
  obtain ⟨u, rfl⟩ : Associated a b := Ideal.span_singleton_eq_span_singleton.1 <| dvd_antisymm
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (by simp [ne])).2 fun P p => (same P p).le)
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (by simp [ne])).2 fun P p => (same P p).ge)
  have : u ∈ Units.torsion K := (Units.mem_torsion K).2 fun w => by
    rw [← w.norm_embedding_eq]; simpa [ne.1] using norm w.embedding
  rw [← Units.rootsOfUnity_eq_torsion, mem_rootsOfUnity'] at this
  rw [mul_pow, this, mul_one]

theorem exists_real_powers (E : Subfield ℂ) [NumberField E] : ∃ m > 0, ∃ V : Set GalQ, IsOpen V ∧ V.Nonempty ∧ ∀ᶠ p : Nat.Primes in cofinite,
    ∀ σ ∈ V, IsFrobMod p σ → ∀ α ∈ E, IsIntegral ℤ α → ∀ n : ℕ, (∀ τ : ℂ ≃+* ℂ, ‖τ α‖ ^ 2 = (p : ℝ) ^ n) → α ^ (m : ℕ) = conj α ^ m := by
  obtain ⟨K, _, _, e, onto⟩ : ∃ (K : IntermediateField ℚ Qbar) (_ : NumberField K) (_ : IsGalois ℚ K) (e : K →+* ℂ), ∀ α ∈ E, ∃ a, e a = α := by
    let e : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
    obtain ⟨x, gen⟩ := Field.exists_primitive_element ℚ E
    obtain ⟨y, eq⟩ := IsIntegral.mem_range_algHom_of_minpoly_splits ((Algebra.IsIntegral.isIntegral x).map E.subtype.toRatAlgHom) (IsAlgClosed.splits _) e
    let K := FiniteGaloisIntermediateField.adjoin ℚ {y}
    have : ⊤ ≤ (K.1.map e).comap E.subtype.toRatAlgHom :=
      gen ▸ IntermediateField.adjoin_simple_le_iff.2 ⟨y, FiniteGaloisIntermediateField.subset_adjoin ℚ _ rfl, eq⟩
    refine ⟨K, {to_finiteDimensional := K.2}, K.3, e.comp K.1.val, fun α m => ?_⟩
    obtain ⟨a, i, e⟩ := @this ⟨α, m⟩ trivial
    exact ⟨⟨a, i⟩, e⟩
  obtain ⟨c, bar⟩ : ∃ c : Gal(K/ℚ), ∀ a, e (c a) = conj (e a) :=
    have ⟨c, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) e (ComplexEmbedding.conjugate e) (Subsingleton.elim ..)
    ⟨c.symm, fun a => congr($h a)⟩
  obtain ⟨τ, lift⟩ := GalQ.res_surjective K c
  refine ⟨_, Units.torsionOrder_pos K, (τ⁻¹ * ·) ⁻¹' K.fixingSubgroup, K.fixingSubgroup_isOpen.preimage (by fun_prop), ⟨τ, by simp⟩, ?_⟩
  filter_upwards [eventually_primes_iff.2 (eventually_inertia_le K)] with p un σ near frob α m int n norm
  obtain ⟨a, rfl⟩ := onto α m
  obtain ⟨a, rfl⟩ : ∃ b : 𝓞 K, b = a := ⟨⟨a, (isIntegral_algHom_iff e.toIntAlgHom e.injective).1 int⟩, rfl⟩
  have size (φ : K →+* ℂ) : φ a * conj (φ a) = (p : ℂ) ^ n := by
    obtain ⟨τ, h⟩ := Relations.exists_automorphism_root (z := e.toRatAlgHom a) (z' := φ.toRatAlgHom a) <| by
      rw [minpoly.algHom_eq _ e.injective, mem_aroots, aeval_algHom_apply, minpoly.aeval, map_zero]
      exact ⟨minpoly.ne_zero_of_finite _ _, rfl⟩
    rw [Complex.mul_conj', ← show τ (e a) = φ a from h]; exact mod_cast norm τ
  have prod : a * c • a = (p : 𝓞 K) ^ n := RingOfIntegers.ext (e.injective (by simpa [← bar] using! size e))
  have ne : a * c • a ≠ 0 := by simp [prod, p.2.ne_zero]
  have all (φ : K →+* ℂ) : φ (c a) = conj (φ a) := mul_left_cancel₀ (by simpa using left_ne_zero_of_mul ne) <|
    Eq.trans (by simpa using! congr(φ (algebraMap _ K $prod))) (size φ).symm
  obtain ⟨P, _, over', f⟩ := frob.res K un
  rw [show GalQ.res K σ = c by rw [← lift, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]; exact (GalQ.res_eq_one K).2 near,
    ← isArithFrobAt_iff p.2 over'] at f
  have := pow_eq_of_primes ne (fun φ => ((congrArg _ (all φ)).trans (Complex.norm_conj _)).symm) fun Q q m => by
    have := Arithmetic.liesOver p.2 over'
    have := Arithmetic.liesOver p.2 (q.mem_of_pow_mem n (prod ▸ m))
    obtain ⟨g, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (.span {((p : ℕ) : ℤ)}) P Q Gal(K/ℚ)
    refine ⟨g * c * g⁻¹, (f.conj g).mem_stabilizer, ?_⟩
    rw [mul_smul, mul_smul, ← eq_inv_smul_iff]
    exact RingOfIntegers.ext (e.injective ((bar _).trans (all (e.comp g⁻¹.toRingHom)).symm))
  simpa [← bar] using! congr(e (algebraMap _ K $this))

end GaussianFoundations.SlidingFunctions.Packets
