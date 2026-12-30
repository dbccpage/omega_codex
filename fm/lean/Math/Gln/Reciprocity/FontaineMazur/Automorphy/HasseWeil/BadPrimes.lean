import Gln.Reciprocity.FontaineMazur.Character.Reduction

open NumberField IsDedekindDomain Polynomial Filter Topology FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler

namespace FontaineMazurTheory.Automorphy.HasseWeil

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CharZero Ω] {ℓ r w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  {S : Finset (HeightOneSpectrum (𝓞 F))} {𝔭 : HeightOneSpectrum (𝓞 F)} {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]} {φ : Gal(Ω/ℚ)}

structure Covers (bad : Finset ℕ) (ℓ : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop where
  ell : ℓ ∈ bad
  unramified : ∀ {p}, p.Prime → p ∉ bad → ¬(p : ℤ) ∣ discr F
  notMem : ∀ {𝔭 : HeightOneSpectrum (𝓞 F)}, 𝔭.residueChar ∉ bad → 𝔭 ∉ S

namespace Covers

variable (c : Covers bad ℓ S)
include c

theorem trace_pow (h : HasPolynomials S ρ Q) (good : 𝔭.residueChar ∉ bad) (hφ : IsFrobeniusOver 𝔭 φ) :
    (Q 𝔭).Monic ∧ ∀ i, extendedTrace ρ (φ ^ i) = powerSum (residueDegree 𝔭) (Q 𝔭).roots i := by
  have unramified := c.unramified 𝔭.residueChar_prime good
  obtain ⟨σ, eq, 𝔓, max, lies, acts⟩ := hφ.exists_pow_eq unramified
  rw [← (h 𝔭 (c.notMem good) 𝔓 max lies).2 σ acts]
  refine ⟨Matrix.charpoly_monic _, fun i => ?_⟩
  by_cases dvd : residueDegree 𝔭 ∣ i
  · obtain ⟨n, rfl⟩ := dvd
    rw [powerSum_mul (residueDegree_pos 𝔭), pow_mul, eq, (isTrace_extendedTrace ρ).apply_pow ⟨_, rfl⟩, ← rangeRep_apply,
      ← eigenvalues_eq_roots _ (extendedTrace_eq ρ)]
  · rw [powerSum, if_neg dvd, extendedTrace_of_notMem _ _ (mt (hφ.pow_mem_iff unramified i).1 dvd)]

variable [IsGalois ℚ Ω]

theorem inertia_le (h : HasPolynomials S ρ Q) (hρ : Continuous ρ) : inertiaOutside Ω bad ≤ ρ.ker.map (inclusion Ω F) := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
    ((isOpenEmbedding_inclusion Ω F).continuous.isClosedMap _ (isClosed_singleton.preimage hρ))
  rintro σ ⟨p, good, hp, 𝔓, max, mem, hσ⟩
  have := charP_quotient hp mem
  obtain ⟨σ, rfl⟩ : σ ∈ (inclusion Ω F).range := mem_range_inclusion (RingHom.congr_fun (ringHom_eq_of_not_dvd_discr (p := p)
    (ι := σ.toRingHom.comp (algebraMap F Ω)) (ι' := algebraMap F Ω) (Ideal.Quotient.mk 𝔓) (c.unramified hp good)
    fun a => Ideal.Quotient.eq.2 (hσ (algebraMap (𝓞 F) (𝓞 Ω) a))))
  obtain ⟨𝔭, eq, rfl⟩ := exists_eq_comap hp mem (algebraMap (𝓞 F) _)
  exact ⟨σ, (h 𝔭 (c.notMem good) 𝔓 max ⟨eq⟩).1 σ hσ, rfl⟩

theorem isArithmetic {E : Type} [Field E] [NumberField E] {j : E →+* PadicAlgCl ℓ}
    {P : HeightOneSpectrum (𝓞 F) → E[X]} (h : HasPolynomials S ρ fun 𝔭 => (P 𝔭).map j) (hρ : Continuous ρ)
    (integral : ∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n))
    (pure : ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = √𝔭.residueChar ^ (residueDegree 𝔭 * w)) :
    IsArithmetic bad (inclusion Ω F).range w (extendedTrace ρ) where
  ell_mem := c.ell
  isOpen := (isOpenEmbedding_inclusion Ω F).isOpen_range
  inertia_le := (c.inertia_le h hρ).trans (Subgroup.map_le_range ..)
  isTrace := isTrace_extendedTrace ρ
  continuous := continuous_extendedTrace hρ
  unramified σ hσ g := by
    obtain ⟨σ, ker, rfl⟩ := c.inertia_le h hρ hσ
    by_cases mem : g ∈ (inclusion Ω F).range
    · obtain ⟨g, rfl⟩ := mem
      rw [← map_mul, extendedTrace_inclusion, extendedTrace_inclusion, map_mul, MonoidHom.mem_ker.1 ker, mul_one]
    · rw [extendedTrace_of_notMem ρ g mem, extendedTrace_of_notMem]
      rwa [Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨σ, rfl⟩)]
  pure {p φ} hφ i mem := by
    obtain ⟨𝔭, rfl, above⟩ := exists_prime_below F hφ.prime hφ.isFrobenius
    obtain ⟨n, rfl⟩ := (above.pow_mem_iff (c.unramified hφ.prime hφ.good) i).1 mem
    have monic := (c.trace_pow h hφ.good above).1
    have notMem := c.notMem hφ.good
    rw [eigenvalues_eq (Z := ((P 𝔭).map j).roots.map (· ^ n)) fun i => by
      rw [← pow_mul, (c.trace_pow h hφ.good above).2, mul_assoc, powerSum_mul (residueDegree_pos 𝔭)]
      simp [pow_mul], Multiset.forall_mem_map_iff]
    refine fun α hα => ⟨.pow (.of_aeval_monic_of_isIntegral_coeff monic (fun zero => ?_) ?_ fun n => ?_) n, fun σ => ?_⟩
    · simp [monic.natDegree_eq_zero.1 zero] at hα
    · rw [(isRoot_of_mem_roots hα).eq_zero]
      exact isIntegral_zero
    · rw [coeff_map]
      exact map_isIntegral_int j (integral 𝔭 notMem n)
    · rw [map_pow, norm_pow, pure 𝔭 notMem (σ.comp j) (σ α), ← pow_mul _ _ n, pow_right_comm,
        Real.sq_sqrt (Nat.cast_nonneg _), mul_right_comm, Nat.cast_pow]
      rw [← Polynomial.map_map, (IsAlgClosed.splits _).roots_map]
      exact Multiset.mem_map_of_mem _ hα
  rational := by
    refine ⟨j.toRatAlgHom.fieldRange, (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional,
      fun hφ i => ?_⟩
    obtain ⟨𝔭, rfl, above⟩ := exists_prime_below F hφ.prime hφ.isFrobenius
    rw [(c.trace_pow h hφ.good above).2, powerSum]
    split_ifs
    exacts [sum_roots_pow_mem_range .., zero_mem _]

end Covers

theorem ind_one [IsGalois ℚ Ω] {k : Type} [Field k] (τ : Gal(Ω/ℚ) → k) : ind (inclusion Ω F).range τ 1 = Module.finrank ℚ F * τ 1 := by
  have := Subgroup.quotient_finite_of_isOpen (inclusion Ω F).range (isOpenEmbedding_inclusion Ω F).isOpen_range
  have := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ (inclusion Ω F).range)
  have index : Module.finrank ℚ F = (inclusion Ω F).range.index := by
    rw [show (inclusion Ω F).range = (algebraMap F Ω).toRatAlgHom.fieldRange.fixingSubgroup from Subgroup.ext fun φ => by
      rw [mem_range_inclusion_iff, IntermediateField.mem_fixingSubgroup_iff]; simp, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact (AlgEquiv.ofInjectiveField (algebraMap F Ω).toRatAlgHom).toLinearEquiv.finrank_eq
  simp [ind, finsum_eq_sum_of_fintype, index, Subgroup.index_eq_card]

end FontaineMazurTheory.Automorphy.HasseWeil
