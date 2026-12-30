import Gln.Reciprocity.FontaineMazur.Character.Reduction.Frobenius

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter Topology FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.Character.Euler

theorem sum_roots_pow_mem_range {E k : Type} [Field E] [CharZero E] [Field k] [IsAlgClosed k] (j : E →+* k)
    (P : E[X]) (n : ℕ) : ((P.map j).roots.map (· ^ n)).sum ∈ Set.range j := by
  let := j.toAlgebra
  have : IsGalois E P.SplittingField := ⟨⟩
  have key {L : Type} [Field L] [Algebra E L] (g : P.SplittingField →ₐ[E] L) :
      g ((P.aroots P.SplittingField).map (· ^ n)).sum = ((P.map (algebraMap E L)).roots.map (· ^ n)).sum := by
    rw [← g.comp_algebraMap, ← Polynomial.map_map, (SplittingField.splits P).roots_map]
    simp [map_multiset_sum]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := E) _).2 fun σ => key σ.toAlgHom
  have := key (IsAlgClosed.lift (M := k))
  rw [← ha, AlgHom.commutes] at this
  exact ⟨a, this⟩

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {ℓ r p w : ℕ}
  {S : Finset (HeightOneSpectrum (𝓞 F))} {𝔭 : HeightOneSpectrum (𝓞 F)}

variable (ℓ S) in
def badPrimes : Finset ℕ := insert ℓ (Finset.Iic (discr F).natAbs ∪ S.image HeightOneSpectrum.residueChar)

theorem natAbs_discr_lt (good : p ∉ badPrimes ℓ S) : (discr F).natAbs < p :=
  not_le.1 fun le => good (by simp [badPrimes, le])

theorem not_dvd_discr (good : p ∉ badPrimes ℓ S) : ¬(p : ℤ) ∣ discr F := fun dvd =>
  (natAbs_discr_lt good).not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natCast_dvd.1 dvd))

theorem notMem_of_good (good : 𝔭.residueChar ∉ badPrimes ℓ S) : 𝔭 ∉ S := fun mem =>
  good (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)))

variable [Fact ℓ.Prime] (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ))

variable (S) in
def HasPolynomials (Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]) : Prop :=
  ∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → (∀ σ ∈ 𝔓.inertia Gal(Ω/F), ρ σ = 1) ∧
    ∀ σ : Gal(Ω/F), (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → (ρ σ⁻¹).val.charpoly = Q 𝔭

variable [CharZero Ω] {φ : Gal(Ω/ℚ)}

def extendedTrace : Gal(Ω/ℚ) → PadicAlgCl ℓ := Function.extend (inclusion Ω F) (fun σ => (ρ σ).val.trace) 0

theorem inclusion_injective : Function.Injective (inclusion Ω F) := AlgEquiv.restrictScalars_injective ℚ

theorem extendedTrace_inclusion (σ : Gal(Ω/F)) : extendedTrace ρ (inclusion Ω F σ) = (ρ σ).val.trace :=
  inclusion_injective.extend_apply ..

theorem extendedTrace_of_notMem (g : Gal(Ω/ℚ)) (h : g ∉ (inclusion Ω F).range) : extendedTrace ρ g = 0 :=
  Function.extend_apply' _ _ _ h

theorem extendedTrace_one : extendedTrace ρ 1 = r := by
  rw [← map_one (inclusion Ω F), extendedTrace_inclusion]
  simp

def rangeRep : (inclusion Ω F).range →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) :=
  (Units.coeHom _).comp (ρ.comp (MonoidHom.ofInjective inclusion_injective).symm.toMonoidHom)

theorem rangeRep_apply (σ : Gal(Ω/F)) : rangeRep ρ ⟨inclusion Ω F σ, σ, rfl⟩ = (ρ σ).val :=
  congrArg (fun σ => (ρ σ).val) ((MonoidHom.ofInjective inclusion_injective).symm_apply_apply σ)

theorem extendedTrace_eq (h : (inclusion Ω F).range) : extendedTrace ρ h = (rangeRep ρ h).trace := by
  obtain ⟨_, σ, rfl⟩ := h
  rw [rangeRep_apply, extendedTrace_inclusion]

theorem isTrace_extendedTrace : IsTrace (inclusion Ω F).range (extendedTrace ρ) :=
  ⟨extendedTrace_of_notMem ρ, r, rangeRep ρ, extendedTrace_eq ρ⟩

variable {ρ}

theorem isIrreducibleTrace_extendedTrace (pos : 0 < r) (irr : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
    (∀ σ, ∀ v ∈ W, (ρ σ).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    IsIrreducibleTrace (inclusion Ω F).range (extendedTrace ρ) :=
  isIrreducibleTrace_of_irreducible pos (rangeRep ρ) (fun W h => irr W fun σ => rangeRep_apply ρ σ ▸ h _)
    (extendedTrace_of_notMem ρ) (extendedTrace_eq ρ)

variable {Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]}

theorem HasPolynomials.exists_pow_eq (h : HasPolynomials S ρ Q) (good : 𝔭.residueChar ∉ badPrimes ℓ S)
    (hφ : IsFrobeniusOver 𝔭 φ) : ∃ σ, φ ^ residueDegree 𝔭 = inclusion Ω F σ ∧ (ρ σ).val.charpoly = Q 𝔭 := by
  obtain ⟨σ, eq, 𝔓, max, lies, acts⟩ := hφ.exists_pow_eq (not_dvd_discr good)
  exact ⟨_, eq, (h 𝔭 (notMem_of_good good) 𝔓 max lies).2 σ acts⟩

theorem HasPolynomials.extendedTrace_pow (h : HasPolynomials S ρ Q) (good : 𝔭.residueChar ∉ badPrimes ℓ S)
    (hφ : IsFrobeniusOver 𝔭 φ) (i : ℕ) : extendedTrace ρ (φ ^ i) = powerSum (residueDegree 𝔭) (Q 𝔭).roots i := by
  by_cases dvd : residueDegree 𝔭 ∣ i
  · obtain ⟨n, rfl⟩ := dvd
    obtain ⟨σ, eq, char⟩ := h.exists_pow_eq good hφ
    rw [powerSum_mul (residueDegree_pos 𝔭), pow_mul, eq, (isTrace_extendedTrace ρ).apply_pow ⟨σ, rfl⟩, ← char,
      ← rangeRep_apply, ← eigenvalues_eq_roots _ (extendedTrace_eq ρ)]
  · rw [powerSum, if_neg dvd, extendedTrace_of_notMem _ _ (mt (hφ.pow_mem_iff (not_dvd_discr good) i).1 dvd)]

variable [IsGalois ℚ Ω]

theorem HasPolynomials.monic (h : HasPolynomials S ρ Q) (good : 𝔭.residueChar ∉ badPrimes ℓ S) :
    (Q 𝔭).Monic ∧ (Q 𝔭).natDegree = r := by
  obtain ⟨φ, hφ⟩ := exists_isFrobeniusOver Ω 𝔭
  obtain ⟨σ, -, eq⟩ := h.exists_pow_eq good hφ
  simp [← eq, Matrix.charpoly_monic]

theorem HasPolynomials.exists_natDegree_le (h : HasPolynomials S ρ Q) : ∃ R, ∀ 𝔭, (Q 𝔭).natDegree ≤ R := by
  refine ⟨r ⊔ (primesAbove F (badPrimes ℓ S)).sup fun 𝔭 => (Q 𝔭).natDegree, fun 𝔭 => ?_⟩
  by_cases bad : 𝔭.residueChar ∈ badPrimes ℓ S
  · exact le_sup_of_le_right (Finset.le_sup (f := fun 𝔭 => (Q 𝔭).natDegree) (mem_primesAbove.2 bad))
  · exact le_sup_of_le_left (h.monic bad).2.le

theorem continuous_extendedTrace (hρ : Continuous ρ) : Continuous (extendedTrace ρ) := by
  have emb := isOpenEmbedding_inclusion Ω F
  refine continuous_iff_continuousAt.2 fun g => ?_
  by_cases mem : g ∈ (inclusion Ω F).range
  · obtain ⟨σ, rfl⟩ := mem
    exact emb.continuousAt_iff.1 ((Units.continuous_val.comp hρ).matrix_trace.congr
      fun σ => (extendedTrace_inclusion ρ σ).symm).continuousAt
  · exact EventuallyEq.continuousAt (y := 0) (eventually_of_mem
      (((inclusion Ω F).range.isClosed_of_isOpen emb.isOpen_range).compl_mem_nhds mem) (extendedTrace_of_notMem ρ))

theorem HasPolynomials.inertiaOutside_le (h : HasPolynomials S ρ Q) (hρ : Continuous ρ) :
    inertiaOutside Ω (badPrimes ℓ S) ≤ ρ.ker.map (inclusion Ω F) := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
    ((isOpenEmbedding_inclusion Ω F).continuous.isClosedMap _ (isClosed_singleton.preimage hρ))
  rintro σ ⟨p, good, hp, 𝔓, max, mem, hσ⟩
  obtain ⟨σ, rfl⟩ := unramifiedFrom_range Ω F p hp (natAbs_discr_lt good) 𝔓 max mem hσ
  obtain ⟨𝔭, eq, rfl⟩ := exists_eq_comap hp mem (algebraMap (𝓞 F) _)
  exact ⟨σ, (h 𝔭 (notMem_of_good good) 𝔓 max ⟨eq⟩).1 σ hσ, rfl⟩

theorem HasPolynomials.isArithmetic {E : Type} [Field E] [NumberField E] {j : E →+* PadicAlgCl ℓ}
    {P : HeightOneSpectrum (𝓞 F) → E[X]} (h : HasPolynomials S ρ fun 𝔭 => (P 𝔭).map j) (hρ : Continuous ρ)
    (integral : ∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n))
    (pure : ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = √𝔭.residueChar ^ (residueDegree 𝔭 * w)) :
    IsArithmetic (badPrimes ℓ S) (inclusion Ω F).range w (extendedTrace ρ) where
  ell_mem := Finset.mem_insert_self ..
  isOpen := (isOpenEmbedding_inclusion Ω F).isOpen_range
  inertia_le := (h.inertiaOutside_le hρ).trans (Subgroup.map_le_range ..)
  isTrace := isTrace_extendedTrace ρ
  continuous := continuous_extendedTrace hρ
  unramified σ hσ g := by
    obtain ⟨σ, ker, rfl⟩ := h.inertiaOutside_le hρ hσ
    by_cases mem : g ∈ (inclusion Ω F).range
    · obtain ⟨g, rfl⟩ := mem
      rw [← map_mul, extendedTrace_inclusion, extendedTrace_inclusion, map_mul, MonoidHom.mem_ker.1 ker, mul_one]
    · rw [extendedTrace_of_notMem ρ g mem, extendedTrace_of_notMem]
      rwa [Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨σ, rfl⟩)]
  pure {p φ} hφ i mem := by
    obtain ⟨𝔭, rfl, above⟩ := exists_prime_below F hφ.prime hφ.isFrobenius
    obtain ⟨n, rfl⟩ := (above.pow_mem_iff (not_dvd_discr hφ.good) i).1 mem
    have monic := (h.monic hφ.good).1
    have notMem := notMem_of_good hφ.good
    rw [eigenvalues_eq (Z := ((P 𝔭).map j).roots.map (· ^ n)) fun i => by
      rw [← pow_mul, h.extendedTrace_pow hφ.good above, mul_assoc, powerSum_mul (residueDegree_pos 𝔭)]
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
    rw [h.extendedTrace_pow hφ.good above, powerSum]
    split_ifs
    exacts [sum_roots_pow_mem_range .., zero_mem _]

end FontaineMazurTheory.Character.Euler
