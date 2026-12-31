import Gln.Reciprocity.FontaineMazur.Traces.Galois.Inertia

noncomputable section

open NumberField Topology Filter

namespace FontaineMazurTheory.Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem eventually_fixes (k : Type) [Field k] [Algebra k Ω] [Algebra.IsIntegral k Ω] {E : Type}
    [Field E] [NumberField E] (f : E →+* Ω) : ∀ᶠ σ : Gal(Ω/k) in 𝓝 1, ∀ x, σ (f x) = f x := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := k) (f b.gen)).mem_nhds (one_mem _)] with σ hσ
  exact AlgHom.congr_fun (b.algHom_ext (f := (σ.toRingHom.comp f).toRatAlgHom) (g := f.toRatAlgHom) hσ)

variable (Ω) (K : Type) [Field K] [NumberField K] [Algebra K Ω]

abbrev inclusion : Gal(Ω/K) →* Gal(Ω/ℚ) := AlgEquiv.restrictScalarsHom ℚ

variable {Ω K} in
theorem mem_range_inclusion {σ : Gal(Ω/ℚ)} (h : ∀ x, σ (algebraMap K Ω x) = algebraMap K Ω x) :
    σ ∈ (inclusion Ω K).range :=
  ⟨.ofRingEquiv (f := σ.toRingEquiv) h, rfl⟩

theorem unramifiedFrom_range : UnramifiedFrom ((discr K).natAbs + 1) (inclusion Ω K).range := by
  intro p hp le 𝔓 max mem σ hσ
  have : CharP (𝓞 Ω ⧸ 𝔓) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rwa [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
  refine mem_range_inclusion (RingHom.congr_fun (ringHom_eq_of_not_dvd_discr (p := p)
    (ι := σ.toRingHom.comp (algebraMap K Ω)) (ι' := algebraMap K Ω) (Ideal.Quotient.mk 𝔓)
    (fun dvd => ?_) fun a => Ideal.Quotient.eq.2 (hσ (algebraMap (𝓞 K) (𝓞 Ω) a))))
  have := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 dvd)
  omega

variable {Ω K} {A : Type} [Group A] (ρ : Gal(Ω/K) →* A)

abbrev inducedKernel : Subgroup Gal(Ω/ℚ) := (ρ.ker.map (inclusion Ω K)).normalCore

theorem exists_unramifiedFrom_inducedKernel
    (finite : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(Ω/K), ρ σ ≠ 1}.Finite) : ∃ first, UnramifiedFrom first (inducedKernel ρ) := by
  obtain ⟨B, hB⟩ := (finite.image fun 𝔭 => ringChar (𝓞 K ⧸ 𝔭)).bddAbove
  refine ⟨B + (discr K).natAbs + 1, .normalCore fun p hp le 𝔓 max mem σ hσ => ?_⟩
  obtain ⟨σ, rfl⟩ := unramifiedFrom_range Ω K p hp (by omega) 𝔓 max mem hσ
  refine ⟨σ, by_contra fun ne => ?_, rfl⟩
  have : p ≤ B := hB ⟨𝔓.under (𝓞 K), ⟨𝔓, max, inferInstance, σ, hσ, ne⟩,
    CharP.ringChar_of_prime_eq_zero hp <| by
      rwa [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
        map_natCast]⟩
  omega

variable [IsGalois ℚ Ω]

variable (Ω K) in
theorem isOpenEmbedding_inclusion : IsOpenEmbedding (inclusion Ω K) := by
  have : IsGalois K Ω := .tower_top_of_isGalois ℚ K Ω
  have continuous : Continuous (inclusion Ω K) := by
    refine continuous_of_continuousAt_one _ fun s hs => ?_
    rw [map_one, krullTopology_mem_nhds_one_iff] at hs
    obtain ⟨E, finite, sub⟩ := hs
    have : NumberField E := { to_finiteDimensional := finite }
    exact (eventually_fixes K (algebraMap E Ω)).mono fun σ hσ => sub hσ
  exact ⟨(continuous.isClosedEmbedding (AlgEquiv.restrictScalars_injective ℚ)).isEmbedding,
    (inclusion Ω K).range.isOpen_of_mem_nhds
      ((eventually_fixes ℚ (algebraMap K Ω)).mono fun _ => mem_range_inclusion)⟩

theorem finiteInertia_inducedKernel {p : ℕ} (finite : ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal →
    (p : 𝓞 Ω) ∈ 𝔓 → (ρ '' 𝔓.inertia Gal(Ω/K)).Finite) : FiniteInertia p (inducedKernel ρ) := by
  have emb := isOpenEmbedding_inclusion Ω K
  have := (inclusion Ω K).range.quotient_finite_of_isOpen emb.isOpen_range
  have := (inclusion Ω K).range.finiteIndex_of_finite_quotient
  refine .normalCore (fun 𝔓 max mem => ?_) (inclusion Ω K).range ?_
  · refine Subgroup.relIndex_ne_zero_trans (K := (inclusion Ω K).range ⊓ 𝔓.inertia Gal(Ω/ℚ)) ?_ ?_
    · rw [← Subgroup.map_comap_eq, Subgroup.relIndex_map_map_of_injective _ _ emb.injective,
        Subgroup.relIndex_ker]
      exact Nat.card_ne_zero.2 ⟨inferInstance, finite 𝔓 max mem⟩
    · rw [Subgroup.inf_relIndex_right]
      exact mt Subgroup.index_eq_zero_of_relIndex_eq_zero Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨τ, rfl⟩ _ ⟨σ, hσ, rfl⟩
    exact ⟨τ * σ * τ⁻¹, ρ.normal_ker.conj_mem σ hσ τ, by simp only [map_mul, map_inv]⟩

end FontaineMazurTheory.Traces.Galois
