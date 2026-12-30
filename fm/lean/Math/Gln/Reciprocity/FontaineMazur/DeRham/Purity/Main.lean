import Gln.Reciprocity.FontaineMazur.DeRham.Purity.Weights
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.TateTwist
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.Constituent
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.FrobeniusPolynomials
import Gln.Reciprocity.FontaineMazur.Character.Constituents

noncomputable section

open NumberField IsDedekindDomain Filter FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler

namespace FontaineMazurTheory.DeRham

open Purity

variable {Ω n : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Fintype n] [DecidableEq n]
  {ℓ : ℕ} [Fact ℓ.Prime] {M : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]}

theorem HasIntegralTraces.exists_isSummand (h : HasIntegralTraces M) (U : Traces.UPlus)
    {H : Subgroup Gal(Ω/ℚ)} (isOpen : IsOpen (H : Set Gal(Ω/ℚ))) {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (irr : IsIrreducibleTrace H τ) (coeff : IsCoefficientOn H τ (overClosure M)) :
    ∃ bad w τ', IsArithmetic bad H w τ' ∧ IsSummand H τ τ' := by
  obtain ⟨bad, s, T, hT, sum⟩ := h.exists_sum U
  obtain ⟨bad', inertia, le⟩ := ((eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop bad)).exists
  have arithmetic (w) := ((hT w).mono le).restrict le_top isOpen inertia
  obtain ⟨w, hw⟩ := coeff.exists_isSummand irr (s := s) (fun w => (arithmetic w).isTrace) fun g hg => by
    simp only [res_of_mem hg, ← sum]
    exact (AddMonoidHom.map_trace (toClosure ℓ) (M g)).symm
  exact ⟨_, w, _, arithmetic w, hw⟩

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω] {r : ℕ}
  {ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)}

omit [IsGalois ℚ Ω] [IsAlgClosed Ω] in
theorem Purity.NoStableSubspace.twist (irr : NoStableSubspace ρ) (t : ℕ) : NoStableSubspace (tateTwist ρ t) := by
  refine fun W stable => irr W fun σ v hv => ?_
  have := stable σ v hv
  rwa [val_tateTwist, Matrix.smul_mulVec,
    W.smul_mem_iff ((((Group.isUnit _).map (normCharacter Ω ℓ)).map (toClosure ℓ)).pow t).ne_zero] at this

theorem HasIntegralTwist.exists_isArithmeticOfWeight (h : HasIntegralTwist M) (U : Traces.UPlus)
    (irr : NoStableSubspace ρ) (coeff : IsCoefficient M fun σ => (ρ σ).val.trace) :
    ∃ t w, IsArithmeticOfWeight (tateTwist ρ t) w := by
  obtain rfl | pos := r.eq_zero_or_pos
  · exact ⟨0, 0, ℚ, inferInstance, inferInstance, Rat.castHom _, ∅, 1,
      fun _ _ _ _ _ => ⟨fun _ _ => Subsingleton.elim _ _, by simp⟩,
      fun _ _ n => by cases n <;> simp [Polynomial.coeff_one, isIntegral_one, isIntegral_zero], by simp⟩
  obtain ⟨t, integral⟩ := h.exists_hasIntegralTraces
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 coeff
  obtain ⟨bad, w, τ, arithmetic, summand⟩ := integral.exists_isSummand U (H := (inclusion Ω K).range)
    (isOpenEmbedding_inclusion Ω K).isOpen_range (isIrreducibleTrace_extendedTrace pos (irr.twist t))
    ⟨∑ a, c a • Matrix.entryLinearMap _ _ a.1 a.2, by
      rintro _ ⟨σ, rfl⟩
      rw [extendedTrace_inclusion, val_tateTwist, Matrix.trace_smul, ← congrFun eq σ]
      simp [Finset.mul_sum, mul_left_comm, algebraMap_coe]⟩
  exact ⟨t, w, (irr.twist t).isArithmeticOfWeight (arithmetic.of_isSummand summand)⟩

theorem HasIntegralTwist.exists_polynomials (h : HasIntegralTwist M) (U : Traces.UPlus)
    (irr : NoStableSubspace ρ) (coeff : IsCoefficient M fun σ => (ρ σ).val.trace) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (m w : ℕ)
      (S : Finset (HeightOneSpectrum (𝓞 K))) (P : HeightOneSpectrum (𝓞 K) → Polynomial E),
      (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ∀ σ : Gal(Ω/K),
        (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        ((Ideal.absNorm 𝔭.asIdeal : PadicAlgCl ℓ) ^ m • (ρ σ⁻¹).val).charpoly = (P 𝔭).map j) ∧
      (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
      ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
        ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) := by
  classical
  obtain ⟨m, w, E, _, _, j, S, P, poly, integral, pure⟩ := h.exists_isArithmeticOfWeight U irr coeff
  refine ⟨E, inferInstance, inferInstance, j, m, w, S ∪ primesAbove K {ℓ}, P, ?_⟩
  simp only [Finset.notMem_union, mem_primesAbove_singleton]
  refine ⟨fun 𝔭 good 𝔓 max lies σ acts => ?_, fun 𝔭 good => integral 𝔭 good.1, fun 𝔭 good => pure 𝔭 good.1⟩
  rw [← val_tateTwist_of_acts ρ m
    (natCast_notMem_of_ne max.ne_top 𝔭.residueChar_prime Fact.out good.2 (residueChar_mem lies)) acts]
  exact (poly 𝔭 good.1 𝔓 max lies).2 σ acts

end FontaineMazurTheory.DeRham
