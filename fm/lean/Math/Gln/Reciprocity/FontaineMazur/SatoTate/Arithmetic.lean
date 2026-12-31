import Gln.Reciprocity.FontaineMazur.SatoTate.Frobenius
import Gln.Reciprocity.FontaineMazur.SatoTate.Density
import Gln.Reciprocity.FontaineMazur.Character.Means
import Gln.Reciprocity.FontaineMazur.SatoTate.Constituent

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter FontaineMazurTheory.Traces.Galois
open FontaineMazurTheory.Character (IsTrace IsIrreducibleTrace IsSummand eigenvalues)

namespace FontaineMazurTheory.SatoTate

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] {ℓ r w w' : ℕ} [Fact ℓ.Prime]
  {τ τ' : Gal(Ω/F) → PadicAlgCl ℓ}

def IsArithmeticTrace (w : ℕ) (τ : Gal(Ω/F) → PadicAlgCl ℓ) : Prop :=
  ∃ bad, Character.IsArithmetic bad (inclusion Ω F).range w (Function.extend (inclusion Ω F) τ 0)

def frobeniusTrace (ι : PadicAlgCl ℓ →+* ℂ) (w : ℕ) (τ : Gal(Ω/F) → PadicAlgCl ℓ) (𝔭 : HeightOneSpectrum (𝓞 F)) : ℂ :=
  ι (τ (frob Ω 𝔭)) / (√(Ideal.absNorm 𝔭.asIdeal) : ℝ) ^ w

variable {bad : Finset ℕ} {T : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem extend_inclusion_eq (zero : ∀ g ∉ (inclusion Ω F).range, T g = 0) (eq : ∀ σ, τ σ = T (inclusion Ω F σ)) :
    Function.extend (inclusion Ω F) τ 0 = T := by
  funext g
  by_cases mem : g ∈ (inclusion Ω F).range
  · obtain ⟨σ, rfl⟩ := mem
    rw [Character.Euler.inclusion_injective.extend_apply, eq]
  · exact (Function.extend_apply' _ _ _ mem).trans (zero g mem).symm

theorem isTrace_extend_inclusion (h : IsTrace ⊤ τ) : IsTrace (inclusion Ω F).range (Function.extend (inclusion Ω F) τ 0) := by
  obtain ⟨n, ρ, eq⟩ := h.exists_rep
  let e := Subgroup.topEquiv.trans (MonoidHom.ofInjective (Character.Euler.inclusion_injective (F := F) (Ω := Ω)))
  refine ⟨fun _ => Function.extend_apply' _ _ _, n, ρ.comp e.symm.toMonoidHom, e.surjective.forall.2 fun g => ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply, ← eq]
  exact Character.Euler.inclusion_injective.extend_apply _ _ g.1

theorem IsArithmeticTrace.of_subgroup (h : Character.IsArithmetic bad (inclusion Ω F).range w T) :
    IsArithmeticTrace w (T ∘ inclusion Ω F) :=
  ⟨bad, by rwa [extend_inclusion_eq (τ := T ∘ inclusion Ω F) h.isTrace.zero fun _ => rfl]⟩

theorem IsArithmeticTrace.exists_subgroup (h : IsArithmeticTrace w τ) :
    ∃ bad T, T ∘ inclusion Ω F = τ ∧ Character.IsArithmetic bad (inclusion Ω F).range w T :=
  h.imp fun _ h => ⟨_, Function.extend_comp Character.Euler.inclusion_injective _ _, h⟩

open Character.Euler in
private theorem sumOfNorm_eq_degree_one (a : HeightOneSpectrum (𝓞 F) → ℂ) {p : ℕ} (hp : p.Prime) :
    sumOfNorm a p = ∑ 𝔭 ∈ primesAbove F {p} with residueDegree 𝔭 = 1, a 𝔭 :=
  finsum_cond_eq_sum_of_cond_iff _ fun {𝔭} _ => by
    rw [Finset.mem_filter, mem_primesAbove_singleton, ← hp.pow_eq_iff, pow_residueDegree]
    rfl

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem IsArithmeticTrace.of_rat (h : Character.IsArithmetic bad ⊤ w T) : IsArithmeticTrace w (T ∘ inclusion Ω F) := by
  have isOpen : IsOpen ((inclusion Ω F).range : Set Gal(Ω/ℚ)) := (isOpenEmbedding_inclusion Ω F).isOpen_range
  obtain ⟨bad', inertia, sub⟩ := ((Character.eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop bad)).exists
  convert of_subgroup ((h.mono sub).restrict le_top isOpen inertia) using 1
  exact funext fun σ => (Character.res_of_mem (MonoidHom.mem_range.2 ⟨σ, rfl⟩)).symm

theorem isArithmeticTrace_of_polynomials {E : Type} [Field E] [NumberField E] {j : E →+* PadicAlgCl ℓ}
    {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)} {S : Finset (HeightOneSpectrum (𝓞 F))} {P : HeightOneSpectrum (𝓞 F) → E[X]}
    (hρ : Continuous ρ) (h : Character.Euler.HasPolynomials S ρ fun 𝔭 => (P 𝔭).map j)
    (integral : ∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n))
    (pure : ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) :
    IsArithmeticTrace w fun σ => (ρ σ).val.trace :=
  ⟨_, h.isArithmetic hρ integral (by simpa only [Character.Euler.absNorm_rpow] using pure)⟩

variable (F Ω ℓ) in
theorem isArithmeticTrace_tate_pow (k : ℕ) : IsArithmeticTrace (2 * k) ⇑(tate F Ω ℓ ^ k) := by
  have := Character.isArithmetic_prod (Finset.mem_singleton_self ℓ)
    (fun _ => (Character.isTate_inverseCyclotomic Ω ℓ).isArithmetic) (Finset.range k)
  rw [Finset.sum_const, Finset.prod_const, Finset.card_range, smul_eq_mul, mul_comm] at this
  exact .of_rat this

namespace IsArithmeticTrace

theorem isTrace (h : IsArithmeticTrace w τ) : IsTrace ⊤ τ := by
  replace h := h.exists_subgroup
  obtain ⟨bad, T, rfl, h⟩ := h
  simpa using h.isTrace.comp (inclusion Ω F)

theorem mul (h : IsArithmeticTrace w τ) (h' : IsArithmeticTrace w' τ') : IsArithmeticTrace (w + w') (τ * τ') := by
  replace h := h.exists_subgroup
  obtain ⟨bad, T, rfl, h⟩ := h
  replace h' := h'.exists_subgroup
  obtain ⟨bad', T', rfl, h'⟩ := h'
  exact of_subgroup ((h.mono Finset.subset_union_left).mul (h'.mono Finset.subset_union_right))

theorem dual (h : IsArithmeticTrace w τ) : IsArithmeticTrace w fun g => tate F Ω ℓ g ^ w * τ g⁻¹ := by
  replace h := h.exists_subgroup
  obtain ⟨bad, T, rfl, h⟩ := h
  exact of_subgroup (h.dual (Character.isTate_inverseCyclotomic Ω ℓ))

theorem of_isSummand (h : IsArithmeticTrace w τ) (sum : IsSummand ⊤ τ' τ) : IsArithmeticTrace w τ' := by
  refine h.imp fun bad h => h.of_isSummand ⟨isTrace_extend_inclusion sum.left, ?_⟩
  rw [← Function.extend_sub, sub_zero]
  exact isTrace_extend_inclusion sum.right

theorem pure (h : IsArithmeticTrace w τ) (ι : PadicAlgCl ℓ →+* ℂ) : ∀ᶠ 𝔭 in cofinite, ∀ φ, IsFrobenius 𝔭 φ →
    ∀ α ∈ eigenvalues τ φ, ‖ι α‖ = √(Ideal.absNorm 𝔭.asIdeal) ^ w := by
  replace h := h.exists_subgroup
  obtain ⟨bad, T, rfl, h⟩ := h
  filter_upwards [DeRham.Purity.eventually_exists_isFrobeniusAt F Ω, DeRham.Purity.eventually_residueChar_notMem F bad]
  rintro 𝔭 ⟨σ, ψ, hσ, hψ, eq⟩ good φ hφ α hα
  have := h.pure ⟨𝔭.residueChar_prime, good, hψ⟩ _ ⟨σ, eq.symm⟩ α
  rw [pow_mul, Character.Euler.pow_residueDegree, eq] at this
  refine (this ?_).norm_eq_pow ι
  simpa only [eigenvalues, Function.comp_apply, map_pow, hσ.apply_pow_eq hφ h.toIsPureTrace good] using hα

theorem bounded (h : IsArithmeticTrace w τ) (ι : PadicAlgCl ℓ →+* ℂ) : ∃ C, ∀ 𝔭, ‖frobeniusTrace ι w τ 𝔭‖ ≤ C := by
  suffices ∀ᶠ 𝔭 in cofinite, ‖frobeniusTrace ι w τ 𝔭‖ ≤ ‖ι (τ 1)‖ from
    (isBoundedUnder_of_eventually_le this).bddAbove_range_of_cofinite.imp fun C hC 𝔭 => hC ⟨𝔭, rfl⟩
  filter_upwards [h.pure ι] with 𝔭 pure
  have mem := Subgroup.mem_top (frob Ω 𝔭)
  rw [frobeniusTrace, norm_div, ← h.isTrace.sum_eigenvalues mem, ← h.isTrace.cast_card_eigenvalues mem, map_multiset_sum]
  refine div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ((norm_multiset_sum_le _).trans_eq ?_)
  rw [Multiset.map_map, Function.comp_def, Multiset.map_congr rfl (pure _ (isFrobenius_frob Ω 𝔭))]
  simp [abs_of_nonneg]

theorem exists_induced (h : IsArithmeticTrace w τ) (irr : IsIrreducibleTrace ⊤ τ) (ne : ∀ k : ℕ, τ ≠ ⇑(tate F Ω ℓ ^ k))
    (ι : PadicAlgCl ℓ →+* ℂ) : ∃ (bad : Finset ℕ) (τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ), Character.IsArithmetic bad ⊤ w τ' ∧
      Character.HasMean (Character.normalTrace ι w τ') 0 ∧
      ∀ p ∉ bad, p.Prime → Character.normalTrace ι w τ' p = sumOfNorm (frobeniusTrace ι w τ) p := by
  replace h := h.exists_subgroup
  obtain ⟨bad, T, rfl, h⟩ := h
  have := h.finiteIndex
  refine ⟨bad ∪ Primes.ramified F, _, h.induce.mono Finset.subset_union_left, ?_, fun p good prime => ?_⟩
  · obtain ⟨k, rfl | rfl⟩ := w.even_or_odd'
    swap
    · exact h.induce.hasMean_odd ⟨k, rfl⟩ ι
    have zero := (isIrreducibleTrace_twist irr (invMonoidHom.comp (tate F Ω ℓ ^ k))).hasAverage_zero fun eq =>
      ne k (funext fun σ => (eq_of_inv_mul_eq_one (congrFun eq σ)).symm)
    rw [mul_comm] at zero
    rw [← map_zero ι]
    refine h.induce.hasMean_even (Character.isTate_inverseCyclotomic Ω ℓ) ι (h.isTrace.hasAverage_ind_mul _ ?_)
    simp only [map_inv]
    exact zero
  rw [Finset.notMem_union] at good
  have unramified := Primes.not_dvd_discr prime good.2
  have sum := Character.Euler.ind_pow_eq_sum h.isTrace.conj prime unramified (Primes.isFrobenius_frob Ω prime) (i := 1)
    (c := fun 𝔭 => if Character.Euler.residueDegree 𝔭 = 1 then T (inclusion Ω F (frob Ω 𝔭)) else 0) <| by
      rintro 𝔭 ψ rfl above
      split_ifs with degree
      · obtain ⟨σ, eq, hσ⟩ := above.exists_pow_eq unramified
        rw [← degree, eq]
        simpa only [pow_one] using
          DeRham.Purity.IsFrobeniusAt.apply_pow_eq (σ := σ⁻¹) hσ (isFrobenius_frob Ω 𝔭) h.toIsPureTrace good.1 1
      · exact h.isTrace.zero _ (by rwa [above.pow_mem_iff unramified, Nat.dvd_one])
  rw [pow_one] at sum
  rw [Character.normalTrace, sum, sumOfNorm_eq_degree_one _ prime, Finset.sum_filter, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun 𝔭 mem => ?_
  split_ifs with degree
  · rw [frobeniusTrace, ← Character.Euler.pow_residueDegree, degree, Character.Euler.mem_primesAbove_singleton.1 mem]
    simp
  · simp

theorem hasNaturalMean_zero (h : IsArithmeticTrace w τ) (irr : IsIrreducibleTrace ⊤ τ) (ne : ∀ k : ℕ, τ ≠ ⇑(tate F Ω ℓ ^ k))
    (ι : PadicAlgCl ℓ →+* ℂ) : HasNaturalMean (frobeniusTrace ι w τ) 0 :=
  let ⟨bad, _, _, mean, eq⟩ := h.exists_induced irr ne ι
  hasNaturalMean_of_hasMean (h.bounded ι) (mean.congr bad eq)

end IsArithmeticTrace

end FontaineMazurTheory.SatoTate
