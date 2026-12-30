import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.CorollarySteps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedTraces
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.GeometricDirectSum
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Subquotients
import Gln.Reciprocity.FontaineMazur.DeRham.Main
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.JordanHolder
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.IntegerCoefficients

set_option autoImplicit false

noncomputable section

open Matrix Filter NumberField IsDedekindDomain FontaineMazurTheory.SatoTate FontaineMazurTheory.DeRham.Purity

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace GeometricRepresentations₃

section

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)}

omit [NumberField F] in
theorem eventually_isUnramified
    (h : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ ∃ g ∈ 𝔓.inertia Gal(Ω/F), ρ g ≠ 1}.Finite) :
    ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, IsUnramified ρ 𝔭 := by
  refine eventually_cofinite.2 ((h.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ e => HeightOneSpectrum.ext e).subset fun 𝔭 no => ?_)
  by_contra ne
  exact no fun 𝔓 max lies g mem => by_contra fun k => ne ⟨𝔓, max, lies, g, mem, k⟩

variable [CharZero Ω]

theorem trace_tateTwist (m : ℕ) : (fun σ => (tateTwist ρ m σ).val.trace) = ⇑(tate F Ω ℓ ^ m) * fun σ => (ρ σ).val.trace := by
  funext σ
  rw [val_tateTwist, trace_smul, smul_eq_mul, Pi.mul_apply, MonoidHom.pow_apply]
  rfl

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem isMixed_of_twist {E : Type} [Field E] [NumberField E] {j : E →+* PadicAlgCl ℓ} {m w : ℕ} {S : Finset (HeightOneSpectrum (𝓞 F))}
    {P : HeightOneSpectrum (𝓞 F) → Polynomial E} (cont : Continuous ρ) (unr : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, IsUnramified ρ 𝔭)
    (poly : ∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ∀ σ : Gal(Ω/F),
      (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → ((Ideal.absNorm 𝔭.asIdeal : PadicAlgCl ℓ) ^ m • (ρ σ⁻¹).val).charpoly = (P 𝔭).map j)
    (integral : ∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n))
    (pure : ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) :
    IsMixed fun σ => (ρ σ).val.trace := by
  have fin := eventually_cofinite.1 (S.eventually_cofinite_notMem.and (unr.and (eventually_natCast_notMem F ℓ)))
  have good (𝔭) (h : 𝔭 ∉ fin.toFinset) : 𝔭 ∉ S ∧ IsUnramified ρ 𝔭 ∧ (ℓ : 𝓞 F) ∉ 𝔭.asIdeal := not_not.1 fun k => h (fin.mem_toFinset.2 k)
  refine IsMixed.of_arithmetic (m := m) (w := w) ?_
  rw [← trace_tateTwist]
  refine isArithmeticTrace_of_polynomials (j := j) (S := fin.toFinset) (P := P) (continuous_tateTwist m cont) (fun 𝔭 h 𝔓 max lies => ?_)
    (fun 𝔭 h => integral 𝔭 (good 𝔭 h).1) fun 𝔭 h => pure 𝔭 (good 𝔭 h).1
  obtain ⟨h₁, h₂, h₃⟩ := good 𝔭 h
  have away : (ℓ : 𝓞 Ω) ∉ 𝔓 := fun k => h₃ ((Ideal.mem_of_liesOver 𝔓 𝔭.asIdeal _).2 (by rwa [map_natCast]))
  refine ⟨fun σ mem => Units.ext ?_, fun σ acts => ?_⟩
  · have := val_tateTwist_of_acts ρ m away (σ := σ⁻¹) (m := 1) fun x => by
      rw [pow_one]
      exact inv_mem mem x
    rw [inv_inv, Nat.cast_one, one_pow, one_smul, h₂ 𝔓 max lies σ mem] at this
    exact this
  · rw [val_tateTwist_of_acts ρ m away acts]
    exact poly 𝔭 h₁ 𝔓 max lies σ acts

end

theorem trace_eq {E : Type} [Field E] {r : ℕ} {M M' : Matrix (Fin r) (Fin r) E} (h : M'.charpoly = M.charpoly) : M'.trace = M.trace := by
  rcases isEmpty_or_nonempty (Fin r) with _ | _
  · rw [Subsingleton.elim M' M]
  · rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, h]

theorem nonempty_algEquiv (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] : Nonempty (Ω ≃ₐ[F] AlgebraicClosure F) :=
  ⟨IsAlgClosure.equiv F _ _⟩

open Cardinal in
theorem nonempty_ringEquiv (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ ≃+* ℂ) := by
  have lo : 𝔠 ≤ #(PadicAlgCl ℓ) := continuum_le_cardinal_of_module ℚ_[ℓ] _
  have hi : #(PadicAlgCl ℓ) ≤ #ℂ := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans
    (max_le (ReciprocityAllWeights.EtaleCohomologyOfVarieties.IntegerCoefficientPolynomial.mk_padic_le ℓ) ReciprocityAllWeights.EtaleCohomologyOfVarieties.IntegerCoefficientPolynomial.aleph0_lt_complex.le)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le lo) (Cardinal.eq.1 (hi.antisymm (mk_complex.trans_le lo)))

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem isMixed_of_irreducible (g : IsGeometric ρ) (irr : IsIrreducible ρ) : IsMixed fun σ => (ρ σ).val.trace := by
  have := FontaineMazurTheory.DeRham.Kummer.isGalois_rat F (AlgebraicClosure F)
  obtain ⟨E, _, _, j, m, w, S, P, poly, integral, pure⟩ := FontaineMazurTheory.geometricRepresentationsAreArithmetic F ℓ r ρ g.1 irr.2 g.2 g.3
  exact isMixed_of_twist g.1 (eventually_isUnramified g.2) poly integral pure

theorem isMixed_of_semisimple (g : IsGeometric ρ) (ss : MainClauses.ArithmeticGeometry.IsSemisimple ρ) : IsMixed fun σ => (ρ σ).val.trace := by
  obtain ⟨k, n, D, ρs, rep, irr⟩ := IsobaricReciprocityDirectSums.st_decompose _ _ r ρ ss
  have gs := (IsobaricReciprocityDirectSums.st_geometric F ℓ r k n D ρ ρs rep).1 g
  have e : (fun σ => (ρ σ).val.trace) = ∑ i, fun σ => (ρs i σ).val.trace := by
    funext σ
    rw [Finset.sum_apply]
    exact ((IsobaricReciprocityDirectSums.st_charpoly _ _ _ _ D).2 _ _ (rep σ)).2
  rw [e]
  exact IsMixed.sum _ fun i _ => isMixed_of_irreducible (gs i) (irr i)

theorem isMixed (g : IsGeometric ρ) : IsMixed fun σ => (ρ σ).val.trace := by
  obtain ⟨P, lam, ρ', -, -, graded, ss⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.exists_graded g.1
  have im : PureGeometricRepresentations.IsImage ρ' ρ := ⟨ReciprocityAllWeights.EtaleCohomologyOfVarieties.grade lam lam ∘ₗ LinearMap.mulRight _ (P⁻¹).val ∘ₗ LinearMap.mulLeft _ P.val, graded⟩
  have g' : IsGeometric ρ' := ⟨ss.1, g.2.subset fun 𝔭 ⟨𝔓, a, b, x, c, ne⟩ => ⟨𝔓, a, b, x, c, mt im.eq_one ne⟩,
    im.isDeRham ((FontaineMazurTheory.Checks.DeRhamExamples.geometric_iff _).2 ⟨g.1, g.2, g.3⟩)⟩
  rw [← funext fun σ => trace_eq (ss.2.1 σ)]
  exact isMixed_of_semisimple g' ss.2.2

end GeometricRepresentations₃

theorem geometric_of : St_Law → Geometric := fun law F _ ℓ _ ι r ρ g =>
  have := FontaineMazurTheory.DeRham.Kummer.isGalois_rat F (AlgebraicClosure F)
  law F (AlgebraicClosure F) ℓ r ι ρ (GeometricRepresentations₃.isMixed g)

theorem isobaric_of : IsobaricReciprocity → St_Unitary → Geometric → Isobaric := by
  intro recip unitary geometric F _ A alg
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  obtain ⟨i⟩ := GeometricRepresentations₃.nonempty_algEquiv F CharactersWithLocalConditions.Qb
  refine ⟨fun ℓ _ σ => ((recip.2 F i ℓ σ).galois A alg).imp fun ρ h => ⟨h.1, h.2.1, h.2.2, geometric F ℓ _ _ ρ h.1⟩, ?_⟩
  obtain ⟨σ⟩ := GeometricRepresentations₃.nonempty_ringEquiv 2
  obtain ⟨ρ, g, -, mat⟩ := (recip.2 F i 2 σ).galois A alg
  obtain ⟨K, closed, x, equi, hx⟩ := unitary F (AlgebraicClosure F) 2 _ σ.toRingHom ρ (geometric F 2 _ _ ρ g)
  refine ⟨K, closed, x, equi, ?_⟩
  have := FontaineMazurTheory.DeRham.Kummer.isGalois_rat F (AlgebraicClosure F)
  filter_upwards [mat, GeometricRepresentations₃.eventually_isUnramified g.2, eventually_natCast_notMem F 2] with v m unr away
  have fr := isFrobenius_frob (AlgebraicClosure F) v
  rw [hx v away unr _ fr]
  obtain ⟨𝔓, max, lies, acts⟩ := fr
  have e := m.2 𝔓 max lies _ acts
  rw [inv_inv] at e
  rw [e]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
