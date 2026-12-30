import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedTraces
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.CorollarySteps
import Gln.Results.Clauses.EtaleCohomology.Automorphy.HasseWeil
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.ReductionToIntegrality

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.SatoTate ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem IsMixed.of_pure {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ w : ℕ} [Fact ℓ.Prime]
    {τ : Gal(Ω/F) → PadicAlgCl ℓ} (h : IsArithmeticTrace w τ) : IsMixed τ := by
  refine IsMixed.of_arithmetic (m := 0) (w := w) ?_
  have e : ⇑(tate F Ω ℓ ^ 0) * τ = τ := funext fun g => by rw [Pi.mul_apply, MonoidHom.pow_apply, pow_zero, one_mul]
  rwa [e]

theorem pure_of (law : St_Law) : FontaineMazurTheory.SatoTateForPureRepresentations := by
  intro F E _ _ _ _ ℓ _ j ι w r ρ S P cont frob int pure
  have := FontaineMazurTheory.DeRham.Kummer.isGalois_rat F (AlgebraicClosure F)
  exact law F _ ℓ r ι ρ (.of_pure (isArithmeticTrace_of_polynomials cont frob int pure))

theorem cohomology_of (law : St_Law) : Cohomology := by
  intro k _ X f d hf ℓ prime i
  refine ⟨exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i, Etale.nonempty_embedding ℓ, fun r ρ coh => ?_⟩
  obtain ⟨b, P, h⟩ := Etale.weilConjectures k X f d hf
  obtain ⟨-, cont, has⟩ := h.independent ℓ i r ρ coh
  refine ⟨(h.good.and (eventually_natCast_notMem k ℓ)).mono fun 𝔭 g => ⟨P i 𝔭, h.pure i 𝔭 g.1, has 𝔭 g.1 g.2⟩, fun ι => ?_⟩
  have fin := Filter.eventually_cofinite.1 (h.good.and (eventually_natCast_notMem k ℓ))
  have good (𝔭) (out : 𝔭 ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 out)
  have := Etale.isAlgClosure k
  have := FontaineMazurTheory.DeRham.Kummer.isGalois_rat k CharactersWithLocalConditions.Qb
  refine law k _ ℓ r ι ρ (.of_pure (isArithmeticTrace_of_polynomials (w := i) (j := algebraMap ℚ (PadicAlgCl ℓ)) (S := fin.toFinset)
    (P := fun 𝔭 => (P i 𝔭).map (Int.castRingHom ℚ)) cont (fun 𝔭 out 𝔓 max lies => ?_) (fun 𝔭 _ n => ?_)
    fun 𝔭 out e α root => h.pure i 𝔭 (good 𝔭 out).1 α (Etale.roots_rat e _ ▸ root)))
  · refine (has 𝔭 (good 𝔭 out).1 (good 𝔭 out).2 𝔓 max lies).imp_right fun frob σ hσ => (frob σ hσ).trans ?_
    beta_reduce
    rw [Polynomial.map_map]
    exact congrArg (Polynomial.map · (P i 𝔭)) (RingHom.ext_int _ _)
  · rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap (R := ℤ)

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
