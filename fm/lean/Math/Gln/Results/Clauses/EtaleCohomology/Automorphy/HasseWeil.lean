import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry Polynomial Matrix Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Etale

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of k)} {b : ℕ → ℕ} {P : ℕ → HeightOneSpectrum (𝓞 k) → Polynomial ℤ}
  {ℓ i r : ℕ} [prime : Fact ℓ.Prime] {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem nonempty_equiv_of (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] : Nonempty (Ω ≃ₐ[F] AlgebraicClosure F) :=
  ⟨IsAlgClosure.equiv F _ _⟩

variable (k) in
omit [NumberField k] in
theorem nonempty_equiv : Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) :=
  @nonempty_equiv_of k CharactersWithLocalConditions.Qb _ _ _ (isAlgClosure k)

theorem roots_rat (e : ℚ →+* ℂ) (Q : Polynomial ℤ) : ((Q.map (Int.castRingHom ℚ)).map e).roots = Q.aroots ℂ := by
  rw [Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)]

theorem IsWeilSystem.hypotheses (h : IsWeilSystem d f b P) (coh : IsCohomology f i ρ) (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 k)), Continuous (ρ.comp c.autCongr.symm.toMonoidHom) ∧
      (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure k)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure k/k), ρ.comp c.autCongr.symm.toMonoidHom σ = 1) ∧
        ∀ σ : Gal(AlgebraicClosure k/k), (∀ x : 𝓞 (AlgebraicClosure k), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
          (ρ.comp c.autCongr.symm.toMonoidHom σ⁻¹).val.charpoly = ((P i 𝔭).map (Int.castRingHom ℚ)).map (algebraMap ℚ (PadicAlgCl ℓ))) ∧
      (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ (((P i 𝔭).map (Int.castRingHom ℚ)).coeff n)) ∧
      ∀ 𝔭 ∉ S, ∀ e : ℚ →+* ℂ, ∀ α ∈ (((P i 𝔭).map (Int.castRingHom ℚ)).map e).roots,
        ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((i : ℝ) / 2) := by
  obtain ⟨-, cont, has⟩ := h.independent ℓ i r ρ coh
  have fin := Filter.eventually_cofinite.1 (h.good.and (GoodReductionPurity.eventually_away k prime.out.ne_zero))
  have good (𝔭) (out : 𝔭 ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 out)
  refine ⟨fin.toFinset, cont.comp (continuous_autCongr_symm c), fun 𝔭 out 𝔓 max lies => ?_, fun 𝔭 _ n => ?_,
    fun 𝔭 out e α root => h.pure i 𝔭 (good 𝔭 out).1 α (roots_rat e _ ▸ root)⟩
  · refine ((has 𝔭 (good 𝔭 out).1 (good 𝔭 out).2).autCongr c 𝔓 max lies).imp_right fun frob σ hσ => (frob σ hσ).trans ?_
    rw [Polynomial.map_map]
    exact congrArg (Polynomial.map · (P i 𝔭)) (RingHom.ext_int _ _)
  · rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap (R := ℤ)

theorem hasseWeil_of (main : FontaineMazurTheory.HasseWeilWithTrueFactors) : HasseWeil := by
  intro k _ X f d hf ℓ _ i
  refine ⟨exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i, nonempty_equiv k, nonempty_embedding ℓ, fun r ρ coh c ι => ?_⟩
  obtain ⟨b, P, h⟩ := weilConjectures k X f d hf
  obtain ⟨S, cont, frob, int, pure⟩ := h.hypotheses coh c
  exact main k ℚ ℓ (algebraMap ℚ _) ι i r _ S _ cont frob int pure

theorem automorphy_of (main : ∀ (F : Type) [Field F] [NumberField F], FontaineMazurTheory.PureRepresentationsAreAutomorphic F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces) :
    Automorphy := by
  intro k _ X f d b P h i
  have each (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (coh : IsCohomology f i ρ) :
      ∃ π : RamanujanSelberg.RealIsobaricSum k, IsFormOf π (P i) i ∧ (π.r = 1 ↔ 0 < r ∧ ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
        (∀ σ, ∀ x ∈ W, (ρ σ).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) := by
    obtain ⟨c⟩ := nonempty_equiv k
    obtain ⟨S, cont, frob, int, pure⟩ := h.hypotheses coh c
    obtain ⟨π, unitary, tempered, sat, cusp⟩ := main k ℚ ℓ (algebraMap ℚ _) (algebraMap ℚ ℂ) i r _ S _ cont frob int pure
    refine ⟨π, ⟨unitary, tempered, sat.mono fun v hv => roots_rat _ (P i v) ▸ hv⟩,
      cusp.trans (and_congr_right fun _ => forall_congr' fun W => imp_congr_left ⟨fun hW g => ?_, fun hW g => hW _⟩)⟩
    have := hW (c.autCongr g)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  obtain ⟨ρ, coh⟩ := h.cohomology 2 i
  exact ⟨(each 2 _ ρ coh).imp fun _ h => h.1, each⟩

end MainClauses.ArithmeticGeometry.Etale
