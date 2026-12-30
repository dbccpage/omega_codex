import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.CongruenceGeometricDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ComplexBaseChange
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.FrobeniusDensity
section
open CategoryTheory
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace LatticeTorsionArgument
section les
open PrimePowerCoefficientShortExact
variable {Λ T 𝒢 Γ N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module Λ N]
  {K : Subgroup 𝒢} (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (p : Λ) (k : ℕ)
  (hp : ∀ v : N, p • v = 0 → v = 0)
include hp
theorem kill_img (j : ℕ) (f : T)
    (hf : ∀ z : coefficientCohomology a ρ ι j, f • (groupCohomology.map (MonoidHom.id Γ) (primePowerCoefficientShortComplex a ρ ι p k).g j).hom z = 0) (n : ℕ)
    (hn : ∀ y : coefficientCohomology a ρ ι (j + 1), algebraMap Λ T (p ^ k) • y = 0 → algebraMap Λ T (p ^ n) • y = 0) :
    ∀ x : groupCohomology (primePowerCoefficientShortComplex a ρ ι p k).X₃ j, (f * algebraMap Λ T (p ^ n)) • x = 0 := by
  intro x
  have hX := primePowerCoefficientShortComplex_shortExact a ρ ι p k hp
  have h1 : (groupCohomology.δ hX j (j + 1) rfl).hom (algebraMap Λ T (p ^ n) • x) = 0 := by
    rw [map_smul]; exact hn _ (CoefficientCohomologyEigenclass.delta_tors a ρ ι p k hp j x)
  have ex := groupCohomology.mapShortComplex₃_exact hX (rfl : j + 1 = j + 1)
  rw [ShortComplex.moduleCat_exact_iff] at ex
  obtain ⟨z, hz⟩ := ex _ h1
  let g := (groupCohomology.map (A := (primePowerCoefficientShortComplex a ρ ι p k).X₂) (B := (primePowerCoefficientShortComplex a ρ ι p k).X₃) (MonoidHom.id Γ)
    (primePowerCoefficientShortComplex a ρ ι p k).g j).hom
  let z' : coefficientCohomology a ρ ι j := z
  have hz' : g z' = algebraMap Λ T (p ^ n) • x := hz
  calc (f * algebraMap Λ T (p ^ n)) • x = f • (algebraMap Λ T (p ^ n) • x) := mul_smul _ _ _
    _ = f • g z' := by rw [hz']
    _ = 0 := hf z'
end les
theorem unif_bound {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [IsNoetherianRing Λ] (M : ℕ → ModuleCat.{0} T)
    (n : ℕ) (hvan : ∀ j, n < j → Subsingleton (M j)) (hfin : ∀ j, Module.Finite Λ (RestrictScalars Λ T (M j)))
    (p : Λ) : ∃ N : ℕ, ∀ (j : ℕ) (x : M j) (k : ℕ), algebraMap Λ T (p ^ k) • x = 0 → algebraMap Λ T (p ^ N) • x = 0 := by
  choose Nf hNf using fun j => IntegerRingTorsionBound.tors_bound (hfin j) p
  refine ⟨∑ i ∈ Finset.range (n + 1), Nf i, fun j x k hx => ?_⟩
  rcases le_or_gt j n with h | h
  · have hle : Nf j ≤ ∑ i ∈ Finset.range (n + 1), Nf i :=
      Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    rw [← Nat.sub_add_cancel hle, pow_add, map_mul, mul_smul, hNf j x k hx, smul_zero]
  · have := hvan j h; exact Subsingleton.elim _ _
section red
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ : Type} [Group Γ] {d : ℕ}
theorem redM_equivariant (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (r : ℕ) (γ : Γ) (v : Fin d → OE E) :
    CoefficientCohomologyEigenclass.vectorReductionModPow E d r (NormFunctor.latticeRepBaseChange W (OE E) γ v) = NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModMaximalPow E r) γ (CoefficientCohomologyEigenclass.vectorReductionModPow E d r v) := by
  funext i
  simp [NormFunctor.latticeRepBaseChange, Matrix.mulVec, dotProduct, Matrix.map_apply]
variable {𝒢 T : Type} [CommRing T] [Algebra (OE E) T] [Group 𝒢] {K : Subgroup 𝒢} (a : (Level.triv (OE E) K).Act T)
    (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) {ϖ : OE E} (hmax : maximalIdeal (OE E) = Ideal.span {ϖ})
    (hlam : DerivedPatching.maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E)) (r j : ℕ)
theorem red_comp (z : coefficientCohomology a (NormFunctor.latticeRepBaseChange W (OE E)) ι j) :
    CoefficientCohomologyEigenclass.cohIso a ι _ _ (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv hmax hlam r) (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv_equivariant hmax hlam r W) j
      ((groupCohomology.map (MonoidHom.id Γ) (PrimePowerCoefficientShortExact.primePowerCoefficientShortComplex a (NormFunctor.latticeRepBaseChange W (OE E)) ι ϖ r).g j).hom z) =
    ((groupCohomology.functor T Γ j).map
      (PrimePowerCoefficientShortExact.fnHom a ι (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModMaximalPow E r)) (CoefficientCohomologyEigenclass.vectorReductionModPow E d r) (redM_equivariant W r))).hom z := by
  have hc : (PrimePowerCoefficientShortExact.primePowerCoefficientShortComplex a (NormFunctor.latticeRepBaseChange W (OE E)) ι ϖ r).g ≫ (CoefficientCohomologyEigenclass.coefIso a ι _ _ (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv hmax hlam r)
      (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv_equivariant hmax hlam r W)).hom =
      PrimePowerCoefficientShortExact.fnHom a ι (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModMaximalPow E r)) (CoefficientCohomologyEigenclass.vectorReductionModPow E d r) (redM_equivariant W r) := by
    apply Rep.hom_ext
    ext F
    exact ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → NormFunctor.IntegersModMaximalPow E r) fun x => rfl
  rw [← hc]
  refine Eq.trans ?_ (congrArg (fun φ => ModuleCat.Hom.hom φ z) ((groupCohomology.functor T Γ j).map_comp _ _)).symm
  rfl
end red
theorem l_mem {l : ℕ} [Fact l.Prime] {E : Cf l} : (l : OE E) ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) :=
  Ideal.subset_span ⟨(l : OE E), LocalLiftingRing.norm_natCast_coefficientRing_lt_one, rfl⟩

theorem ocTor_of (hG : GeneralLinearGeometricData) (hP : PartGL) (hS : GeometricDatumSLevel) (hF : FinTop) (hC : ValuationNoetherianCoherent) :
    ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : CharactersWithLocalConditions.Fld) [NumberField L] [NumberField.IsCMField L] (m : ℕ)
    (J : NormFunctor.LvJ L m) (S : Finset (AdelicSymplecticBasics.Pl L)) (d : ℕ) (W : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    (a₀ : (Level.triv (OE E) (NormFunctor.levelAwayFromPrime l J)).Act (MvPolynomial (NormFunctor.IxS m S) (OE E))),
    FiniteDimensional ℚ_[l] E → 0 < m → NormFunctor.IsHyperspecialOutsideLevel l J S → NormFunctor.IsSys a₀ (NormFunctor.sphericalHeckeMultiset m S) →
    (∀ D ≥ m ^ 2 * Module.finrank ℚ L, NormFunctor.FinAt E (NormFunctor.arithmeticSubgroupEmbedding l J) W (NormFunctor.levelAwayFromPrime l J) D) →
    ∃ N : ℕ, ∀ (j r : ℕ) (f : MvPolynomial (NormFunctor.IxS m S) (OE E)),
      (∀ x : coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j, f • ((groupCohomology.functor _ _ j).map
        (PrimePowerCoefficientShortExact.fnHom a₀ (NormFunctor.arithmeticSubgroupEmbedding l J) (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModMaximalPow E r)) (CoefficientCohomologyEigenclass.vectorReductionModPow E d r)
          (LatticeTorsionArgument.redM_equivariant W r))).hom x = 0) →
      ∀ y : coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModMaximalPow E r)) (NormFunctor.arithmeticSubgroupEmbedding l J) j,
        ((l : MvPolynomial (NormFunctor.IxS m S) (OE E)) ^ N * f) • y = 0 := by
  intro l _ E L _ _ m J S d W a₀ fd hm hJ hs₀ hFA
  obtain ⟨hn, ϖ, hmax, hϖ0, hlam⟩ := IntegerRingTorsionBound.facts fd
  have hCoh : Coh (OE E) := hC.2 _
  have htf : ∀ v : Fin d → OE E, ϖ • v = 0 → v = 0 := fun v hv => funext fun i => by
    have := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left hϖ0
  obtain ⟨S0, hS0⟩ := ProjectionToPlacesOverL.ovFin l J hJ
  obtain ⟨e, hc, hi, hmm, -⟩ := hP L m S0
  have hgeo := ProjectionToPlacesOverL.hasGeo_geometricDatumAtLevel hS0 hc hG hS hm hJ hi hmm
  have hfi : (Level.triv (OE E) (NormFunctor.levelAwayFromPrime l J)).χ = 1 := rfl
  have hall := fun j' => hF (OE E) _ _ _ (Fin d → OE E) _ (Level.triv (OE E) (NormFunctor.levelAwayFromPrime l J)) a₀ (NormFunctor.latticeRepBaseChange W (OE E))
    (NormFunctor.arithmeticSubgroupEmbedding l J) (ProjectionToPlacesOverL.geometricDatumAtLevel L m l J) _ hgeo hfi j'
  obtain ⟨N1, hN1⟩ := LatticeTorsionArgument.unif_bound (fun j => coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j) _
    (fun j hj => ((hall j).1 hj).1) (fun j => ((hall j).2.2 hCoh inferInstance inferInstance).1) ϖ
  have hl : (l : OE E) ∈ Ideal.span {ϖ} := by rw [← hmax, ← hlam]; exact LatticeTorsionArgument.l_mem
  obtain ⟨c, hcl⟩ := Ideal.mem_span_singleton'.1 hl
  refine ⟨N1, fun j r f hf y => ?_⟩
  have hf' : ∀ z : coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j, f • (groupCohomology.map (MonoidHom.id _)
      (PrimePowerCoefficientShortExact.primePowerCoefficientShortComplex a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) ϖ r).g j).hom z = 0 := fun z =>
    (CoefficientCohomologyEigenclass.cohIso a₀ (NormFunctor.arithmeticSubgroupEmbedding l J) _ _ (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv hmax hlam r) (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv_equivariant hmax hlam r W) j).injective (by erw [LinearEquiv.map_smul, LatticeTorsionArgument.red_comp, hf, map_zero]; rfl)
  have key := LatticeTorsionArgument.kill_img a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) ϖ r htf j f hf' N1
    (fun y hy => hN1 (j + 1) y r hy)
  have hL : (l : MvPolynomial (NormFunctor.IxS m S) (OE E)) = algebraMap (OE E) _ (c * ϖ) := by rw [hcl, map_natCast]
  have he : (l : MvPolynomial (NormFunctor.IxS m S) (OE E)) ^ N1 * f =
      algebraMap (OE E) _ (c ^ N1) * (f * algebraMap (OE E) _ (ϖ ^ N1)) := by
    rw [hL, map_pow, map_pow, map_mul, mul_pow]; ring
  obtain ⟨y', rfl⟩ := (CoefficientCohomologyEigenclass.cohIso a₀ (NormFunctor.arithmeticSubgroupEmbedding l J) _ _ (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv hmax hlam r) (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv_equivariant hmax hlam r W) j).surjective y
  rw [he, mul_smul, ← LinearEquiv.map_smul]
  erw [key y', LinearEquiv.map_zero, smul_zero]
end LatticeTorsionArgument
end IntegralDuality
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace ChangeOfWeight.GaloisSetting

theorem wDenOfHolds : WDenOf := by
  intro l m c _ L E₀ L₁ _ _ E D q Q Ix ix hPsi hL hQ hcov
  subst hL
  refine ⟨hPsi.fin, hPsi.norm, hPsi.three, fun n => ⟨?_, ?_⟩⟩
  · rintro γ (⟨i, rfl⟩ | ⟨a, P, -, hφ⟩)
    · exact (Gal D.L).inv_mem (hQ n i)
    · simpa using (Gal D.L).inv_mem hφ.1
  · obtain ⟨Z, hZ, hw⟩ := hcov n
    refine (hPsi.den Z hZ).trans (closure_mono ?_)
    rintro γ ⟨w, ⟨hwc, hwZ⟩, P, hP, hφ⟩
    obtain ⟨a, ha⟩ := hw w hwc hwZ
    exact Or.inr ⟨a, P, ha ▸ hP, hφ⟩

end ChangeOfWeight.GaloisSetting

end
end
