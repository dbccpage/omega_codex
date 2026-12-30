import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.ReductionsAtOnePrime
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.QuadricCharts
import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Reciprocity.RegularWeight.Families.Monodromy.ContinuityModPrimePower
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.PrimesOfGivenOrder
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.FiniteGaloisQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ConjugateDual
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.ChoiceOfFields
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.PolarisationOfTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Reciprocity.RegularWeight.Families.Monodromy.GaloisChainAdjointIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.StickelbergerCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.PadicRootsOfUnity
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.Norm
import Gln.Reciprocity.RegularWeight.Families.Monodromy.InertiaNontrivial
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.CyclotomicEmbeddings
import Gln.Reciprocity.RegularWeight.Families.Monodromy.Automorphy
section

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PicardLefschetzUnipotence
open DworkFamily.DworkPicardLefschetz

theorem localUnipotence_all (l : ℕ) : DoublePointInertiaCharZeroAt l :=
  Q.doublePointInertiaCharZeroAt_of_parts DworkFamily.DworkPicardLefschetz.QuadricOverTrait.quadricTotalVanishing_holds Q.quadricVertexSinglePoint_holds Q.quadricAutPreservesPunctured_holds Q.puncturedQuadricInertiaTrivialCharZero_holds l

theorem picardLefschetz_unipotent_all_primes (l : ℕ) [Fact l.Prime] : DworkPicardLefschetzUnipotentAt l :=
  primewiseReductions_holds.2.2.2.2.2.1 l (primewiseReductions_holds.2.2.2.1 l abstractPicardLefschetzUnipotent_holds (primewiseReductions_holds.1 l localCohomologyEtaleExcision_holds (Q.doublePointCohomologyAt_of_localCohomology Q.doublePointLocalCohomology_holds l)) dworkMorseCharts_holds
    (dworkLocalInertiaReductionCharZero_holds l (localUnipotence_all l) localCokernelEtaleExcision_holds dworkEquivariantMorseCharts_holds))

end DeRhamReciprocity.MonodromyResidualImage.PicardLefschetzUnipotence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre

theorem integralFamilyExists_holds : IntegralFamilyExists := by
  intro l _ j
  refine ⟨FermatCohomologyPairing.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  have hF : T.FermatEigenspaceRanks₂ l j := fermat_hypersurface_eigenspaces_allRanks l j
  have hJ : T.JacobiCharacterOnEigenlines l j (FermatCohomologyPairing.J0 l j) := jacobi_character_on_eigenlines l j
  have hD := DworkFibreProperties.dwork_rank_smooth_fibres hM j hP hl hF
  have h0 := DworkFibreProperties.dwork_rank_fermat_fibre hM j hP hl hF
  have hmul : ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h →
      residualMonodromy₂ hM l j n u (g * h) = residualMonodromy₂ hM l j n u g * residualMonodromy₂ hM l j n u h := fun g h hg hh => by
    change DworkFamily.rd _ = DworkFamily.rd _ * DworkFamily.rd _
    rw [mul_O hM hP hl h0 hg hh, DworkFamily.rd, DworkFamily.rd, DworkFamily.rd, map_mul]
  refine ⟨⟨SymmetrisedCharLattice.R l hM n u j, SymmetrisedCharLattice.V0 l hM n u j, residualMonodromy₂ hM l j n u,
    DworkFibreProperties.rep hM j hP hl hD, DworkFibreProperties.unr hM j hP hl hD, DworkFibreProperties.frob hM j hP hl hD,
    DworkFibreProperties.cris hM j hP hl hD, DworkFibreProperties.pol hM j hP hl hD, DworkFibreProperties.dworkFibreRational_holds₂ hM j hP hl hD,
    DworkFibreProperties.fer hM j hP hl hD hF (FermatCohomologyPairing.J0 l j) hJ, DworkFibreProperties.scale₃ hM j hP hl hD,
    DworkFibreProperties.dworkZeroFibreMultiplicative_holds₂ hM j hP hl hD, DworkFibreProperties.v0R hM j hP hl hD, DworkFibreProperties.v0c hM j hP hl hD,
    DworkFibreProperties.v0z hM j hP hl hD hF, hmul, residual_monodromy_continuous l hM n u j hP hl h0,
    fun g hg f hf => trace_residualMonodromy_pow_eq₂ hM hP hl h0 hg f hf, fun t0 p a b => residualMonodromy_specialisation_conj hM hP hl h0 t0 p a b,
    fun p => spec0G hM hP hl h0 p, fun h σ a ho ia om hh => trace_residualMonodromy_conj_polarised hM hP hl h0 h σ a ho ia om hh⟩,
    ⟨⟨integralMonodromy₂ hM l j n u, fun _ _ => rfl, fun _ _ hg hh => mul_O hM hP hl h0 hg hh,
      fun k => MonodromyContinuityModPower.integralMonodromy_congr_mod_pow l hM n u j hP hl h0 k, fun t0 p a b => MonodromySpecialisation.integralMonodromy_eq_conj_specialisation hM hP hl h0 t0 p a b,
      fun p => MonodromySpecialisation.spec0O hM hP hl h0 p,
      fun h σ a ho ia om hh g σ' hg hog => MonodromyPolarisation.integralMonodromy_trace_polarised hM hP hl h0 h σ a ho ia om hh g σ' hg hog,
      fun t0 p g h1 h2 h3 => (PicardLefschetzUnipotence.picardLefschetz_unipotent_all_primes l j M hM n u hP hl h0 t0 p g h1 h2 h3).2⟩⟩,
    fun t0 p g h1 h2 h3 => ?_⟩
  obtain ⟨q1, q2⟩ := PicardLefschetzUnipotence.picardLefschetz_unipotent_all_primes l j M hM n u hP hl h0 t0 p g h1 h2 h3
  exact ⟨(DworkFamily.DworkPicardLefschetz.red l n _).trans q1, DworkFamily.DworkPicardLefschetz.ExplicitDworkFamily.rd_sub_one_sq_eq_zero _ q2⟩

end DeRhamReciprocity.MonodromyResidualImage

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.MoretBaillyPoint
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.RationalPolarisationFq

section
variable {F : Fld} (S : Sg F) {Q : Type} [Group Q] (Ad B : FunctionFieldGaloisGroup F →* Q)

theorem pt (hi1 : HilbertIrreducibilityGaloisForm₂) (hF : OpenSubgroupFiniteIndex₂) (hTR : TR F) (K : Subgroup (FunctionFieldGaloisGroup F)) (hN : K.Normal) (hO : IsOpenGaloisSubgroup K) (d : F[X])
    (hd : d ≠ 0) : ∃ (t0 : F) (pa : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb t0)), d.eval t0 ≠ 0 ∧
      (∀ h, MemPlaceDecompositionGroup pa h → S.σ h = 1 → h ∈ K) ∧ ∀ h : FunctionFieldGaloisGroup F, ∃ g, MemPlaceDecompositionGroup pa g ∧ g⁻¹ * h ∈ K := by
  have : FiniteDimensional ℚ F := hTR.1
  have : NumberField F := ⟨⟩
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F Qb := ⟨inferInstance, inferInstance⟩
  have := hF F K hO
  have : Finite (FunctionFieldGaloisGroup F ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let φ : FunctionFieldGaloisGroup F →* FunctionFieldGaloisGroup F ⧸ K := QuotientGroup.mk' K
  have hφ1 : ∀ h, φ h = 1 ↔ h ∈ K := fun h => QuotientGroup.eq_one_iff h
  obtain ⟨t0, pa, h1, h2, h3⟩ := hi1 F Qb _ φ (by
    obtain ⟨T, hT⟩ := hO
    exact ⟨T, fun g hg => (hφ1 g).2 (hT g hg)⟩) d hd
  refine ⟨t0, pa, h1, fun h a1 a2 => (hφ1 h).1 (h2 h ⟨a1, fun c _ => ?_⟩), fun h => ?_⟩
  · have := S.act h c
    rw [a2] at this
    exact this
  · obtain ⟨g, g1, g2⟩ := h3 (φ h) ⟨_, rfl⟩
    exact ⟨g, g1, QuotientGroup.eq.1 g2⟩

theorem aux1 (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (hTR : TR F) (K : Subgroup (FunctionFieldGaloisGroup F)) (hK : ∀ h ∈ K, Ad h = 1 ∧ B h = 1)
    {t0 : F} (pa : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb t0)) (W : Fld) (fW : FiniteDimensional ℚ W) (hFW : F ≤ W)
    (hW : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → h ∈ K) (Bd : Finset ℕ) (c : FunctionFieldGaloisGroup F) (hc : MemPlaceDecompositionGroup pa c)
    (hcs : Ad c = B c) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off Bd P ∧ (∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ loc F P → Ad h = B h) ∧
      ∃ g₂, MemPlaceDecompositionGroup pa g₂ ∧ S.σ g₂ ∈ loc F P ∧ g₂⁻¹ * c ∈ K := by
  have : FiniteDimensional ℚ F := hTR.1
  have : NumberField F := ⟨⟩
  obtain ⟨P, hP, hOff, hD, hI, φ, hF, hφ⟩ := cheb F W hFW fW _ (S.mem c) Bd
  have : P.IsMaximal := hP
  have hφF : φ ∈ Gal F := hF.1
  have hφa : φ (algebraMap F Qb t0) = algebraMap F Qb t0 :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hφF _ t0.2
  obtain ⟨gφ, u1, u2⟩ := S.lift _ pa φ hφF hφa
  have e1 : gφ⁻¹ * c ∈ K := hW _ (J.MemPlaceDecompositionGroup₂.mul (J.MemPlaceDecompositionGroup₂.inv u1) hc) (by
    rw [map_mul, map_inv, u2]; exact hφ)
  refine ⟨P, hP, hOff, fun h st hm => ?_, gφ, u1, Subgroup.mem_inf.2 ⟨?_, ?_⟩, e1⟩
  · obtain ⟨j, i, hi, n0, hn0, e⟩ := CharactersWithLocalConditions.cyc W hFW hF (S.mem h) (Subgroup.mem_inf.1 hm).1
    have e2 : (gφ ^ j)⁻¹ * h ∈ K := hW _ (J.MemPlaceDecompositionGroup₂.mul (J.MemPlaceDecompositionGroup₂.inv (st_pow u1 j)) st) (by
      rw [map_mul, map_inv, map_pow, u2, e]
      have : (φ ^ j)⁻¹ * (φ ^ j * i * n0) = i * n0 := by group
      rw [this]
      exact (Gal W).mul_mem (hI hi.1) hn0)
    have a1 : Ad gφ = Ad c := by
      have := (hK _ e1).1
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    have b1 : B gφ = B c := by
      have := (hK _ e1).2
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    have a2 : Ad (gφ ^ j) = Ad h := by
      have := (hK _ e2).1
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    have b2 : B (gφ ^ j) = B h := by
      have := (hK _ e2).2
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    rw [← a2, ← b2, map_pow, map_pow, a1, b1, hcs]
  · rw [u2]; exact EtaleCohomologyTheory.Frob.frob_mem_dec hF
  · rw [u2]; exact hφF
end
end DeRhamReciprocity.MonodromyResidualImage.MoretBaillyPoint
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.MoretBaillyAuxiliary
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.RationalPolarisationFq DeRhamReciprocity.MonodromyResidualImage.MoretBaillyPoint

section
variable {F : Fld} (S : Sg F) {Q : Type} [Group Q] (Ad B : FunctionFieldGaloisGroup F →* Q)

theorem auxs (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (hTR : TR F) (K : Subgroup (FunctionFieldGaloisGroup F)) (hK : ∀ h ∈ K, Ad h = 1 ∧ B h = 1)
    {t0 : F} (pa : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb t0)) (W : Fld) (fW : FiniteDimensional ℚ W) (hFW : F ≤ W)
    (hW : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → h ∈ K) (Bd : Finset ℕ) (Λ : Finset (FunctionFieldGaloisGroup F))
    (hΛ : ∀ c ∈ Λ, MemPlaceDecompositionGroup pa c ∧ Ad c = B c) :
    ∃ T : Finset (Ideal Zb), (∀ P ∈ T, P.IsMaximal ∧ Off Bd P ∧ ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ loc F P → Ad h = B h) ∧
      (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') ∧
      ∀ c ∈ Λ, ∃ P ∈ T, ∃ g₂, MemPlaceDecompositionGroup pa g₂ ∧ S.σ g₂ ∈ loc F P ∧ g₂⁻¹ * c ∈ K := by
  induction Λ using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert c Λ _ ih =>
    obtain ⟨T, t1, t2, t3⟩ := ih fun c' h => hΛ c' (Finset.mem_insert_of_mem h)
    have ex : ∀ P ∈ T, ∃ q : ℕ, q.Prime ∧ (q : Zb) ∈ P := fun P h =>
      DworkFamily.M.MonodromyResidueSums.exists_prime P (t1 P h).1
    choose! ℓ hℓ using ex
    obtain ⟨P₁, m1, o1, r1, g₂, s1, s2, s3⟩ := aux1 S Ad B cheb hTR K hK pa W fW hFW hW (Bd ∪ T.image ℓ) c
      (hΛ c (Finset.mem_insert_self _ _)).1 (hΛ c (Finset.mem_insert_self _ _)).2
    have new : ∀ P ∈ T, ¬ Same F P₁ P ∧ ¬ Same F P P₁ := fun P hP => by
      have hq := hℓ P hP
      have hmem : ℓ P ∈ Bd ∪ T.image ℓ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP)
      generalize ℓ P = q at hq hmem
      have off := o1 q hmem hq.1
      constructor
      · rintro ⟨g, -, e⟩
        have h2 := hq.2
        rw [e] at h2
        exact off (nat_smul_mem (s := g) h2)
      · rintro ⟨g, -, e⟩
        refine off (nat_smul_mem (s := g⁻¹) ?_)
        rw [e, inv_smul_smul]
        exact hq.2
    refine ⟨insert P₁ T, fun P h => ?_, fun P h P' h' e => ?_, fun c' h => ?_⟩
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact ⟨m1, fun q hq hp => o1 q (Finset.mem_union_left _ hq) hp, r1⟩
      · exact t1 P h
    · rcases Finset.mem_insert.1 h with rfl | a <;> rcases Finset.mem_insert.1 h' with rfl | b
      · rfl
      · exact ((new P' b).1 e).elim
      · exact ((new P a).2 e).elim
      · exact t2 P a P' b e
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact ⟨P₁, Finset.mem_insert_self _ _, g₂, s1, s2, s3⟩
      · obtain ⟨P, hP, rest⟩ := t3 c' h
        exact ⟨P, Finset.mem_insert_of_mem hP, rest⟩
end
end DeRhamReciprocity.MonodromyResidualImage.MoretBaillyAuxiliary
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.MoretBaillyLocalConditions
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.A DworkFamily.F.RationalPolarisationFq

section
theorem moretBailly_local_conditions (hI : PlaceImageStatement) (hF : OpenSubgroupFiniteIndex₂) (F : Fld) (S : Sg F) (Q : Type) [Group Q] (Ad B : FunctionFieldGaloisGroup F →* Q) (K : Subgroup (FunctionFieldGaloisGroup F))
    (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Ss Sa : Finset (Ideal Zb)) (d : F[X]) (k₀ : Ideal Zb → FunctionFieldGaloisGroup F) (t0 : F)
    (pa : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb t0)) (hTR : TR F) (hmax : ∀ P ∈ Ss ∪ Sa, P.IsMaximal)
    (hsame : ∀ P ∈ Ss ∪ Sa, ∀ P' ∈ Ss ∪ Sa, Same F P P' → P = P') (hdis : ∀ P ∈ Ss, P ∉ Sa)
    (hd : d.eval 0 ≠ 0) (hda : d.eval t0 ≠ 0) (hN : K.Normal) (hO : IsOpenGaloisSubgroup K)
    (hin : ∀ h, MemPlaceDecompositionGroup p0 h → S.σ h = 1 → h ∈ K) (hina : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h = 1 → h ∈ K)
    (hK : ∀ h ∈ K, Ad h = 1 ∧ B h = 1) (hB : ∀ k, S.σ k = 1 → B k = 1)
    (hk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * B h)
    (hk0 : ∀ P ∈ Ss, S.σ (k₀ P) = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc F P → Ad g * Ad (k₀ P) = Ad (k₀ P) * B g)
    (hka : ∀ P ∈ Sa, ∀ g, MemPlaceDecompositionGroup pa g → S.σ g ∈ loc F P → Ad g = B g)
    (hc : ∀ s, EllipticTateModule.IsComplexConjugation₄ s → ∃ k, S.σ k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g = s → Ad g * Ad k = Ad k * B g) :
    ∃ (M : Fld) (a : Qb) (pb : MoretBaillyTheory.PlaceOverPoint₂ a), GalOver F M ∧ TR M ∧ a ∈ M ∧ aeval a d ≠ 0 ∧
      (∀ g, MemPlaceDecompositionGroup pb g → S.σ g ∈ Gal M → Ad g = B g) ∧
      (∀ P ∈ Ss, ∀ s ∈ Gal F, loc F (s • P) ≤ Gal M ∧ (∀ O, EllipticTateModule.IsValuationRingOf O P → O.valuation (s a) < 1) ∧
        ∃ w, S.σ w = s ∧ Ad w * Ad (k₀ P) = B w ∧ ∀ g g₂, MemPlaceDecompositionGroup pb g → MemPlaceDecompositionGroup p0 g₂ → S.σ g₂ ∈ loc F P →
          S.σ g = s * S.σ g₂ * s⁻¹ → g⁻¹ * (w * g₂ * w⁻¹) ∈ K) ∧
      (∀ P ∈ Sa, ∀ s ∈ Gal F, loc F (s • P) ≤ Gal M) ∧
      ∀ P ∈ Sa, ∀ g₂, MemPlaceDecompositionGroup pa g₂ → S.σ g₂ ∈ loc F P → ∃ g, MemPlaceDecompositionGroup pb g ∧ S.σ g ∈ loc F P ∧
        ∃ w, Ad w = B w ∧ g⁻¹ * (w * g₂ * w⁻¹) ∈ K := by
  have := hF F K hO
  have : Finite (FunctionFieldGaloisGroup F ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (XX S Ad) := fin S Ad K fun h hh => (hK h hh).1
  let ψ : FunctionFieldGaloisGroup F ⧸ K →* Equiv.Perm (XX S Ad) := QuotientGroup.lift K (ac S Ad B hk) (fun h hh => by
    show ac S Ad B hk h = 1
    ext x
    rw [ac_val, (hK h hh).1, (hK h hh).2]
    simp)
  let _ : MulAction (FunctionFieldGaloisGroup F ⧸ K) (XX S Ad) := MulAction.compHom (XX S Ad) ψ
  let φ : FunctionFieldGaloisGroup F →* FunctionFieldGaloisGroup F ⧸ K := QuotientGroup.mk' K
  have hφ : ∀ (h : FunctionFieldGaloisGroup F) (x : XX S Ad), (φ h • x).1 = Ad h * x.1 * (B h)⁻¹ := fun _ _ => rfl
  have hφ1 : ∀ h, φ h = 1 ↔ h ∈ K := fun h => QuotientGroup.eq_one_iff h
  let τ : Ideal Zb → F := fun P => if P ∈ Sa then t0 else 0
  have hτa : ∀ P ∈ Sa, τ P = t0 := fun P h => if_pos h
  have hτs : ∀ P ∈ Ss, τ P = 0 := fun P h => if_neg (hdis P h)
  have pick : ∀ P, ∃ pp : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb (τ P)), (P ∈ Sa → pp.O = pa.O) ∧ (P ∉ Sa → pp.O = p0.O) := by
    intro P
    by_cases h : P ∈ Sa
    · obtain ⟨pp, e⟩ := exists_place_valuationRing_eq_of_eq pa (algebraMap F Qb (τ P)) (by rw [hτa P h])
      exact ⟨pp, fun _ => e, fun h' => (h' h).elim⟩
    · obtain ⟨pp, e⟩ := exists_place_valuationRing_eq_of_eq p0 (algebraMap F Qb (τ P)) (by
        have : τ P = 0 := if_neg h
        rw [this, map_zero])
      exact ⟨pp, fun h' => (h h').elim, fun _ => e⟩
  choose p₀ hp₀ using pick
  have hsts : ∀ P ∈ Ss, ∀ g : FunctionFieldGaloisGroup F, MemPlaceDecompositionGroup (p₀ P) g ↔ MemPlaceDecompositionGroup p0 g := fun P h g => by
    unfold MemPlaceDecompositionGroup
    rw [(hp₀ P).2 (hdis P h)]
  have hsta : ∀ P ∈ Sa, ∀ g : FunctionFieldGaloisGroup F, MemPlaceDecompositionGroup (p₀ P) g ↔ MemPlaceDecompositionGroup pa g := fun P h g => by
    unfold MemPlaceDecompositionGroup
    rw [(hp₀ P).1 h]
  have ref : ∀ (t : F) (pp : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb t)) (H : Set G) (k : FunctionFieldGaloisGroup F) (h1 : S.σ k = 1), d.eval t ≠ 0 →
      (∀ h, MemPlaceDecompositionGroup pp h → S.σ h = 1 → h ∈ K) → (∀ g, MemPlaceDecompositionGroup pp g → S.σ g ∈ H → Ad g * Ad k = Ad k * B g) →
      MoretBaillyTheory.ReferencePoint φ d H t pp (⟨Ad k, k, h1, rfl⟩ : XX S Ad) := fun t pp H k h1 hne hu h2 =>
    { unr := fun h hh => by
        obtain ⟨a1, a2⟩ := decOn_id S _ _ hh
        exact (hφ1 h).2 (hu h a1 a2)
      fix := fun σ hσ g hg => by
        obtain ⟨a1, a2⟩ := (decOn_iff S _ _ _).1 hg
        apply Subtype.ext
        rw [hφ]
        show Ad g * Ad k * _ = Ad k
        rw [h2 g a1 (a2 ▸ hσ)]
        simp
      ne := hne }
  let x₀ : Ideal Zb → XX S Ad := fun P =>
    if h : P ∈ Ss then ⟨Ad (k₀ P), k₀ P, (hk0 P h).1, rfl⟩ else ⟨Ad 1, 1, map_one _, rfl⟩
  have hx₀ : ∀ P (h : P ∈ Ss), x₀ P = ⟨Ad (k₀ P), k₀ P, (hk0 P h).1, rfl⟩ := fun P h => dif_pos h
  have hx₁ : ∀ P, P ∈ Sa → x₀ P = ⟨Ad 1, 1, map_one _, rfl⟩ := fun P h =>
    dif_neg fun h' => hdis P h' h
  obtain ⟨N, a, p, x, hG, hT, ha, hda', hfix, hP⟩ := MoretBaillyTheory.moretBaillyTotallyReal_holds F hTR (Ss ∪ Sa) hmax hsame (FunctionFieldGaloisGroup F ⧸ K) (XX S Ad) φ d
    (by
      obtain ⟨T, hT⟩ := hO
      exact ⟨T, fun g hg => (hφ1 g).2 (hT g hg)⟩)
    (by
      rintro ⟨_, k₁, a1, rfl⟩ ⟨_, k₂, a2, rfl⟩
      have e : S.σ (k₂ * k₁⁻¹) = 1 := by simp [a1, a2]
      refine ⟨k₂ * k₁⁻¹, (S.geo _).2 e, Subtype.ext ?_⟩
      rw [hφ, hB _ e]
      simp)
    τ (fun _ => 1) p₀ x₀
    (fun P h => ⟨one_ne_zero, by
      rcases Finset.mem_union.1 h with h | h
      · rw [hx₀ P h]
        exact ref _ _ _ (k₀ P) (hk0 P h).1 (by rw [hτs P h]; exact hd)
          (fun g g1 g2 => hin g ((hsts P h g).1 g1) g2)
          (fun g g1 g2 => (hk0 P h).2 g ((hsts P h g).1 g1) g2)
      · rw [hx₁ P h]
        exact ref _ _ _ 1 (map_one _) (by rw [hτa P h]; exact hda)
          (fun g g1 g2 => hina g ((hsta P h g).1 g1) g2)
          (fun g g1 g2 => by
            rw [map_one, mul_one, one_mul]
            exact hka P h g ((hsta P h g).1 g1) g2)⟩)
    (fun c hc' => by
      obtain ⟨k, a1, a2⟩ := hc c hc'
      obtain ⟨pp, e⟩ := exists_place_valuationRing_eq_of_eq p0 (algebraMap F Qb 0) (map_zero _)
      have st : ∀ g : FunctionFieldGaloisGroup F, MemPlaceDecompositionGroup pp g ↔ MemPlaceDecompositionGroup p0 g := fun g => by unfold MemPlaceDecompositionGroup; rw [e]
      exact ⟨0, pp, _, ref 0 pp {c} k a1 hd (fun g g1 g2 => hin g ((st g).1 g1) g2)
        (fun g g1 g2 => a2 g ((st g).1 g1) g2)⟩)
  obtain ⟨x, k, hk1, rfl⟩ := x
  have hki : S.σ k⁻¹ = 1 := by simp [hk1]
  obtain ⟨pb, hpb⟩ : ∃ pb : MoretBaillyTheory.PlaceOverPoint₂ a, ∀ z, (k⁻¹).1 z ∈ pb.O ↔ z ∈ p.O := by
    have h := img S hI k⁻¹ a p
    rw [hki] at h
    exact h
  refine ⟨N, a, pb, hG, hT, ha, hda', fun g g1 g2 => ?_, fun P hPs s hs => ?_,
    ⟨fun P hPs s hs => ((hP P (Finset.mem_union_right _ hPs)).1 s hs).1, fun P hPs g₂ s1 s2 => ?_⟩⟩
  · have h1 := fontaineMazurStatement_conj pb p k⁻¹⁻¹ g (mv_inv p pb k⁻¹ hpb) g1
    rw [inv_inv] at h1
    have h2 : S.σ (k * g * k⁻¹) ∈ Gal N := by simpa [hk1] using g2
    have h3 := congrArg Subtype.val (hfix _ (decOn_N S p _ N h1 h2))
    rw [hφ] at h3
    simp only [map_mul, map_inv, hB k hk1, one_mul, inv_one, mul_one, inv_mul_cancel_right] at h3
    rw [mul_assoc, mul_eq_left, mul_inv_eq_one] at h3
    exact h3
  · obtain ⟨hP1, hP2⟩ := hP P (Finset.mem_union_left _ hPs)
    refine ⟨(hP1 s hs).1, fun O hO' => by simpa [hτs P hPs] using (hP1 s hs).2 O hO', ?_⟩
    obtain ⟨t, -, ht⟩ := S.lift 0 p0 s hs (map_zero s)
    obtain ⟨p', hp'⟩ := img S hI t⁻¹ a pb
    obtain ⟨δ, d1, d2, d3⟩ := hP2 (t⁻¹ * k⁻¹) _ p' fun z => by
      rw [← hpb, ← hp']
      rfl
    have d1' := (S.geo δ).1 d1
    refine ⟨t * δ, by simp [ht, d1'], ?_, fun g g₂ g1 g2 g3 g4 => ?_⟩
    · have h3 := congrArg Subtype.val d2
      rw [hφ, hφ, hx₀ P hPs] at h3
      simp only [map_mul, map_inv, hB k hk1, hB δ d1', inv_one, mul_one, inv_mul_cancel_right, inv_inv] at h3 ⊢
      rw [mul_assoc, h3]
      simp
    · have h1 := fontaineMazurStatement_conj pb p' t⁻¹ g hp' g1
      have h2 : S.σ (t⁻¹ * g * t⁻¹⁻¹) = S.σ g₂ := by
        simp only [map_mul, map_inv, ht, g4]
        group
      have h3 := d3 _ g3 _ g₂ ((decOn_iff S _ _ _).2 ⟨h1, h2⟩) ((decOn_iff S _ _ _).2 ⟨(hsts P hPs g₂).2 g2, rfl⟩)
      rw [← hφ1]
      simp only [map_mul, map_inv] at h3 ⊢
      have h4 : φ g = φ t * (φ δ * φ g₂ * (φ δ)⁻¹) * (φ t)⁻¹ := by
        rw [← h3]
        group
      rw [h4]
      group

  · obtain ⟨hP1, hP2⟩ := hP P (Finset.mem_union_right _ hPs)
    have hloc : loc F P ≤ Gal N := by
      have := (hP1 1 (Gal F).one_mem).1
      rwa [one_smul] at this
    obtain ⟨δ, d1, d2, d3⟩ := hP2 k⁻¹ a pb hpb
    have d1' := (S.geo δ).1 d1
    have hσa : S.σ g₂ a = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hloc s2) a ha
    obtain ⟨g, u1, u2⟩ := S.lift a pb (S.σ g₂) (S.mem g₂) hσa
    refine ⟨g, u1, by rw [u2]; exact s2, δ, ?_, ?_⟩
    · have h3 := congrArg Subtype.val d2
      rw [hφ, hφ, hx₁ P hPs] at h3
      simp only [map_one, map_inv, hB k hk1, hB δ d1', inv_one, mul_one, inv_mul_cancel] at h3
      rw [hB δ d1']
      exact h3
    · have h3 := d3 _ s2 g g₂ ((decOn_iff S _ _ _).2 ⟨u1, u2⟩)
        ((decOn_iff S _ _ _).2 ⟨(hsta P hPs g₂).2 s1, rfl⟩)
      rw [← hφ1]
      simp only [map_mul, map_inv]
      rw [h3]
      group
end
end DeRhamReciprocity.MonodromyResidualImage.MoretBaillyLocalConditions
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage
namespace MoretBaillyHilbertIrreducibilityProof
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.RationalPolarisationFq DeRhamReciprocity.MonodromyResidualImage.MoretBaillyPoint DeRhamReciprocity.MonodromyResidualImage.MoretBaillyAuxiliary DeRhamReciprocity.MonodromyResidualImage.MoretBaillyLocalConditions DeRhamReciprocity.MonodromyResidualImage.JordanLemma

theorem moretBaillyHilbertIrreducibility_holds₂ : MoretBaillyHilbertIrreducibility := by
  intro F S Q _ Ad B K p0 Ss d k₀ hTR hmax hsame hd hN hO hin hK hB hk hk0 hc hOW
  have hi : HilbertIrreducibilityGaloisForm₂ := DworkFamily.F.hi1 (DworkFamily.F.hilbert_irreducibility_galois_of_root DworkFamily.F.hilbert_irreducibility_root_form)
  have cheb : TotallyRealModularity.ChebotarevDegreeOne₂ := TotallyRealModularity.ChebotarevDegreeOne₃.chebotarevDegreeOne_aux
  have hd0 : d ≠ 0 := fun h => hd (by rw [h]; simp)
  obtain ⟨t0, pa, hdt, hina, hsur⟩ := pt S hi DworkFamily.R.fi hTR K hN hO d hd0
  obtain ⟨W, fW, hFW, hW⟩ := hOW t0 pa hdt hina
  have ex : ∀ P ∈ Ss, ∃ q : ℕ, q.Prime ∧ (q : Zb) ∈ P := fun P h =>
    DworkFamily.M.MonodromyResidueSums.exists_prime P (hmax P h)
  choose! ℓ hℓ using ex
  have := DworkFamily.R.fi F K hO
  have : Finite (FunctionFieldGaloisGroup F ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (FunctionFieldGaloisGroup F ⧸ K)
  have rep : ∀ q : FunctionFieldGaloisGroup F ⧸ K, ∃ c : FunctionFieldGaloisGroup F, (∃ h, Ad h = B h ∧ (h : FunctionFieldGaloisGroup F ⧸ K) = q) →
      MemPlaceDecompositionGroup pa c ∧ Ad c = B c ∧ (c : FunctionFieldGaloisGroup F ⧸ K) = q := fun q => by
    by_cases hq : ∃ h, Ad h = B h ∧ (h : FunctionFieldGaloisGroup F ⧸ K) = q
    · obtain ⟨h, h1, rfl⟩ := hq
      obtain ⟨g, g1, g2⟩ := hsur h
      obtain ⟨a1, a2⟩ := hK _ g2
      rw [map_mul, map_inv, inv_mul_eq_one] at a1 a2
      exact ⟨g, fun _ => ⟨g1, by rw [a1, a2, h1], QuotientGroup.eq.2 g2⟩⟩
    · exact ⟨1, fun h => (hq h).elim⟩
  choose rc hrc using rep
  let Λ : Finset (FunctionFieldGaloisGroup F) :=
    (Finset.univ.filter fun q : FunctionFieldGaloisGroup F ⧸ K => ∃ h, Ad h = B h ∧ (h : FunctionFieldGaloisGroup F ⧸ K) = q).image rc
  have hΛ : ∀ c ∈ Λ, MemPlaceDecompositionGroup pa c ∧ Ad c = B c := fun c hc' => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨a1, a2, -⟩ := hrc q (Finset.mem_filter.1 hq).2
    exact ⟨a1, a2⟩
  obtain ⟨Sa, a1, a2, a3⟩ := auxs S Ad B cheb hTR K hK pa W fW hFW hW (Ss.image ℓ) Λ hΛ
  have hoff : ∀ P ∈ Ss, ∀ P' ∈ Sa, (ℓ P : Zb) ∉ P' := fun P h P' h' =>
    (a1 P' h').2.1 (ℓ P) (Finset.mem_image_of_mem _ h) (hℓ P h).1
  have hmx : ∀ P ∈ Ss ∪ Sa, P.IsMaximal := fun P h => by
    rcases Finset.mem_union.1 h with h | h
    · exact hmax P h
    · exact (a1 P h).1
  have hsm : ∀ P ∈ Ss ∪ Sa, ∀ P' ∈ Ss ∪ Sa, Same F P P' → P = P' := fun P h P' h' e => by
    rcases Finset.mem_union.1 h with a | a <;> rcases Finset.mem_union.1 h' with b | b
    · exact hsame P a P' b e
    · obtain ⟨g, -, e⟩ := e
      refine absurd (nat_smul_mem (s := g⁻¹) ?_) (hoff P a P' b)
      rw [e, inv_smul_smul]
      exact (hℓ P a).2
    · obtain ⟨g, -, e⟩ := e
      have h2 := (hℓ P' b).2
      have ho := hoff P' b P a
      generalize ℓ P' = q at h2 ho
      rw [e] at h2
      exact (ho (nat_smul_mem (s := g) h2)).elim
    · exact a2 P a P' b e
  have hdis : ∀ P ∈ Ss, P ∉ Sa := fun P h h' => hoff P h P h' (hℓ P h).2
  have hka : ∀ P ∈ Sa, ∀ g, MemPlaceDecompositionGroup pa g → S.σ g ∈ loc F P → Ad g = B g := fun P h => (a1 P h).2.2
  obtain ⟨M, a, pb, gal, tr, ha, hda, hfix, hS, hSa, hX⟩ := moretBailly_local_conditions DworkFamily.R.img DworkFamily.R.fi F S Q Ad B K p0 Ss Sa d k₀ t0
    pa hTR hmx hsm hdis hd hdt hN hO hin hina hK hB hk hk0 hka hc
  refine ⟨M, a, pb, gal, tr, ha, hda, hfix, hS, fun h hh => ?_⟩
  let Stb : Subgroup (FunctionFieldGaloisGroup F ⧸ K) := (Ad.eqLocus B).map (QuotientGroup.mk' K)
  let Dg : Subgroup (FunctionFieldGaloisGroup F) :=
    { carrier := {g | MemPlaceDecompositionGroup pb g ∧ S.σ g ∈ Gal M}
      mul_mem' := fun {x y} hx hy => ⟨J.MemPlaceDecompositionGroup₂.mul hx.1 hy.1, by rw [map_mul]; exact (Gal M).mul_mem hx.2 hy.2⟩
      one_mem' := ⟨fun _ => Iff.rfl, by rw [map_one]; exact (Gal M).one_mem⟩
      inv_mem' := fun {x} hx => ⟨J.MemPlaceDecompositionGroup₂.inv hx.1, by rw [map_inv]; exact (Gal M).inv_mem hx.2⟩ }
  let Db : Subgroup (FunctionFieldGaloisGroup F ⧸ K) := Dg.map (QuotientGroup.mk' K)
  have hJ : Db.subgroupOf Stb = ⊤ := jordan _ fun x => by
    obtain ⟨h', h1, hx⟩ := x.2
    have h1' : Ad h' = B h' := h1
    have hq : ∃ h₀, Ad h₀ = B h₀ ∧ (h₀ : FunctionFieldGaloisGroup F ⧸ K) = (h' : FunctionFieldGaloisGroup F ⧸ K) := ⟨h', h1', rfl⟩
    have hmem : rc (h' : FunctionFieldGaloisGroup F ⧸ K) ∈ Λ := Finset.mem_image_of_mem rc (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)
    obtain ⟨-, -, r3⟩ := hrc _ hq
    obtain ⟨P, hP, g₂, s1, s2, s3⟩ := a3 _ hmem
    obtain ⟨g, u1, u2, w, w1, w2⟩ := hX P hP g₂ s1 s2
    have hloc : loc F P ≤ Gal M := by
      have := hSa P hP 1 (Gal F).one_mem
      rwa [one_smul] at this
    refine ⟨⟨(w : FunctionFieldGaloisGroup F ⧸ K), w, w1, rfl⟩, Subgroup.mem_subgroupOf.2 ⟨g, ⟨u1, hloc u2⟩, ?_⟩⟩
    have e1 : (g : FunctionFieldGaloisGroup F ⧸ K) = ((w * g₂ * w⁻¹ : FunctionFieldGaloisGroup F) : FunctionFieldGaloisGroup F ⧸ K) := QuotientGroup.eq.2 w2
    have e2 : (g₂ : FunctionFieldGaloisGroup F ⧸ K) = (h' : FunctionFieldGaloisGroup F ⧸ K) := (QuotientGroup.eq.2 s3).trans r3
    show (g : FunctionFieldGaloisGroup F ⧸ K) = (w : FunctionFieldGaloisGroup F ⧸ K) * (x : FunctionFieldGaloisGroup F ⧸ K) * (w : FunctionFieldGaloisGroup F ⧸ K)⁻¹
    rw [e1, ← hx]
    simp only [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv, e2]
  have hm : (⟨(h : FunctionFieldGaloisGroup F ⧸ K), h, hh, rfl⟩ : Stb) ∈ Db.subgroupOf Stb := by rw [hJ]; exact Subgroup.mem_top _
  obtain ⟨g, ⟨g1, g2⟩, e⟩ := Subgroup.mem_subgroupOf.1 hm
  exact ⟨g, g1, g2, QuotientGroup.eq.1 e⟩

end MoretBaillyHilbertIrreducibilityProof
end DeRhamReciprocity.MonodromyResidualImage
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage
theorem moretBaillyHilbertIrreducibility_holds : MoretBaillyHilbertIrreducibility := MoretBaillyHilbertIrreducibilityProof.moretBaillyHilbertIrreducibility_holds₂
end DeRhamReciprocity.MonodromyResidualImage

end
section

namespace DeRhamReciprocity.MonodromyResidualImage

theorem picardLefschetzUnipotence_pm_holds : SylowPermutationTargets := FiniteGaloisQuotientRepresentation.sylowPermutationTargets_of FiniteGaloisQuotientRepresentation.finiteGaloisQuotient_holds₂ FiniteGaloisQuotientRepresentation.absPerm_holds FiniteGaloisQuotientRepresentation.sylowPermutationTargetsOfFinite_holds FiniteGaloisQuotientRepresentation.finiteSylowTargetsOfPermutation_holds
theorem auxiliaryParameterChoice_holds : MonodromyParameterChoiceExists := ParameterChoiceExistence.monodromyParameterChoiceExists_holds

end DeRhamReciprocity.MonodromyResidualImage

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage
namespace RegularSemisimpleSymmetricForm

def SymmetricFormRegularSemisimple : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J) (L : Fld)
  (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y : GL (Fin n) (kl p)) (A : PolarisedRepWithAdjoint S L n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb))
  (h : FunctionFieldGaloisGroup (kp L)), IsDworkParameterAnyRank N n u → ¬ p ∣ N → Fd L → K0 N n u ≤ L → c ∈ kp L → c ≠ 0 → MatrixPolarisation F → IrG F →
  (∀ g, A.ρ g = Y⁻¹ * F.rhob (Θ.g g) * Y) → (∀ g, S.σ g = 1 → A.lam g = 1) → MemPlaceDecompositionGroup p0 h → GreenbergWilesCohomology.Conj (S.σ h) →
  (∃ x, MemPlaceDecompositionGroup p0 x ∧ S.σ x ∈ Gal L ∧ S.σ h * S.σ x * (S.σ h)⁻¹ = (S.σ x)⁻¹ ∧ A.lam x = 1 ∧
    ∃ (P : GL (Fin n) (kl p)) (d : Fin n → kl p), Function.Injective d ∧
      (A.ρ x).val = P.val * Matrix.diagonal d * P⁻¹.val) →
  (A.J h).valᵀ = (A.J h).val

section st
variable {F : Fld} {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a}

lemma st_mul' {g h : FunctionFieldGaloisGroup F} (hg : MemPlaceDecompositionGroup pl g) (hh : MemPlaceDecompositionGroup pl h) : MemPlaceDecompositionGroup pl (g * h) := fun z =>
  (hg (h.1 z)).trans (hh z)

lemma st_inv' {g : FunctionFieldGaloisGroup F} (hg : MemPlaceDecompositionGroup pl g) : MemPlaceDecompositionGroup pl g⁻¹ := fun z => by
  have := hg (g⁻¹.1 z)
  have e : g.1 (g⁻¹.1 z) = z := by
    show (g * g⁻¹).1 z = z
    simp
  rw [e] at this
  exact this.symm

end st

lemma diag_sym {n : ℕ} {K : Type} [Field K] (D J : Matrix (Fin n) (Fin n) K) (P : GL (Fin n) K) (d : Fin n → K)
    (hd : Function.Injective d) (hD : D = P.val * Matrix.diagonal d * P⁻¹.val) (hc : D * J = J * Dᵀ) :
    Jᵀ = J := by
  have h1 : P.val * P⁻¹.val = 1 := Units.mul_inv P
  have h2 : P⁻¹.val * P.val = 1 := Units.inv_mul P
  have hPP : ∀ X, P.val * (P⁻¹.val * X) = X := fun X => by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hPtP : ∀ X, (P⁻¹.val)ᵀ * (P.valᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul]
  set J' := P⁻¹.val * J * (P⁻¹.val)ᵀ with hJ'
  clear_value J'
  have hJ : J = P.val * J' * P.valᵀ := by
    rw [hJ']
    calc J = (P.val * P⁻¹.val) * J * (P.val * P⁻¹.val)ᵀ := by
          rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have eD : Matrix.diagonal d = P⁻¹.val * D * P.val := by
    rw [hD]
    simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
  have eDt : Matrix.diagonal d = P.valᵀ * Dᵀ * (P⁻¹.val)ᵀ := by
    rw [← Matrix.diagonal_transpose, eD, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hcomm : Matrix.diagonal d * J' = J' * Matrix.diagonal d := by
    calc Matrix.diagonal d * J' = P⁻¹.val * (D * J) * (P⁻¹.val)ᵀ := by
          rw [eD, hJ']; simp only [Matrix.mul_assoc, hPP]
      _ = P⁻¹.val * (J * Dᵀ) * (P⁻¹.val)ᵀ := by rw [hc]
      _ = J' * Matrix.diagonal d := by rw [eDt, hJ']; simp only [Matrix.mul_assoc, hPtP]
  have hz : ∀ i k, i ≠ k → J' i k = 0 := fun i k hik => by
    have e := congrFun (congrFun hcomm i) k
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    have e2 : (d i - d k) * J' i k = 0 := by rw [sub_mul, e]; ring
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact absurd (hd (sub_eq_zero.1 e3)) hik
    · exact e3
  have hs : J'ᵀ = J' := by
    ext i k
    by_cases hik : i = k
    · subst hik; rfl
    · rw [Matrix.transpose_apply, hz k i (Ne.symm hik), hz i k hik]
  conv_lhs => rw [hJ]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs, ← Matrix.mul_assoc]
  exact hJ.symm

lemma geo_triv {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J) {L : Fld}
    {c : Qb} {S : Sg (kp L)} (Θ : ConjugationTransport N n u L c S) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (hγ : Θ.γ ≠ 0) {g : FunctionFieldGaloisGroup (kp L)}
    (hg : MemPlaceDecompositionGroup p0 g) (h1 : S.σ g = 1) : F.rhob (Θ.g g) = 1 := by
  obtain ⟨p', hp'⟩ := Θ.plc 0 p0
  revert p' hp'
  rw [zero_div]
  intro p' hp'
  obtain ⟨X, hX⟩ := F.spec0 p'
  have hin : ScalesParameterByRootOfUnity N n u (Θ.g g) := Θ.in0 g (by rw [h1]; exact one_mem _)
  have hdec := hp' g hg
  rw [h1] at hdec
  have htt : Θ.g g tt = kc 1 * tt := by rw [Θ.ht g, h1]; simp [div_self hγ]
  rw [hX (Θ.g g) 1 1 hin hdec htt]
  have hv : F.V0 1 1 = 1 := by
    have := F.v0mul 1 1 1 1 (one_mem _) (one_mem _) (one_pow _) (one_pow _)
    simp only [mul_one, map_one] at this
    exact left_eq_mul.mp this
  rw [hv]
  simp [rd]

theorem symmetricFormRegularSemisimple_aux : SymmetricFormRegularSemisimple := by
  intro N n u p _ j J F L c S Θ Y A p0 h hP _ hfd _ _ hc0 _ _ hA _ hst hconj hx
  obtain ⟨x, hxs, hxL, hxc, hlx, P, d, hd, hD⟩ := hx
  have cm := hfd.1
  have hL : S.σ h ∉ Gal L := cm.cx _ hconj
  have hγ : Θ.γ ≠ 0 := fun e => hc0 (by
    rw [← Θ.hγ, e, zero_pow]
    have := hP.three
    omega)
  have key : A.ρ (h * x * h⁻¹) = (A.ρ x)⁻¹ := by
    have hσ : S.σ (h * x * h⁻¹) = (S.σ x)⁻¹ := by rw [map_mul, map_mul, map_inv, hxc]
    have hy1 : S.σ (h * x * h⁻¹ * x) = 1 := by rw [map_mul, hσ, inv_mul_cancel]
    have hyst : MemPlaceDecompositionGroup p0 (h * x * h⁻¹ * x) := st_mul' (st_mul' (st_mul' hst hxs) (st_inv' hst)) hxs
    have e1 : A.ρ (h * x * h⁻¹ * x) = 1 := by
      rw [hA, geo_triv F Θ p0 hγ hyst hy1, mul_one, inv_mul_cancel]
    rw [A.mul _ _ (by rw [hσ]; exact inv_mem hxL) hxL] at e1
    exact eq_inv_of_mul_eq_one_left e1
  have hp := A.pol h x hL hxL
  rw [key, hlx, Units.val_one, one_smul] at hp
  have e2 : (A.ρ x)⁻¹.val * (A.J h).val = (A.J h).val * ((A.ρ x)⁻¹.val)ᵀ := by
    conv_lhs => rw [hp]
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hc' : (A.ρ x).val * (A.J h).val = (A.J h).val * (A.ρ x).valᵀ := by
    calc (A.ρ x).val * (A.J h).val
        = (A.ρ x).val * (A.J h).val * (((A.ρ x)⁻¹.val)ᵀ * (A.ρ x).valᵀ) := by
          rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.mul_one]
      _ = (A.ρ x).val * ((A.J h).val * ((A.ρ x)⁻¹.val)ᵀ) * (A.ρ x).valᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (A.ρ x).val * ((A.ρ x)⁻¹.val * (A.J h).val) * (A.ρ x).valᵀ := by rw [e2]
      _ = (A.J h).val * (A.ρ x).valᵀ := by rw [← Matrix.mul_assoc (A.ρ x).val, Units.mul_inv, Matrix.one_mul]
  exact diag_sym _ _ P d hd hD hc'

end RegularSemisimpleSymmetricForm
end DeRhamReciprocity.MonodromyResidualImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage
namespace SpecialisationTransport

theorem integralSpecialisation : IntegralSpecialisationAfterTransport := by
  intro N n u p _ j J F O L c S Θ hP hK hc hc0 a pl k ha hfd hLk hak
  have hck : c ∈ k := hLk ((inf_le_left : kp L ≤ L) hc)
  have hKk : K0 N n u ≤ k := hK.trans hLk
  have hGal : ∀ s, s ∈ Gal k → s ∈ Gal L := fun s hs =>
    IntermediateField.fixingSubgroup_antitone hLk hs
  have hN : N ≠ 0 := by have := hP.three; omega
  have hγ0 : Θ.γ ≠ 0 := by
    intro h
    have := Θ.hγ
    rw [h, zero_pow hN] at this
    exact hc0 this.symm
  obtain ⟨p', hp'⟩ := Θ.plc a pl
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨q, hq⟩ : ∃ q : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn q (Θ.g h) Set.univ (S.σ h) := by
      have key : ∀ (b : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ b), b = 0 →
          (∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn q (Θ.g h) Set.univ (S.σ h)) →
          ∃ q : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn q (Θ.g h) Set.univ (S.σ h) := by
        rintro b q rfl h
        exact ⟨q, h⟩
      exact key _ p' (zero_div _) hp'
    obtain ⟨X, hX⟩ := O.spec0 q
    obtain ⟨W, hW⟩ := F.v0c k c Θ.γ hfd hKk hck Θ.hγ hc0
    refine ⟨X * W⁻¹, fun g hg hgk => ?_⟩
    have hw := hW _ hgk
    beta_reduce at hw
    rw [hX (Θ.g g) (S.σ g) _ (Θ.in0 g (hGal _ hgk)) (hq g hg) (Θ.ht g), hw]
    group
  · have ht0 : a / Θ.γ ≠ 0 := div_ne_zero ha0 hγ0
    have ht1 : (a / Θ.γ) ^ N ≠ 1 := by
      rw [div_pow, Θ.hγ]
      intro h
      exact ha ((div_eq_one_iff_eq hc0).1 h)
    obtain ⟨X, hX⟩ := O.spec _ p' ht0 ht1
    have e : ((a / Θ.γ) ^ N)⁻¹ = c / a ^ N := by rw [div_pow, Θ.hγ, inv_div]
    rw [e] at hX
    obtain ⟨W, hW⟩ := F.scale₃ k (c / a ^ N) 1 a hfd hKk (div_mem hck (pow_mem hak N)) k.one_mem hak ha0
    rw [div_mul_cancel₀ _ (pow_ne_zero N ha0), one_mul] at hW
    refine ⟨X * W⁻¹, fun g hg hgk => ?_⟩
    rw [hX (Θ.g g) (S.σ g) (Θ.in0 g (hGal _ hgk)) (hp' g hg), hW _ hgk]
    group

end SpecialisationTransport
end DeRhamReciprocity.MonodromyResidualImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R
open DeRhamReciprocity.MonodromyResidualImage.PolarisedTargetForm DeRhamReciprocity.MonodromyResidualImage.RegularSemisimpleSymmetricForm DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage
namespace SymmetricPairingSign

lemma form_of {n : ℕ} {K : Type} [Field K] (Z J₀ Rg Rc : GL (Fin n) K) (e : K)
    (hE : e • (Z * Rc * Z⁻¹).val = J₀.val * ((Z * Rg * Z⁻¹)⁻¹.val)ᵀ * J₀⁻¹.val) :
    e • (Rg.valᵀ * (Z⁻¹ * J₀ * inverseTransposeHom₂ Z)⁻¹.val * Rc.val) = (Z⁻¹ * J₀ * inverseTransposeHom₂ Z)⁻¹.val := by
  rw [← tIv_val] at hE
  have h0 : J₀.val * (inverseTransposeHom₂ (Z * Rg * Z⁻¹)).val * J₀⁻¹.val = (J₀ * inverseTransposeHom₂ (Z * Rg * Z⁻¹) * J₀⁻¹).val := by
    rw [Units.val_mul, Units.val_mul]
  rw [h0] at hE
  have h1 : e • Rc.val = ((Z⁻¹ * J₀ * inverseTransposeHom₂ Z) * inverseTransposeHom₂ Rg * (Z⁻¹ * J₀ * inverseTransposeHom₂ Z)⁻¹).val := by
    have e1 : Rc.val = Z⁻¹.val * (Z * Rc * Z⁻¹).val * Z.val := by
      rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
    rw [e1, ← Matrix.smul_mul, ← Matrix.mul_smul, hE, ← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [map_mul, map_inv]
    group
  rw [← Matrix.mul_smul, h1, show Rg.valᵀ = (inverseTransposeHom₂ Rg⁻¹).val by rw [tIv_val, inv_inv], ← Units.val_mul,
    ← Units.val_mul]
  congr 1
  rw [map_inv]
  group

lemma sym_inv {n : ℕ} {K : Type} [Field K] (Z J₀ : GL (Fin n) K) (hJ : J₀.valᵀ = J₀.val) :
    ((Z⁻¹ * J₀ * inverseTransposeHom₂ Z)⁻¹.val)ᵀ = (Z⁻¹ * J₀ * inverseTransposeHom₂ Z)⁻¹.val := by
  have hK : (Z⁻¹ * J₀ * inverseTransposeHom₂ Z).valᵀ = (Z⁻¹ * J₀ * inverseTransposeHom₂ Z).val := by
    rw [Units.val_mul, Units.val_mul, tIv_val, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hJ, Matrix.mul_assoc]
  have := congrArg Units.val (tIv_sym _ hK)
  rw [tIv_val] at this
  exact this

theorem sign_of (sgm : PolarisationMatrixIntegral) (sgs : PolarisationMatrixSymmetric) : FibreSymmetricPairings := by
  intro integralSpecialisation N n u p _ j J F O L Lp c a S Θ Y A pb hP hpN hpty hfd hK hc hc0 hirr htr _ ha hac hA hlam hsym c' hc'
  have cm := hfd.1
  haveI : FiniteDimensional ℚ L := cm.fd
  haveI : FiniteDimensional ℚ Lp := htr.1
  have hfk : FiniteDimensional ℚ (Lp ⊔ L : Fld) := inferInstance
  have hLk : L ≤ Lp ⊔ L := le_sup_right
  have hLpk : Lp ≤ Lp ⊔ L := le_sup_left
  have hak : a ∈ Lp ⊔ L := hLpk ha
  obtain ⟨X₁, hX₁⟩ := integralSpecialisation N n u p j J F O L c S Θ hP hK hc hc0 a pb (Lp ⊔ L) hac hfk hLk hak
  have hkL : Gal (Lp ⊔ L) ≤ Gal L := IntermediateField.fixingSubgroup_antitone hLk
  have hLF : Gal L ≤ Gal (kp L) := IntermediateField.fixingSubgroup_antitone cm.le
  have hc'F := PolarisedDeformation.hf.tr_conj cm.tr hc'
  have hc'Lp : c' ∈ Gal Lp := PolarisedDeformation.hf.tr_conj htr hc'
  have fixa : ∀ s ∈ Gal Lp, s a = a := fun s hs => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs a ha
  have hmemk : ∀ s, s ∈ Gal Lp → s ∈ Gal L → s ∈ Gal (Lp ⊔ L) := fun s h1 h2 => by
    show s ∈ (Lp ⊔ L).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨h1, h2⟩
  obtain ⟨h, hst, hσ⟩ := S.lift a pb c' hc'F (fixa c' hc'Lp)
  have hconj : GreenbergWilesCohomology.Conj (S.σ h) := hσ ▸ hc'
  obtain ⟨J₀, hJ₀⟩ := sgm N n u p j J F O L c S Θ h hP hpN hfd hK hc hc0 hirr hconj
  have hR1 : F.R c a 1 = 1 := by
    have hrep := F.rep (Lp ⊔ L) c a hfk (hK.trans hLk) (hLk ((inf_le_left : kp L ≤ L) hc)) hak hc0 hac
    have := hrep.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.mp this
  have hh2 : O.ro (Θ.g (h * h)) = 1 := by
    have e : S.σ (h * h) = 1 := by rw [map_mul, hσ, PolarisedDeformation.hf.conj_sq hc']
    rw [hX₁ (h * h) (st_mul' hst hst) (by rw [e]; exact one_mem _), e, hR1, mul_one, mul_inv_cancel]
  have hJs := sgs N n u p j J F O L c S Θ Y A h J₀ hP hpN hpty hfd hK hc hc0 hirr hA hlam hconj
    (hsym h hst hconj) hh2 hJ₀
  refine ⟨((gn X₁)⁻¹ * gn J₀ * inverseTransposeHom₂ (gn X₁))⁻¹.val, sym_inv _ _ hJs, ?_, fun g hg => ?_⟩
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  have hgL := hkL hg
  have hgLp : g ∈ Gal Lp := IntermediateField.fixingSubgroup_antitone hLpk hg
  obtain ⟨g', hg'st, hg'σ⟩ := S.lift a pb g (hLF hgL) (fixa g hgLp)
  have hcg : c' * g * c' ∈ Gal (Lp ⊔ L) := by
    refine hmemk _ (mul_mem (mul_mem hc'Lp hgLp) hc'Lp) ?_
    have h1 : c' * g ∉ Gal L := fun e => cm.cx c' hc' (by simpa using mul_mem e (inv_mem hgL))
    exact cm.two _ (mul_mem hc'F (hLF hgL)) _ hc'F h1 (cm.cx c' hc')
  have hσ3 : S.σ (h * g' * h⁻¹) = c' * g * c' := by
    rw [map_mul, map_mul, map_inv, hσ, hg'σ, PolarisedDeformation.hf.conj_inv hc']
  have hst3 : MemPlaceDecompositionGroup pb (h * g' * h⁻¹) := st_mul' (st_mul' hst hg'st) (st_inv' hst)
  have e3 := hX₁ (h * g' * h⁻¹) hst3 (by rw [hσ3]; exact hcg)
  have e1 := hX₁ g' hg'st (by rw [hg'σ]; exact hg)
  have hin : ScalesParameterByRootOfUnity N n u (Θ.g g') := Θ.in0 g' (by rw [hg'σ]; exact hgL)
  have hov : DworkFamily.Over (Θ.g g') g := hg'σ ▸ Θ.ovr g'
  have hE := hJ₀ (Θ.g g') g hin hov
  rw [show Θ.g h * Θ.g g' * (Θ.g h)⁻¹ = Θ.g (h * g' * h⁻¹) by simp only [map_mul, map_inv], e3, e1, hσ3,
    hg'σ] at hE
  simp only [map_mul, map_inv] at hE
  exact form_of (gn X₁) (gn J₀) (gen (F.R c a) g) (gen (F.R c a) (c' * g * c')) _ hE

end SymmetricPairingSign
end DeRhamReciprocity.MonodromyResidualImage
end
end
section

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage

theorem tgt_holds : PolarisedTargetOverFunctionField := PolarisedTargetRepresentation.tgt

theorem integralSpecialisation_holds : IntegralSpecialisationAfterTransport := SpecialisationTransport.integralSpecialisation

theorem sign_of_sub : PolarisationMultiplierSign.PolarisationMatrixIntegral → PolarisationMultiplierSign.PolarisationMatrixSymmetric → FibreSymmetricPairings := SymmetricPairingSign.sign_of

namespace RegularSemisimpleSymmetricForm
theorem symmetricFormRegularSemisimple_holds : SymmetricFormRegularSemisimple := symmetricFormRegularSemisimple_aux
end RegularSemisimpleSymmetricForm

end DeRhamReciprocity.MonodromyResidualImage

end
end
section

open CharactersWithLocalConditions PolarisedDeformation

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.KummerRatioConjugation

lemma conj_conjugate {c : G} (hc : GreenbergWilesCohomology.Conj c) (t : G) : GreenbergWilesCohomology.Conj (t * c * t⁻¹) := by
  obtain ⟨φ, hφ⟩ := hc
  refine ⟨φ.comp (t⁻¹ : G).toRingEquiv.toRingHom, fun x => ?_⟩
  show φ ((t⁻¹ : G) ((t * c * t⁻¹) x)) = (starRingEnd ℂ) (φ ((t⁻¹ : G) x))
  rw [← hφ]
  congr 1
  show (t⁻¹ * (t * c * t⁻¹)) x = (c * t⁻¹) x
  congr 1
  group

lemma conj_root {c : G} (hc : GreenbergWilesCohomology.Conj c) {ζ : Qb} {N : ℕ} (hN : 0 < N) (hz : ζ ^ N = 1) : c ζ = ζ⁻¹ := by
  obtain ⟨φ, hφ⟩ := hc
  refine φ.injective ?_
  rw [hφ, map_inv₀]
  have h1 : φ ζ ^ N = 1 := by rw [← map_pow, hz, map_one]
  have hn : ‖φ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hN.ne'
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

lemma real_root {e : ℕ} (he : Odd e) {b : Qb} (hb : b ≠ 0) {c : G} (hc : GreenbergWilesCohomology.Conj c) (hcb : c b = b) :
    ∃ γ : Qb, γ ^ e = b ∧ c γ = γ := by
  obtain ⟨γ₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq b he.pos
  have g0 : γ₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [← h₀, zero_pow he.pos.ne'])
  set ξ := c γ₀ / γ₀ with hξ
  have cγ : c γ₀ = γ₀ * ξ := by rw [hξ]; field_simp
  have ξe : ξ ^ e = 1 := by
    rw [hξ, div_pow, ← map_pow, h₀, hcb, div_self hb]
  have ξ0 : ξ ≠ 0 := by
    rintro h
    rw [h, zero_pow he.pos.ne'] at ξe
    exact zero_ne_one ξe
  have e0 : 0 < e := he.pos
  obtain ⟨k, hk⟩ := he
  have kk : ξ ^ (k + 1) * ξ ^ (k + 1) = ξ := by
    rw [← pow_add, show k + 1 + (k + 1) = e + 1 by omega, pow_succ, ξe, one_mul]
  refine ⟨γ₀ * ξ ^ (k + 1), ?_, ?_⟩
  · rw [mul_pow, h₀, ← pow_mul, mul_comm (k + 1), pow_mul, ξe, one_pow, mul_one]
  · rw [map_mul, map_pow, cγ, conj_root hc e0 ξe, inv_pow, mul_assoc]
    congr 1
    have p0 : ξ ^ (k + 1) ≠ 0 := pow_ne_zero _ ξ0
    field_simp
    rw [sq]
    exact kk.symm

lemma exists_root_of_unity_kummer_ratio {e : ℕ} (e0 : 0 < e) {L : Fld} {b γ : Qb} (bL : b ∈ L) (hγ : γ ^ e = b) (b0 : b ≠ 0) {s : G}
    (hs : s ∈ Gal L) (hr : DworkFamily.PolarisedTypeConjugation.rho γ s ≠ 1) :
    ∃ z : Qb, z ^ e = 1 ∧ z ≠ 1 ∧ s γ = z * γ := by
  have g0 : γ ≠ 0 := by
    rintro rfl
    exact b0 (by rw [← hγ, zero_pow e0.ne'])
  refine ⟨s γ / γ, ?_, fun h => hr ?_, by field_simp⟩
  · rw [div_pow, ← map_pow, hγ, mem_Gal.1 hs _ bL, div_self b0]
  · have h' : s γ = γ := by
      rw [div_eq_one_iff_eq g0] at h
      exact h
    show γ / s γ = 1
    rw [h', div_self g0]

end DeRhamReciprocity.MonodromyResidualImage.KummerRatioConjugation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.KummerPreliminaries
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
set_option backward.isDefEq.respectTransparency false

theorem preS (h0 : Z.ExistsSplitPrime) (hPsi : TwistingCharacterExists) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {N e n u p : ℕ} [Fact p.Prime] {L₀ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {ιp : Ql p ≃+* ℂ} {X : Fld} (fX : FiniteDimensional ℚ X) (hpar : IsDworkParameterAnyRank N n u) (nn : IsPrimeDivisorOfSquarefree N e) (hu : orderOf (u : ZMod e) = n)
    (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e)
    (pn : p ≠ n) (e2 : e ≠ 2) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) (C' : ℕ) (pC : p ≤ C') :
    ∃ (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb) (c₁ : Zb) (ψp : G → (Ol p)ˣ)
      (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Bc : Finset ℕ), C' < l ∧
      BaseFieldData N e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L₀ c c₁ ψp ψl D₀ Bc ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal X ∧ ∀ g ∈ Dec P ⊓ Gal L₀,
        red ((Fm p (jOf ιp φ₀) N u hpar hp).R c 0) g = 1) ∧
      ∃ (γ z : Qb) (τ₀ : G) (Q : Ideal Zb), Q.IsMaximal ∧ (p : Zb) ∉ Q ∧ (N : Zb) ∉ Q ∧ τ₀ ∈ Ine Q ⊓ Gal L₀ ∧
        γ ^ N = c ∧ γ ^ e ∈ L₀ ∧ (∃ c' : G, GreenbergWilesCohomology.Conj c' ∧ c' γ = γ) ∧ z ^ e = 1 ∧ z ≠ 1 ∧ τ₀ γ = z * γ := by
  have cm := fL.1
  have fd : FiniteDimensional ℚ L₀ := cm.fd
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have nk : NumberField (kp L₀) := { to_charZero := inferInstance, to_finiteDimensional := fdk }
  have ep := nn.ep
  obtain ⟨P₁, P₂, b', b0, hDm, hspl, hDe, ⟨Bd, hBd⟩, hDo, htwo, hs⟩ := seed_ex hCh fL hu nn ht h1
  have bk0 : (b' : kp L₀) ≠ 0 := by exact_mod_cast b0
  have bq0 : ((b' : kp L₀) : Qb) ≠ 0 := fun e => bk0 (Subtype.ext e)
  have bL : ((b' : kp L₀) : Qb) ∈ L₀ := cm.le (b' : kp L₀).2
  obtain ⟨c', hc'⟩ : ∃ c' : 𝓞 (kp L₀), c' = b' ^ (N / e) := ⟨_, rfl⟩
  have c0 : c' ≠ 0 := hc' ▸ pow_ne_zero _ b0
  have ck0 : (c' : kp L₀) ≠ 0 := by exact_mod_cast c0
  have cq0 : ((c' : kp L₀) : Qb) ≠ 0 := fun e => ck0 (Subtype.ext e)
  have cm' : ((c' : kp L₀) : Qb) ∈ kp L₀ := (c' : kp L₀).2
  have cL : ((c' : kp L₀) : Qb) ∈ L₀ := cm.le cm'
  have cb : ((c' : kp L₀) : Qb) = ((b' : kp L₀) : Qb) ^ (N / e) := by
    rw [hc']
    push_cast
    rfl
  obtain ⟨Bc, hBc⟩ := PolarisedTypeConjugation.almost_unit c' c0
  obtain ⟨ψ, Bψ, hψ⟩ := hPsi N n u φ₀ J Fm L₀ ((c' : kp L₀) : Qb) (ConjugatePlacesOfPair L₀ P₁ P₂) hpar nn.sq fL k0 cm' cq0
    (fun P hP => ⟨hDm P hP, hspl P hP⟩) hDe ⟨Bd, hBd⟩
  obtain ⟨ψrep, ψcd, -, ψcmp, -⟩ := hψ p ιp hp
  have repF : IsRep (Gal L₀) ((Fm p (jOf ιp φ₀) N u hpar hp).R ((c' : kp L₀) : Qb) 0) :=
    (Fm p (jOf ιp φ₀) N u hpar hp).rep L₀ _ 0 fd k0 cL (zero_mem _) cq0
      (by rw [zero_pow nn.Npos.ne']; exact cq0.symm)
  obtain ⟨N₂, fN₂, hN₂⟩ := th2.sm_red_of_isRep repF
  have fc : FiniteDimensional ℚ (cyc N) := AutomorphyLiftingStatement.fd_cyc nn.Npos
  have fW : FiniteDimensional ℚ (L₀ ⊔ X ⊔ N₂ ⊔ cyc N : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fd fX) fN₂) fc
  obtain ⟨X₂, fX₂, leX₂, nX₂⟩ := exists_normal (L₀ ⊔ X ⊔ N₂ ⊔ cyc N : Fld)
  have l1' : L₀ ≤ X₂ := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l2' : X ≤ X₂ := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l3' : N₂ ≤ X₂ := (le_sup_right.trans le_sup_left).trans leX₂
  have l4' : cyc N ≤ X₂ := le_sup_right.trans leX₂
  obtain ⟨l, lp, Cl, hlX⟩ := h0 X₂ (C' + N + Bc.sup id + Bψ.sup id + Bd.sup id) fX₂
    ⟨bot_le, fun g _ h hh => nX₂ g h hh⟩
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ιl⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have notin : ∀ {B : Finset ℕ}, B.sup id + 0 < l → l ∉ B := fun {B} hb m => by
    have := Finset.le_sup (f := id) m
    simp only [id] at this
    omega
  have lBc : l ∉ Bc := notin (by omega)
  have lBψ : l ∉ Bψ := notin (by omega)
  have lBd : l ∉ Bd := notin (by omega)
  have hl : ¬ l ∣ N := fun d => by
    have := Nat.le_of_dvd nn.Npos d
    omega
  have leN : e ≤ N := nn.prime_factor_le_level
  have l1 : l ≡ 1 [MOD N] := mod_N lp nn.sq (by omega) fun td P hP lP =>
    ((hlX P hP lP).trans (Gal_anti l4')).trans (Gal_anti (cyc_le td))
  have dl : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (l : Zb) ∉ P := fun P hP lP => by
    have := hDm P hP
    have o := hBd P hP
    simp only [Off, not_forall, not_not] at o
    obtain ⟨t, tB, tp, tP⟩ := o
    exact lBd (CharactersWithLocalConditions.prime_unique (hDm P hP).ne_top tp lp tP lP ▸ tB)
  have unit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P ((c' : kp L₀) : Qb) := fun P hP lP =>
    hBc P hP fun t tB tp tP => lBc (CharactersWithLocalConditions.prime_unique hP.ne_top tp lp tP lP ▸ tB)
  have decL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L₀ := fun P hP lP =>
    (hlX P hP lP).trans (Gal_anti l1')
  obtain ⟨lrep, lcd, lunr, lcmp, lwt⟩ := hψ l ιl hl
  obtain ⟨B₁, c1'⟩ := ψcmp l ιl hl
  obtain ⟨B₂, c2'⟩ := lcmp p ιp hp
  have wt := lwt lBψ hl l1 fun P hP lP => ⟨decL P hP lP, unit P hP lP⟩
  have comp : ∀ x : Qb, ιl (jOf ιl φ₀ x) = ιp (jOf ιp φ₀ x) := fun x => by simp [jOf]
  have npl : p ≠ l := fun e' => by omega
  have dinv : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ∀ g ∈ Gal (kp L₀), g • P ∈ ConjugatePlacesOfPair L₀ P₁ P₂ := fun P hP g hg => smul_mem_Dset hP hg
  refine ⟨l, ‹_›, ιl, hl, ((c' : kp L₀) : Qb), algebraMap (𝓞 (kp L₀)) Zb c', ψ p ιp, ψ l ιl, ConjugatePlacesOfPair L₀ P₁ P₂, Bc, by omega, ?_,
    fun P hP lP => ⟨(hlX P hP lP).trans (Gal_anti l2'), fun g hg => hN₂ g hg.2 (Gal_anti l3' (hlX P hP lP hg.1))⟩, ?_⟩
  swap
  · obtain ⟨Q₁, hQ₁, Q₂, hQ₂, far, -, -⟩ := htwo
    obtain ⟨Q, hQ, pQ⟩ : ∃ Q ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (p : Zb) ∉ Q := by
      by_cases h : (p : Zb) ∈ Q₁
      · exact ⟨Q₂, hQ₂, far p Fact.out h⟩
      · exact ⟨Q₁, hQ₁, h⟩
    obtain ⟨c'', hc''⟩ := PolarisedDeformation.hu.conj_ex
    have eodd : Odd e := ep.odd_of_ne_two e2
    obtain ⟨γ, hγe, hγc⟩ := KummerRatioConjugation.real_root eodd bq0 hc'' (mem_Gal.1 (PolarisedDeformation.hu.conj_mem hc'') _ (b' : kp L₀).2)
    obtain ⟨s, hs1, hs2⟩ := hs Q hQ γ hγe
    obtain ⟨z, ze, z1, sz⟩ := KummerRatioConjugation.exists_root_of_unity_kummer_ratio ep.pos bL hγe bq0 hs1.2 hs2
    have hγN : γ ^ N = ((c' : kp L₀) : Qb) := by rw [nn.Neq, pow_mul, hγe, cb]
    exact ⟨γ, z, s, Q, hDm Q hQ, pQ, hDe Q hQ, hs1, hγN, hγe ▸ bL, ⟨c'', hc'', hγc⟩, ze, z1, sz⟩
  exact
    { par := hpar, nn := nn, comp := comp, fd := fL, k0 := k0, c0 := cq0, const_mem_plusField := cm', cz := rfl, cu := hBc, cl := unit
      ψrp := ψrep, ψrl := lrep, ψcd := lcd, psiConjugateDual := ψcd
      ψcmp := ⟨B₁ ∪ B₂, fun P hP o pP lP => by
        have a := c1' P hP (fun t ht => o t (Finset.mem_union_left _ ht)) pP lP
        have b := c2' P hP (fun t ht => o t (Finset.mem_union_right _ ht)) lP pP
        exact ⟨a.1, b.1, a.2⟩⟩
      ψl1 := fun P hP lP => (wt P hP lP).1, wtW := fun P hP lP => (wt P hP lP).2
      pl := npl, pn := pn, lN := hl, l1N := l1, pN := hp, lsplit := decL
      dv0 := ⟨hDm, hspl, dl, ⟨Bd, hBd⟩, dinv⟩, two0 := htwo
      tyW := fun P hP => by
        have := hDm P hP
        obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((b' : kp L₀) : Qb) ep.pos
        have hγN : γ ^ N = ((c' : kp L₀) : Qb) := by rw [nn.Neq, pow_mul, hγ, cb]
        exact inertial_type_fermat_fibre ep nn.eN nn.Npos hu _ ιl fd k0 (hDm P hP) (dl P hP) (hDe P hP) (by omega) hJ cL cq0 bL bq0 hγN hγ
          (coprime_residueCard ep (nn.e_of (hDe P hP))) (hDo P hP) (hs P hP γ hγ)
      ψD := fun P hP => lunr P hP (dl P hP)
      od := hDo, eD := hDe, el := by omega }


end DeRhamReciprocity.MonodromyResidualImage.KummerPreliminaries
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.KummerTranslation
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData

theorem exists_kummer_gal_residually_trivial {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp)
    {L₀ L X' N₂ : Fld} (fd : FiniteDimensional ℚ L₀) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀) (hN1 : 1 < N)
    (rep : IsRep (Gal L₀) (Fp.R 1 0)) (hN₂ : ∀ g ∈ Gal L₀, g ∈ Gal N₂ → red (Fp.R 1 0) g = 1)
    (le : L₀ ≤ L) (dL : LinearlyDisjointFromGalois L₀ L X') (B2 : cyc N ≤ X') (BN : N₂ ≤ X') (BL : L₀ ≤ X')
    (nX' : ∀ g : G, ∀ h ∈ Gal X', g * h * g⁻¹ ∈ Gal X')
    {γ z : Qb} {τ₀ : G} {Q : Ideal Zb} (hQ : Q.IsMaximal) (pQ : (p : Zb) ∉ Q) (NQ : (N : Zb) ∉ Q)
    (hτ : τ₀ ∈ Ine Q ⊓ Gal L₀) (γX : γ ∈ X') (hz : τ₀ γ = z * γ) :
    ∃ τ' : G, τ' ∈ Gal (L ⊔ cyc N) ∧ (∀ s ∈ Gal (kp L), red (Fp.R 1 0) (s * τ' * s⁻¹) = 1) ∧ τ' γ = z * γ := by
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd }
  obtain ⟨τ', h1, h2, h3⟩ := step_cyc dL B2 hτ.2 (DworkFamily.F.RootOfUnityExponent.inertia_le_gal_cyclotomic hQ hN1 NQ hτ.1)
  refine ⟨τ', mem_Gal_sup.2 ⟨h1, h2⟩, fun s hs => ?_, ?_⟩
  · have s0 : s ∈ Gal (kp L₀) := Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono le) hs
    have hx : τ₀⁻¹ * τ' ∈ Gal X' := by
      have := inv_mem h3
      rwa [mul_inv_rev, inv_inv] at this
    have e : s * τ' * s⁻¹ = (s * τ₀ * s⁻¹) * (s * (τ₀⁻¹ * τ') * s⁻¹) := by group
    have ha : s * τ₀ * s⁻¹ ∈ Gal L₀ := PolarisedDeformation.kb.conj_mem_gal_of_fd fL s0 hτ.2
    have hb' : s * (τ₀⁻¹ * τ') * s⁻¹ ∈ Gal X' := nX' s _ hx
    have hb : s * (τ₀⁻¹ * τ') * s⁻¹ ∈ Gal L₀ := Gal_anti BL hb'
    have ia : s * τ₀ * s⁻¹ ∈ Ine (s • Q) := AutomorphyLiftingStatement.mem_Ine_smul.2 (by
      have e' : s⁻¹ * (s * τ₀ * s⁻¹) * s = τ₀ := by group
      rw [e']
      exact hτ.1)
    have one : (1 : Zb) ∉ s • Q := fun h => (smul_max hQ s).ne_top ((Ideal.eq_top_iff_one _).2 h)
    have ra : Fp.R 1 0 (s * τ₀ * s⁻¹) = 1 :=
      ClearedFamilyPolarisation.unr_sc Fp (m := 1) (τ := 0) (τ₁ := 0) (c₁ := 1) fd k0 (one_mem _) (zero_mem _) one_pos (by simp)
        (by simp) (smul_max hQ s) (fun h => pQ (nat_mem.1 h)) (fun h => NQ (nat_mem.1 h)) one
        (by
          rw [zero_pow (by omega), zero_sub]
          exact fun h => one (by simpa using h)) _ ⟨ia, ha⟩
    have rb := hN₂ _ hb (Gal_anti BN hb')
    rw [e]
    dsimp only [AutomorphyLiftingStatement.red] at rb ⊢
    rw [rep.1 _ ha _ hb, map_mul, ra, map_one, one_mul, rb]
  · have e1 := mem_Gal.1 h3 γ γX
    calc τ' γ = τ' ((τ'⁻¹ * τ₀) γ) := by rw [e1]
      _ = τ₀ γ := by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
      _ = z * γ := hz

end DeRhamReciprocity.MonodromyResidualImage.KummerTranslation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PrimeSwitchTower
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
set_option backward.isDefEq.respectTransparency false

variable {N e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ : Fld} {c : Qb} {c₁ : Zb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {Bc : Finset ℕ}

theorem exists_tower_primeSwitchData (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (pre : BaseFieldData N e n u p l jp jl ιp ιl Jp Jl Fp Fl L₀ c c₁ ψp ψl D₀ Bc)
    {X' : Fld} (fX : FiniteDimensional ℚ X')
    (gX : GalOver (kp L₀) X') {Cc : ℕ} (hC : Cc < l) :
    ∃ (L : Fld) (_ : NumberField L), FieldTower₃ L₀ L ∧ LinearlyDisjointFromGalois L₀ L X' ∧
      DeRhamReciprocity.MonodromyResidualImage.PrimeSwitchData N n u p l jp jl ιp ιl Fl Cc L c ψp ψl D₀ e := by
  have fL₀ := pre.fd
  have fd₀ : FiniteDimensional ℚ L₀ := fL₀.1.fd
  have nL₀ : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd₀ }
  have nn := pre.nn
  have ep := nn.ep
  have lp : l.Prime := Fact.out
  have pp : p.Prime := Fact.out
  have cL₀ : c ∈ L₀ := fL₀.1.le pre.const_mem_plusField
  have rF₀ : IsRep (Gal L₀) (Fl.R c 0) := Fl.rep L₀ c 0 fd₀ pre.k0 cL₀ (zero_mem _) pre.c0
    (by rw [zero_pow nn.Npos.ne']; exact pre.c0.symm)
  have rW₀ : IsRep (Gal L₀) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF₀ pre.ψrl
  obtain ⟨B₁, hB₁⟩ := pre.ψcmp
  obtain ⟨BD, hBD⟩ := pre.dv0.fin
  set B : Finset ℕ := insert l (insert p (N.primeFactors ∪ (Bc ∪ B₁ ∪ BD))) with hB
  have lB : l ∈ B := Finset.mem_insert_self _ _
  have pB : p ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have NB : ∀ {t : ℕ}, t.Prime → t ∣ N → t ∈ B := fun tp td => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨tp, td, nn.sq.ne_zero⟩)))
  have cB : ∀ {x : ℕ}, x ∈ Bc ∪ B₁ ∪ BD → x ∈ B := fun h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  obtain ⟨L, tw, fL, dL, kD, kl, kU⟩ := top_d (l := l) hQU hFl (D := D₀) (B := B) fL₀ fX gX rW₀ rW₀ lB
    (fun P hP => ⟨pre.dv0.max P hP, fun o => hBD P hP fun t ht => o t (cB (Finset.mem_union_right _ ht)),
      pre.dv0.ne P hP⟩) pre.dv0.inv (q := N) nn.Npos
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have nL : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have lk : kp L₀ ≤ kp L := BrauerDescentCMFields.maximalRealSubfield_mono₂ le
  have k0L : K0 N n u ≤ L := pre.k0.trans le
  have cL : c ∈ L := le cL₀
  have decL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L := fun P hm hl g hg => by
    have : g ∈ loc L₀ P := ⟨hg, pre.lsplit P hm hl hg⟩
    rw [← (kl P hm hl).2] at this
    exact this.2
  have eL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P = loc L₀ P := fun P hm hl => (kl P hm hl).2
  have sD : ∀ P ∈ D₀, loc L₀ P ≤ Gal L := fun P hP g hg => by
    rw [← (kD P hP).2] at hg
    exact hg.2
  have ψI : ∀ P ∈ D₀, ∀ g ∈ Ine P ⊓ Gal L, (ψl g)⁻¹ = 1 := fun P hP g hg =>
    one_chr (pre.ψD P hP g ⟨hg.1, Gal_anti le hg.2⟩)
  obtain ⟨P₀, h0, -⟩ := id pre.two0
  have hP₀ := pre.dv0.max P₀ h0
  have := hP₀
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P₀
  have od : orderOf (GaloisComparison.qq L P₀ : ZMod e) = n := by
    rw [mh1.residueCard_eq_of_split₂ le hP₀ (sD P₀ h0)]
    exact pre.od P₀ h0
  obtain ⟨W', iW, dW⟩ := fermat_fibre_conj_diagonal Fl pre.par ep nn.eN fd k0L cL pre.c0 (nn.e_of (pre.eD P₀ h0)) hφ od
  have unrW : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₀ → (l : Zb) ∉ P →
      Unram L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := fun P hP nD nl x hx => by
    by_cases o : Off B P
    · have oc : Off Bc P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
      have o1 : Off B₁ P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
      have nP : (p : Zb) ∉ P := o p pB pp
      have nE : (N : Zb) ∉ P := not_mem_N nn.sq hP fun t tp td => o t (NB tp td) tp
      have u1 : c₁ ∉ P := ClearedFamilyPolarisation.not_mem_of_unit (pre.cz ▸ pre.cu P hP oc)
      have e1 : (ψl x)⁻¹ = 1 := one_chr ((hB₁ P hP o1 nP nl).2.1 x ⟨hx.1, Gal_anti le hx.2⟩)
      rw [CharacterTwistImage.tw_one e1]
      exact unr_sc Fl (m := 1) (τ := 0) (τ₁ := 0) (c₁ := c₁) fd k0L cL (zero_mem _) one_pos (by simp [pre.cz]) (by simp) hP
        nl nE u1 (by
          rw [zero_pow nn.Npos.ne', zero_sub]
          exact fun z => u1 (by simpa using z)) x hx
    · have hU : P ∈ RemainingBadPlaces l D₀ B := ⟨hP, o, nD, nl⟩
      have xl : x ∈ loc L P := ⟨Ine_le_Dec P hx.1, hx.2⟩
      refine one_of_diag (CharacterTwistImage.iso_tw (fun g => (ψl g)⁻¹) iW) hx.2 (fun a b h => ?_) ((kU P hU).2.2.2 x hx).2
      rw [CharacterTwistImage.tw_val, Matrix.smul_apply, dW x ⟨hx.2, (kU P hU).2.1 xl⟩ a b h, smul_zero]
  refine ⟨L, nL, tw, dL, ?_⟩
  exact
    { par := pre.par
      comp := pre.comp
      fd := fL
      k0 := k0L
      c0 := pre.c0
      const_mem_plusField := lk pre.const_mem_plusField
      ψrp := BrauerDescentCMFields.isRep_mono (Gal_anti le) pre.ψrp
      ψrl := BrauerDescentCMFields.isRep_mono (Gal_anti le) pre.ψrl
      ψcd := fun s hs sn g hg => pre.ψcd s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL₀ fL le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      psiConjugateDual := fun s hs sn g hg => pre.psiConjugateDual s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL₀ fL le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      ψcmp := by
        refine ⟨B₁, fun P hm o hp hl => ?_⟩
        obtain ⟨a, b, e'⟩ := hB₁ P hm o hp hl
        refine ⟨BrauerDescentCMFields.unram_mono le a, BrauerDescentCMFields.unram_mono le b, fun φ hφ => ?_⟩
        have := hm
        obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
        obtain ⟨φ₀, h₀⟩ := exists_frob L₀ P
        rw [chr_frob le hm hφ h₀ hf pre.ψrp a, chr_frob le hm hφ h₀ hf pre.ψrl b]
        have := e' φ₀ h₀
        push_cast
        rw [map_pow, map_pow, this]
      ψl1 := fun P hm hl => cris_up fd (eL P hm hl) (pre.ψl1 P hm hl)
      wtW := fun P hm hl => deRham_of_loc_eq fd (eL P hm hl) (pre.wtW P hm hl)
      lC := hC
      pl := pre.pl
      lN := pre.lN
      l1N := pre.l1N
      pN := pre.pN
      lsplit := decL
      cl := pre.cl
      ep := ep
      eN := nn.eN
      dv0 := divisionPlaces_of_extension fL₀ fL le pre.dv0
      two0 := pre.two0
      tyW := fun P hP => CharacterTwistImage.galoisType_twist_of_split_extension le (sD P hP) (ψI P hP) (pre.tyW P hP)
      unrW := unrW }

end DeRhamReciprocity.MonodromyResidualImage.PrimeSwitchTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.KummerConsequences
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
set_option backward.isDefEq.respectTransparency false

theorem afterS (h0 : Z.ExistsSplitPrime) (hPsi : TwistingCharacterExists) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension)
    (hBW : DworkBigImageWeight) {N e n u p : ℕ} [Fact p.Prime] {F X L₀ : Fld} {ιp : Ql p ≃+* ℂ}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    (hpar : IsDworkParameterAnyRank N n u) (nn : IsPrimeDivisorOfSquarefree N e) (hu : orderOf (u : ZMod e) = n) (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e)
    (pn : p ≠ n) (e2 : e ≠ 2) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀) (fX : FiniteDimensional ℚ X) (gX : GalOver ⊥ X)
    (dC : LinearlyDisjointFromGalois F (L₀ ⊔ cyc N : Fld) X)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C') :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      DeRhamReciprocity.MonodromyResidualImage.PrimeSwitchData N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (Fm l (jOf ιl φ₀) N u hpar hl) Cc L c ψp ψl D₀ e ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal X ∧
        ∀ g ∈ Dec P, red ((Fm p (jOf ιp φ₀) N u hpar hp).R c 0) g = 1) ∧
      FiniteDimensional ℚ Y ∧ GalOver ⊥ Y ∧ L ≤ Y ∧ X ≤ Y ∧ cyc N ≤ Y ∧ LinearlyDisjointFromGalois F (L ⊔ cyc N : Fld) X ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y →
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      ∃ (γ z : Qb) (τ' : G), γ ^ N = c ∧ (∃ c', GreenbergWilesCohomology.Conj c' ∧ c' γ = γ) ∧ z ^ e = 1 ∧ z ≠ 1 ∧ τ' ∈ Gal (L ⊔ cyc N) ∧
        (∀ s ∈ Gal (kp L), red ((Fm p (jOf ιp φ₀) N u hpar hp).R 1 0) (s * τ' * s⁻¹) = 1) ∧ τ' γ = z * γ := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl, γ, z, τ₀, Q, hQ, pQ, NQ, hτ, hγN, -, hγc, ze, z1, sz⟩ := KummerPreliminaries.preS (J := J) (Fm := Fm) (ιp := ιp)
    (φ₀ := φ₀) h0 hPsi hCh fX hpar nn hu hp hJ pn e2 fL k0 ht h1 C' pC
  have cechNerveFace : FiniteDimensional ℚ (cyc N) := AutomorphyLiftingStatement.fd_cyc nn.Npos
  have rep1 : IsRep (Gal L₀) ((Fm p (jOf ιp φ₀) N u hpar hp).R 1 0) :=
    (Fm p (jOf ιp φ₀) N u hpar hp).rep L₀ 1 0 fd₀ k0 (one_mem _) (zero_mem _) one_ne_zero
      (by rw [zero_pow nn.Npos.ne']; exact zero_ne_one)
  obtain ⟨N₂, fN₂, hN₂⟩ := th2.sm_red_of_isRep rep1
  have fA : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {γ} : Fld) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral γ)
  have fS : FiniteDimensional ℚ (X ⊔ L₀ ⊔ cyc N ⊔ (N₂ ⊔ IntermediateField.adjoin ℚ {γ}) : Fld) :=
    AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX fd₀) cechNerveFace) (AutomorphyLiftingStatement.fd_sup fN₂ fA)
  obtain ⟨X', fX', leX'', nX'⟩ := exists_normal (X ⊔ L₀ ⊔ cyc N ⊔ (N₂ ⊔ IntermediateField.adjoin ℚ {γ}) : Fld)
  have leX' : (X ⊔ L₀ ⊔ cyc N : Fld) ≤ X' := le_sup_left.trans leX''
  have BN : N₂ ≤ X' := (le_sup_left.trans le_sup_right).trans leX''
  have γX : γ ∈ X' := ((le_sup_right.trans le_sup_right).trans leX'') (IntermediateField.mem_adjoin_simple_self ℚ γ)
  have BL : L₀ ≤ X' := (le_sup_right.trans le_sup_left).trans leX'
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := PrimeSwitchTower.exists_tower_primeSwitchData hQU hFl pre fX' gX' (lt_of_le_of_lt CC lC)
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  obtain ⟨τ', m1, m2, m3⟩ := KummerTranslation.exists_kummer_gal_residually_trivial (Fm p (jOf ιp φ₀) N u hpar hp) fd₀ fL k0
    (lt_of_lt_of_le nn.ep.one_lt nn.prime_factor_le_level) rep1 hN₂ le dL (le_sup_right.trans leX') BN BL nX' hQ pQ NQ hτ γX sz
  have fLL := sw.fd
  have fd : FiniteDimensional ℚ L := fLL.1.fd
  have cL : c ∈ L := fLL.1.le sw.const_mem_plusField
  have rF : IsRep (Gal L) ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) := (Fm l (jOf ιl φ₀) N u hpar hl).rep L c 0 fd sw.k0 cL
    (zero_mem _) sw.c0 (by rw [zero_pow nn.Npos.ne']; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW N n u l e _ ιl _ (Fm l (jOf ιl φ₀) N u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.eN sw.l1N
    (by omega) fLL sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW
    (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  have B1 : X ≤ X' := (le_sup_left.trans le_sup_left).trans leX'
  have B2 : cyc N ≤ X' := le_sup_right.trans leX'
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XW ⊔ (X ⊔ cyc N), tw, lC, sw, fun P hP lP =>
    ⟨(atl P hP lP).1, fun g hg => (atl P hP lP).2 g ⟨hg, pre.lsplit P hP lP hg⟩⟩,
    AutomorphyLiftingStatement.fd_sup fW (AutomorphyLiftingStatement.fd_sup fX cechNerveFace), sup_gal gW (sup_gal gX (gal_cyc N)), lW.trans le_sup_left,
    le_sup_left.trans le_sup_right, le_sup_right.trans le_sup_right, fun g hg => ?_, ⟨fun K' a b => hXW _ K' le_sup_left a b, γ, z, τ', hγN, hγc, ze, z1, m1, m2, m3⟩⟩
  obtain ⟨h₁, hh₁, m₁⟩ := dC g hg
  obtain ⟨a₁, a₂⟩ := mem_Gal_sup.1 hh₁
  obtain ⟨h₂, hh₂, c₂, m₂⟩ := step_cyc dL B2 a₁ a₂
  refine ⟨h₂, mem_Gal_sup.2 ⟨hh₂, c₂⟩, ?_⟩
  have e' : h₂⁻¹ * g = (h₂⁻¹ * h₁) * (h₁⁻¹ * g) := by group
  rw [e']
  exact mul_mem (Gal_anti B1 m₂) m₁

end DeRhamReciprocity.MonodromyResidualImage.KummerConsequences
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclicGaloisKummer
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData

lemma cyc_gal_k {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : AutomorphicRepresentationsGL.Hecke k}
    (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) : GalOver k k' := by
  refine ⟨C.le, fun g hg h hh => ?_⟩
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have hK : h ∈ Gal k := Gal_anti C.le hh
  have m : g * h * g⁻¹ ∈ Gal k := mul_mem (mul_mem hg hK) (inv_mem hg)
  have e : (⟨g * h * g⁻¹, m⟩ : Gal k) = ⟨g, hg⟩ * ⟨h, hK⟩ * (⟨g, hg⟩ : Gal k)⁻¹ := rfl
  refine (hξ ⟨_, m⟩).1 ?_
  rw [e, map_mul, map_mul, (hξ ⟨h, hK⟩).2 hh, mul_one, map_inv, mul_inv_cancel]

theorem s0r_of (h0 : Z.ExistsSplitPrime) (hCyc : SplitCyclotomicTower) (hPsi : TwistingCharacterExists) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl)
    (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkBigImageWeight) (hV4 : TotallyRealFunctoriality.V4) : DeRhamReciprocity.MonodromyResidualImage.GaloisTowerChain.S0r := by
  intro n p _ K X ιp J Fm φ₀ n3 pointProperty fK mK fX gX KX
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  have nK : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := fdK }
  obtain ⟨cmK, -⟩ := fd_cm K fK
  obtain ⟨n₀, hn₀⟩ := AutomorphyLiftingStatement.ram_bound fX
  refine ⟨n₀ + PrimeOrderBound n + 2 * n + p + 3, fun N u f B C ch hB0 => ?_⟩
  have hB : ∀ t : ℕ, t.Prime → t ∣ N → n₀ + PrimeOrderBound n + 2 * n + p + 3 < t := fun t tp td => by
    have := ch.lg t tp td
    omega
  obtain ⟨e, ep, eN, hu⟩ := ch.ed n dvd_rfl (by omega)
  have nn : IsPrimeDivisorOfSquarefree N e := ⟨ep, eN, ch.sqf⟩
  have eB := hB e ep eN
  obtain ⟨B₁, hB₁⟩ := exists_finset_places_over_primes (F := K) N.primeFactors
  obtain ⟨S, hS⟩ := ChoiceOfFields.frob_cosets hCh KX fX
  obtain ⟨Q, hQ, -⟩ := hV4 K (B₁ ∪ S) (Or.inr cmK)
  have he : ∀ (t : ℕ) (P : Ideal Zb) (hP : P.IsMaximal), t.Prime → t ∣ N → (t : Zb) ∈ P →
      (pt K P hP).v ∈ B₁ ∪ S := fun t P hP tp td tP => Finset.mem_union_left _
    (hB₁ P hP fun o => o t (Nat.mem_primeFactors.2 ⟨tp, td, ch.sqf.ne_zero⟩) tp tP)
  have hfro : ∀ g ∈ Gal K, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt K P hP).v ∈ B₁ ∪ S ∧
      IsFrob K P φ ∧ φ⁻¹ * g ∈ Gal X := fun g hg => by
    obtain ⟨P, hP, φ, a, b, c⟩ := hS g hg
    exact ⟨P, hP, φ, Finset.mem_union_right _ a, b, c⟩
  obtain ⟨tw0, fL₀, -, dC, t, ht, h1⟩ := l0_ex hFl hCyc Q hQ KX gX ch.par ch.sqf
    (fun t tp td => hn₀ t tp (by have := hB t tp td; omega)) he hfro
  have h1e : ∀ z : Qb, z ^ e = 1 → t z = z ^ u := fun z hz => h1 z (by
    obtain ⟨m, hm'⟩ := eN
    rw [hm', pow_mul, hz, one_pow])
  have pn : p ≠ n := fun h => pointProperty.1 (h ▸ dvd_rfl)
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, sw, atl, fY, gY, lY, XY, cY, dis, big, γ, z, τ', hγN, hγc, ze, z1, m1, m2, m3⟩ :=
    KummerConsequences.afterS (ιp := ιp) (φ₀ := φ₀) (J := J) (Fm := Fm) (Cc := C) h0 hPsi hCh hQU hFl hBigImageDisjointExtension hBW ch.par nn hu
      ch.pN (by omega) pn (by omega) fL₀ le_sup_right fX gX dC ht h1e (C + p + 2 * n + 1) (by omega) (by omega) (by omega)
  have KL : K ≤ L := Q.le.trans (le_sup_left.trans (mh1.le_of_fieldTower₃ tw))
  refine ⟨L, nL, l, e, fl, ιl, hl, c, ψp, ψl, D₀, Y, ⟨Q.k, (Relation.ReflTransGen.single (cyc_gal_k Q.C₁)).tail
    (cyc_gal_k Q.C₂), sq_fd hFl Q, tw0.trans tw⟩, ?_, sw, cY, dis, big⟩
  exact { ch := ch, pointProperty := pointProperty, pl := sw.pl, lN := sw.lN, l1 := sw.l1N, fd := sw.fd, k0 := sw.k0
          mu := fun z hz => KL (mK z hz), const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0
          atl := fun P hP lP => ⟨sw.cl P hP lP, sw.lsplit P hP lP, (atl P hP lP).1, (atl P hP lP).2⟩
          kum := ⟨γ, z, e, τ', hγN, hγc, ep, eN, hu, ze, z1, m1, m2, m3⟩
          fY := fY, gY := gY, lY := lY, mY := XY }

end DeRhamReciprocity.MonodromyResidualImage.CyclicGaloisKummer
end
end
section

noncomputable section

namespace DeRhamReciprocity.MonodromyResidualImage.KummerConclusion

theorem s0r_k : GaloisTowerChain.S0r :=
  CyclicGaloisKummer.s0r_of DworkFamily.Z.existsSplitPrime_holds DworkFamily.FontaineMazurAllRanks.splitCyclotomicTower_holds (DworkFamily.FontaineMazurAllRanks.twistingCharacterExists_of_cmCharacterExistence DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds
    PolarisedDeformation.flMain DworkFamily.F.bigl DworkFamily.FontaineMazurAllRanks.bigWeX TotallyRealFunctoriality.v4

end DeRhamReciprocity.MonodromyResidualImage.KummerConclusion

namespace DeRhamReciprocity.MonodromyResidualImage

theorem s0k_holds : S0 := GaloisTowerChain.s0_of KummerConclusion.s0r_k

end DeRhamReciprocity.MonodromyResidualImage

end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.BaseCaseOddPrime

theorem sign_holds : FibreSymmetricPairings := sign_of_sub PolarisationMultiplierSign.polarisationMatrixIntegral_holds PolarisationMultiplierSign.polarisationMatrixSymmetric_holds

theorem seed0o_of (symz : SymmetricFormDiscriminantPower) (img1 : AdjointIrreducibleFiniteWitness) (cur : CurveStepImplication) : Seed0o :=
  baseCaseAssemblyOdd_holds integralFamilyExists_holds auxiliaryParameterChoice_holds picardLefschetzUnipotence_pm_holds monodromyNontrivialOdd_holds grp_holds sq_holds
    (cur symz moretBaillyHilbertIrreducibility_holds img1 inertiaNontrivial_holds tgt_holds integralSpecialisation_holds sign_holds) s0k_holds fibreAutomorphic_holds

end DeRhamReciprocity.MonodromyResidualImage.BaseCaseOddPrime
end
