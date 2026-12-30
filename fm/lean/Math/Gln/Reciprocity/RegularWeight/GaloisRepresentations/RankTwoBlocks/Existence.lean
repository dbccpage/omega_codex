import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.TowerAscent
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.LocalCharacters
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.SymmetricFormsCharTwo
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.SymmetricForms
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.ReferencePointClass
import Gln.Reciprocity.RegularWeight.Families.Monodromy.InertiaNontrivial
import Gln.Reciprocity.RegularWeight.Families.Monodromy.PicardLefschetzUnipotence
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CharacterExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.StickelbergerCount
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.GeometricMonodromy
import Gln.Reciprocity.RegularWeight.Families.Monodromy.GaloisChainAdjointIrreducible
import Gln.Reciprocity.RegularWeight.Families.Monodromy.BurnsideAdjointAction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.SumsOverZMod
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.CyclotomicEmbeddings
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.BlockKroneckerRanks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.GaloisPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.RankTwoIdentities
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.DeterminantCharacter
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.BoundedMatrixGroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.SplittingTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.GrunwaldWangStep
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.EigenvaluesOfPowers
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.CurveExistence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.PolarisationSymInd
section

open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace WeightZeroPurityStatements
namespace TwistEntries

theorem tw_entry {p : ℕ} [Fact p.Prime] (r : Rep 1 (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    (gen (TensorProductLifting.tw r θ) g).val 0 0 = ((θ g : Ol p) : Ql p) * (gen r g).val 0 0 := by
  simp [AutomorphyLiftingStatement.gen, TensorProductLifting.tw, TensorProductLifting.dg, Matrix.mul_apply]

theorem c1_entry {p : ℕ} [Fact p.Prime] (θ : G → (Ol p)ˣ) (g : G) :
    (gen (c1 θ) g).val 0 0 = ((θ g : Ol p) : Ql p) := by
  simp [AutomorphyLiftingStatement.gen, PolarisedDeformation.c1, TensorProductLifting.dg]

end TwistEntries

theorem longWeylElementProperties_holds : LongWeylElementProperties := by
  intro H p _ ι K _ e a θ hK χ hχ
  obtain ⟨hW, hG, hA, -, -, hAt, -⟩ := H
  have tw := (DeRhamReciprocity.F.trA_holds hW hG hA).2.2.1
  obtain ⟨π', hπ', -⟩ := tw p 1 ι K e e (fun j => {a j}) a (c1 θ) θ χ χ one_pos hK hχ hχ
    (RankOneIrreducibleCyclotomic.irreducible_of_rank_one _ _)
  refine ⟨π', TensorProductLifting.tw (TensorProductLifting.tw (c1 θ) θ) (RankOneIrreducibleCyclotomic.cyclotomicUnitZPow p e), hπ'.conjSelfDual₂, ?_, ?_, ?_⟩
  · refine RankOneIrreducibleCyclotomic.regularAlgebraic_gl1_of_inf_int π' fun τ => ?_
    obtain ⟨φ, hφ⟩ := RankOneIrreducibleCyclotomic.emb_ext τ
    have e1 : τ = rsC K (ι.toRingHom.comp (ι.symm.toRingHom.comp φ)) := by
      ext x; simp [PolarisedDeformation.rsC, hφ]
    refine ⟨e - (a (ι.symm.toRingHom.comp φ) + a (ι.symm.toRingHom.comp φ)), ?_⟩
    rw [e1, hπ'.inf]
    simp only [Multiset.map_singleton]
    congr 1
    push_cast
    ring
  · have h0 := ((hAt p 1 K ι π' (e + e) (TensorProductLifting.tw (c1 θ) θ)).2 one_pos hπ'.conjSelfDual₂.1 hπ'.att).2.2.1 (-e)
      (RankOneIrreducibleCyclotomic.cyclotomicUnitZPow p e) fun g => by
        rw [RankOneIrreducibleCyclotomic.coe_cyclotomicUnitZPow, ← zpow_add₀ (RankOneIrreducibleCyclotomic.eps_ne g)]; simp
    have e0 : e + e + 2 * -e = 0 := by ring
    rwa [e0] at h0
  · intro g _
    rw [TwistEntries.tw_entry, TwistEntries.tw_entry, TwistEntries.c1_entry, RankOneIrreducibleCyclotomic.coe_cyclotomicUnitZPow]
    ring

theorem finiteExponentInertiaCharacter_holds : FiniteExponentInertiaCharacter := by
  intro p _ K θ P m hR _ _ hm hθ
  set f : G → Ql p := fun g => (gen (c1 θ) g).val 0 0 with hf
  have hc : ContinuousOn f (Gal K) := (continuous_id.matrix_elem 0 0).comp_continuousOn hR.2
  have h1 : f 1 = 1 := by
    simp only [hf, CharacterFiniteBadPlaces.entry_eq, CharacterFiniteBadPlaces.val_one K θ hR]; simp
  have hU : {z : Ql p | z ^ m = 1 ∧ z ≠ 1}ᶜ ∈ 𝓝 (f 1) :=
    (CharacterFiniteBadPlaces.finite_bad m hm).isOpen_compl.mem_nhds (by simp [h1])
  have hW := hc 1 (one_mem _) hU
  obtain ⟨u, hu, h1u, hsub⟩ := mem_nhdsWithin.1 hW
  obtain ⟨E, hE, hEu⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 (hu.mem_nhds h1u)
  refine ⟨E, hE, fun g hg => ?_⟩
  obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
  have hgu : g ∈ u := hEu hg2
  have hgK : g ∈ Gal K := (Subgroup.mem_inf.1 hg1).2
  have hpow := hθ g hg1
  have hfg : g ∈ f ⁻¹' {z : Ql p | z ^ m = 1 ∧ z ≠ 1}ᶜ := hsub ⟨hgu, hgK⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, hf, CharacterFiniteBadPlaces.entry_eq,
    not_and, not_not] at hfg
  have := hfg hpow
  exact Units.ext (Subtype.ext (by simpa using this))

end WeightZeroPurityStatements
end AlgebraicCharacterPurity
end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace PurityOfWeightZero

theorem of_w0p (h1 : WeightZeroPurityStatements.LongWeylElementProperties) : CharacterPurityAwayFromP :=
  PurityFromSplitPlaces.pur_of_pureAtSplitPlaces (PurityAtSplitPlaces.pureAtSplitPlaces_of_lG0_finI h1 RankOneLocalGlobal.lg0 RootsOfUnitySeparation.finiteExponentInertiaCharacter₂)

end PurityOfWeightZero

theorem characterPurityAwayFromP_holds : CharacterPurityAwayFromP := PurityOfWeightZero.of_w0p WeightZeroPurityStatements.longWeylElementProperties_holds
end AlgebraicCharacterPurity
end DeRhamReciprocity.F

end
end
section

namespace DeRhamReciprocity.F.AlgebraicCharacterPurity

theorem characterTransfer_of_localCharacter (hl : GaloisCharacterFromLocal.LocalCrystallineCharacterExists) : TrC := trC_of_pur_of_locCh characterPurityAwayFromP_holds hl

end DeRhamReciprocity.F.AlgebraicCharacterPurity

end
section

namespace DeRhamReciprocity.F
theorem characterTransfer_holds : TrC := AlgebraicCharacterPurity.characterTransfer_of_localCharacter AlgebraicCharacterPurity.GaloisCharacterFromLocal.locCh_holds
end DeRhamReciprocity.F
end
section

namespace DeRhamReciprocity.F

theorem inductionSymmetricPowerTransfer_holds : TrB :=
  InductionSymmetricAssembly.inductionSymmetricPowerTransfer_of InducedUnramified₂.inducedUnramifiedAlmostEverywhere_holds InductionSymmetricPowerStatements.inducedTracePolarised_holds SymmetricPowerCharpoly.symPowerCharpoly_holds

end DeRhamReciprocity.F

end
section

namespace DeRhamReciprocity.MonodromyResidualImage.FixedMatrixProductInverse

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ}

theorem fixHom (f : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    DworkFamily.C.Fix (p ^ f) A ↔ (iterateFrobenius K p f).mapMatrix A = A := by
  constructor
  · intro h; ext i j; simp [iterateFrobenius_def, h i j]
  · intro h i j
    have := congrFun (congrFun h i) j
    simpa [iterateFrobenius_def] using this

theorem fix_mul (f : ℕ) {A B : Matrix (Fin n) (Fin n) K} (hA : DworkFamily.C.Fix (p ^ f) A) (hB : DworkFamily.C.Fix (p ^ f) B) :
    DworkFamily.C.Fix (p ^ f) (A * B) := by
  rw [fixHom] at *
  rw [map_mul, hA, hB]

theorem fix_inv (f : ℕ) {A : Matrix (Fin n) (Fin n) K} (hd : A.det ≠ 0) (hA : DworkFamily.C.Fix (p ^ f) A) :
    DworkFamily.C.Fix (p ^ f) A⁻¹ := by
  rw [fixHom] at *
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hd
  have h1 : A * (iterateFrobenius K p f).mapMatrix A⁻¹ = 1 := by
    have := congrArg (iterateFrobenius K p f).mapMatrix (Matrix.mul_nonsing_inv A hu)
    rwa [map_mul, map_one, hA] at this
  exact (Matrix.inv_eq_right_inv h1).symm

end DeRhamReciprocity.MonodromyResidualImage.FixedMatrixProductInverse
end
section

open scoped Matrix
open AutomorphyLiftingStatement DeRhamReciprocity.MonodromyResidualImage.FixedMatrixProductInverse

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.SquareInjectiveSymmetry

theorem eq_of_sq_eq_sq_charTwo {K : Type} [Field K] [CharP K 2] {x y : K} (h : x ^ 2 = y ^ 2) : x = y :=
  frobenius_inj K 2 (by simpa [frobenius_def] using h)

theorem symmetricFormDiscriminantPower_holds₂ : SymmetricFormDiscriminantPower := by
  intro p n f _ J J' a hn hf hpty hdv hJ hJ' sJ sJ' dJ ha haq hdet
  haveI : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  haveI : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have dJ' : J'.det ≠ 0 := by rw [hdet]; exact mul_ne_zero (pow_ne_zero _ ha) dJ
  by_cases hp2 : p = 2
  · have hodd : Odd n := hpty.2.1 hp2
    subst hp2
    obtain ⟨A, hA, hAJ⟩ := FiniteGaloisQuotientRepresentation.symOdd2_holds n f J hodd hf hJ sJ dJ
    obtain ⟨A', hA', hAJ'⟩ := FiniteGaloisQuotientRepresentation.symOdd2_holds n f J' hodd hf hJ' sJ' dJ'
    have dA : A.det ^ 2 * J.det = 1 := by
      have := congrArg Matrix.det hAJ; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      rw [← this]; ring
    have dA2 : A'.det ^ 2 * J'.det = 1 := by
      have := congrArg Matrix.det hAJ'; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      rw [← this]; ring
    have nA' : A'.det ≠ 0 := fun h => by rw [h] at dA2; simp at dA2
    have nA : A.det ≠ 0 := fun h => by rw [h] at dA; simp at dA
    have hu : IsUnit A'.det := isUnit_iff_ne_zero.2 nA'
    have hut : IsUnit A'ᵀ.det := by rwa [Matrix.det_transpose]
    have hJ'eq : J' = A'⁻¹ * (A'ᵀ)⁻¹ := by
      calc J' = A'⁻¹ * (A' * J' * A'ᵀ) * (A'ᵀ)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hut, Matrix.mul_one, ← Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
        _ = _ := by rw [hAJ', Matrix.mul_one]
    set Z := A'⁻¹ * A with hZ
    have hZJ : Z * J * Zᵀ = J' := by
      rw [hZ, Matrix.transpose_mul, hJ'eq, Matrix.transpose_nonsing_inv]
      calc A'⁻¹ * A * J * (Aᵀ * A'ᵀ⁻¹) = A'⁻¹ * (A * J * Aᵀ) * A'ᵀ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hAJ, Matrix.mul_one]
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact ha hb.symm
    have hdZ : Z.det = A.det / A'.det := by
      rw [hZ, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_inv_mul]
    have hZb : Z.det = b ^ n := by
      apply eq_of_sq_eq_sq_charTwo
      rw [hdZ, div_pow, ← pow_mul, mul_comm n 2, pow_mul, hb]
      have e1 : A.det ^ 2 = (J.det)⁻¹ := eq_inv_of_mul_eq_one_left dA
      have e2 : A'.det ^ 2 = (J'.det)⁻¹ := eq_inv_of_mul_eq_one_left dA2
      rw [e1, e2, hdet]
      field_simp
    have hZu : IsUnit Z.det := by rw [hZb]; exact isUnit_iff_ne_zero.2 (pow_ne_zero _ hb0)
    refine ⟨⟨Z, Z⁻¹, Matrix.mul_nonsing_inv Z hZu, Matrix.nonsing_inv_mul Z hZu⟩, 1, b,
      fix_mul f (fix_inv f nA' hA') hA, one_ne_zero, by rw [one_smul]; exact hZJ, ?_, hZb.symm⟩
    apply eq_of_sq_eq_sq_charTwo
    rw [← pow_mul, mul_comm, pow_mul, hb, haq]
  · have hev : Even n := by
      rcases Nat.even_or_odd n with h | h
      · exact h
      · exact absurd (hpty.2.2 h) hp2
    obtain ⟨c, hc⟩ := hev
    have hq1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have haq1 : a ^ (p ^ f - 1) = 1 := by
      have : a ^ (p ^ f - 1) * a = 1 * a := by rw [← pow_succ, Nat.sub_add_cancel hq1, haq, one_mul]
      exact mul_right_cancel₀ ha this
    have hx : (a ^ c) ^ 2 = J'.det / J.det := by
      rw [hdet, mul_div_assoc, div_self dJ, mul_one, ← pow_mul, hc]; ring_nf
    have hxq : (a ^ c) ^ (p ^ f) = a ^ c := by rw [← pow_mul, mul_comm, pow_mul, haq]
    have hz : (1 : kl p) ^ 2 = ((a ^ c) ^ 2) ^ ((p ^ f - 1) / n) := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc, show c * 2 = n by omega, Nat.mul_div_cancel' hdv, haq1, one_pow]
    obtain ⟨Y, ν, hY, hYd, hν, -, hYJ, hYz⟩ := DworkFamily.ResidualMatchingAllRanks.exists_rational_similitude_det_class p (kl p) n f J J' hp2 hf hn ⟨c, hc⟩ hdv hJ hJ' sJ sJ'
      dJ dJ' (a ^ c) hxq hx 1 hz
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq Y.det hn
    have hb0 : b ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hb; exact hYd hb.symm
    have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hYd
    refine ⟨⟨Y, Y⁻¹, Matrix.mul_nonsing_inv Y hYu, Matrix.nonsing_inv_mul Y hYu⟩, ν, b, hY, hν, hYJ, ?_, hb⟩
    have h1 : b ^ (p ^ f - 1) = 1 := by rw [← Nat.mul_div_cancel' hdv, pow_mul, hb, hYz]
    rw [← Nat.sub_add_cancel hq1, pow_succ, h1, one_mul]

end DeRhamReciprocity.MonodromyResidualImage.SquareInjectiveSymmetry
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage

theorem symmetricFormDiscriminantPower_holds : SymmetricFormDiscriminantPower := SquareInjectiveSymmetry.symmetricFormDiscriminantPower_holds₂

end DeRhamReciprocity.MonodromyResidualImage

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.SymmetricFormComparison
open DworkFamily DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)
open DworkFamily.R.I
open DeRhamReciprocity.MonodromyResidualImage (SymmetricFormDiscriminantPower Pty)

theorem conjugateByGeometricDetClass_of_symmetric {N n p f : ℕ} [Fact p.Prime] {L : Fld} {S : Sg (kp L)} {c : Qb} {R : Qb → Qb → Rep n (Ol p)}
    {om : G →* (kl p)ˣ} (A B : PolarisedRepWithAdjoint S L n (kl p)) {ρb : Rep n (kl p)} (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (s : G)
    (hN : 0 < N) (hc : c ≠ 0) (hf : 0 < f) (hsym : SymmetricFormDiscriminantPower) (hpty : Pty p n) (cm : CM (kp L) L) (tf : IsTransportedFamily A N c R om)
    (tg : IsTargetRep B ρb om) (hJA : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (A.J h))
    (hJB : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (B.J h)) (hs : EllipticTateModule.IsComplexConjugation₄ s) (hn0 : 0 < n) (hdv : n ∣ p ^ f - 1) (hrat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (A.ρ h))
    (cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (A.J h) = cv p f (A.ρ k) * cv p f (B.J h))
    (hk1 : ∀ k, S.σ k = 1 → cv p f (A.ρ k) = 1)
    (hsA : ∀ g, MemPlaceDecompositionGroup p0 g → GreenbergWilesCohomology.Conj (S.σ g) → (A.J g).valᵀ = (A.J g).val)
    (hsB : ∀ g, GreenbergWilesCohomology.Conj (S.σ g) → (B.J g).valᵀ = (B.J g).val) :
    ConjugateByGeometricDetClass f A B p0 {s} := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  by_cases hex : ∃ g0, MemPlaceDecompositionGroup p0 g0 ∧ S.σ g0 = s
  swap
  · exact ⟨1, by simpa using Fr.fix_one (p := p) (f := f), ⟨1, map_one _, by rw [rho_one, detClass_one hn0 hdv]⟩, fun g hg hσ => (hex ⟨g, hg, hσ⟩).elim⟩
  obtain ⟨g0, hg0, hσ0⟩ := hex
  obtain ⟨φ, hφ⟩ := id hs
  have hconj : GreenbergWilesCohomology.Conj s := ⟨φ, fun x => by rw [hφ]; rfl⟩
  have hout : S.σ g0 ∉ Gal L := hσ0 ▸ cm.cx s hconj
  have hc0 : GreenbergWilesCohomology.Conj (S.σ g0) := by rw [hσ0]; exact hconj
  have sA : (A.J g0).valᵀ = (A.J g0).val := hsA g0 hg0 hc0
  have sB : (B.J g0).valᵀ = (B.J g0).val := hsB g0 hc0
  obtain ⟨μA, hFA⟩ := hJA g0 hout
  obtain ⟨μB, hFB⟩ := hJB g0 hout
  have dA := unit_det (A.J g0)
  have dB := unit_det (B.J g0)
  have dsm : ∀ (μ : (kl p)ˣ) (J : Mat n (kl p)), IsUnit J.det → ((μ : kl p) • J).det ≠ 0 := by
    intro μ J hJ
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) hJ.ne_zero
  obtain ⟨a, ha0, haq, hda⟩ : ∃ a : kl p, a ≠ 0 ∧ a ^ (p ^ f) = a ∧
      ((μA : kl p) • (A.J g0).val).det = a ^ n * ((μB : kl p) • (B.J g0).val).det := by
    obtain ⟨k, hk, hck⟩ := cJ g0 hout
    rw [hk1 k hk, one_mul, detClass_eq_det_pow hn0 hdv hFA, detClass_eq_det_pow hn0 hdv hFB] at hck
    have hB0 : ((μB : kl p) • (B.J g0).val).det ≠ 0 := dsm _ _ dB
    set x := ((μA : kl p) • (A.J g0).val).det * (((μB : kl p) • (B.J g0).val).det)⁻¹ with hx
    have hxm : x ^ ((p ^ f - 1) / n) = 1 := by
      rw [hx, mul_pow, inv_pow, hck, mul_inv_cancel₀ (pow_ne_zero _ hB0)]
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x hn0
    have hx0 : x ≠ 0 := mul_ne_zero (dsm _ _ dA) (inv_ne_zero hB0)
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow hn0.ne'] at ha
      exact hx0 ha.symm
    refine ⟨a, ha0, ?_, ?_⟩
    · have h1 : a ^ (p ^ f - 1) = 1 := by
        rw [← Nat.mul_div_cancel' hdv, pow_mul, ha, hxm]
      have hq : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      calc a ^ (p ^ f) = a ^ (p ^ f - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel hq]
        _ = a := by rw [h1, one_mul]
    · rw [ha, hx, mul_assoc, inv_mul_cancel₀ hB0, mul_one]
  obtain ⟨Z, ν, b, hY, hν, hYJ, hbq, hbn⟩ := hsym p n f ((μB : kl p) • (B.J g0).val)
    ((μA : kl p) • (A.J g0).val) a hn0 hf hpty hdv hFB hFA (by rw [Matrix.transpose_smul, sB])
    (by rw [Matrix.transpose_smul, sA]) (dsm _ _ dB) ha0 haq hda
  have hdet : Z.val.det ≠ 0 := (unit_det Z).ne_zero
  have hYu : IsUnit Z.val.det := isUnit_iff_ne_zero.2 hdet
  have cls : ∃ k, S.σ k = 1 ∧ cv p f (Matrix.GeneralLinearGroup.mkOfDetNeZero Z.val hdet) = cv p f (A.ρ k) := by
    refine ⟨1, map_one _, ?_⟩
    rw [cv_eq_det_pow_of_fix hn0 hdv (M := Matrix.GeneralLinearGroup.mkOfDetNeZero Z.val hdet) hY, rho_one, detClass_one hn0 hdv]
    show Z.val.det ^ ((p ^ f - 1) / n) = 1
    rw [← hbn, ← pow_mul, Nat.mul_div_cancel' hdv]
    exact pow_q1 (fun h => hdet (by rw [← hbn, h, zero_pow hn0.ne'])) hbq (Fact.out : p.Prime).pos
  set Y := Z.val with hYdef
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet, hY, cls, fun g hg hσ => ?_⟩
  have hσ' : S.σ (g0⁻¹ * g) = 1 := by rw [map_mul, map_inv, hσ0, hσ, inv_mul_cancel]
  rw [ad_eq A (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul (st_inv hg0) hg) hσ'), ad_eq B (targetRep_adjoint_eq_one tg hσ'),
    A.adjoint_eq_outer g0 hout, B.adjoint_eq_outer g0 hout]
  have eZ : (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet).val = Y := rfl
  rw [eZ]
  funext M
  simp only [Function.comp]
  rw [innerAut_outerAut Y _ hYu M]
  have hu : IsUnit (Y * (B.J g0).val * Yᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hYu.mul dB).mul hYu
  have e1 : C.out (Y * (B.J g0).val * Yᵀ) = C.out (A.J g0).val := by
    rw [← out_smul _ hu μB.ne_zero]
    have : (μB : kl p) • (Y * (B.J g0).val * Yᵀ) = ν • (μA : kl p) • (A.J g0).val := by
      rw [← hYJ]; simp
    rw [this, smul_smul, out_smul _ dA (mul_ne_zero hν μA.ne_zero)]
  rw [e1]

end DeRhamReciprocity.MonodromyResidualImage.SymmetricFormComparison
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PolarisedFamilyCurve
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurveGroupTransport DworkFamily.ResidualMatchingAllRanks.DworkCurveGroupTransport.F DworkFamily.ResidualMatchingAllRanks.DworkPolarisedFibre DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation.G DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.ReferencePointClass
open DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq
open DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage

theorem polarised_of_geomTrivialMultiplier {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j} {F : Fam N n u q j J}
    (H : PolarisedGeomTrivialMultiplier F) : MatrixPolarisation F := fun h σ a h1 h2 h3 h4 => by
  obtain ⟨lam, Jm, a1, a2, a3, a4, -⟩ := H h σ a h1 h2 h3 h4
  exact ⟨lam, Jm, a1, a2, a3, a4⟩

theorem conj_mem_tr {K : Fld} (hK : TR K) {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal K := by
  obtain ⟨φ, hφ⟩ := hc
  refine mem_Gal.2 fun x hx => φ.injective ?_
  have := hK.2
  rw [hφ]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal
    (φ.comp K.val.toRingHom)) ⟨x, hx⟩

theorem gal_sup_mem {A B : Fld} {g : G} (a : g ∈ Gal A) (b : g ∈ Gal B) : g ∈ Gal (A ⊔ B) := by
  refine mem_Gal.2 fun x hx => ?_
  have h : A ⊔ B ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · rw [IntermediateField.mem_fixedField_iff]
      rintro f ⟨k, rfl⟩
      exact (MulAction.fixedBy_subset_fixedBy_zpow (α := Qb) g k) (show g • y = y from mem_Gal.1 a y hy)
    · rw [IntermediateField.mem_fixedField_iff]
      rintro f ⟨k, rfl⟩
      exact (MulAction.fixedBy_subset_fixedBy_zpow (α := Qb) g k) (show g • y = y from mem_Gal.1 b y hy)
  exact (IntermediateField.mem_fixedField_iff _ _).1 (h hx) g (Subgroup.mem_zpowers g)

theorem fd_le {A B : Fld} (hB : FiniteDimensional ℚ B) (h : A ≤ B) : FiniteDimensional ℚ A :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem scal_of {n p : ℕ} [Fact p.Prime] {H H' : Subgroup G} {ρ : Rep n (kl p)} {η : G → (kl p)ˣ}
    {r : Rep n (Ol p)} (hH : H' ≤ H) (hI : Iso H (TensorProductLifting.tw ρ η) (red r)) (h1 : ∀ g ∈ H', ρ g = 1) :
    Scal H' r := by
  obtain ⟨X, hX⟩ := hI
  intro g hg
  refine ⟨(η g : kl p), ?_⟩
  have e : (red r g).val = Matrix.diagonal (fun _ => (η g : kl p)) := by
    rw [hX g (hH hg)]
    have e2 : Matrix.diagonal (fun _ : Fin n => (η g : kl p)) = (η g : kl p) • (1 : Matrix (Fin n) (Fin n) (kl p)) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    show X.val * ((TensorProductLifting.dg (fun _ => η) g).val * (ρ g).val) * X⁻¹.val = _
    have e3 : (TensorProductLifting.dg (fun _ => η) g).val = Matrix.diagonal (fun _ : Fin n => (η g : kl p)) := rfl
    rw [h1 g hg, e3, Units.val_one, mul_one, e2, Matrix.mul_smul, mul_one, Matrix.smul_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  rw [e, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

open DworkFamily.R.Z DworkFamily.R.I in
theorem curve_of (hho : OuterElementActsOnRootsOfUnity) (hpm : ScPolM) (hker : ScKer) (had : ScAd) (hjs : SymmetryOfEqualAdjoint) (hxs : ScX)
    (symz : SymmetricFormDiscriminantPower) (moretBaillyHilbertIrreducibility_holds₂ : MoretBaillyHilbertIrreducibility) (img1 : AdjointIrreducibleFiniteWitness) (ine : SingularInertiaNontrivial) (tgt : PolarisedTargetOverFunctionField) (integralSpecialisation : IntegralSpecialisationAfterTransport)
    (sign : FibreSymmetricPairings) : CurveStepStatement := by
  intro N n u p f l B _ _ jp jl Jp Jl Fp Fl L c M Y Z h hO hnt auxiliary_condition asq tgs
  obtain ⟨O⟩ := hO
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have cm : CM (kp L) L := h.fd.1
  have par : IsDworkParameterAnyRank N n u := h.ch.par
  have hN : 0 < N := by have := par.three; omega
  have hn : 0 < n := par.np.pos
  have f0 : 0 < f := h.ch.f0
  have hdv : n ∣ p ^ f - 1 := h.ch.dv
  have hnp : ¬ p ∣ n := h.pointProperty.1
  have hc := h.const_mem_plusField
  have hc0 := h.c0
  have hout := hho N n u L par cm h.k0
  obtain ⟨S⟩ := sig (kp L)
  obtain ⟨Θ⟩ := dworkCurveGroupExists_holds img N n u L c S par h.k0 hc hc0
  obtain ⟨op, hop⟩ := om p N
  obtain ⟨ol, hol⟩ := om l N
  obtain ⟨Y0, hrat0, hsl0, hcl0⟩ := asq
  have pmG := hpm N n u p jp Jp Fp par h.ch.pN O auxiliary_condition.residual_irreducible_at_p
  obtain ⟨Ap, tp, hAp, hlam⟩ := GeometricMultiplierPolarisation.exists_polarised_rep_trivial_multiplier polarisedRepConstruction_holds dworkSpecialisationCompat_holds N n u p jp Jp Fp L c S Θ Y0 op par cm h.k0 hout hc hc0
    hop pmG auxiliary_condition.irreducible_mod_p
  obtain ⟨Al, tl, hAl⟩ := dworkPolarisedFibreAllRanks_holds polarisedRepConstruction_holds dworkSpecialisationCompat_holds N n u l jl Jl Fl L c S Θ 1 ol par cm h.k0 hout hc hc0 hol
    (dworkMonodromyPolarised_holds C.brauerNesbittIrreducibleCase_holds N n u l jl Jl Fl par h.l1 auxiliary_condition.residual_irreducible_at_ell) auxiliary_condition.irreducible_mod_l
  have gr := DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime.dwork_goursat_class_smallPrime Fp Fl L c S Θ par f0 hnp auxiliary_condition Y0 hrat0 hsl0 Ap Al hAp hAl
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  have hsA : ∀ g, MemPlaceDecompositionGroup p0 g → GreenbergWilesCohomology.Conj (S.σ g) → (Ap.J g).valᵀ = (Ap.J g).val := fun g hg hcj =>
    RegularSemisimpleSymmetricForm.symmetricFormRegularSemisimple_aux N n u p jp Jp Fp L c S Θ Y0 Ap p0 g par h.ch.pN h.fd h.k0 hc hc0 (polarised_of_geomTrivialMultiplier pmG) auxiliary_condition.residual_irreducible_at_p hAp hlam hg hcj
      (hxs N n u p jp Jp Fp L c S Θ Y0 Ap op p0 g par h.ch.pN h.fd h.k0 h.mu hc hc0 hop tp hAp hlam h.kum hg hcj)
  obtain ⟨c₀, hc₀⟩ := DworkFamily.ResidualMatchingAllRanks.exists_conj
  have c₀F : c₀ ∈ Gal (kp L) := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx.2 c₀ (Subgroup.subset_closure hc₀)
  obtain ⟨h₁, -, hh₁⟩ := S.lift 0 p0 c₀ c₀F (map_zero c₀)
  have o₁ : S.σ h₁ ∉ Gal L := hh₁ ▸ cm.cx c₀ hc₀
  obtain ⟨μ₀, hμ₀⟩ := gr.projFixedOutside h₁ o₁
  set x := ((μ₀ : kl p) • (Ap.J h₁).val).det with hx
  have hx0 : x ≠ 0 := det_smul_ne μ₀
  have hxq : x ^ (p ^ f) = x := DworkFamily.F.Fr.fix_det hμ₀
  obtain ⟨ρ, J₀, tg, hdJ, hZ⟩ := tgs c₀ hc₀ x hx0 hxq
  have fdM : FiniteDimensional ℚ M := fd_le h.fY h.mY
  obtain ⟨Bp, gp, hBJ, hBs⟩ := tgt N n p (p ^ f) L M S op ρ c₀ J₀ hn h.fd h.mu fdM hop hc₀ tg
  have hρ1 : ρ 1 = 1 := by
    have e := tg.hom 1 (Gal L).one_mem 1 (Gal L).one_mem
    rw [mul_one] at e
    exact mul_eq_left.1 e.symm
  have hr : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Bp.ρ h) := fun h hh =>
    ⟨1, by rw [gp.hρ h hh, Units.val_one, one_smul]; exact (tg.fix _ hh).1⟩
  have hin : ∀ h, S.σ h ∉ Gal L → S.σ h * c₀⁻¹ ∈ Gal L := fun h hh =>
    cm.two _ (S.mem h) _ ((Gal (kp L)).inv_mem c₀F) hh
      (fun e => cm.cx c₀ hc₀ (by simpa using (Gal L).inv_mem e))
  have hj : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (Bp.J h) := fun h hh =>
    ⟨1, by rw [hBJ h hh, Units.val_one, one_smul, Units.val_mul]; exact fix_mul (tg.fix _ (hin h hh)).1 tg.form_fixed₂⟩
  have hb0 : ∀ h, S.σ h ∈ Gal L → cv p f (Bp.ρ h) = 1 := fun h hh => by
    rw [gp.hρ h hh, cv_eq_det_pow_of_fix hn hdv (tg.fix _ hh).1, (tg.fix _ hh).2, one_pow]
  have hA1 : ∀ h, S.σ h ∈ Gal L → cv p f (Ap.ρ h) = 1 := fun h hh => by
    rw [hAp]; exact cv_eq_one_of_pSq hn hdv (hcl0 _ _ (Θ.ovr h) hh (Θ.in0 h hh))
  have hk1 : ∀ k, S.σ k = 1 → cv p f (Ap.ρ k) = 1 := fun k hk => hA1 k (by rw [hk]; exact (Gal L).one_mem)
  have cρ : ∀ h, S.σ h ∈ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (Ap.ρ h) = cv p f (Ap.ρ k) * cv p f (Bp.ρ h) :=
    fun h hh => ⟨1, map_one _, by rw [rho_one, detClass_one hn hdv, one_mul, hb0 h hh, hA1 h hh]⟩
  have eJ : cv p f (Ap.J h₁) = cv p f (Bp.J h₁) := by
    rw [detClass_eq_det_pow hn hdv hμ₀, hBJ h₁ o₁, hh₁, mul_inv_cancel, hρ1, one_mul, cv_eq_det_pow_of_fix hn hdv tg.form_fixed₂, hdJ]
  have cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (Ap.J h) = cv p f (Ap.ρ k) * cv p f (Bp.J h) := by
    intro h hh
    have ht : S.σ (h₁⁻¹ * h) ∈ Gal L := by
      rw [map_mul, map_inv]
      exact cm.two _ ((Gal (kp L)).inv_mem (S.mem h₁)) _ (S.mem h)
        (fun e => o₁ (by simpa using (Gal L).inv_mem e)) hh
    obtain ⟨k, hk, hck⟩ := cρ _ ht
    have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
    obtain ⟨μA, hμA⟩ := gr.projFixedOutside h₁ o₁
    obtain ⟨μB, hμB⟩ := hj h₁ o₁
    obtain ⟨νA, hνA⟩ := gr.rat _ ht
    obtain ⟨νB, hνB⟩ := hr _ ht
    obtain ⟨νk, hνk⟩ := gr.rat k hkL
    have eA := cv_J_mul hn hdv Ap o₁ ht hμA hνA
    have eB := cv_J_mul hn hdv Bp o₁ ht hμB hνB
    rw [mul_inv_cancel_left] at eA eB
    refine ⟨k⁻¹, by rw [map_inv, hk, inv_one], ?_⟩
    rw [eA, eB, eJ, hck, rho_inv Ap hkL, detClass_inv hn hdv hνk]
    ring
  obtain ⟨Bl, X, gl, hX, hBl⟩ := targetRepModL_holds N n l L S c Fl.R ol Al p0 hN hc0 cm tl
  obtain ⟨k1, k2⟩ := exists_simultaneous_adjoint_conj hn hdv Ap Bp Al Bl p0 gr hr hj hBl cρ cJ
  obtain ⟨k, T, hT, hTad⟩ := had img1 ine N n u p f l jp jl Jp Jl Fp Fl O L c S Θ Y0 Ap Al par h.ch.pN h.pointProperty
    f0 hdv h.k0 hc hc0 hnt auxiliary_condition gr hAp hAl hsl0
  obtain ⟨K, Kn, Ko, Ki, Kp, KY, Kk, KW⟩ := hker N n u p l jp Jp Fp O L S c Θ Fl.R op ol Ap Bp Al Bl ρ _ p0 Y k
    par h.ch.pN h.k0 hc hc0 cm tp tl gp gl h.fY h.gY h.lY
  have hD0 : IsSplitPlaceSetAwayFromEll p L ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨Ss, s1, s2, s3⟩ := exists_place_representatives_division p l L ∅ Fact.out cm.tr.1 hD0
  have hSl : ∀ P ∈ Ss, (l : Zb) ∈ P := fun P h => (s1 P h).2.resolve_left (by simp)
  let Ad := Ap.Ad.prod Al.Ad
  let Bd := Bp.Ad.prod Bl.Ad
  have hKq : ∀ h ∈ K, Ad h = 1 ∧ Bd h = 1 := fun h hh => by
    obtain ⟨-, -, -, a1, a2, a3, a4⟩ := Kp h hh
    simp [Ad, Bd, Prod.ext_iff, a1, a2, a3, a4]
  have hBg : ∀ k, S.σ k = 1 → Bd k = 1 := fun k hk => by
    simp [Bd, Prod.ext_iff, adjoint_eq_one_of_isTargetRep gp k hk, adjoint_eq_one_of_isTargetRep gl k hk]
  have hkk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * Bd h := fun h => by
    obtain ⟨k, e1, e2, e3⟩ := k1 h
    exact ⟨k, e1, Prod.ext e2 e3⟩
  let d : (kp L)[X] := Polynomial.X ^ N - Polynomial.C ⟨c, hc⟩
  have spl : ∀ P ∈ Ss, loc (kp L) P ≤ Gal L := fun P hP x hx =>
    (h.atl P (s1 P hP).1 (hSl P hP)).2.1 hx.1
  have ref : ∀ P : Ideal Zb, ∃ k, P ∈ Ss → S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc (kp L) P →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
    intro P
    by_cases hP : P ∈ Ss
    · have : ConjugateByGeometricDetClass f Ap Bp p0 (loc (kp L) P) := by
        have hsc := h.atl P (s1 P hP).1 (hSl P hP)
        refine ⟨1, by simpa using Fr.fix_one (p := p) (f := f) (n := n) (K := kl p),
          ⟨1, map_one _, by rw [rho_one, detClass_one hn hdv]⟩, fun g hst hσ => ?_⟩
        have hm : S.σ g ∈ Gal L := hsc.2.1 hσ.1
        obtain ⟨-, X', hX'⟩ := DworkFamily.R.I.isHom_red_and_exists_conj tp hN hc0 cm p0
        have e1 : Ap.Ad g = 1 := by
          refine DworkFamily.R.I.ad_one Ap hm (a := 1) ?_
          rw [hX' g hst hm, hsc.2.2.2 _ hσ.1]
          simp
        have e2 : Bp.Ad g = 1 := by
          refine DworkFamily.R.I.ad_one Bp hm (a := 1) ?_
          rw [gp.hρ g hm, tg.ker _ hm (hsc.2.2.1 hσ.1)]
          simp
        rw [e1, e2]
        rfl
      obtain ⟨k, hk⟩ := k2 _ this
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose k₀ hk₀ using ref
  have hdc : ∀ t0 : kp L, d.eval t0 ≠ 0 → (algebraMap (kp L) Qb t0) ^ N ≠ c := fun t0 hdt e => hdt (by
    have e' : t0 ^ N = ⟨c, hc⟩ := Subtype.ext (by simpa using e)
    simp [d, e'])
  obtain ⟨Lp, a, pb, gal, tr, ha, hd, hfix, hS, hsur⟩ := moretBaillyHilbertIrreducibility_holds₂ (kp L) S _ Ad Bd K p0 Ss d k₀ cm.tr
    (fun P h => (s1 P h).1) s2
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, zero_pow hN.ne', zero_sub, neg_ne_zero]
      exact fun h => hc0 (congrArg Subtype.val h))
    Kn Ko Ki hKq hBg hkk
    (fun P hP => ⟨(hk₀ P hP).1, fun g h1 h2 => Prod.ext ((hk₀ P hP).2.2 g h1 h2).1 ((hk₀ P hP).2.2 g h1 h2).2⟩)
    (fun s hs => by
      obtain ⟨k, e1, -, e3⟩ := k2 {s} (SymmetricFormComparison.conjugateByGeometricDetClass_of_symmetric Ap Bp p0 s hN hc0 f0 symz h.pointProperty cm tp gp gr.projFixedOutside hj hs hn hdv
        gr.rat cJ hk1 hsA hBs)
      exact ⟨k, e1, fun g h1 h2 => Prod.ext (e3 g h1 h2).1 (e3 g h1 h2).2⟩)
    (fun t0 pa hdt hge => KW t0 pa (hdc t0 hdt) hge)
  have hac : a ^ N ≠ c := by
    intro h; apply hd
    simp only [d]
    rw [map_sub, map_pow, aeval_X, aeval_C, h]
    exact sub_self c
  obtain ⟨η, cdp, isop, hη⟩ := out N n p L Lp S c a Fp.R op Ap Bp ρ pb hn cm gal.1 tr ha hac tp gp
    (fun g h1 h2 => congrArg Prod.fst (hfix g h1 h2))
  obtain ⟨η', cdl, isol, hη'⟩ := out N n l L Lp S c a Fl.R ol Al Bl _ pb hn cm gal.1 tr ha hac tl gl
    (fun g h1 h2 => congrArg Prod.snd (hfix g h1 h2))
  have s5 : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ P ∈ Ss, ∃ s ∈ Gal (kp L), P' = s • P :=
    fun P' hP' h => s3 P' hP' (Or.inr h)
  have splM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp L) P ≤ Gal Lp := by
    intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact (hS P hP s hs).1
  have setup : ∀ P ∈ Ss, ∀ s ∈ Gal (kp L), ∀ τ ∈ Dec (s • P), τ ∈ Gal (Lp ⊔ L) → ∃ w g g₂, S.σ w = s ∧
      Al.Ad w = Bl.Ad w ∧ MemPlaceDecompositionGroup pb g ∧ S.σ g = τ ∧ MemPlaceDecompositionGroup p0 g₂ ∧ S.σ g₂ = s⁻¹ * τ * s ∧ S.σ g₂ ∈ loc L P ∧
      S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ ∧ g⁻¹ * (w * g₂ * w⁻¹) ∈ K := by
    intro P hP s hs τ h1 h2
    obtain ⟨-, -, w, w1, w2, w3⟩ := hS P hP s hs
    have hτ : τ ∈ Gal (kp L) := gal_le cm.le (gal_sup h2).2
    obtain ⟨g, g1, g2⟩ := S.lift a pb τ hτ ((gal_sup h2).1 ⟨a, ha⟩)
    have hm : s⁻¹ * τ * s ∈ loc (kp L) P :=
      ⟨dec_conj h1, (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem (inv_mem hs) hτ) hs⟩
    obtain ⟨g₂, e1, e2⟩ := S.lift 0 p0 _ hm.2 (map_zero _)
    have e3 : S.σ g = s * S.σ g₂ * s⁻¹ := by rw [g2, e2]; group
    refine ⟨w, g, g₂, w1, ?_, g1, g2, e1, e2, ?_, by rw [w1, e3], w3 g g₂ g1 e1 (e2 ▸ hm) e3⟩
    · have := congrArg Prod.snd w2
      simpa [Ad, Bd, (hk₀ P hP).2.1] using this
    · rw [e2]; exact ⟨hm.1, spl P hP hm⟩
  refine ⟨ρ, Lp, a, η, η', hZ, ⟨tr, gal, ha, by simp, fun P h h' => splM P h h', ?_, iso_tw _ _ _ X _ isol,
    isop, cdl, cdp, ?_, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro P' hP' hl'
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' hl'
    exact good N P s a c hN (s1 P hP).1 (hS P hP s⁻¹ (inv_mem hs)).2.1 (h.atl _ hP' hl').1
  · intro P' hP' hq τ hτ
    have h' := hq.resolve_left (by simp)
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h'
    obtain ⟨w, g, g₂, w1, w2, g1, g2, e1, -, e3, e4, e5⟩ := setup P hP s hs τ hτ.1 hτ.2
    obtain ⟨w0, v1, v2⟩ := S.lift 0 p0 s hs (map_zero _)
    have := hη' g g1 (g2 ▸ hτ.2)
    rw [← g2]
    exact trl_holds n l L S Al (fun τ => X * red (Fl.R c 0) τ * X⁻¹) p0 K w w0 g g₂ _ hn cm hX
      (fun h hh => ⟨(Kp h hh).1, (Kp h hh).2.2.1⟩) v1
      (v2.trans w1.symm) (w2.trans (hBl w w0 v1 (v2.trans w1.symm))) e1 e3.2 e4 e5 this
  ·
    intro g hg
    have hgk : g ∈ Gal (kp L) := gal_le cm.le hg
    obtain ⟨h0, -, e0⟩ := S.lift 0 p0 g hgk (map_zero g)
    obtain ⟨k', hk', ek⟩ := hkk h0
    have e' : Ad (k'⁻¹ * h0) = Bd (k'⁻¹ * h0) := by
      rw [map_mul, map_mul, ek, map_inv, map_inv, hBg k' hk', inv_one, one_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    obtain ⟨g', -, hg'2, hg'3⟩ := hsur _ e'
    have hy := KY _ hg'3
    rw [map_mul, map_inv, map_mul, map_inv, hk', inv_one, one_mul, e0] at hy
    have hgL : S.σ g' ∈ Gal L := by
      have := (Gal L).mul_mem hg ((Gal L).inv_mem (Gal_anti h.lY hy))
      simpa [mul_inv_rev] using this
    exact ⟨S.σ g', gal_sup_mem hg'2 hgL, hy⟩
  ·
    haveI : FiniteDimensional ℚ Lp := tr.1
    haveI := h.fY
    have fdLY : FiniteDimensional ℚ (Lp ⊔ Y : Fld) := IntermediateField.finiteDimensional_sup Lp Y
    have hLY : L ≤ Lp ⊔ Y := h.lY.trans le_sup_right
    have haY : a ∈ Lp ⊔ Y := (le_sup_left : Lp ≤ Lp ⊔ Y) ha
    obtain ⟨Xs, hXs⟩ := integralSpecialisation N n u p jp Jp Fp O L c S Θ par h.k0 hc hc0 a pb (Lp ⊔ Y) hac fdLY hLY haY
    have hom := (Fp.rep (Lp ⊔ Y) c a fdLY (h.k0.trans hLY) (hLY (cm.le hc)) haY hc0 hac).1
    refine hTad (Gal (Lp ⊔ Y)) (Fp.R c a) Xs hom fun t ht => ?_
    obtain ⟨t1, t2, t3⟩ := hT t ht
    have e' : Ad t = Bd t := by
      rw [hBg t t1]; exact Prod.ext t2 t3
    obtain ⟨g, hg1, hg2, hg3⟩ := hsur t e'
    have hy := KY _ hg3
    rw [map_mul, map_inv, t1, mul_one] at hy
    have hgY : S.σ g ∈ Gal Y := by simpa using (Gal Y).inv_mem hy
    have hgL : S.σ g ∈ Gal L := Gal_anti h.lY hgY
    have hs : S.σ g ∈ Gal (Lp ⊔ Y) := gal_sup_mem hg2 hgY
    refine ⟨S.σ g, hs, fun i j => ?_⟩
    have := Kk _ hg3 g hgL i j
    rw [mul_inv_cancel_left, hXs g hg1 hs] at this
    exact dvd_sub_comm.1 this
  ·
    refine scal_of (fun g hg => gal_sup_mem (gal_sup hg).1 (Gal_anti h.lY (gal_sup hg).2)) isop fun g hg => ?_
    have hgY := (gal_sup hg).2
    exact tg.ker g (Gal_anti h.lY hgY) (Gal_anti h.mY hgY)
  ·
    refine sign integralSpecialisation N n u p jp Jp Fp O L Lp c a S Θ Y0 Ap pb par h.ch.pN h.pointProperty h.fd h.k0 hc hc0 auxiliary_condition.residual_irreducible_at_p tr gal.1 ha
      hac hAp hlam fun g hg hcj => ?_
    have hgM : S.σ g ∈ Gal Lp := conj_mem_tr tr hcj
    have e := congrArg Prod.fst (hfix g hg hgM)
    exact hjs (kp L) L S n (kl p) Ap Bp g hn (cm.cx _ hcj) e (hBs g hcj)

end DeRhamReciprocity.MonodromyResidualImage.PolarisedFamilyCurve
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
namespace ExponentOrbitNegation
open PolarisedDeformation DworkFamily DworkFamily.CyclotomicEmbeddingExponent DworkFamily.Q.LabelSumCharacterExistence

theorem exponentOrbit_negX {N n u : ℕ} {L : Fld} (cm : CM (kp L) L) (hp : IsDworkParameterAnyRank N n u) (hK : K0 N n u ≤ L) (s : G)
    (hs : s ∈ Gal (kp L)) (hs' : s ∉ Gal L) : ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a) := by
  have hN : 0 < N := by have := hp.three; omega
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨c, hc⟩ := hu.conj_ex
  have sc : s * c ∈ Gal L := cm.two s hs c (hu.conj_mem hc) hs' (cm.cx c hc)
  obtain ⟨b, hb⟩ := exists_exponent_actsOnRootsOfUnityByPow hN (s * c)
  refine ⟨b, DworkFamily.FontaineMazurAllRanks.DworkStickelbergerCount.memPowersMod_of_mem_gal₂ hp (Gal_anti hK sc) hb, fun z hz => ?_⟩
  have e1 : s z⁻¹ = z ^ b.val := by
    rw [← hb z hz, AlgEquiv.mul_apply, SolubleExtensionTower.conj_root hc hN hz]
  have z0 : z ≠ 0 := fun e => by
    rw [e, zero_pow hN.ne'] at hz
    exact zero_ne_one hz
  have e2 : z ^ (b.val + (-b).val) = 1 := by
    have : N ∣ b.val + (-b).val := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; simp)
    obtain ⟨m, hm⟩ := this
    rw [hm, pow_mul, hz, one_pow]
  rw [map_inv₀] at e1
  rw [pow_add] at e2
  rw [← e1] at e2
  have sz : s z ≠ 0 := (_root_.map_ne_zero _).2 z0
  field_simp at e2
  exact e2.symm

end ExponentOrbitNegation

theorem outerElementActsOnRootsOfUnity_holds : OuterElementActsOnRootsOfUnity := fun _ _ _ _ hp cm hK s hs hs' => ExponentOrbitNegation.exponentOrbit_negX cm hp hK s hs hs'

theorem symmetryOfEqualAdjoint_holds : SymmetryOfEqualAdjoint := by
  intro F L S n K _ A B h hn hs hAd hB
  have e := A.adjoint_eq_outer h hs
  have e' := B.adjoint_eq_outer h hs
  have hc : DworkFamily.C.out (A.J h).val = DworkFamily.C.out (B.J h).val := by rw [← e, ← e', hAd]
  obtain ⟨c, hc⟩ := (DworkFamily.C.scale₃ n K (A.J h) (A.J h) (A.J h) (B.J h) hn).2.1 hc
  rw [hc, Matrix.transpose_smul, hB]

end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
section

namespace DeRhamReciprocity.MonodromyResidualImage

theorem curveof_holds : CurveStepImplication :=
  PolarisedFamilyCurve.curve_of GeometricMonodromyImage.outerElementActsOnRootsOfUnity_holds GeometricMonodromyImage.scPolM_holds GeometricMonodromyImage.scKer_holds GeometricMonodromyImage.scAd_holds
    GeometricMonodromyImage.symmetryOfEqualAdjoint_holds GeometricMonodromyImage.scX_holds

end DeRhamReciprocity.MonodromyResidualImage
end
section

namespace DeRhamReciprocity.MonodromyResidualImage

theorem adjointIrreducibleFiniteWitness_holds : AdjointIrreducibleFiniteWitness := FiniteAdjointWitness.adjointIrreducibleFiniteWitness_of adjointSLAbsolutelyIrreducible_holds adjointIrreducibleLifts_holds adjointIrreducibleOfUnipotent_holds adjointBurnside_holds spanningOpenCondition_holds

theorem seed0o_holds : Seed0o := BaseCaseOddPrime.seed0o_of symmetricFormDiscriminantPower_holds adjointIrreducibleFiniteWitness_holds curveof_holds

theorem seed0_of_unitEval (u : PowerCosetSums.UnitEval) : Seed0 :=
  baseCaseAssembly_holds integralFamilyExists_holds auxiliaryParameterChoice_holds picardLefschetzUnipotence_pm_holds monodromyNontrivialOdd_holds (monodromyNontrivialSquarefree_of_unitEval u) grp_holds sq_holds
    (curveof_holds symmetricFormDiscriminantPower_holds moretBaillyHilbertIrreducibility_holds adjointIrreducibleFiniteWitness_holds inertiaNontrivial_holds tgt_holds integralSpecialisation_holds BaseCaseOddPrime.sign_holds) s0k_holds
    fibreAutomorphic_holds

theorem seed0_holds : Seed0 := seed0_of_unitEval PowerCosetSums.unitEval_holds

end DeRhamReciprocity.MonodromyResidualImage

end
section

namespace DeRhamReciprocity.F
theorem coreOf_holds : CoreOf := InducedWeightsAssembly.coreOf_of_regular_of_irreducible BlockFamilyCore.coReg_holds BlockFamilyCore.coIrr_holds
theorem filCore_of (h0 : JointDensityDichotomy) (hP : BlockProductAutomorphy) (hQ : SymmetricPairingBlocksInduction) (hI : IndX) : FilCore :=
  coreOf_holds h0 jointDensityByDimension_holds jointDensityConjugation_holds cjL_holds separable_charpoly_symProduct_holds regM_holds spanD_holds symA_holds hP hQ genericityFromPurity_holds jTa_holds hI
end DeRhamReciprocity.F
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PurityAwayFromP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.ResidualRamificationStatements

theorem purityFromAutomorphyOffP_of_box (hH : AlgebraicCharacterPurity.Hyp) (hB : CrystallineOverP₂) (hPur : AlgebraicCharacterPurity.CharacterPurityAwayFromP) (J : JTa) (L : SphericalLocalCompatibility₂) : PurityFromAutomorphyOffP := by
  intro p _ ι K _ μ Un r π hK hA hI hS hsph hnz hUp P hP hp
  have hPr : DeterminantWeightTameSpherical.RankTwoPurityPremises ι K μ r π P := ⟨hK, hA, hI, hS, hP, hp⟩
  obtain ⟨ν, hc, hPc⟩ := PotentiallyCrystallineWeightBox.isPotCrystallineWithWeights_box hB (hH.2.2.2.2.2.2.2.2.2.2.2.2.1 p).1 hK hA hI
    fun Q hQ hpQ => hsph Q hQ fun hU => hUp Q hU hpQ
  have hd := DeterminantWeightTameSpherical.DeterminantCharacterProperties.detWeightAutomorphic_of hPur hH p ι K μ r π P ν hPr hc hPc
  by_cases hU : P ∈ Un
  · exact SphericalPurity.purity_nz (TameQuadraticCoefficients.infiniteInertiaFrobeniusEigenvalues_of J) hPr hd (hnz P hU)
  · exact SphericalPurity.purity_sph (DeterminantWeightTameSpherical.sphericalFrobeniusEigenvaluesNormEq_of L) hPr hd (hsph P hP hU)

end DeRhamReciprocity.F.PurityAwayFromP

end
end
section

namespace DeRhamReciprocity

namespace InductionSymmetricPowerTransfer
theorem trC : F.AlgebraicCharacterPure ∧ F.AlgebraicCharactersSplitOverP ∧ ExistsCrystallineAlgebraicCharacter :=
  F.characterTransfer_holds wIn F.galoisNotionsComparison_holds F.automorphicNotionsComparison_holds AutomorphicTransferProperties.trA.2.2.2 gal0E attachedRepInput_holds kFl kUp kLo kKill (AutomorphyLifting.T.tow kFl PolarisedDeformation.H.imUp)
    (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity) (fun p _ => ⟨PadicHodge.local_admissibility_laws p, PadicHodge.trans p⟩) AutomorphicTransferProperties.trA.1
theorem trB : F.IndX ∧ (F.SymIn → F.SymX) := F.inductionSymmetricPowerTransfer_holds wIn F.galoisNotionsComparison_holds F.automorphicNotionsComparison_holds AutomorphicTransferProperties.trA.2.2.2
theorem symIn : F.SymIn := fun K _ _ h => (SolubleTowers.all.2.2.2.2.2.2.1 K h).2.2.1
end InductionSymmetricPowerTransfer

theorem chPure : F.AlgebraicCharacterPure := InductionSymmetricPowerTransfer.trC.1
theorem algebraicCharactersSplitOverP_holds : F.AlgebraicCharactersSplitOverP := InductionSymmetricPowerTransfer.trC.2.1
theorem chrX : ExistsCrystallineAlgebraicCharacter := InductionSymmetricPowerTransfer.trC.2.2
theorem inductionTransfer_holds : F.IndX := InductionSymmetricPowerTransfer.trB.1
theorem symmetricPowerTransfer_holds : F.SymX := InductionSymmetricPowerTransfer.trB.2 InductionSymmetricPowerTransfer.symIn

theorem locZ : SphericalLocalCompatibility₂ := F.locZ_from wIn F.galoisNotionsComparison_holds F.automorphicNotionsComparison_holds gal0E

theorem seedF0 : InitialAutomorphicRepExists False :=
  seedF_holds False avoidFieldsAndWitnesses_holds MonodromyResidualImage.seed0_holds w2T wBig_holds wPol_holds AutomorphicTransferProperties.trA.2.2.2 AutomorphicTransferProperties.trA.2.2.1 chrX
    AutomorphicTransferProperties.trA.1 locZ crBox frattini_avoidFieldKeepsJointImage_holds jd0 jointDensityByDimension_holds potentiallyCrystallineLaws_holds fun h => h.elim
end DeRhamReciprocity
end
section

namespace DeRhamReciprocity
open RegularReciprocity (W0)

theorem core (k : RegularReciprocity.St.Kind) (𝒞 : RegularReciprocity.Cls) (𝓛 : LocalTheoryOverP)
    (b : Prop) (laws : 𝓛.Laws) (gal : W0.GaloisRepOfForms b) (up : 𝒞.Up) (hk : k = .pcr → 𝓛.sph) (lift : AutomorphyLiftingStatement₂ 𝓛 b False)
    (fil : FilC k 𝒞 𝓛 b) : W0.PotentialAutomorphyAvoiding k 𝒞 :=
  core_of sharedTransferHypotheses_holds (parts uninducingTransfer_holds) k 𝒞 𝓛 b False laws gal up hk seedF0 lift fil

theorem pa0 (fil : FIL) (h0 : FramedDeformation.T.PolarisedLiftingPotCrystalline) : W0.PotentialAutomorphyPolarised .pcr :=
  potentialAutomorphy_potCrystalline_of sharedTransferHypotheses_holds (parts uninducingTransfer_holds) RegularReciprocity.clsUp0 symP_holds potCrystallineClasses_holds fil seedF0 (liftX0 h0)

theorem potentialAutomorphy_symmetricType (fil : FIL) (gal : W0.GaloisRepOfForms False)
    (lift : AutomorphyLiftingStatement₂ potCrystallineLocalTheory False False) : W0.PAs :=
  pAs_of_symP_fil_seed_liftX sharedTransferHypotheses_holds (parts uninducingTransfer_holds) RegularReciprocity.clsUp0 symP_holds potCrystallineClasses_holds fil gal seedF0 lift

theorem potentialAutomorphy_extension (fil : FIL) (gal : W0.GaloisRepOfForms False)
    (lift : AutomorphyLiftingStatement₂ potCrystallineLocalTheory False False) : W0.PAe .pcr :=
  extSym_holds RegularReciprocity.basic (potentialAutomorphy_symmetricType fil gal lift)
end DeRhamReciprocity
end
section

namespace DeRhamReciprocity.F
open AutomorphicTensorProduct.TensorProductFromCohomology BlockFamilyStatements UnipotentSeparation BlockInductionStep

theorem w2I_closed : W2I :=
  W.iwahoriWeightChange_holds gal0E UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.seed' UnitaryTraceFormula.Top.up UnitaryTraceFormula.Top.down UnitaryTraceFormula.Top.upIrr UnitaryTraceFormula.Top.galDall _root_.TameTaylorWilesSystems.TaylorWilesLevels.splitDense
    _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds AutomorphyLifting.E.T.out0_holds kFl kLo kUp kKill iwPot attachedRepInput_holds (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
    (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
theorem purityTraceConjugation_hyp_holds : AlgebraicCharacterPurity.Hyp :=
  ⟨wIn, galoisNotionsComparison_holds, automorphicNotionsComparison_holds, AutomorphicTransferProperties.trA.2.2.2, gal0E, attachedRepInput_holds, kFl, kUp, kLo, kKill, AutomorphyLifting.T.tow kFl PolarisedDeformation.H.imUp,
    WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity, fun p _ => ⟨PadicHodge.local_admissibility_laws p, PadicHodge.trans p⟩, AutomorphicTransferProperties.trA.1⟩
theorem purityFromAutomorphyOffP_closed : PurityAwayFromP.PurityFromAutomorphyOffP := PurityAwayFromP.purityFromAutomorphyOffP_of_box purityTraceConjugation_hyp_holds crBox AlgebraicCharacterPurity.characterPurityAwayFromP_holds jTa_holds locZ
theorem blkUp_closed : BlkUp := blkUp_holds AutomorphicTransferProperties.trA.1 (BigImageJointAscent.bigUpJ_holds jd0) BigImagePurityAscent.purityAscends_holds
theorem irreducibleBigWitness_holds : IrreducibleBigWitness := irreducibleBigWitness_of_jointDensity frattini_avoidFieldKeepsJointImage_holds wBig_holds jd0 jointDensityByDimension_holds
theorem yStepZ_closed (hC : TowerForCurveSplit) (hI : CurveTowerCMGalois.IwahoriUnipotentBigImage) : YStepZ :=
  yStepZ_final avoidFieldsAndWitnesses_holds frattini_avoidFieldKeepsJointImage_holds w2I_closed AutomorphicTransferProperties.trA.2.2.2 blkUp_closed (curveTowerSplit_of auxiliaryPlaceExists_holds prescribedCurveExists_holds hC) wNe_holds
    irreducibleBigWitness_holds (wPl_holds frattini_avoidFieldKeepsJointImage_holds wPol_holds)
    (rankTwoBlockProperties_holds avoidFieldsAndWitnesses_holds frattini_avoidFieldKeepsJointImage_holds wBig_holds jd0 jointDensityByDimension_holds adjointQuotientTrace_holds unipotentSeparates_holds nCl_holds nClFd_holds galoisSubgroupFiniteLeftCosets_holds
      conjRep_holds) hI purityFromAutomorphyOffP_closed
theorem yStep_closed (hC : TowerForCurveSplit) (hI : CurveTowerCMGalois.IwahoriUnipotentBigImage) : RankTwoBlockExtension := yStep_of_Z (yStepZ_closed hC hI) irreducibleBigWitness_holds
end DeRhamReciprocity.F
end
section

namespace DeRhamReciprocity.F
theorem filCore_holds : FilCore :=
  filCore_of DeRhamReciprocity.jd0 (blockProductAutomorphy_holds AutomorphicTransferProperties.trA.2.1 DeRhamReciprocity.symmetricPowerTransfer_holds symA_holds)
    (polarisedProduct_of_symPowerProperties symA_holds ProductAutomorphyPolarization.polSym_holds ProductAutomorphyPolarization.polInd_holds) DeRhamReciprocity.inductionTransfer_holds
end DeRhamReciprocity.F
end
