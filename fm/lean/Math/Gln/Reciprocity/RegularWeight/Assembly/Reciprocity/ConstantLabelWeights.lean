import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.UnramifiedCharacterNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.MonodromyLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.ChangeOfEmbedding
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.MonodromyCocycle
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.LocalDegree
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.RankOneSlope
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TypesByRanks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CyclicField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.JordanTypeInvariance
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.RepeatedBlocks
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.StableEigenlines
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.EquivariantSL2Maps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.LastTowerCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.EigenvaluesOfPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.RegularAdjoint
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.AttachedWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.LiftingTheorems
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.SeparationOfBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.KroneckerProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.BlockDiagonalMatrices
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.LocalRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.ExtensionContainingConjugates
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.WeightMultisets
import Gln.Reciprocity.RegularWeight.Assembly.RegularAlgebraic.PolarisedTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.LatticeDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.InducedTensorStatements₂
namespace JordanTypeBaseChange
variable {p n : ℕ} [Fact p.Prime]

theorem isJordanTypeUniform_up {K L : Fld} {r : Rep n (Ol p)} (le : K ≤ L) (h : IsJordanTypeUniform K r) : IsJordanTypeUniform L r := by
  intro P P' j j' H H' J J' hP hP' hp hs hj hj' hH hH' hJ hJ'
  obtain ⟨g, hg, e⟩ := hs
  exact h P P' j j' H H' J J' hP hP' hp ⟨g, Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono le) hg, e⟩ hj hj'
    (hH.trans (Subgroup.comap_mono (loc_mono le))) (hH'.trans (Subgroup.comap_mono (loc_mono le))) hJ hJ'

omit [Fact p.Prime] in
theorem bf_two_of_bf_four {M : Fld} (h : AutomorphyLifting.IsDefiniteUnitaryBaseField p 4 M) : AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M :=
  ⟨h.fd, h.ell, fun P hP => (h.q P hP).imp id fun x => le_trans (by norm_num) x, by have := h.d; omega⟩

end JordanTypeBaseChange
open JordanTypeBaseChange SymmetricIrreducibleChain

theorem fh1 : T.SemistableExtensionStep := by
  intro hpre hn0 hcr hlocs hlaw p n _ ι K Y e μ r b _ hn hK hmu hav hr hu hdr hreg hwok hih hsym hty polarization_condition
  obtain ⟨N₀, fN₀, hN₀⟩ := hn0 p n K μ r hlocs hK hr hdr
  have : FiniteDimensional ℚ K := hK.1.fd
  let _ : NumberField K := CharactersWithLocalConditions.nf K
  obtain ⟨s, hs, -, hsp⟩ := AutomorphyLifting.X.MonodromyLiftingTowers.spread hwok
  have hab : ∀ t : Fin (n - 1), (fun (_ : Qb →+* Ql p) => OddDigitLabels.labelOfOddPower n s t) ≠ (fun _ => 1 - OddDigitLabels.labelOfOddPower n s t) ∧
      (∀ j : Qb →+* Ql p, OddDigitLabels.labelOfOddPower n s t + (1 - OddDigitLabels.labelOfOddPower n s t) = 1) ∧
      AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun (_ : Qb →+* Ql p) => ({OddDigitLabels.labelOfOddPower n s t, 1 - OddDigitLabels.labelOfOddPower n s t} : Multiset ℤ)) :=
    fun t => OddDigitLabels.oddLabel_add_one_sub_and_wOk hs K t
  obtain ⟨L, M, nL, nM, σ, B₀, U, Yb, πY, eL, eM, bf, gM, g', -, cosetRepresentatives, pB, cyc, irM, spl, blk, notOffAndPrimeToP, sep, jt⟩ :=
    hpre p n ι K Y N₀ r (fun t _ => OddDigitLabels.labelOfOddPower n s t) (fun t _ => 1 - OddDigitLabels.labelOfOddPower n s t) hn hK hmu hav fN₀ hr hu hih hsym hab
  have le : K ≤ L := chain_le' eL.chain
  have fL : FiniteDimensional ℚ L := inferInstance
  have crY : ∀ t (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      PadicHodge.Crys (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j (Yb t)) ∧
        DrW M (fun j => {OddDigitLabels.labelOfOddPower n s t, 1 - OddDigitLabels.labelOfOddPower n s t}) (Yb t) := by
    intro t P j hP hp hj
    have sph : IsSphericalOverP p (πY t) := fun P hP hp => (blk t).sph P hP fun hU => (notOffAndPrimeToP t P hU).2 hp
    have cr := hcr p 2 ι M (fun j => {OddDigitLabels.labelOfOddPower n s t, 1 - OddDigitLabels.labelOfOddPower n s t}) (Yb t) (πY t) rfl eM.fd (blk t).aut
      (blk t).big sph
    exact ⟨(cr P hP hp).1.2 j hj, fun P hP hp => (cr P hP hp).2⟩
  exact ⟨
    { L := L, M := M, σM := σ, B₀ := B₀, U := U, Yb := Yb, πY := πY,
      an := fun t _ => OddDigitLabels.labelOfOddPower n s t, bn := fun t _ => 1 - OddDigitLabels.labelOfOddPower n s t, ab := hab, anc := fun _ _ _ _ => ⟨rfl, rfl⟩,
      regY := fun j j' => by
        unfold multisetSumset
        exact OddDigitLabels.sum_nodup (hreg j').1 (OddDigitLabels.symmetricProductWeights_oddLabel_nodup hs j) (hsp j') (OddDigitLabels.symPowerProductWeights₂_dvd hs j), extL := eL, extM := eM, bf := bf_two_of_bf_four bf, galM := gM, gal' := g',
      cosetRepresentatives := cosetRepresentatives, pB := pB, cyc := cyc, irrM := irM,
      spl := fun P hP hp => ⟨(spl P hP hp).1, (spl P hP hp).2.trans inf_le_left⟩,
      blk := blk, notOffAndPrimeToP := notOffAndPrimeToP, sep := sep, jt := jt, crY := crY, tys := isJordanTypeUniform_up le hty,
      sst := fun P j hP hp hj => hN₀ L P j le fL hP hp hj ((spl P hP hp).2.trans inf_le_right),
      fdL := eL.fd, mu := mu_up' hmu le, rep := RestrictionToExtension.rep_up hr le, unr := RestrictionToExtension.unramifiedAlmostEverywhere_of_le hu le,
      dr := deRhamWeights_of_le₂ (hlaw p) fL le hdr, weightsAdmissible := AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le hwok hK eL.fd le, irr := irreducible_of_irreducible_extension gM.1 irM,
      sym := symT_of_le le hsym, polarisedCondition := fun hb => RestrictionToExtension.pol_up (polarization_condition hb) le }⟩
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
set_option linter.unusedSectionVars false
namespace SemistableCompatibility
namespace DeRhamCharacterConjugates
variable {p : ℕ} [Fact p.Prime]

theorem max_conj (c : G) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    (c⁻¹ • P).IsMaximal ∧ (p : Zb) ∈ c⁻¹ • P := by
  refine ⟨?_, ?_⟩
  · have e : (c⁻¹ • P) = P.comap (MulSemiringAction.toRingHom G Zb c) := by
      ext x
      simp [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [e]
    exact Ideal.comap_isMaximal_of_surjective _ (fun y => ⟨c⁻¹ • y, by simp⟩)
  · rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have e : c • (p : Zb) = p := by
      rw [← MulSemiringAction.toRingHom_apply]; exact map_natCast _ p
    rw [e]; exact hp

theorem dec_conj (s g : G) (Q : Ideal Zb) (h : g ∈ Dec (s • Q)) : s⁻¹ * g * s ∈ Dec Q := by
  have h' : g • s • Q = s • Q := MulAction.mem_stabilizer_iff.1 h
  refine MulAction.mem_stabilizer_iff.2 ?_
  rw [mul_smul, mul_smul, h', inv_smul_smul]

theorem deRham_character_conj (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {M : Fld} (fd : FiniteDimensional ℚ M) {θ : G → (Ol p)ˣ}
    {a : (Qb →+* Ql p) → ℤ} {c : G} (hc : ∀ h ∈ Gal M, c⁻¹ * h * c ∈ Gal M)
    (hθ : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.deRhamWithHodgeTateWeights 1 p M Q (PolarisedDeformation.c1 θ) (fun j => {a j}))
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    PadicHodge.deRhamWithHodgeTateWeights 1 p M P (PolarisedDeformation.c1 fun h => θ (c⁻¹ * h * c)) (fun j => {a (j.comp (c : Qb →+* Qb))}) := by
  obtain ⟨m1, m2⟩ := max_conj (p := p) c hP hp
  have at' : LocalLiftingRing.At p M (c • c⁻¹ • P) := by rw [smul_inv_smul]; exact ⟨fd, hP, hp⟩
  have r := (PadicHodge.move hL (k := M) (k' := M) (s := c) (P := c⁻¹ • P) at' (fun g hg =>
    ⟨dec_conj c g _ hg.1, hc g hg.2⟩) (PolarisedDeformation.c1 θ)).2 _ (hθ _ m1 m2)
  rw [smul_inv_smul] at r
  exact r

variable {k : Fld} {P : Ideal Zb}

theorem deRham_congr (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {n : ℕ} {σ σ' : Rep n (Ol p)} {M : (Qb →+* Ql p) → Multiset ℤ}
    (e : ∀ g ∈ loc k P, σ' g = σ g) (h : PadicHodge.deRhamWithHodgeTateWeights n p k P σ M) : PadicHodge.deRhamWithHodgeTateWeights n p k P σ' M :=
  PadicHodge.deRham_restrict_iso hL h.1.1 le_rfl ⟨1, fun g hg => by simp [gen, e g hg]⟩ h

theorem deRham_character_mul (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {χ χ' : G → (Ol p)ˣ} {a b : (Qb →+* Ql p) → ℤ}
    (h : PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 χ) (fun j => {a j})) (h' : PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 χ') (fun j => {b j})) :
    PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 fun g => χ g * χ' g) (fun j => {a j + b j}) := by
  have r := (PadicHodge.cris_and_dR_tensor hL (t := (PolarisedDeformation.c1 fun g => χ g * χ' g : Rep (1 * 1) (Ol p))) fun g => by
    ext x y
    obtain rfl : x = y := Fin.ext (by have := x.2; have := y.2; simp only [Nat.mul_one] at *; omega)
    simp [PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.kroneckerMap, Matrix.diagonal, Matrix.reindex]).2 _ _ h h'
  simpa using r

theorem deRham_character_inv (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {χ : G → (Ol p)ˣ} {a : (Qb →+* Ql p) → ℤ}
    (h : PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 χ) (fun j => {a j})) :
    PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 fun g => (χ g)⁻¹) (fun j => {-a j}) := by
  have r := (PadicHodge.dual_of hL (k := k) (P := P) 0 (θ := fun _ => 1) (fun g => by simp) (PolarisedDeformation.c1 χ)).2 _ h
  refine deRham_congr hL (fun g _ => ?_) (by simpa using r)
  ext x y
  obtain rfl : x = y := Subsingleton.elim x y
  fin_cases x
  simp [PolarisedDeformation.c1, TensorProductLifting.dg, TensorProductLifting.tw, LocalLiftingRing.dual, Matrix.diagonal, Matrix.mul_apply]


theorem deRham_character_one (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (a : LocalLiftingRing.At p k P) :
    PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 fun _ => 1) (fun _ => {0}) := by
  have := a.1
  refine PadicHodge.dR_of_forall_deR_hasHT a fun j hj => ?_
  have e : PadicHodge.localPullbackRep j (PolarisedDeformation.c1 fun _ => (1 : (Ol p)ˣ)) = 1 := funext fun γ => by
    ext x y
    obtain rfl : x = y := Subsingleton.elim x y
    simp [PadicHodge.localPullbackRep, gen, PolarisedDeformation.c1, TensorProductLifting.dg]
  rw [e]
  have o := LarsenPink.isOpen_localGaloisSubgroup hj k
  exact ⟨hL.cris_dR _ _ _ (hL.triv 1 _ o).1, by simpa using (hL.triv 1 _ o).2 1⟩

theorem deRham_prod_characters (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (a : LocalLiftingRing.At p k P) {χ : ℕ → G → (Ol p)ˣ} {b : ℕ → (Qb →+* Ql p) → ℤ}
    (h : ∀ t, PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 (χ t)) (fun j => {b t j})) (o : ℕ) :
    PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 fun g => ∏ t ∈ Finset.range o, χ t g)
      (fun j => {∑ t ∈ Finset.range o, b t j}) := by
  induction o with
  | zero => simpa using deRham_character_one hL a
  | succ o ih =>
    simp only [Finset.prod_range_succ, Finset.sum_range_succ]
    exact deRham_character_mul hL ih (h o)

theorem deRham_div_characters (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {χ χ' : G → (Ol p)ˣ} {a b : (Qb →+* Ql p) → ℤ}
    (h : PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 χ) (fun j => {a j})) (h' : PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 χ') (fun j => {b j})) :
    PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 fun g => χ g / χ' g) (fun j => {a j - b j}) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using deRham_character_mul hL h (deRham_character_inv hL h')

theorem gal_le {K K' : Fld} (le : K ≤ K') : Gal K' ≤ Gal K := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (le hx)

theorem norm_conj {L M : Fld} (hG : GalOver L M) {c : G} (hc : c ∈ Gal L) :
    ∀ h ∈ Gal M, c⁻¹ * h * c ∈ Gal M := fun h hh => by
  simpa using hG.2 c⁻¹ (inv_mem hc) h hh

theorem deRham_character_ratio (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {L M K : Fld} (fM : FiniteDimensional ℚ M) (fK : FiniteDimensional ℚ K)
    (le : M ≤ K) (hG : GalOver L M) {θ : G → (Ol p)ˣ} {a : (Qb →+* Ql p) → ℤ}
    (hθ : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.deRhamWithHodgeTateWeights 1 p M Q (PolarisedDeformation.c1 θ) (fun j => {a j}))
    {o : ℕ} {c c' : ℕ → G} (hc : ∀ t, c t ∈ Gal L) (hc' : ∀ t, c' t ∈ Gal L)
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    PadicHodge.deRhamWithHodgeTateWeights 1 p K P (PolarisedDeformation.c1 fun h => (∏ t ∈ Finset.range o, θ ((c t)⁻¹ * h * c t)) /
        ∏ t ∈ Finset.range o, θ ((c' t)⁻¹ * h * c' t))
      (fun j => {∑ t ∈ Finset.range o, a (j.comp (c t : Qb →+* Qb)) -
        ∑ t ∈ Finset.range o, a (j.comp (c' t : Qb →+* Qb))}) := by
  have at' : LocalLiftingRing.At p M P := ⟨fM, hP, hp⟩
  have d := deRham_div_characters hL (deRham_prod_characters hL at' (fun t => deRham_character_conj hL fM (norm_conj hG (hc t)) hθ hP hp) o)
    (deRham_prod_characters hL at' (fun t => deRham_character_conj hL fM (norm_conj hG (hc' t)) hθ hP hp) o)
  exact PadicHodge.deRham_restrict_iso hL fK (fun g hg => ⟨hg.1, gal_le le hg.2⟩) ⟨1, fun _ _ => by simp⟩ d

end DeRhamCharacterConjugates
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
set_option linter.unusedSectionVars false
namespace SemistableCompatibility
namespace HodgeTateWeightSums
variable {p : ℕ} [Fact p.Prime]

theorem comp_mul (j : Qb →+* Ql p) (a b : G) :
    j.comp ((a * b : G) : Qb →+* Qb) = (j.comp (a : Qb →+* Qb)).comp (b : Qb →+* Qb) :=
  RingHom.ext fun _ => rfl

theorem hom_of {M : Fld} {θ : G → (Ol p)ˣ} (h : IsRep (Gal M) (PolarisedDeformation.c1 θ)) {a b : G} (ha : a ∈ Gal M)
    (hb : b ∈ Gal M) : θ (a * b) = θ a * θ b := by
  have := congrArg (fun X : GL (Fin 1) (Ol p) => X.val 0 0) (h.1 a ha b hb)
  simp only [PolarisedDeformation.c1, TensorProductLifting.dg, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  exact Units.ext this

theorem conj_eq {M : Fld} {θ : G → (Ol p)ˣ} (h : IsRep (Gal M) (PolarisedDeformation.c1 θ)) {m g : G} (hm : m ∈ Gal M)
    (hg : g ∈ Gal M) : θ (m⁻¹ * g * m) = θ g := by
  have h1 : θ 1 = 1 := by
    have := hom_of h (one_mem _) (one_mem _)
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have hi : θ m⁻¹ * θ m = 1 := by rw [← hom_of h (inv_mem hm) hm, inv_mul_cancel, h1]
  rw [hom_of h (mul_mem (inv_mem hm) hg) hm, hom_of h (inv_mem hm) hg, mul_comm (θ m⁻¹), mul_assoc, hi, mul_one]

theorem wt_inv (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {M : Fld} (fd : FiniteDimensional ℚ M) {θ : G → (Ol p)ˣ}
    {a : (Qb →+* Ql p) → ℤ} (hr : IsRep (Gal M) (PolarisedDeformation.c1 θ))
    (hθ : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.deRhamWithHodgeTateWeights 1 p M Q (PolarisedDeformation.c1 θ) (fun j => {a j}))
    (j : Qb →+* Ql p) {m : G} (hm : m ∈ Gal M) : a (j.comp (m : Qb →+* Qb)) = a j := by
  obtain ⟨P, hj⟩ := PadicHodge.exists_P j
  have hP := PadicHodge.Ind.max hj
  have hp := LarsenPink.Ind.mem hj
  have d1 := hθ P hP hp
  have d2 := DeRhamCharacterConjugates.deRham_character_conj hL fd (c := m) (fun h hh => mul_mem (mul_mem (inv_mem hm) hh) hm) hθ hP hp
  have d3 := DeRhamCharacterConjugates.deRham_congr hL (σ' := PolarisedDeformation.c1 θ) (fun g hg => by
    simp only [PolarisedDeformation.c1, TensorProductLifting.dg, conj_eq hr hm hg.2]) d2
  have u := PadicHodge.HasHT.uniq (d3.2 j hj).2 (d1.2 j hj).2
  simpa using u

def orbitWeightSum (a : (Qb →+* Ql p) → ℤ) (o : ℕ) (c : ℕ → G) (j : Qb →+* Ql p) : ℤ :=
  ∑ t ∈ Finset.range o, a (j.comp (c t : Qb →+* Qb))

theorem sum_shift {L M : Fld} [Fintype (G ⧸ Gal M)] (hG : GalOver L M) {F : (Qb →+* Ql p) → ℤ}
    (hF : ∀ j, ∀ m ∈ Gal M, F (j.comp (m : Qb →+* Qb)) = F j) (j0 : Qb →+* Ql p) {c : G} (hc : c ∈ Gal L) :
    ∑ q : G ⧸ Gal M, F (j0.comp ((q.out * c : G) : Qb →+* Qb)) =
      ∑ q : G ⧸ Gal M, F (j0.comp (q.out : Qb →+* Qb)) := by
  have key : ∀ σ : G, F (j0.comp (σ : Qb →+* Qb)) =
      F (j0.comp (((σ : G ⧸ Gal M)).out : Qb →+* Qb)) := fun σ => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Gal M) σ
    rw [hh, comp_mul, hF _ _ h.2]
  let φ : G ⧸ Gal M → G ⧸ Gal M := fun q => ((q.out * c : G) : G ⧸ Gal M)
  have inj : Function.Injective φ := fun q1 q2 e => by
    have e' := QuotientGroup.eq.1 e
    have h2 : q1.out⁻¹ * q2.out ∈ Gal M := by
      have := hG.2 c hc _ e'
      simpa [mul_assoc, mul_inv_rev] using this
    rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
    exact QuotientGroup.eq.2 h2
  calc ∑ q : G ⧸ Gal M, F (j0.comp ((q.out * c : G) : Qb →+* Qb))
      = ∑ q : G ⧸ Gal M, F (j0.comp ((φ q).out : Qb →+* Qb)) := Finset.sum_congr rfl fun q _ => key _
    _ = _ := (Finite.injective_iff_bijective.1 inj).sum_comp (fun q => F (j0.comp (q.out : Qb →+* Qb)))

theorem w_zero {L M : Fld} (fd : FiniteDimensional ℚ M) (hG : GalOver L M) {a : (Qb →+* Ql p) → ℤ}
    (hF : ∀ j, ∀ m ∈ Gal M, a (j.comp (m : Qb →+* Qb)) = a j) {o : ℕ} {c c' : ℕ → G}
    (hc : ∀ t, c t ∈ Gal L) (hc' : ∀ t, c' t ∈ Gal L)
    (hk : ∀ j j', orbitWeightSum a o c j - orbitWeightSum a o c' j = orbitWeightSum a o c j' - orbitWeightSum a o c' j') (j0 : Qb →+* Ql p) :
    orbitWeightSum a o c j0 - orbitWeightSum a o c' j0 = 0 := by
  have : Finite (G ⧸ Gal M) := Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen M)
  let _ : Fintype (G ⧸ Gal M) := Fintype.ofFinite _
  have e : ∀ d : ℕ → G, (∀ t, d t ∈ Gal L) → ∑ q : G ⧸ Gal M, orbitWeightSum a o d (j0.comp (q.out : Qb →+* Qb)) =
      ∑ t ∈ Finset.range o, ∑ q : G ⧸ Gal M, a (j0.comp (q.out : Qb →+* Qb)) := fun d hd => by
    unfold orbitWeightSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [← comp_mul]
    exact sum_shift hG hF j0 (hd t)
  have hs : ∑ q : G ⧸ Gal M, (orbitWeightSum a o c (j0.comp (q.out : Qb →+* Qb)) - orbitWeightSum a o c' (j0.comp (q.out : Qb →+* Qb))) = 0 := by
    rw [Finset.sum_sub_distrib, e c hc, e c' hc', sub_self]
  rw [Finset.sum_congr rfl fun q _ => hk (j0.comp (q.out : Qb →+* Qb)) j0, Finset.sum_const, Finset.card_univ] at hs
  have hpos : 0 < Fintype.card (G ⧸ Gal M) := Fintype.card_pos
  rcases smul_eq_zero.1 hs with h | h
  · omega
  · exact h

end HodgeTateWeightSums
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
set_option linter.unusedSectionVars false
namespace SemistableCompatibility
namespace ConjugateCharacterRep
variable {p : ℕ} [Fact p.Prime]

def uv (x : (Ol p)ˣ) : Ql p := ((x : Ol p) : Ql p)

theorem uv_map_mul (x y : (Ol p)ˣ) : uv (x * y) = uv x * uv y := by simp [uv]

theorem uv_ne_zero (x : (Ol p)ˣ) : uv x ≠ 0 := fun h => by
  have := congrArg uv (inv_mul_cancel x)
  rw [uv_map_mul, h, mul_zero] at this
  simp [uv] at this

theorem unitValue_inv (x : (Ol p)ˣ) : uv x⁻¹ = (uv x)⁻¹ := by
  have := congrArg uv (inv_mul_cancel x)
  rw [uv_map_mul] at this
  exact eq_inv_of_mul_eq_one_left (by simpa [uv] using this)

theorem uv_map_div (x y : (Ol p)ˣ) : uv (x / y) = uv x * (uv y)⁻¹ := by
  rw [div_eq_mul_inv, uv_map_mul, unitValue_inv]

theorem uv_map_prod (s : Finset ℕ) (f : ℕ → (Ol p)ˣ) : uv (∏ t ∈ s, f t) = ∏ t ∈ s, uv (f t) := by
  induction s using Finset.induction_on with
  | empty => simp [uv]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, uv_map_mul, ih]

theorem val_c1 (χ : G → (Ol p)ˣ) (g : G) (i j : Fin 1) : (gen (PolarisedDeformation.c1 χ) g).val i j = uv (χ g) := by
  obtain rfl : i = j := Subsingleton.elim i j
  fin_cases i
  simp [gen, PolarisedDeformation.c1, TensorProductLifting.dg, uv]

theorem continuousOn_uv {K : Fld} {χ : G → (Ol p)ˣ} (h : IsRep (Gal K) (PolarisedDeformation.c1 χ)) :
    ContinuousOn (fun g => uv (χ g)) (Gal K) := by
  have := ((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))).comp_continuousOn h.2
  exact this.congr fun g _ => (val_c1 χ g 0 0).symm

theorem isRep_of {K : Fld} {χ : G → (Ol p)ˣ} (hm : ∀ a ∈ Gal K, ∀ b ∈ Gal K, χ (a * b) = χ a * χ b)
    (hc : ContinuousOn (fun g => uv (χ g)) (Gal K)) : IsRep (Gal K) (PolarisedDeformation.c1 χ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · ext i j
    obtain rfl : i = j := Subsingleton.elim i j
    fin_cases i
    simp [PolarisedDeformation.c1, TensorProductLifting.dg, hm a ha b hb]
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact hc.congr fun g _ => val_c1 χ g i j

theorem cont_conj {K M : Fld} {θ : G → (Ol p)ˣ} (hr : IsRep (Gal M) (PolarisedDeformation.c1 θ)) {d : G}
    (hd : ∀ h ∈ Gal K, d⁻¹ * h * d ∈ Gal M) : ContinuousOn (fun g => uv (θ (d⁻¹ * g * d))) (Gal K) := by
  have hcj : Continuous fun g : G => d⁻¹ * g * d := (continuous_const.mul continuous_id).mul continuous_const
  exact (continuousOn_uv hr).comp hcj.continuousOn fun g hg => hd g hg

theorem isRep_psi {L M K : Fld} (le : M ≤ K) (hG : GalOver L M) {θ : G → (Ol p)ˣ}
    (hr : IsRep (Gal M) (PolarisedDeformation.c1 θ)) {o : ℕ} {c c' : ℕ → G} (hc : ∀ t, c t ∈ Gal L) (hc' : ∀ t, c' t ∈ Gal L) :
    IsRep (Gal K) (PolarisedDeformation.c1 fun h => (∏ t ∈ Finset.range o, θ ((c t)⁻¹ * h * c t)) /
      ∏ t ∈ Finset.range o, θ ((c' t)⁻¹ * h * c' t)) := by
  have nK : ∀ d : G, d ∈ Gal L → ∀ h ∈ Gal K, d⁻¹ * h * d ∈ Gal M := fun d hd h hh =>
    DeRhamCharacterConjugates.norm_conj hG hd h (DeRhamCharacterConjugates.gal_le le hh)
  have split : ∀ d : G, d ∈ Gal L → ∀ a ∈ Gal K, ∀ b ∈ Gal K,
      θ (d⁻¹ * (a * b) * d) = θ (d⁻¹ * a * d) * θ (d⁻¹ * b * d) := fun d hd a ha b hb => by
    rw [← HodgeTateWeightSums.hom_of hr (nK d hd a ha) (nK d hd b hb)]
    congr 1
    group
  refine isRep_of (fun a ha b hb => ?_) ?_
  · simp only [split _ (hc _) a ha b hb, split _ (hc' _) a ha b hb, Finset.prod_mul_distrib]
    exact mul_div_mul_comm _ _ _ _
  · refine ContinuousOn.congr (f := fun g => (∏ t ∈ Finset.range o, uv (θ ((c t)⁻¹ * g * c t))) *
        (∏ t ∈ Finset.range o, uv (θ ((c' t)⁻¹ * g * c' t)))⁻¹) ?_ fun g _ => by
      simp only [uv_map_div, uv_map_prod]
    refine (continuousOn_finsetProd _ fun t _ => cont_conj hr (nK _ (hc t))).mul
      ((continuousOn_finsetProd _ fun t _ => cont_conj hr (nK _ (hc' t))).inv₀ fun g _ => ?_)
    exact Finset.prod_ne_zero_iff.2 fun t _ => uv_ne_zero _

end ConjugateCharacterRep
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
set_option linter.unusedSectionVars false
namespace SemistableCompatibility
namespace SenCharacterFiniteImage
variable {p : ℕ} [Fact p.Prime]

def SenCyclotomicWeightConstant : Prop := ∀ (p : ℕ) [Fact p.Prime] (f : PadicHodge.Qp p → (PadicHodge.Qp p)ˣ) (H H' : Subgroup (PadicHodge.Γ p)) (x x' : ℤ),
  PadicHodge.DeR H (PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) → PadicHodge.HasHT H (PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) 1 {x} →
  PadicHodge.DeR H' (PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) → PadicHodge.HasHT H' (PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) 1 {x'} →
  x = x'

theorem eps_mul (a b : G) : eps p (a * b) = eps p a * eps p b := by
  have : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  simp [eps, this]

theorem eps_one : eps p (1 : G) = 1 := by
  have : (1 : G).toRingEquiv = 1 := rfl
  simp [eps, this]

theorem eps_pow (a : G) (n : ℕ) : eps p (a ^ n) = eps p a ^ n := by
  induction n with
  | zero => simp [eps_one]
  | succ n ih => rw [pow_succ, eps_mul, ih, pow_succ]

theorem inf_pow {K : Fld} {h : G} (hh : h ∈ DeRhamReciprocity.CyclotomicTowerGalois p K) (n : ℕ) : h ^ n ∈ DeRhamReciprocity.CyclotomicTowerGalois p K :=
  ⟨pow_mem hh.1 n, by rw [eps_pow, hh.2, one_pow]⟩

theorem psi_pow {K : Fld} {ψ : G → (Ol p)ˣ} (hr : IsRep (Gal K) (PolarisedDeformation.c1 ψ)) {h : G} (hh : h ∈ Gal K) (n : ℕ) :
    ψ (h ^ n) = ψ h ^ n := by
  induction n with
  | zero =>
    have := HodgeTateWeightSums.hom_of hr (one_mem _) (one_mem _)
    rw [one_mul] at this
    simpa using (mul_eq_left.1 this.symm)
  | succ n ih => rw [pow_succ, HodgeTateWeightSums.hom_of hr (pow_mem hh n) hh, ih, pow_succ]

theorem exp_ex {K : Fld} {ψ : G → (Ol p)ˣ} (hr : IsRep (Gal K) (PolarisedDeformation.c1 ψ)) (hf : (ψ '' DeRhamReciprocity.CyclotomicTowerGalois p K).Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ h ∈ DeRhamReciprocity.CyclotomicTowerGalois p K, ψ h ^ m = 1 := by
  have fo : ∀ s ∈ hf.toFinset, IsOfFinOrder s := fun s hs => by
    obtain ⟨h, hh, rfl⟩ := hf.mem_toFinset.1 hs
    obtain ⟨a, b, hab, e⟩ := hf.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => ψ h ^ n)
      fun n => (⟨h ^ n, inf_pow hh n, psi_pow hr hh.1 n⟩ : ψ h ^ n ∈ ψ '' DeRhamReciprocity.CyclotomicTowerGalois p K)
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, by omega, ?_⟩
    have e' : ψ h ^ a * ψ h ^ (b - a) = ψ h ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one]; exact e.symm
    exact mul_left_cancel e'
  refine ⟨∏ s ∈ hf.toFinset, orderOf s, Finset.prod_pos fun s hs => (fo s hs).orderOf_pos, fun h hh => ?_⟩
  have hs : ψ h ∈ hf.toFinset := hf.mem_toFinset.2 ⟨h, hh, rfl⟩
  exact orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ hs)

theorem fac_ex {K : Fld} {ψ : G → (Ol p)ˣ} (hr : IsRep (Gal K) (PolarisedDeformation.c1 ψ)) {m : ℕ}
    (hm : ∀ h ∈ DeRhamReciprocity.CyclotomicTowerGalois p K, ψ h ^ m = 1) : ∃ F : Ql p → (Ol p)ˣ, ∀ g ∈ Gal K, ψ g ^ m = F (eps p g) := by
  refine ⟨fun y => if hy : ∃ g ∈ Gal K, eps p g = y then ψ hy.choose ^ m else 1, fun g hg => ?_⟩
  have hy : ∃ g' ∈ Gal K, eps p g' = eps p g := ⟨g, hg, rfl⟩
  simp only [dif_pos hy]
  obtain ⟨h1, h2⟩ := hy.choose_spec
  generalize hy.choose = g' at h1 h2 ⊢
  have hI : g'⁻¹ * g ∈ DeRhamReciprocity.CyclotomicTowerGalois p K := ⟨mul_mem (inv_mem h1) hg, by
    rw [eps_mul, ← h2, ← eps_mul, inv_mul_cancel, eps_one]⟩
  have e := HodgeTateWeightSums.hom_of hr h1 hI.1
  rw [mul_inv_cancel_left] at e
  rw [e, mul_pow, hm _ hI, mul_one]

def CyclotomicFiniteImageWeightConstant : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (ψ : G → (Ol p)ˣ) (a : (Qb →+* Ql p) → ℤ),
  FiniteDimensional ℚ K → IsRep (Gal K) (PolarisedDeformation.c1 ψ) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 p K P (PolarisedDeformation.c1 ψ) (fun j => {a j})) →
  (ψ '' DeRhamReciprocity.CyclotomicTowerGalois p K).Finite → ∀ j j', a j = a j'

theorem finiteImageWeightConstant_of_sen (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hS : SenCyclotomicWeightConstant) : CyclotomicFiniteImageWeightConstant := by
  intro p _ K ψ a fK hr hd hf j j'
  obtain ⟨m, hm0, hm⟩ := exp_ex hr hf
  obtain ⟨F, hF⟩ := fac_ex hr hm
  have dm : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      PadicHodge.deRhamWithHodgeTateWeights 1 p K P (PolarisedDeformation.c1 fun g => ψ g ^ m) (fun j => {(m : ℤ) * a j}) := fun P hP hp => by
    have := DeRhamCharacterConjugates.deRham_prod_characters (hL p) ⟨fK, hP, hp⟩ (χ := fun _ => ψ) (b := fun _ => a) (fun _ => hd P hP hp) m
    simpa [Finset.prod_const, Finset.sum_const] using this
  let f : PadicHodge.Qp p → (PadicHodge.Qp p)ˣ := fun y => Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (F y)
  have loc : ∀ j : Qb →+* Ql p, ∃ H : Subgroup (PadicHodge.Γ p), PadicHodge.DeR H (PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) ∧
      PadicHodge.HasHT H (PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) 1 {(m : ℤ) * a j} := fun j => by
    obtain ⟨P, hj⟩ := PadicHodge.exists_P j
    have d := dm P (PadicHodge.Ind.max hj) (LarsenPink.Ind.mem hj)
    refine ⟨PadicHodge.localGaloisComap j K P, ?_⟩
    have r := PadicHodge.local_properties_restrict_iso (hL p) (LarsenPink.isOpen_localGaloisSubgroup hj K) le_rfl (ρ := PadicHodge.localPullbackRep j (PolarisedDeformation.c1 fun g => ψ g ^ m))
      (ρ' := PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) (X := 1) fun γ hγ => by
        have e1 : ψ (PadicHodge.res j γ) ^ m = F (PadicHodge.epsL γ : PadicHodge.Qp p) := by rw [hF _ hγ.2, PadicHodge.eps_res]
        simp only [one_mul, inv_one, mul_one]
        ext x y
        obtain rfl : x = y := Subsingleton.elim x y
        fin_cases x
        simp only [PadicHodge.localPullbackRep, gen, PolarisedDeformation.c1, TensorProductLifting.dg, e1]
        simp [f, PadicHodge.dgL]
    exact ⟨r.2.2.1 (d.2 j hj).1, ((r.2.2.2.1 ((hL p).hodgeTateOfDeRham _ _ _ (d.2 j hj).1)).2 _ _).1 (d.2 j hj).2⟩
  obtain ⟨H, h1, h2⟩ := loc j
  obtain ⟨H', h1', h2'⟩ := loc j'
  have e := hS p f H H' _ _ h1 h2 h1' h2'
  exact mul_left_cancel₀ (by exact_mod_cast hm0.ne') e

end SenCharacterFiniteImage
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility
theorem chInf_of (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hW : SenCharacterFiniteImage.CyclotomicFiniteImageWeightConstant) : T.CharacterRatioInfiniteImage := by
  intro p _ L M'' N' θ aθ o g s s' _ fM fN le hG hr hθ hg hs hs' ⟨j0, hj0⟩ hfin
  have fK : FiniteDimensional ℚ (M'' ⊔ N' : Fld) := by
    have := fM; have := fN; infer_instance
  have hc : ∀ t, (fun t => g ^ t * s) t ∈ Gal L := fun t => mul_mem (pow_mem hg t) hs
  have hc' : ∀ t, (fun t => g ^ t * s') t ∈ Gal L := fun t => mul_mem (pow_mem hg t) hs'
  have hθ' : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.deRhamWithHodgeTateWeights 1 p M'' Q (PolarisedDeformation.c1 θ) (fun j => {aθ j}) :=
    fun Q hQ hp => (hθ Q hQ hp).2
  have d := fun P (hP : Ideal.IsMaximal P) hp =>
    DeRhamCharacterConjugates.deRham_character_ratio (hL p) fM fK le_sup_left hG hθ' hc hc' (o := o) (P := P) hP hp
  have rep := ConjugateCharacterRep.isRep_psi le_sup_left hG hr hc hc' (o := o) (K := M'' ⊔ N')
  have k := hW p _ _ _ fK rep d hfin
  have z := HodgeTateWeightSums.w_zero fM hG (HodgeTateWeightSums.wt_inv (hL p) fM hr hθ') hc hc' (o := o)
    (fun j j' => by simpa [HodgeTateWeightSums.orbitWeightSum] using k j j') j0
  exact hj0 (by simpa [HodgeTateWeightSums.orbitWeightSum] using sub_eq_zero.1 z)

theorem chInf (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hS : SenCharacterFiniteImage.SenCyclotomicWeightConstant) : T.CharacterRatioInfiniteImage :=
  chInf_of hL (SenCharacterFiniteImage.finiteImageWeightConstant_of_sen hL hS)
end SemistableCompatibility
end
end
section

namespace SemistableCompatibility.SenCharacterInfiniteImage
theorem senCyclotomicWeightConstant_of_lawL (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) : SenCharacterFiniteImage.SenCyclotomicWeightConstant := by
  intro p _ f H H' x x' h1 h2 h3 h4
  have ho : IsOpen ((H ⊓ H' : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := h1.1.1.inter h3.1.1
  have a := (((hL p).res 1 H (H ⊓ H') _ (PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) 1 1 ho
    (fun g hg => by simpa using hg.1) (fun g _ => by simp)).2.2.2.1 ((hL p).hodgeTateOfDeRham 1 H _ h1)).2 1 {x}
  have b := (((hL p).res 1 H' (H ⊓ H') _ (PadicHodge.c1 fun g => f (PadicHodge.epsL g : PadicHodge.Qp p)) 1 1 ho
    (fun g hg => by simpa using hg.2) (fun g _ => by simp)).2.2.2.1 ((hL p).hodgeTateOfDeRham 1 H' _ h3)).2 1 {x'}
  rw [mul_one] at a b
  have e : ({x} : Multiset ℤ) = {x'} := Multiset.ext.2 fun i => (a.1 h2 i).trans (b.1 h4 i).symm
  exact Multiset.singleton_inj.1 e
theorem chInf' (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) : T.CharacterRatioInfiniteImage := chInf hL (senCyclotomicWeightConstant_of_lawL hL)
end SemistableCompatibility.SenCharacterInfiniteImage
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace SemistableCompatibility.CycleProductMonomials
open DeRhamReciprocity.F.SymPowerTensorMap DeRhamReciprocity.F.SymPowerTensorMap.SeparableDiagonalPoint DeRhamReciprocity.F.FreePermutationCycles DeRhamReciprocity.F.BlockMonomialMatrix

theorem gen_mono {F σ J : Type} [Field F] [Infinite F] [Fintype σ] [Fintype J] (K : J → F) (hK : ∀ j, K j ≠ 0)
    (x : J → σ → ℕ) : ∃ l : σ → F, (∀ a, l a ≠ 0) ∧
      ∀ j j', x j ≠ x j' → K j * ∏ a, l a ^ x j a ≠ K j' * ∏ a, l a ^ x j' a := by
  let q : J → MvPolynomial σ F := fun j => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (x j)) (K j)
  have hq : ∀ j (l : σ → F), MvPolynomial.eval l (q j) = K j * ∏ a, l a ^ x j a := by
    intro j l
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp
  have hne : ∀ j j', x j ≠ x j' → q j - q j' ≠ 0 := by
    intro j j' hx h
    have hm : Finsupp.equivFunOnFinite.symm (x j') ≠ Finsupp.equivFunOnFinite.symm (x j) :=
      fun h' => hx (Finsupp.equivFunOnFinite.symm.injective h').symm
    have := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (x j))) h
    rw [CompatibilityTheory.MvPolynomial.coeff_sub, CompatibilityTheory.MvPolynomial.coeff_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl,
      if_neg hm, sub_zero, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    exact hK j this
  set P : MvPolynomial σ F := (∏ t, MvPolynomial.X t) *
    ∏ p ∈ Finset.univ.filter (fun p : J × J => x p.1 ≠ x p.2), (q p.1 - q p.2) with hP
  have hP0 : P ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun t _ => MvPolynomial.X_ne_zero t
    · exact Finset.prod_ne_zero_iff.mpr fun p hp => hne _ _ (Finset.mem_filter.mp hp).2
  obtain ⟨l, hl⟩ : ∃ l : σ → F, MvPolynomial.eval l P ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hP0 (MvPolynomial.funext fun y => by rw [h y, map_zero])
  simp only [hP, map_mul, map_prod, MvPolynomial.eval_X, map_sub] at hl
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hl
  refine ⟨l, fun t => Finset.prod_ne_zero_iff.mp h1 t (Finset.mem_univ t), fun j j' hx h => ?_⟩
  have := Finset.prod_ne_zero_iff.mp h2 (j, j') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  rw [hq, hq, h, sub_self] at this
  exact this rfl

def expo {O : Type} {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (ω : O) (u : Fin D)
    (a : O × Fin s) : ℕ := if a.1 = ω then 2 * (k a.2 - (e u a.2).val) else k a.2

theorem eq_of_expo_eq_of_exists_odd {O : Type} {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (hk : ∃ t, ¬ 2 ∣ k t)
    {ω ω' : O} {u u' : Fin D} (h : expo k e ω u = expo k e ω' u') : ω = ω' ∧ u = u' := by
  have hω : ω = ω' := by
    by_contra hn
    obtain ⟨t, ht⟩ := hk
    have := congrFun h (ω, t)
    simp only [expo, if_true, if_neg hn] at this
    omega
  subst hω
  refine ⟨rfl, e.injective (funext fun t => ?_)⟩
  have := congrFun h (ω, t)
  simp only [expo, if_true] at this
  have h1 := (e u t).isLt
  have h2 := (e u' t).isLt
  exact Fin.ext (by omega)

theorem dv_mul_prod_pow_eq {F O : Type} [Field F] [Fintype O] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (l : O × Fin s → F) (hl : ∀ a, l a ≠ 0) (d : Fin s → F) (ω : O) (u : Fin D) :
    dv k e d (fun t => l (ω, t)) u * ∏ a, l a ^ k a.2 = (∏ t, d t ^ (e u t).val) * ∏ a, l a ^ expo k e ω u a := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ω),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ ω), ← mul_assoc, ← mul_assoc]
  congr 1
  · rw [dv, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [SymPowerTensorDiagonal.term_eq _ _ _ _ (Nat.lt_succ_iff.mp (e u t).isLt) (hl _)]
    simp only [expo, if_true]
  · refine Finset.prod_congr rfl fun ω' hω => Finset.prod_congr rfl fun t _ => ?_
    simp only [expo, if_neg (Finset.ne_of_mem_erase hω)]

section cyc
variable {F I : Type} [Field F] {D : ℕ}

theorem list_prod (π : Equiv.Perm I) (P Q : I → Matrix (Fin D) (Fin D) F) (hQP : ∀ i, Q i * P i = 1)
    (δ : I → Fin D → F) (r : I) (n : ℕ) :
    ((List.range n).map fun j => Q ((π ^ j) r) * Matrix.diagonal (δ ((π ^ j) r)) * P (π ((π ^ j) r))).prod =
      Q r * Matrix.diagonal (fun u => ∏ j ∈ Finset.range n, δ ((π ^ j) r) u) * P ((π ^ n) r) := by
  induction n with
  | zero => simp [hQP]
  | succ n ih =>
    have hPQ : P ((π ^ n) r) * Q ((π ^ n) r) = 1 := mul_eq_one_comm.mp (hQP _)
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton, List.prod_singleton,
      pow_succ', Equiv.Perm.mul_apply]
    simp only [Finset.prod_range_succ, ← Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P _), hPQ, Matrix.one_mul]

theorem cycleProduct_charpoly [Fintype I] [DecidableEq I] (π : Equiv.Perm I) (P Q : I → Matrix (Fin D) (Fin D) F)
    (hQP : ∀ i, Q i * P i = 1) (δ : I → Fin D → F) (r : I) :
    (pf π (fun i => Q i * Matrix.diagonal (δ i) * P (π i)) r 0).charpoly =
      ∏ u, (X - C (∏ j ∈ Finset.range (orderOf π), δ ((π ^ j) r) u)) := by
  have hPQ : P r * Q r = 1 := mul_eq_one_comm.mp (hQP _)
  unfold pf
  simp only [zero_add, Nat.sub_zero]
  rw [list_prod π P Q hQP δ r, pow_orderOf_eq_one, Equiv.Perm.one_apply, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.charpoly_diagonal]

theorem cyc_apply (π : Equiv.Perm I) (f : I → F) (hf : ∀ i, f i ≠ 0) {n : ℕ} (hn : π ^ n = 1) (r : I) :
    ∏ j ∈ Finset.range n, f ((π ^ j) (π r)) = ∏ j ∈ Finset.range n, f ((π ^ j) r) := by
  have h1 := Finset.prod_range_succ (fun j => f ((π ^ j) r)) n
  have h2 := Finset.prod_range_succ' (fun j => f ((π ^ j) r)) n
  rw [hn, Equiv.Perm.one_apply] at h1
  simp only [pow_succ, Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at h2
  exact mul_right_cancel₀ (hf r) (h2.symm.trans h1)

theorem cyc_pow (π : Equiv.Perm I) (f : I → F) (hf : ∀ i, f i ≠ 0) {n : ℕ} (hn : π ^ n = 1) (r : I) (q : ℕ) :
    ∏ j ∈ Finset.range n, f ((π ^ j) ((π ^ q) r)) = ∏ j ∈ Finset.range n, f ((π ^ j) r) := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, cyc_apply π f hf hn, ih]

theorem cyc_mul (π : Equiv.Perm I) (f : I → F) {n : ℕ} (hn : π ^ n = 1) (r : I) (q : ℕ) :
    ∏ j ∈ Finset.range (n * q), f ((π ^ j) r) = (∏ j ∈ Finset.range n, f ((π ^ j) r)) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    simp only [pow_add, pow_mul, hn, one_pow, one_mul]

theorem root_iff (E : Fin D → F) (z : F) : (∏ u, (X - C (E u)) : F[X]).IsRoot z ↔ ∃ u, z = E u := by
  simp [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

end cyc

end SemistableCompatibility.CycleProductMonomials
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace SemistableCompatibility
open DeRhamReciprocity.F.SymPowerTensorMap DeRhamReciprocity.F.SymPowerTensorMap.SeparableDiagonalPoint DeRhamReciprocity.F.FreePermutationCycles DeRhamReciprocity.F.BlockMonomialMatrix DeRhamReciprocity.F.BlockMonomialSeparable SemistableCompatibility.CycleProductMonomials

namespace CycleProductEigenvalues

theorem m_pow {I IM : Type} {π : Equiv.Perm I} {πM : Equiv.Perm IM} {mI : I → IM}
    (hm : ∀ i, mI (π i) = πM (mI i)) (j : ℕ) (i : I) : mI ((π ^ j) i) = (πM ^ j) (mI i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hm, ih]

theorem eig {F I IM : Type} [Field F] [Infinite F] [Fintype I] [Fintype IM] {s D o : ℕ} (k : Fin s → ℕ)
    (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (π : Equiv.Perm I) (πM : Equiv.Perm IM) (mI : I → IM) (c : I → F)
    (d : IM → Fin s → F) (hk : ∃ t, ¬ 2 ∣ k t) (ho : π ^ o = 1) (hm : ∀ i, mI (π i) = πM (mI i))
    (hc : ∀ i, c i ≠ 0) (hd : ∀ m t, d m t ≠ 0)
    (hs : ∀ i i', mI i = mI i' → (∀ j : ℕ, (π ^ j) i ≠ i') →
      ∏ j ∈ Finset.range o, c ((π ^ j) i) ≠ ∏ j ∈ Finset.range o, c ((π ^ j) i')) :
    ∃ l : IM → Fin s → F, (∀ m t, l m t ≠ 0) ∧ ∀ i u i' u', (¬ π.SameCycle i i' ∨ u ≠ u') →
      ∏ j ∈ Finset.range (orderOf π), c ((π ^ j) i) * dv k eZ (d (mI ((π ^ j) i))) (l (mI ((π ^ j) i))) u ≠
      ∏ j ∈ Finset.range (orderOf π), c ((π ^ j) i') * dv k eZ (d (mI ((π ^ j) i'))) (l (mI ((π ^ j) i'))) u' := by
  let _ : Fintype (Orb πM) := Fintype.ofFinite _
  have hn : π ^ orderOf π = 1 := pow_orderOf_eq_one π
  have hn0 : 0 < orderOf π := orderOf_pos π
  obtain ⟨q, rfl⟩ : orderOf π ∣ o := orderOf_dvd_of_pow_eq_one ho
  generalize orderOf π = n at hn hn0 hs ⊢
  let cl : IM → Orb πM := fun m => Quotient.mk _ m
  have hcl : ∀ (j : ℕ) i, cl (mI ((π ^ j) i)) = cl (mI i) := fun j i => by
    rw [m_pow hm]
    exact Quotient.sound (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl πM _))
  let g : Fin D → I → F := fun u i => ∏ t, d (mI i) t ^ (eZ u t).val
  have hg : ∀ u i, g u i ≠ 0 := fun u i => Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (hd _ t)
  let K : I × Fin D → F := fun p =>
    (∏ j ∈ Finset.range n, c ((π ^ j) p.1)) * ∏ j ∈ Finset.range n, g p.2 ((π ^ j) p.1)
  have hK : ∀ p, K p ≠ 0 := fun p => mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hc _)
    (Finset.prod_ne_zero_iff.mpr fun j _ => hg _ _)
  obtain ⟨l, hl, hgen⟩ := gen_mono K hK (fun p a => expo k eZ (cl (mI p.1)) p.2 a * n)
  refine ⟨fun m t => l (cl m, t), fun m t => hl _, fun i u i' u' hne h => ?_⟩
  have key : ∀ i u, (∏ j ∈ Finset.range n,
      c ((π ^ j) i) * dv k eZ (d (mI ((π ^ j) i))) (fun t => l (cl (mI ((π ^ j) i)), t)) u) *
      (∏ a, l a ^ k a.2) ^ n = K (i, u) * ∏ a, l a ^ (expo k eZ (cl (mI i)) u a * n) := by
    intro i u
    simp only [pow_mul, Finset.prod_pow, K]
    rw [← Finset.card_range n, ← Finset.prod_const, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_assoc, dv_mul_prod_pow_eq k eZ l hl, hcl, mul_assoc]
  have h2 : K (i, u) * ∏ a, l a ^ (expo k eZ (cl (mI i)) u a * n) =
      K (i', u') * ∏ a, l a ^ (expo k eZ (cl (mI i')) u' a * n) := by
    rw [← key, ← key, h]
  by_cases hx : expo k eZ (cl (mI i)) u = expo k eZ (cl (mI i')) u'
  · obtain ⟨hω, rfl⟩ := eq_of_expo_eq_of_exists_odd k eZ hk hx
    have hns : ¬ π.SameCycle i i' := hne.resolve_right (fun h' => h' rfl)
    have hsc : πM.SameCycle (mI i) (mI i') := Quotient.exact hω
    obtain ⟨r, -, hr⟩ := hsc.exists_pow_eq'
    rw [← m_pow hm] at hr
    have h3 : K (i, u) = K (i', u) := by
      rw [hω] at h2
      exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hl a)) h2
    have h4 : ∏ j ∈ Finset.range n, g u ((π ^ j) i) = ∏ j ∈ Finset.range n, g u ((π ^ j) i') := by
      rw [← cyc_pow π (g u) (hg u) hn i r]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [g]
      rw [m_pow hm j, hr, ← m_pow hm j]
    simp only [K] at h3
    rw [h4] at h3
    have h5 := mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hg u _) h3
    refine hs ((π ^ r) i) i' hr (fun j hj => hns ?_) ?_
    · rw [← hj]
      exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl π _))
    · rw [cyc_mul π c hn, cyc_mul π c hn, cyc_pow π c hc hn, h5]
  · refine hgen (i, u) (i', u') (fun h' => hx (funext fun a => ?_)) h2
    exact Nat.eq_of_mul_eq_mul_right hn0 (congrFun h' a)

end CycleProductEigenvalues

theorem regM2_holds : SemistableCompatibility.T.BlockMonomialSharedTwistRegularity := by
  intro _ F _ _ _ I IM _ _ _ s D N o k eZ e π πM mI c P Q w Φ hk hπ _ ho hm hQP hc hw hs
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨l, hl, hE⟩ := CycleProductEigenvalues.eig k eZ π πM mI c (fun m t => (w m t).det) hk ho hm hc hw hs
  let z : IM → Fin s → Matrix (Fin 2) (Fin 2) F := fun m t =>
    (w (πM.symm m) t)⁻¹ * Matrix.diagonal ![l (πM.symm m) t, (w (πM.symm m) t).det / l (πM.symm m) t]
  let δ : I → Fin D → F := fun i u => c i * dv k eZ (fun t => (w (mI i) t).det) (l (mI i)) u
  have hδ : ∀ i u, δ i u ≠ 0 := fun i u => mul_ne_zero (hc i) (Finset.prod_ne_zero_iff.mpr fun t _ =>
    mul_ne_zero (pow_ne_zero _ (hl _ _)) (pow_ne_zero _ (div_ne_zero (hw _ _) (hl _ _))))
  have hA : ∀ i, c i • (Q i * Φ (w (mI i) * z (mI (π i))) * P (π i)) =
      Q i * Matrix.diagonal (δ i) * P (π i) := by
    intro i
    have hyz : w (mI i) * z (mI (π i)) =
        fun t => Matrix.diagonal ![l (mI i) t, (w (mI i) t).det / l (mI i) t] := by
      funext t
      simp only [z, hm, Equiv.symm_apply_apply]
      exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hw _ t))
    have hΦ : Φ = phi k eZ := rfl
    rw [hyz, hΦ, SymPowerTensorDiagonal.phi_diag, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  refine ⟨z, fun m t => ?_, ?_⟩
  · simp only [z]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_diagonal, Fin.prod_univ_two, Ring.inverse_eq_inv']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hw (πM.symm m) t, hl (πM.symm m) t]
  · have key := separable_charpoly_bm (F := F) hπ (fun i => Q i * Matrix.diagonal (δ i) * P (π i))
      (fun ω => by
        rw [cycleProduct_charpoly π P Q hQP, root_iff]
        refine ⟨Polynomial.separable_prod_X_sub_C_iff.mpr fun u u' h => ?_, ?_⟩
        · by_contra hu
          exact hE ω.out u ω.out u' (Or.inr hu) h
        · rintro ⟨u, hu⟩
          exact Finset.prod_ne_zero_iff.mpr (fun j _ => hδ _ u) hu.symm)
      (fun ω ω' hne y => by
        rw [cycleProduct_charpoly π P Q hQP, cycleProduct_charpoly π P Q hQP, root_iff, root_iff]
        rintro ⟨u, hu⟩ ⟨u', hu'⟩
        refine hE ω.out u ω'.out u' (Or.inl fun h => hne ?_) (hu.symm.trans hu')
        rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
        exact Quotient.sound h)
    rw [← Matrix.charpoly_reindex e.symm] at key
    refine (congrArg (fun M => (Matrix.reindex e.symm e.symm M).charpoly.Separable) ?_).mpr key
    funext u v
    simp only [bm]
    split_ifs with h
    · rw [← h, hA]
    · rfl

end SemistableCompatibility

end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge IsDedekindDomain NumberField

noncomputable section
namespace SemistableCompatibility.ExactResidueDegree
variable {p : ℕ} [Fact p.Prime]
open SemistableCompatibility.EmbeddingRestrictionAgreement SemistableCompatibility.CrystallineCharacterHodgeTate

theorem exists_residueDegree_locH (hR : EichlerShimuraIwahori.RDw) {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} {j : Qb →+* Ql p}
    (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hj : Ind j P) : ∃ f, 0 < f ∧ SemistableCompatibility.ExD (localGaloisComap j K P) f := by
  have : NumberField K := ⟨⟩
  have := hP.isPrime
  have hpr : (P.comap (algebraMap (𝓞 K) Zb)).IsPrime := Ideal.comap_isPrime _ _
  have hne : P.comap (algebraMap (𝓞 K) Zb) ≠ ⊥ := fun h => by
    have : ((p : ℕ) : 𝓞 K) ∈ P.comap (algebraMap (𝓞 K) Zb) := by
      rw [Ideal.mem_comap, map_natCast]; exact hp
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero this
  let w : HeightOneSpectrum (𝓞 K) := ⟨_, hpr, hne⟩
  let v : UnitarySimilitudeShimura.Over K w := ⟨P, hP, rfl⟩
  obtain ⟨⟨f, hf⟩, h⟩ := hR p K w v hp
  obtain ⟨h1, -⟩ := h j hj f hf
  exact ⟨f, h1.1, NonPolarizableAndCovers.FiniteFieldPolynomialRoots.exD v hj hf h1⟩

end SemistableCompatibility.ExactResidueDegree

namespace SemistableCompatibility
theorem lubinTateCharacter_of_theta_deRham : ∀ (p : ℕ) [Fact p.Prime], T.Theta p → EichlerShimuraIwahori.RDw → T.ExistsCrystallineCharacter p := by
  intro p _ hTh hR K P j hK hP hp hj
  obtain ⟨f, hf, hD⟩ := ExactResidueDegree.exists_residueDegree_locH (K := K) hR hP hp hj
  have ho := ((trans p).op P j K hj hK).1
  have hT := fun γ₀ => hTh (localGaloisComap j K P) f γ₀ ho hD hf
  choose dd hdd0 hdd using hT
  have : NumberField K := ⟨⟩
  have : Fintype (K →+* Qp p) := Fintype.ofFinite _
  obtain ⟨d, hd, h⟩ := CrystallineCharacterHodgeTate.build ho (EmbeddingRestrictionAgreement.twistedEmbedding₂ j K) (fun γ γ' => EmbeddingRestrictionAgreement.sameOn_iff hj) dd hdd0
    (fun γ₀ M hM => by
      obtain ⟨θ, κ, E, -, hc, -, hh, -⟩ := hdd γ₀ M hM
      exact ⟨θ, hc, hh⟩)
  refine ⟨d, by exact_mod_cast hd, fun δ hδ hdv => ?_⟩
  obtain ⟨δc, hc, hh⟩ := h δ (fun γ γ' e => by
    have := (EmbeddingRestrictionAgreement.twistedEmbedding_eq_iff hj).1 e
    rw [← hδ γ _ this, mul_inv_cancel_left]) hdv
  exact ⟨δc, hc, EichlerShimuraIwahori.RankOneSlopeNorm.integralLocal_rankOne hc.1, hh⟩
end SemistableCompatibility
end
end
section

namespace SemistableCompatibility.FiltrationSemistableHyp
open DeRhamReciprocity DeRhamReciprocity.F
theorem hyp (hI : RankTwoBlockExtension) (hG : NonPolarizableAndCovers.GeoPol2) : InducedTensorData.Hyp :=
  ⟨LocalGlobalFieldsAssembly.filPre_of_yStep hI, symmetricPowerTensor_rep_exists, polP_closed, tnL_holds,
    fun p _ => ⟨PhiModuleTheory.P.crystalline_character_sums_potentially_connected p, PadicHodge.localPotDiagonalizable_of_EG p (BreuilKisin.eg p), relCl_holds (PadicHodge.local_admissibility_laws p)⟩, filCore_holds, hI, exists_cyclotomic_subfield_of_degree,
    ellipticCurveWithReduction_holds, w2S, jd0, jointDensityByDimension_holds, frattini_avoidFieldKeepsJointImage_holds, avoidFieldsAndWitnesses_holds, inductionTransfer_holds, AutomorphicTransferProperties.trA.1, AutomorphicTransferProperties.trA.2.1, AutomorphicTransferProperties.trA.2.2.1, chrX, algebraicCharactersSplitOverP_holds,
    kFl, DeRhamReciprocity.N.crEx_two_of hG crBox jd0 jointDensityByDimension_holds, locZ, jTa_holds, RegularReciprocity.irrFil RegularReciprocity.basic RegularReciprocity.hodge, galoisNotionsComparison_holds, potentiallyCrystallineLaws_holds⟩
theorem relL3_holds (p : ℕ) [Fact p.Prime] : T.RelationConjugationSumLaws p := relL3_of_relL (A.lawN p) (A.weilDeligneLaws_holds p) (PadicHodge.local_admissibility_laws p) (Main0.relL p)
theorem locRel2' (p : ℕ) [Fact p.Prime] (hS : T.SemistableLinkPotentiallyDiagonalizable p) : T.LocRel2 p :=
  locRel2 hS (Main0.relL p) (Main0.relL2 p) (relL3_holds p) (PhiModuleTheory.P.crystalline_character_sums_potentially_connected p) (A.lawN p) (A.weilDeligneLaws_holds p) (PadicHodge.local_admissibility_laws p)
    (Main0.locS p).2.2.2.2.1
theorem filCore2 (hC : T.CharacterRatioInfiniteImage) (hR : T.BlockMonomialSharedTwistRegularity) (hI : T.CoIrr2) : T.FilCore2 :=
  fillerCore_of_parts hC jd0 jointDensityByDimension_holds jointDensityConjugation_holds cjL_holds separable_charpoly_symProduct_holds regM_holds spanD_holds symA_holds
    (blockProductAutomorphy_holds AutomorphicTransferProperties.trA.2.1 symmetricPowerTransfer_holds symA_holds) polP_closed genericityFromPurity_holds
    jTa_holds inductionTransfer_holds (coReg2_of hR) hI
theorem hyp2 (hI : RankTwoBlockExtension) (hG : NonPolarizableAndCovers.GeoPol2) (hS : ∀ (p : ℕ) [Fact p.Prime], T.SemistableLinkPotentiallyDiagonalizable p) (hF : T.StF)
    (hM : T.SphericalCrystallinePure) (hW : T.ExistsGridWeights) (hB : T.DecompositionTowerExists) (hY : T.CycUp)
    (hL : ∀ (p : ℕ) [Fact p.Prime], T.ExistsCrystallineCharacter p) : T.SemistableTensorInductionHypotheses where
  rd := hyp hI hG
  mono := fun p _ => (Main0.locS p).2.2.2.2.2.2
  localRelationLaws := fun p _ => ⟨locRel2' p (hS p), relL3_holds p⟩
  locs := Main0.locS
  steinbergBlocks₂ := hF
  steinbergConj := steinbergConjugateBaseChange_of_hypotheses sharedTransferHypotheses_holds
  separation₂ := sepL jd0 jointDensityByDimension_holds Main0.locS fun p _ => ⟨PadicHodge.local_admissibility_laws p, PadicHodge.weilDeligneProperties_holds p, PadicHodge.trans p⟩
  polarisationQ := polQ
  cjx := cjX_of sharedTransferHypotheses_holds
  tow := AutomorphyLifting.tw
  jordanType_symmetricPower_tensor := InducedTensorStatements₂.jordanTypeSymmetricPowerTensor_holds
  jordanType_tensorInduced := InducedTensorStatements₂.jordanTypeTensorInduced_holds
  tensorInduced_polarised := TensorInducedUnramified.tensorInducedPolarisedOfGalois_holds₂
  n0 := existsSemistableExtension_holds
  steinbergSizeCount₂ := tyCnt
  fieldExists := fldX CyclicStepExtension.fStep_holds
  gridWeights := hW
  bc4 := hB
  relationTransport := relTr
  steinbergUnramifiedPure := stOffBc sharedTransferHypotheses_holds gal0E IrreducibleBigImage.irrBig_holds
  bigImageAscent := bigUpG jd0 jointDensityByDimension_holds
  purityAscent₂ := BigImagePurityAscent.purityAscends_holds
  irreducibleBig := IrreducibleBigImage.irrBig_holds
  matX_holds := hM
  crystallineExactWeights₂ := DeRhamReciprocity.N.crEx_two_of hG crBox jd0 jointDensityByDimension_holds
  lawL_holds := fun p _ => PadicHodge.local_admissibility_laws p
  lawW_holds := fun p _ => PadicHodge.weilDeligneProperties_holds p
  chp := chPure
  trans := fun p _ => PadicHodge.trans p
  cycup := hY
  embN_holds := embN
  crystallineCharacter := hL
theorem filSt_of (h2 : T.SteinbergBlockStep) (h4 : T.TowerBaseChangeStep) (h5 : T.WeightsAndCharactersStep) (hc : T.FilCore2) (H : T.SemistableTensorInductionHypotheses) : T.FilSt :=
  T.filSOf_holds sharedTransferHypotheses_holds symP_holds geoDr (wPolDr (tyPolH Main0.locS fun p _ => PadicHodge.local_admissibility_laws p))
    (wExtDr (tyExtH Main0.locS fun p _ => PadicHodge.local_admissibility_laws p)) (T.semistableFiller_assembly fh1 h2 h4 h5) fs6 hc jTa_holds spanD_holds H
end SemistableCompatibility.FiltrationSemistableHyp
end
section

namespace SemistableCompatibility.FiltrationLubinTateAssembly
open DeRhamReciprocity DeRhamReciprocity.F
theorem filCore2 : T.FilCore2 := FiltrationSemistableHyp.filCore2 (SenCharacterInfiniteImage.chInf' fun p _ => PadicHodge.local_admissibility_laws p) regM2_holds coIrr2
theorem decompositionTowerExists_holds : T.DecompositionTowerExists := decompositionTowerExists_of_local_laws kFl frattini_avoidFieldKeepsJointImage_holds jd0 jointDensityByDimension_holds IrreducibleBigImage.irrBig_holds fun p _ => PadicHodge.local_admissibility_laws p
theorem lubinTateCharacter_holds (p : ℕ) [Fact p.Prime] : T.ExistsCrystallineCharacter p := lubinTateCharacter_of_theta_deRham p theta_holds EichlerShimuraIwahori.rDw
theorem filSt_of (h4 : T.GlobalHalfStatement) (h5 : T.WeightsAndCharactersStep) (hW : T.ExistsGridWeights) (hI : RankTwoBlockExtension) (hG : NonPolarizableAndCovers.GeoPol2)
    (hS : ∀ (p : ℕ) [Fact p.Prime], T.SemistableLinkPotentiallyDiagonalizable p) (hF : T.StF) (hM : T.SphericalCrystallinePure) : T.FilSt :=
  FiltrationSemistableHyp.filSt_of fh2 (T.towerBaseChangeStep_of_halves h4 localHalfStatement_holds) h5 filCore2
    (FiltrationSemistableHyp.hyp2 hI hG hS hF hM hW decompositionTowerExists_holds (GaloisSupCyclotomic.cycUp_of frattini_avoidFieldKeepsJointImage_holds) lubinTateCharacter_holds)
end SemistableCompatibility.FiltrationLubinTateAssembly
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace EmbeddingLabelOrder
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible PositiveEmbeddingWeights NegativeEmbeddingWeights MultisetSumWeights GridWeightNodup

theorem cc_back {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) :
    (j.comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp (cconj : Qb →+* Qb) = j := by
  rw [comp_mul, inv_mul_cancel, comp_one]

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem eq_of_numberedEmbedding_eq {P P' : Ideal Zb} (h1 : isPositivePlaceOverP d P) (h2 : isPositivePlaceOverP d P') {t t' : Fin (2 + cosetCard d ^ 3)}
    (h : numberedEmbedding d (orbitRepIdeal d.L P) t = numberedEmbedding d (orbitRepIdeal d.L P') t') : t = t' := by
  have hR := orbitRepIdeal_isMaximal_and_mem d.L h1.1 h1.2.1; have hR' := orbitRepIdeal_isMaximal_and_mem d.L h2.1 h2.2.1
  have i1 := numberedEmbedding_induces d hR.1 hR.2 t; have i2 := numberedEmbedding_induces d hR'.1 hR'.2 t'
  rw [h] at i1
  have e := ind_unique i1 i2
  rw [e] at h
  exact numberedEmbedding_inj d hR'.1 hR'.2 h

theorem not_isSecondClusterEmbedding_zero {P : Ideal Zb} (h1 : isPositivePlaceOverP d P) : ¬ isSecondClusterEmbedding d (numberedEmbedding d (orbitRepIdeal d.L P) 0) := by
  rintro ⟨P', h2, e⟩
  have := congrArg Fin.val (eq_of_numberedEmbedding_eq d h1 h2 e)
  simp at this; omega

theorem isSecondClusterEmbedding_one {P : Ideal Zb} (h1 : isPositivePlaceOverP d P) : isSecondClusterEmbedding d (numberedEmbedding d (orbitRepIdeal d.L P) 1) := ⟨P, h1, rfl⟩

theorem not_isTripleEmbedding_of_lt_two {P : Ideal Zb} (h1 : isPositivePlaceOverP d P) {t : Fin (2 + cosetCard d ^ 3)} (ht : t.val < 2)
    (T : TopPlaceIndex d × TopPlaceIndex d × TopPlaceIndex d) : ¬ isTripleEmbedding d (numberedEmbedding d (orbitRepIdeal d.L P) t) T := by
  rintro ⟨P', h2, e⟩
  have := congrArg Fin.val (eq_of_numberedEmbedding_eq d h1 h2 e)
  simp [tpos] at this; omega

theorem special_numberedEmbedding {P : Ideal Zb} (h1 : isPositivePlaceOverP d P) (t : Fin (2 + cosetCard d ^ 3)) : isSpecialEmbedding d (numberedEmbedding d (orbitRepIdeal d.L P) t) :=
  ⟨P, h1, t, rfl⟩

theorem representativeLabel_eq_base {P : Ideal Zb} (h1 : isPositivePlaceOverP d P) {t : Fin (2 + cosetCard d ^ 3)} (ht : t.val < 2) :
    representativeLabel d Gn (numberedEmbedding d (orbitRepIdeal d.L P) t) = base d Gn (numberedEmbedding d (orbitRepIdeal d.L P) t) := by
  funext x; unfold representativeLabel
  rw [dif_neg (fun ⟨T, hT⟩ => not_isTripleEmbedding_of_lt_two d h1 ht T hT)]

theorem exists_positivePlace_specialEmbeddings {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    ∃ Q, isPositivePlaceOverP d Q ∧ ∃ kk ∈ Gal d.L,
      (liesOverChosenPlace d.L P ∧ PadicHodge.Ind ((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)) P ∧
        PadicHodge.Ind ((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)) P) ∨
      (¬ liesOverChosenPlace d.L P ∧ PadicHodge.Ind (((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)) P ∧
        PadicHodge.Ind (((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)) P) := by
  by_cases hq : liesOverChosenPlace d.L P
  · have h1 : isPositivePlaceOverP d P := ⟨hP, hp, hq⟩
    obtain ⟨g, hg, e⟩ := orbitRepIdeal_same d.L P
    have hR := orbitRepIdeal_isMaximal_and_mem d.L hP hp
    refine ⟨P, h1, g⁻¹, inv_mem hg, Or.inl ⟨hq, ?_, ?_⟩⟩
    · have := LarsenPink.Ind.comp (numberedEmbedding_induces d hR.1 hR.2 0) g⁻¹; rwa [inv_inv, ← e] at this
    · have := LarsenPink.Ind.comp (numberedEmbedding_induces d hR.1 hR.2 1) g⁻¹; rwa [inv_inv, ← e] at this
  · have hc := smul_isMaximal_and_prime_mem hP hp cconj⁻¹
    have hq' : liesOverChosenPlace d.L (cconj⁻¹ • P) :=
      (liesOverChosenPlace_smul_iff_not d.fdL.1 (spl_all d hP hp) (spl_all d hc.1 hc.2) (cc_out d).1 (cc_out d).2).2 hq
    have h1 : isPositivePlaceOverP d (cconj⁻¹ • P) := ⟨hc.1, hc.2, hq'⟩
    obtain ⟨g, hg, e⟩ := orbitRepIdeal_same d.L (cconj⁻¹ • P)
    have hR := orbitRepIdeal_isMaximal_and_mem d.L hc.1 hc.2
    refine ⟨cconj⁻¹ • P, h1, g⁻¹, inv_mem hg, Or.inr ⟨hq, ?_, ?_⟩⟩
    · have := LarsenPink.Ind.comp (LarsenPink.Ind.comp (numberedEmbedding_induces d hR.1 hR.2 0) g⁻¹) cconj⁻¹
      rwa [inv_inv, inv_inv, ← e, smul_inv_smul] at this
    · have := LarsenPink.Ind.comp (LarsenPink.Ind.comp (numberedEmbedding_induces d hR.1 hR.2 1) g⁻¹) cconj⁻¹
      rwa [inv_inv, inv_inv, ← e, smul_inv_smul] at this


section vals
variable {Q : Ideal Zb} (hQ : isPositivePlaceOverP d Q) {t : Fin (2 + cosetCard d ^ 3)} {kk : G} (hk : kk ∈ Gal d.L)
include hQ hk

theorem rho_at : embeddingClassRep d ((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)) = numberedEmbedding d (orbitRepIdeal d.L Q) t := by
  rw [rho_comp d _ hk, embeddingClassRep_of_special d (special_numberedEmbedding d hQ t)]
theorem galoisFactorOfEmbedding_comp : galoisFactorOfEmbedding d ((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)) = kk := by
  rw [galoisFactorOfEmbedding_comp₂ d _ hk, galoisFactorOfEmbedding_eq_one_of_rhoC_eq d (embeddingClassRep_of_special d (special_numberedEmbedding d hQ t)), one_mul]

theorem dfun_eq_clusterOffset (hj : embeddingOverChosenPlace d ((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb))) (h : Fin 2) :
    dfun d Gn h ((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)) = clusterOffset d Gn (numberedEmbedding d (orbitRepIdeal d.L Q) t) h := by
  simp only [dfun, if_pos hj, rho_at d hQ hk]

theorem eq_representativeLabel_cosetIndexOf (hj : embeddingOverChosenPlace d ((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb))) (x : TopPlaceIndex d) :
    thetaSecondWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp (productCosetRep d x : Qb →+* Qb)) =
      representativeLabel d Gn (numberedEmbedding d (orbitRepIdeal d.L Q) t) (cosetIndexOf (productCosetRep d) (Gal d.M'') (kk * productCosetRep d x)) := by
  have hxL : productCosetRep d x ∈ Gal d.L := (isRepresentatives_topField d).1 x
  have hp : embeddingOverChosenPlace d (((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp (productCosetRep d x : Qb →+* Qb)) :=
    (embeddingOverChosenPlace_comp_of_mem d hxL).2 hj
  simp only [thetaSecondWeights, if_pos hp, apos, rho_comp d _ hxL, galoisFactorOfEmbedding_comp₂ d _ hxL, rho_at d hQ hk, galoisFactorOfEmbedding_comp d hQ hk]

theorem thetaPrimeWeights_pos (hj : embeddingOverChosenPlace d ((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb))) (z : Fin d.c) :
    thetaPrimeWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp (d.σ' z : Qb →+* Qb)) =
      thetaPrimeLabel d Gn (numberedEmbedding d (orbitRepIdeal d.L Q) t) (cosetIndexOf d.σ' (Gal d.M') (kk * d.σ' z)) := by
  have hzL : d.σ' z ∈ Gal d.L := (isRepresentatives_primedField d).1 z
  have hp : embeddingOverChosenPlace d (((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp (d.σ' z : Qb →+* Qb)) :=
    (embeddingOverChosenPlace_comp_of_mem d hzL).2 hj
  simp only [thetaPrimeWeights, if_pos hp, thetaPrimePositiveWeight, rho_comp d _ hzL, galoisFactorOfEmbedding_comp₂ d _ hzL, rho_at d hQ hk, galoisFactorOfEmbedding_comp d hQ hk]

theorem dfun_eq_neg_clusterOffset_sub (hj : ¬ embeddingOverChosenPlace d (((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)))
    (h : Fin 2) : dfun d Gn h (((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)) =
      -clusterOffset d Gn (numberedEmbedding d (orbitRepIdeal d.L Q) t) h - (((gridLength d - 1) * Gn : ℕ) : ℤ) := by
  simp only [dfun, if_neg hj]; rw [cc_back, rho_at d hQ hk]

theorem representativeLabel_cosetIndexOf_conj (hj : ¬ embeddingOverChosenPlace d (((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)))
    (x : TopPlaceIndex d) :
    thetaSecondWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp (productCosetRep d x : Qb →+* Qb)) =
      thetaSecondWeight d - representativeLabel d Gn (numberedEmbedding d (orbitRepIdeal d.L Q) t) (cosetIndexOf (productCosetRep d) (Gal d.M'') (kk * (cconj⁻¹ * productCosetRep d x * cconj))) := by
  have hxL : productCosetRep d x ∈ Gal d.L := (isRepresentatives_topField d).1 x
  have hg : cconj⁻¹ * productCosetRep d x * cconj ∈ Gal d.L := conj_in d (conj_mem_gal_baseField d) hxL
  have hn : ¬ embeddingOverChosenPlace d ((((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
      (productCosetRep d x : Qb →+* Qb)) := fun h' => hj ((embeddingOverChosenPlace_comp_of_mem d hxL).1 h')
  simp only [thetaSecondWeights, if_neg hn, apos]
  rw [comp_cc, cc_back, rho_comp d _ hg, galoisFactorOfEmbedding_comp₂ d _ hg, rho_at d hQ hk, galoisFactorOfEmbedding_comp d hQ hk]

theorem thetaPrimeWeights_neg (hj : ¬ embeddingOverChosenPlace d (((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)))
    (z : Fin d.c) :
    thetaPrimeWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp (d.σ' z : Qb →+* Qb)) =
      (AutomorphyLifting.E.hf (n * d.c) - e) - thetaPrimeLabel d Gn (numberedEmbedding d (orbitRepIdeal d.L Q) t) (cosetIndexOf d.σ' (Gal d.M') (kk * (cconj⁻¹ * d.σ' z * cconj))) := by
  have hzL : d.σ' z ∈ Gal d.L := (isRepresentatives_primedField d).1 z
  have hg : cconj⁻¹ * d.σ' z * cconj ∈ Gal d.L := conj_in d (conj_mem_gal_baseField d) hzL
  have hn : ¬ embeddingOverChosenPlace d ((((numberedEmbedding d (orbitRepIdeal d.L Q) t).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
      (d.σ' z : Qb →+* Qb)) := fun h' => hj ((embeddingOverChosenPlace_comp_of_mem d hzL).1 h')
  simp only [thetaPrimeWeights, if_neg hn, thetaPrimePositiveWeight]
  rw [comp_cc, cc_back, rho_comp d _ hg, galoisFactorOfEmbedding_comp₂ d _ hg, rho_at d hQ hk, galoisFactorOfEmbedding_comp d hQ hk]
end vals

theorem gridSumEnumeration_bounds (hμ : DworkFamily.IsRegularHodgeTate n μ) (r0 : Qb →+* Ql p) (q : Fin (half d)) :
    -|weightMultisetBound d| ≤ gridSumEnumeration d Gn r0 q ∧ gridSumEnumeration d Gn r0 q ≤ |weightMultisetBound d| + (((gridLength d - 1) * Gn : ℕ) : ℤ) := by
  have h := Multiset.mem_map_of_mem (gridSumEnumeration d Gn r0) (show q ∈ (Finset.univ : Finset (Fin (half d))).val from Finset.mem_univ q)
  rw [gridSumEnumeration_spec d Gn hμ] at h
  obtain ⟨a, ha, c, hc, e1⟩ := mem_sumset_iff₂.1 h
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hc
  rw [Multiset.mem_range] at hk
  have h1 := (abs_weight_le_bound d r0).1 a ha
  have h2 : ((k * Gn : ℕ) : ℤ) ≤ (((gridLength d - 1) * Gn : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  have h3 : (0 : ℤ) ≤ ((k * Gn : ℕ) : ℤ) := by positivity
  rw [e1]; constructor <;> linarith [le_abs_self a, neg_abs_le a]


theorem grid_gap : (((gridLength d - 1) * Gn : ℕ) : ℤ) + 2 * Gn ≤ clusterDistance d Gn := by
  have hm : 1 ≤ gridLength d := by
    show 0 < gridLength d; unfold gridLength; have := dpos d; have := NeZero.pos n; positivity
  have : (gridLength d - 1) * Gn + 2 * Gn = (gridLength d + 1) * Gn := by rw [← Nat.add_mul]; congr 1; omega
  unfold clusterDistance; exact_mod_cast this.le

theorem two_mul_abs_bndW_le_shiftedWeightBound : 2 * |weightMultisetBound d| ≤ shiftedWeightBound d := by
  unfold shiftedWeightBound; have := abs_nonneg (thetaSecondWeight d - e); have := shiftSpacing_pos d
  have : (0 : ℤ) ≤ shiftSpacing d * (2 * n) := by positivity
  linarith

theorem shiftedGridEnumeration_bounds (r0 : Qb →+* Ql p) (q : Fin (halfCosetCount d)) :
    -shiftedWeightBound d ≤ shiftedGridEnumeration d Gn r0 q ∧ shiftedGridEnumeration d Gn r0 q ≤ shiftedWeightBound d + (((gridLength d - 1) * Gn : ℕ) : ℤ) := by
  have h := Multiset.mem_map_of_mem (shiftedGridEnumeration d Gn r0) (show q ∈ (Finset.univ : Finset (Fin (halfCosetCount d))).val from Finset.mem_univ q)
  rw [shiftedGridEnumeration_spec d Gn] at h
  obtain ⟨a, ha, c, hc, e1⟩ := mem_sumset_iff₂.1 h
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hc
  rw [Multiset.mem_range] at hk
  have h2 : ((k * Gn : ℕ) : ℤ) ≤ (((gridLength d - 1) * Gn : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  have h3 : (0 : ℤ) ≤ ((k * Gn : ℕ) : ℤ) := by positivity
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hi
  have h4 := (abs_weight_le_bound d _).2 z hz
  have h5 := psi_bound d ((d.σM i)⁻¹ • idealOfEmbedding r0)
  have h6 := two_mul_abs_bndW_le_shiftedWeightBound d
  have hw : shiftedWeightBound d = 2 * |weightMultisetBound d| + |thetaSecondWeight d - e| + shiftSpacing d * (2 * n) := rfl
  rw [e1]; constructor <;> linarith [le_abs_self z, neg_abs_le z, le_abs_self (weightShiftUnderPlace d ((d.σM i)⁻¹ • idealOfEmbedding r0)),
    neg_abs_le (weightShiftUnderPlace d ((d.σM i)⁻¹ • idealOfEmbedding r0)), abs_nonneg (weightMultisetBound d)]

theorem base_lt (hμ : DworkFamily.IsRegularHodgeTate n μ) (hG : 2 * shiftedWeightBound d < Gn) (r0 : Qb →+* Ql p) (i : Fin (2 * n)) {y y' : Fin d.d₂}
    (hy : (fibrePositionEquiv d y).1 = 0) (hy' : (fibrePositionEquiv d y').1 = 1) :
    (¬ isSecondClusterEmbedding d r0 → base d Gn r0 (i, y) < base d Gn r0 (i, y')) ∧
      (isSecondClusterEmbedding d r0 → base d Gn r0 (i, y') < base d Gn r0 (i, y)) := by
  have h1 := gridSumEnumeration_bounds d Gn hμ r0 (fibrePositionEquiv d y).2
  have h2 := gridSumEnumeration_bounds d Gn hμ r0 (fibrePositionEquiv d y').2
  have h3 := grid_gap d Gn; have h4 := two_mul_abs_bndW_le_shiftedWeightBound d
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [base, hy, hy', clusterOffset]
  constructor
  · intro hs; simp only [hs, h10, ↓reduceIte]; linarith [abs_nonneg (weightMultisetBound d)]
  · intro hs; simp only [hs, h10, ↓reduceIte]; linarith [abs_nonneg (weightMultisetBound d)]

theorem labc_lt_by_secondCluster (hG : 2 * shiftedWeightBound d < Gn) (r0 : Qb →+* Ql p) {z z' : Fin d.c}
    (hz : (primedFieldPositionEquiv d z).1 = 0) (hz' : (primedFieldPositionEquiv d z').1 = 1) :
    (¬ isSecondClusterEmbedding d r0 → thetaPrimeLabel d Gn r0 z < thetaPrimeLabel d Gn r0 z') ∧ (isSecondClusterEmbedding d r0 → thetaPrimeLabel d Gn r0 z' < thetaPrimeLabel d Gn r0 z) := by
  have h1 := shiftedGridEnumeration_bounds d Gn r0 (primedFieldPositionEquiv d z).2
  have h2 := shiftedGridEnumeration_bounds d Gn r0 (primedFieldPositionEquiv d z').2
  have h3 := grid_gap d Gn
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [thetaPrimeLabel, hz, hz', clusterOffset]
  constructor
  · intro hs; simp only [hs, h10, ↓reduceIte]; linarith
  · intro hs; simp only [hs, h10, ↓reduceIte]; linarith

end EmbeddingLabelOrder
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace WeightClusterBound
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible PositiveEmbeddingWeights NegativeEmbeddingWeights MultisetSumWeights GridWeightNodup EmbeddingLabelOrder

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem posE_iff_posI {j : Qb →+* Ql p} {P : Ideal Zb} (h : PadicHodge.Ind j P) : embeddingOverChosenPlace d j ↔ liesOverChosenPlace d.L P := by
  unfold embeddingOverChosenPlace; rw [idealOfEmbedding_eq h]

theorem exists_pair_dfun_sub_eq_clusterDistance {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    ∃ j₁ j₂, PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧ dfun d Gn 1 j₁ - dfun d Gn 0 j₁ = clusterDistance d Gn ∧
      dfun d Gn 0 j₂ - dfun d Gn 1 j₂ = clusterDistance d Gn := by
  obtain ⟨Q, hQ, kk, hk, h⟩ := exists_positivePlace_specialEmbeddings d hP hp
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  rcases h with ⟨hq, h0, h1⟩ | ⟨hq, h0, h1⟩
  · refine ⟨_, _, h0, h1, ?_, ?_⟩
    · rw [dfun_eq_clusterOffset d Gn hQ hk ((posE_iff_posI d h0).2 hq), dfun_eq_clusterOffset d Gn hQ hk ((posE_iff_posI d h0).2 hq)]
      simp [clusterOffset, not_isSecondClusterEmbedding_zero d hQ, h10]
    · rw [dfun_eq_clusterOffset d Gn hQ hk ((posE_iff_posI d h1).2 hq), dfun_eq_clusterOffset d Gn hQ hk ((posE_iff_posI d h1).2 hq)]
      simp [clusterOffset, isSecondClusterEmbedding_one d hQ, h10]
  · refine ⟨_, _, h1, h0, ?_, ?_⟩
    · rw [dfun_eq_neg_clusterOffset_sub d Gn hQ hk (fun h' => hq ((posE_iff_posI d h1).1 h')),
        dfun_eq_neg_clusterOffset_sub d Gn hQ hk (fun h' => hq ((posE_iff_posI d h1).1 h'))]
      simp [clusterOffset, isSecondClusterEmbedding_one d hQ, h10]; ring
    · rw [dfun_eq_neg_clusterOffset_sub d Gn hQ hk (fun h' => hq ((posE_iff_posI d h0).1 h')),
        dfun_eq_neg_clusterOffset_sub d Gn hQ hk (fun h' => hq ((posE_iff_posI d h0).1 h'))]
      simp [clusterOffset, not_isSecondClusterEmbedding_zero d hQ, h10]; ring

theorem bounds_shiftedWeightBound_of_mem (P : Ideal Zb) (j : Qb →+* Ql p) {x : ℤ}
    (hx : x ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (shiftAtPlace d P) (2 * d.D * n) Gn j) :
    -shiftedWeightBound d ≤ x ∧ x ≤ shiftedWeightBound d + (((gridLength d - 1) * Gn : ℕ) : ℤ) := by
  unfold combinedWeightsAt at hx
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_sumset_iff₂.1 hx
  obtain ⟨a1, ha1, v, hv, rfl⟩ := mem_sumset_iff₂.1 ha
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hv
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hi
  have h1 := (abs_weight_le_bound d j).1 a1 ha1
  have h2 := (abs_weight_le_bound d _).2 z hz
  have h3 := abs_shiftAtPlace_le d P i
  rw [grid_eq] at hc
  have hc' : 0 ≤ c ∧ c ≤ (((gridLength d - 1) * Gn : ℕ) : ℤ) := by
    rcases Multiset.mem_add.1 hc with hc | hc <;>
    · obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hc
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hc'
      rw [Multiset.mem_range] at hk
      have : ((k * Gn : ℕ) : ℤ) ≤ (((gridLength d - 1) * Gn : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right _ (by unfold gridLength; omega)
      constructor <;> push_cast at * <;> nlinarith
  have hw : shiftedWeightBound d = 2 * |weightMultisetBound d| + |thetaSecondWeight d - e| + shiftSpacing d * (2 * n) := rfl
  constructor <;> linarith [le_abs_self a1, neg_abs_le a1, le_abs_self z, neg_abs_le z,
    le_abs_self (shiftAtPlace d P i), neg_abs_le (shiftAtPlace d P i)]

theorem gridWeights_cluster_separated (hG : 2 * shiftedWeightBound d < Gn) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    ∃ j₁ j₂, PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧
      (∀ x ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (shiftAtPlace d P) (2 * d.D * n) Gn j₁,
        ∀ y ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (shiftAtPlace d P) (2 * d.D * n) Gn j₁, x + dfun d Gn 0 j₁ < y + dfun d Gn 1 j₁) ∧
      ∀ x ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (shiftAtPlace d P) (2 * d.D * n) Gn j₂,
        ∀ y ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (shiftAtPlace d P) (2 * d.D * n) Gn j₂, y + dfun d Gn 1 j₂ < x + dfun d Gn 0 j₂ := by
  obtain ⟨j₁, j₂, h1, h2, e1, e2⟩ := exists_pair_dfun_sub_eq_clusterDistance d Gn hP hp
  have hg := grid_gap d Gn
  refine ⟨j₁, j₂, h1, h2, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · have := bounds_shiftedWeightBound_of_mem d Gn P j₁ hx; have := bounds_shiftedWeightBound_of_mem d Gn P j₁ hy; linarith
  · have := bounds_shiftedWeightBound_of_mem d Gn P j₂ hx; have := bounds_shiftedWeightBound_of_mem d Gn P j₂ hy; linarith

end WeightClusterBound
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace CharacterWeightClusters
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible PositiveEmbeddingWeights NegativeEmbeddingWeights MultisetSumWeights GridWeightNodup EmbeddingLabelOrder WeightClusterBound

theorem fin2_one {h : Fin 2} (hh : h ≠ 0) : h = 1 :=
  Fin.ext (by have := h.isLt; have : h.val ≠ 0 := fun e => hh (Fin.ext e); simp; omega)

theorem exists_finset_opposite_order {Z : Type} [Fintype Z] [DecidableEq Z] {m : ℕ} (hm : 0 < m) (E : Z ≃ Fin 2 × Fin m) (φ : Z → Z)
    (hφ : Function.Bijective φ) (A₁ A₂ : Z → ℤ)
    (h : ∀ y y', (E (φ y)).1 = 0 → (E (φ y')).1 = 1 → A₁ y < A₁ y' ∧ A₂ y' < A₂ y) :
    ∃ S : Finset Z, S.Nonempty ∧ Sᶜ.Nonempty ∧ (∀ x ∈ S, ∀ y ∉ S, A₁ x < A₁ y) ∧ ∀ x ∈ S, ∀ y ∉ S, A₂ y < A₂ x := by
  let f := Equiv.ofBijective φ hφ
  have hf : ∀ z, φ (f.symm z) = z := fun z => f.apply_symm_apply z
  refine ⟨Finset.univ.filter fun y => (E (φ y)).1 = 0, ⟨f.symm (E.symm (0, ⟨0, hm⟩)), ?_⟩,
    ⟨f.symm (E.symm (1, ⟨0, hm⟩)), ?_⟩, ?_, ?_⟩
  · simp [hf]
  · simp [hf]
  · intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact (h x y hx (fin2_one hy)).1
  · intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact (h x y hx (fin2_one hy)).2

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem half_pos : 0 < half d := by unfold half gridLength; have := dpos d; have := NeZero.pos n; positivity
theorem halfc_pos : 0 < halfCosetCount d := by unfold halfCosetCount gridLength; have := dpos d; have := NeZero.pos n; positivity

theorem cl_theta (hμ : DworkFamily.IsRegularHodgeTate n μ) (hG : 2 * shiftedWeightBound d < Gn) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (i : Fin (2 * n)) : ∃ (S : Finset (Fin d.d₂)) (j₁ j₂ : Qb →+* Ql p),
    PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
    (∀ x ∈ S, ∀ y ∉ S, thetaSecondWeights d Gn (j₁.comp (productCosetRepresentatives d.σM d.σ₂ (i, x) : Qb →+* Qb)) <
      thetaSecondWeights d Gn (j₁.comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb))) ∧
    ∀ x ∈ S, ∀ y ∉ S, thetaSecondWeights d Gn (j₂.comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb)) <
      thetaSecondWeights d Gn (j₂.comp (productCosetRepresentatives d.σM d.σ₂ (i, x) : Qb →+* Qb)) := by
  obtain ⟨Q, hQ, kk, hk, h⟩ := exists_positivePlace_specialEmbeddings d hP hp
  have h0' : (0 : Fin (2 + cosetCard d ^ 3)).val < 2 := by simp
  have h1' : (1 : Fin (2 + cosetCard d ^ 3)).val < 2 := by
    have : (1 : Fin (2 + cosetCard d ^ 3)).val = 1 % (2 + cosetCard d ^ 3) := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  rcases h with ⟨hq, h0, h1⟩ | ⟨hq, h0, h1⟩
  · let T : G → G := fun a => kk * a
    have hT1 : ∀ a ∈ Gal d.L, T a ∈ Gal d.L := fun a ha => mul_mem hk ha
    have hfst : ∀ y, (cosetIndexOf (productCosetRep d) (Gal d.M'') (T (productCosetRep d (i, y)))) =
        (cosetIndexOf d.σM (Gal d.M) (T (d.σM i)), (cosetIndexOf (productCosetRep d) (Gal d.M'') (T (productCosetRep d (i, y)))).2) :=
      fun y => Prod.ext (fst_xOf (baseField_le_middleField d) (middleField_le_topField d) d.representativesTower d.secondCosetRepresentatives T hT1 (left_T3 d kk) i y) rfl
    have key : ∀ y y', (fibrePositionEquiv d (cosetIndexOf (productCosetRep d) (Gal d.M'') (T (productCosetRep d (i, y)))).2).1 = 0 →
        (fibrePositionEquiv d (cosetIndexOf (productCosetRep d) (Gal d.M'') (T (productCosetRep d (i, y')))).2).1 = 1 →
        thetaSecondWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp (productCosetRep d (i, y) : Qb →+* Qb)) <
          thetaSecondWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp (productCosetRep d (i, y') : Qb →+* Qb)) ∧
        thetaSecondWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp (productCosetRep d (i, y') : Qb →+* Qb)) <
          thetaSecondWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp (productCosetRep d (i, y) : Qb →+* Qb)) := by
      intro y y' hy hy'
      rw [eq_representativeLabel_cosetIndexOf d Gn hQ hk ((posE_iff_posI d h0).2 hq), eq_representativeLabel_cosetIndexOf d Gn hQ hk ((posE_iff_posI d h0).2 hq),
        eq_representativeLabel_cosetIndexOf d Gn hQ hk ((posE_iff_posI d h1).2 hq), eq_representativeLabel_cosetIndexOf d Gn hQ hk ((posE_iff_posI d h1).2 hq),
        representativeLabel_eq_base d Gn hQ h0', representativeLabel_eq_base d Gn hQ h1']
      simp only [T] at hfst
      rw [hfst y, hfst y']
      exact ⟨(base_lt d Gn hμ hG _ _ hy hy').1 (not_isSecondClusterEmbedding_zero d hQ), (base_lt d Gn hμ hG _ _ hy hy').2 (isSecondClusterEmbedding_one d hQ)⟩
    obtain ⟨S, hS1, hS2, hS3, hS4⟩ := exists_finset_opposite_order (half_pos d) (fibrePositionEquiv d) _
      (fibre_bij (baseField_le_middleField d) (middleField_le_topField d) d.representativesTower d.secondCosetRepresentatives T hT1 (left_T2 d kk) (left_T3 d kk) i) _ _ key
    exact ⟨S, _, _, h0, h1, hS1, hS2, hS3, hS4⟩
  · let T : G → G := fun a => kk * (cconj⁻¹ * a * cconj)
    have hT1 : ∀ a ∈ Gal d.L, T a ∈ Gal d.L := neg_T1 d kk hk
    have hfst : ∀ y, (cosetIndexOf (productCosetRep d) (Gal d.M'') (T (productCosetRep d (i, y)))) =
        (cosetIndexOf d.σM (Gal d.M) (T (d.σM i)), (cosetIndexOf (productCosetRep d) (Gal d.M'') (T (productCosetRep d (i, y)))).2) :=
      fun y => Prod.ext (fst_xOf (baseField_le_middleField d) (middleField_le_topField d) d.representativesTower d.secondCosetRepresentatives T hT1 (neg_T3 d (conj_mem_gal_middleField d) kk) i y) rfl
    have key : ∀ y y', (fibrePositionEquiv d (cosetIndexOf (productCosetRep d) (Gal d.M'') (T (productCosetRep d (i, y)))).2).1 = 0 →
        (fibrePositionEquiv d (cosetIndexOf (productCosetRep d) (Gal d.M'') (T (productCosetRep d (i, y')))).2).1 = 1 →
        thetaSecondWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
          (productCosetRep d (i, y) : Qb →+* Qb)) <
        thetaSecondWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
          (productCosetRep d (i, y') : Qb →+* Qb)) ∧
        thetaSecondWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
          (productCosetRep d (i, y') : Qb →+* Qb)) <
        thetaSecondWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
          (productCosetRep d (i, y) : Qb →+* Qb)) := by
      intro y y' hy hy'
      rw [representativeLabel_cosetIndexOf_conj d Gn hQ hk (fun h' => hq ((posE_iff_posI d h1).1 h')), representativeLabel_cosetIndexOf_conj d Gn hQ hk (fun h' => hq ((posE_iff_posI d h1).1 h')),
        representativeLabel_cosetIndexOf_conj d Gn hQ hk (fun h' => hq ((posE_iff_posI d h0).1 h')), representativeLabel_cosetIndexOf_conj d Gn hQ hk (fun h' => hq ((posE_iff_posI d h0).1 h')),
        representativeLabel_eq_base d Gn hQ h0', representativeLabel_eq_base d Gn hQ h1']
      simp only [T] at hfst
      rw [hfst y, hfst y']
      have a1 := (base_lt d Gn hμ hG (numberedEmbedding d (orbitRepIdeal d.L Q) 1) (cosetIndexOf d.σM (Gal d.M) (kk * (cconj⁻¹ * d.σM i * cconj)))
        hy hy').2 (isSecondClusterEmbedding_one d hQ)
      have a2 := (base_lt d Gn hμ hG (numberedEmbedding d (orbitRepIdeal d.L Q) 0) (cosetIndexOf d.σM (Gal d.M) (kk * (cconj⁻¹ * d.σM i * cconj)))
        hy hy').1 (not_isSecondClusterEmbedding_zero d hQ)
      constructor <;> linarith
    obtain ⟨S, hS1, hS2, hS3, hS4⟩ := exists_finset_opposite_order (half_pos d) (fibrePositionEquiv d) _
      (fibre_bij (baseField_le_middleField d) (middleField_le_topField d) d.representativesTower d.secondCosetRepresentatives T hT1 (neg_T2 d (conj_mem_gal_topField d) kk) (neg_T3 d (conj_mem_gal_middleField d) kk) i) _ _ key
    exact ⟨S, _, _, h1, h0, hS1, hS2, hS3, hS4⟩

theorem cl_eta (hG : 2 * shiftedWeightBound d < Gn) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    ∃ (S : Finset (Fin d.c)) (j₁ j₂ : Qb →+* Ql p),
    PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
    (∀ x ∈ S, ∀ y ∉ S, thetaPrimeWeights d Gn (j₁.comp (d.σ' x : Qb →+* Qb)) < thetaPrimeWeights d Gn (j₁.comp (d.σ' y : Qb →+* Qb))) ∧
    ∀ x ∈ S, ∀ y ∉ S, thetaPrimeWeights d Gn (j₂.comp (d.σ' y : Qb →+* Qb)) < thetaPrimeWeights d Gn (j₂.comp (d.σ' x : Qb →+* Qb)) := by
  obtain ⟨Q, hQ, kk, hk, h⟩ := exists_positivePlace_specialEmbeddings d hP hp
  rcases h with ⟨hq, h0, h1⟩ | ⟨hq, h0, h1⟩
  · let T : G → G := fun a => kk * a
    have key : ∀ z z', (primedFieldPositionEquiv d (cosetIndexOf d.σ' (Gal d.M') (T (d.σ' z)))).1 = 0 →
        (primedFieldPositionEquiv d (cosetIndexOf d.σ' (Gal d.M') (T (d.σ' z')))).1 = 1 →
        thetaPrimeWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp (d.σ' z : Qb →+* Qb)) <
          thetaPrimeWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp (d.σ' z' : Qb →+* Qb)) ∧
        thetaPrimeWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp (d.σ' z' : Qb →+* Qb)) <
          thetaPrimeWeights d Gn (((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp (d.σ' z : Qb →+* Qb)) := by
      intro z z' hz hz'
      rw [thetaPrimeWeights_pos d Gn hQ hk ((posE_iff_posI d h0).2 hq), thetaPrimeWeights_pos d Gn hQ hk ((posE_iff_posI d h0).2 hq),
        thetaPrimeWeights_pos d Gn hQ hk ((posE_iff_posI d h1).2 hq), thetaPrimeWeights_pos d Gn hQ hk ((posE_iff_posI d h1).2 hq)]
      exact ⟨(labc_lt_by_secondCluster d Gn hG _ hz hz').1 (not_isSecondClusterEmbedding_zero d hQ), (labc_lt_by_secondCluster d Gn hG _ hz hz').2 (isSecondClusterEmbedding_one d hQ)⟩
    obtain ⟨S, hS1, hS2, hS3, hS4⟩ := exists_finset_opposite_order (halfc_pos d) (primedFieldPositionEquiv d) _
      (perm_bij (base_le_characterField d) (isRepresentatives_primedField d) T (fun a ha => mul_mem hk ha) (left_T2 d kk)) _ _ key
    exact ⟨S, _, _, h0, h1, hS1, hS2, hS3, hS4⟩
  · let T : G → G := fun a => kk * (cconj⁻¹ * a * cconj)
    have key : ∀ z z', (primedFieldPositionEquiv d (cosetIndexOf d.σ' (Gal d.M') (T (d.σ' z)))).1 = 0 →
        (primedFieldPositionEquiv d (cosetIndexOf d.σ' (Gal d.M') (T (d.σ' z')))).1 = 1 →
        thetaPrimeWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
          (d.σ' z : Qb →+* Qb)) <
        thetaPrimeWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) 1).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
          (d.σ' z' : Qb →+* Qb)) ∧
        thetaPrimeWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
          (d.σ' z' : Qb →+* Qb)) <
        thetaPrimeWeights d Gn ((((numberedEmbedding d (orbitRepIdeal d.L Q) 0).comp (kk : Qb →+* Qb)).comp ((cconj⁻¹ : G) : Qb →+* Qb)).comp
          (d.σ' z : Qb →+* Qb)) := by
      intro z z' hz hz'
      rw [thetaPrimeWeights_neg d Gn hQ hk (fun h' => hq ((posE_iff_posI d h1).1 h')), thetaPrimeWeights_neg d Gn hQ hk (fun h' => hq ((posE_iff_posI d h1).1 h')),
        thetaPrimeWeights_neg d Gn hQ hk (fun h' => hq ((posE_iff_posI d h0).1 h')), thetaPrimeWeights_neg d Gn hQ hk (fun h' => hq ((posE_iff_posI d h0).1 h'))]
      have a1 := (labc_lt_by_secondCluster d Gn hG (numberedEmbedding d (orbitRepIdeal d.L Q) 1) hz hz').2 (isSecondClusterEmbedding_one d hQ)
      have a2 := (labc_lt_by_secondCluster d Gn hG (numberedEmbedding d (orbitRepIdeal d.L Q) 0) hz hz').1 (not_isSecondClusterEmbedding_zero d hQ)
      constructor <;> linarith
    obtain ⟨S, hS1, hS2, hS3, hS4⟩ := exists_finset_opposite_order (halfc_pos d) (primedFieldPositionEquiv d) _
      (perm_bij (base_le_characterField d) (isRepresentatives_primedField d) T (neg_T1 d kk hk) (neg_T2 d (conj_mem_gal_characterField d) kk)) _ _ key
    exact ⟨S, _, _, h1, h0, hS1, hS2, hS3, hS4⟩

end CharacterWeightClusters
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace CharacterSeparation
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible PositiveEmbeddingWeights NegativeEmbeddingWeights MultisetSumWeights GridWeightNodup EmbeddingLabelOrder WeightClusterBound CharacterWeightClusters

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem fin2_cases (h : Fin 2) : h = 0 ∨ h = 1 := by
  rcases Fin.eq_zero_or_eq_succ h with h | ⟨j, rfl⟩
  · exact Or.inl h
  · right; fin_cases j; rfl

theorem pow_rel {g g' : G} (hg : g ∈ Gal d.L) (hgg : g⁻¹ * g' ∈ Gal d.M'') (t : ℕ) :
    (g ^ t)⁻¹ * g' ^ t ∈ Gal d.M'' := by
  induction t with
  | zero => simp [one_mem]
  | succ t ih =>
    have := mul_mem (d.gal.2 _ (inv_mem hg) _ ih) hgg
    convert this using 1
    simp only [pow_succ, inv_inv]; group

theorem cos_pow {g s : G} (hg : g ∈ Gal d.L) (hs : s ∈ Gal d.L) (t : ℕ) :
    cosetIndexOf (productCosetRep d) (Gal d.M'') (g ^ t * s) =
      cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d (cosetIndexOf (productCosetRep d) (Gal d.M'') g) ^ t * productCosetRep d (cosetIndexOf (productCosetRep d) (Gal d.M'') s)) := by
  have hr := isRepresentatives_topField d
  have h1 : g⁻¹ * productCosetRep d (cosetIndexOf (productCosetRep d) (Gal d.M'') g) ∈ Gal d.M'' := by
    have := inv_mem (cosetIndexOf_spec hr hg); simpa using this
  have h2 : s⁻¹ * productCosetRep d (cosetIndexOf (productCosetRep d) (Gal d.M'') s) ∈ Gal d.M'' := by
    have := inv_mem (cosetIndexOf_spec hr hs); simpa using this
  have hgt := pow_rel d hg h1 t
  refine (cosetIndexOf_eq_iff (base_le_topField d) hr (mul_mem (pow_mem hg t) hs) (mul_mem (pow_mem (hr.1 _) t) (hr.1 _))).2 ?_
  have := mul_mem (d.gal.2 _ (inv_mem hs) _ hgt) h2
  convert this using 1
  simp only [inv_inv]; group

theorem fin_ord {g : G} (hg : g ∈ Gal d.L) : ∃ N, 0 < N ∧ g ^ N ∈ Gal d.M'' := by
  have hr := isRepresentatives_topField d
  obtain ⟨a, ha, b', hb, hne, e1⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (cosetCard d + 1)) (t := (Finset.univ : Finset (TopPlaceIndex d)))
    (f := fun t => cosetIndexOf (productCosetRep d) (Gal d.M'') (g ^ t)) (by simp) (fun _ _ => Finset.mem_univ _)
  have h := (cosetIndexOf_eq_iff (base_le_topField d) hr (pow_mem hg a) (pow_mem hg b')).1 e1
  rcases Nat.lt_or_gt_of_ne hne with hab | hab
  · obtain ⟨c, rfl⟩ : ∃ c, b' = a + c := ⟨b' - a, by omega⟩
    refine ⟨c, by omega, ?_⟩
    simpa [pow_add] using h
  · obtain ⟨c, rfl⟩ : ∃ c, a = b' + c := ⟨a - b', by omega⟩
    refine ⟨c, by omega, ?_⟩
    have := inv_mem h
    simpa [pow_add] using this

theorem isTripleEmbedding_unique {r0 : Qb →+* Ql p} {T T' : TopPlaceIndex d × TopPlaceIndex d × TopPlaceIndex d} (h : isTripleEmbedding d r0 T) (h' : isTripleEmbedding d r0 T') :
    T = T' := by
  obtain ⟨P, hP, e1⟩ := h; obtain ⟨P', hP', e2⟩ := h'
  have := eq_of_numberedEmbedding_eq d hP hP' (e1.symm.trans e2)
  unfold tpos at this
  apply (tripleNumbering d).injective
  exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)

theorem representativeLabel_tpos_eq_labT {Q : Ideal Zb} (hQ : isPositivePlaceOverP d Q) (T : TopPlaceIndex d × TopPlaceIndex d × TopPlaceIndex d) :
    representativeLabel d Gn (numberedEmbedding d (orbitRepIdeal d.L Q) (tpos d T)) = tripleEmbeddingLabel d Gn (numberedEmbedding d (orbitRepIdeal d.L Q) (tpos d T)) T := by
  have h : ∃ T', isTripleEmbedding d (numberedEmbedding d (orbitRepIdeal d.L Q) (tpos d T)) T' := ⟨T, Q, hQ, rfl⟩
  funext x; unfold representativeLabel; rw [dif_pos h, isTripleEmbedding_unique d (Classical.choose_spec h) ⟨Q, hQ, rfl⟩]

theorem arithmeticGrid_gap {w : ℤ} (hw : w < Gn) : ∀ t ∈ arithmeticGrid (gridLength d) Gn, ∀ t' ∈ arithmeticGrid (gridLength d) Gn, t ≠ t' →
    w < t - t' ∨ w < t' - t := by
  intro t ht t' ht' hne
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 ht
  obtain ⟨k', -, rfl⟩ := Multiset.mem_map.1 ht'
  have hkk : k ≠ k' := fun h => hne (by rw [h])
  rcases Nat.lt_or_gt_of_ne hkk with h | h
  · right
    have : ((k * Gn : ℕ) : ℤ) + Gn ≤ ((k' * Gn : ℕ) : ℤ) := by
      push_cast; nlinarith [show (k : ℤ) + 1 ≤ k' by exact_mod_cast h, show (0 : ℤ) ≤ Gn by positivity]
    linarith
  · left
    have : ((k' * Gn : ℕ) : ℤ) + Gn ≤ ((k * Gn : ℕ) : ℤ) := by
      push_cast; nlinarith [show (k' : ℤ) + 1 ≤ k by exact_mod_cast h, show (0 : ℤ) ≤ Gn by positivity]
    linarith

theorem arithmeticGrid_nodup (hG : 0 < Gn) : (arithmeticGrid (gridLength d) Gn).Nodup :=
  (Multiset.nodup_range _).map fun a b h => Nat.eq_of_mul_eq_mul_right hG (by exact_mod_cast h)

theorem base_inj (hμ : DworkFamily.IsRegularHodgeTate n μ) (hG : 2 * shiftedWeightBound d < Gn) (r0 : Qb →+* Ql p) (i : Fin (2 * n)) {y y' : Fin d.d₂}
    (h : base d Gn r0 (i, y) = base d Gn r0 (i, y')) : y = y' := by
  have hB := two_mul_abs_bndW_le_shiftedWeightBound d
  have hb0 := abs_nonneg (weightMultisetBound d)
  have hGpos : 0 < Gn := by exact_mod_cast (show (0 : ℤ) < Gn by linarith)
  have hnd : (multisetSumset (μ r0) (arithmeticGrid (gridLength d) Gn)).Nodup := by
    refine nodup_sumset_of_separated _ _ (2 * |weightMultisetBound d|) (hμ r0).1 (arithmeticGrid_nodup d Gn hGpos) ?_ (arithmeticGrid_gap d Gn (by linarith))
    intro x hx x' hx'
    have := (abs_weight_le_bound d r0).1 x hx; have := (abs_weight_le_bound d r0).1 x' hx'
    linarith [le_abs_self x, neg_abs_le x']
  have hinj : Function.Injective (gridSumEnumeration d Gn r0) := by
    intro q q' e
    have h1 := gridSumEnumeration_spec d Gn hμ r0
    rw [← h1] at hnd
    exact Multiset.inj_on_of_nodup_map hnd q (show q ∈ (Finset.univ : Finset _).val from Finset.mem_univ q) q'
      (show q' ∈ (Finset.univ : Finset _).val from Finset.mem_univ q') e
  simp only [base] at h
  have h2 : gridSumEnumeration d Gn r0 (fibrePositionEquiv d y).2 + clusterOffset d Gn r0 (fibrePositionEquiv d y).1 =
      gridSumEnumeration d Gn r0 (fibrePositionEquiv d y').2 + clusterOffset d Gn r0 (fibrePositionEquiv d y').1 := by linarith
  apply (fibrePositionEquiv d).injective
  have m1 := gridSumEnumeration_bounds d Gn hμ r0 (fibrePositionEquiv d y).2
  have m2 := gridSumEnumeration_bounds d Gn hμ r0 (fibrePositionEquiv d y').2
  have hg := grid_gap d Gn
  by_cases e1 : (fibrePositionEquiv d y).1 = (fibrePositionEquiv d y').1
  · rw [e1] at h2
    exact Prod.ext e1 (hinj (by linarith))
  · exfalso
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    rcases fin2_cases (fibrePositionEquiv d y).1 with a | a <;> rcases fin2_cases (fibrePositionEquiv d y').1 with c | c <;>
      simp only [a, c, not_true_eq_false] at e1 h2
    all_goals (simp only [clusterOffset, h10, ↓reduceIte] at h2; split_ifs at h2 <;> linarith)

theorem ex_pos : ∃ Q, isPositivePlaceOverP d Q := by
  obtain ⟨hm, hp⟩ := idealOfEmbedding_isMaximal_and_mem (basePadicEmbedding (p := p))
  by_cases h : liesOverChosenPlace d.L (idealOfEmbedding (basePadicEmbedding (p := p)))
  · exact ⟨_, hm, hp, h⟩
  · have hc := smul_isMaximal_and_prime_mem hm hp cconj⁻¹
    exact ⟨_, hc.1, hc.2,
      (liesOverChosenPlace_smul_iff_not d.fdL.1 (spl_all d hm hp) (spl_all d hc.1 hc.2) (cc_out d).1 (cc_out d).2).2 h⟩

theorem cnt_pos {q : ℕ → TopPlaceIndex d} {A : TopPlaceIndex d} (h0 : q 0 = A) :
    1 ≤ ∑ t ∈ Finset.range (cosetCard d), (if q t = A then (1 : ℤ) else 0) := by
  have ho : 0 < cosetCard d := Fintype.card_pos
  calc (1 : ℤ) = if q 0 = A then 1 else 0 := by rw [if_pos h0]
    _ ≤ _ := Finset.single_le_sum (f := fun t => if q t = A then (1 : ℤ) else 0)
        (fun t _ => by split_ifs <;> norm_num) (Finset.mem_range.2 ho)

theorem cnt_zero {q : ℕ → TopPlaceIndex d} {A : TopPlaceIndex d} (h : ∀ t, q t ≠ A) :
    ∑ t ∈ Finset.range (cosetCard d), (if q t = A then (1 : ℤ) else 0) = 0 :=
  Finset.sum_eq_zero fun t _ => if_neg (h t)

theorem fst_cos {w : G} (hw : w ∈ Gal d.L) : (cosetIndexOf (productCosetRep d) (Gal d.M'') w).1 = cosetIndexOf d.σM (Gal d.M) w := by
  have hs := cosetIndexOf_spec (isRepresentatives_topField d) hw
  symm; refine cosetIndexOf_eq d.representativesTower hw ?_
  set x := cosetIndexOf (productCosetRep d) (Gal d.M'') w
  have : (d.σM x.1)⁻¹ * w = d.σ₂ x.2 * ((productCosetRep d x)⁻¹ * w) := by simp only [productCosetRep, productCosetRepresentatives]; group
  rw [this]; exact mul_mem (d.secondCosetRepresentatives.1 _) (Gal_anti (middleField_le_topField d) hs)

theorem weightsSeparateCycles_thetaSecondWeights (hμ : DworkFamily.IsRegularHodgeTate n μ) (hG : 2 * shiftedWeightBound d < Gn) :
    WeightsSeparateCycles d.L d.M d.M'' (Fintype.card (Fin (2 * n) × Fin d.d₂)) (thetaSecondWeights d Gn) := by
  intro g hg s hs s' hs' hss hnot
  have hr := isRepresentatives_topField d
  obtain ⟨Q, hQ⟩ := ex_pos d
  set xg := cosetIndexOf (productCosetRep d) (Gal d.M'') g
  set xs := cosetIndexOf (productCosetRep d) (Gal d.M'') s
  set xs' := cosetIndexOf (productCosetRep d) (Gal d.M'') s'
  set T : TopPlaceIndex d × TopPlaceIndex d × TopPlaceIndex d := (xg, xs, xs')
  set j := numberedEmbedding d (orbitRepIdeal d.L Q) (tpos d T)
  have hR := orbitRepIdeal_isMaximal_and_mem d.L hQ.1 hQ.2.1
  have hjR : PadicHodge.Ind j (orbitRepIdeal d.L Q) := numberedEmbedding_induces d hR.1 hR.2 _
  have hposR : liesOverChosenPlace d.L (orbitRepIdeal d.L Q) := by
    obtain ⟨g0, hg0, e0⟩ := orbitRepIdeal_same d.L Q
    have := hQ.2.2; rw [e0] at this
    exact (liesOverChosenPlace_smul_of_mem_gal d.fdL.1 hg0).1 this
  have hj : embeddingOverChosenPlace d j := (posE_iff_posI d hjR).2 hposR
  have hsp := special_numberedEmbedding d hQ (tpos d T)
  have hval : ∀ w ∈ Gal d.L, thetaSecondWeights d Gn (j.comp (w : Qb →+* Qb)) =
      tripleEmbeddingLabel d Gn j T (cosetIndexOf (productCosetRep d) (Gal d.M'') w) := by
    intro w hw
    have hp' : embeddingOverChosenPlace d (j.comp (w : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_of_mem d hw).2 hj
    simp only [thetaSecondWeights, if_pos hp', apos, rho_comp d j hw, galoisFactorOfEmbedding_comp₂ d j hw]
    rw [galoisFactorOfEmbedding_eq_one_of_rhoC_eq d (embeddingClassRep_of_special d hsp), one_mul, embeddingClassRep_of_special d hsp, representativeLabel_tpos_eq_labT d Gn hQ T]
  refine ⟨j, ?_⟩
  rw [Finset.sum_congr rfl (fun t _ => hval _ (mul_mem (pow_mem hg t) hs)),
    Finset.sum_congr rfl (fun t _ => hval _ (mul_mem (pow_mem hg t) hs'))]
  simp only [cos_pow d hg hs, cos_pow d hg hs']
  have exists_place_above₆ : xs.1 = xs'.1 := by
    rw [fst_cos d hs, fst_cos d hs']
    exact (cosetIndexOf_eq_iff (baseField_le_middleField d) d.representativesTower hs hs').2 hss
  have hAB : xs ≠ xs' := by
    intro e; apply hnot 0
    simpa using (cosetIndexOf_eq_iff (base_le_topField d) hr hs hs').1 e
  have hcB : ∀ t, cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d xg ^ t * productCosetRep d xs) ≠ xs' := by
    intro t e; apply hnot t
    rw [← cos_pow d hg hs] at e
    exact (cosetIndexOf_eq_iff (base_le_topField d) hr (mul_mem (pow_mem hg t) hs) hs').1 e
  obtain ⟨N, hN0, hN⟩ := fin_ord d hg
  have hcA : ∀ t, cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d xg ^ t * productCosetRep d xs') ≠ xs := by
    intro t e; apply hnot ((N - 1) * t)
    rw [← cos_pow d hg hs'] at e
    have h1 := (cosetIndexOf_eq_iff (base_le_topField d) hr (mul_mem (pow_mem hg t) hs') hs).1 e
    have hv : g ^ ((N - 1) * t) * g ^ t = (g ^ N) ^ t := by
      rw [← pow_add, ← pow_mul, show (N - 1) * t + t = N * t by
        rcases N with _ | N
        · omega
        · simp [Nat.succ_sub_one, Nat.succ_mul]]
    have key : (g ^ ((N - 1) * t) * s)⁻¹ * s' =
        ((g ^ t * s')⁻¹ * s)⁻¹ * (s'⁻¹ * (g ^ ((N - 1) * t) * g ^ t)⁻¹ * s'⁻¹⁻¹) := by group
    rw [key, hv]
    exact mul_mem (inv_mem h1) (d.gal.2 _ (inv_mem hs') _ (inv_mem (pow_mem hN t)))
  have hq0 : cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d xg ^ 0 * productCosetRep d xs) = xs := by
    rw [pow_zero, one_mul, cosetIndexOf_self hr]
  have hq0' : cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d xg ^ 0 * productCosetRep d xs') = xs' := by
    rw [pow_zero, one_mul, cosetIndexOf_self hr]
  have hne : base d Gn j xs ≠ base d Gn j xs' := by
    intro e
    have h2 : xs.2 = xs'.2 := by
      have hx' : xs' = (xs.1, xs'.2) := Prod.ext exists_place_above₆.symm rfl
      have e' : base d Gn j (xs.1, xs.2) = base d Gn j (xs.1, xs'.2) := by rw [← hx', Prod.mk.eta]; exact e
      exact base_inj d Gn hμ hG j xs.1 e'
    exact hAB (Prod.ext exists_place_above₆ h2)
  by_cases hc : xs.1 = xs'.1 ∧ cosetOrbitSum d (base d Gn j) xg xs = cosetOrbitSum d (base d Gn j) xg xs'
  · have hl : tripleEmbeddingLabel d Gn j T = fun x => base d Gn j (Equiv.swap xs xs' x) := by
      funext x; simp only [tripleEmbeddingLabel, T]; rw [if_pos hc]
    rw [hl]
    simp only
    rw [sum_swap _ _ _ hAB, sum_swap _ _ _ hAB, cnt_zero d hcB, cnt_zero d hcA]
    have c1 := cnt_pos d (q := fun t => cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d xg ^ t * productCosetRep d xs)) hq0
    have c2 := cnt_pos d (q := fun t => cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d xg ^ t * productCosetRep d xs')) hq0'
    unfold cosetOrbitSum at hc
    rw [hc.2]
    intro e
    have : (base d Gn j xs' - base d Gn j xs) *
        ((∑ t ∈ Finset.range (cosetCard d), if cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d xg ^ t * productCosetRep d xs) = xs then (1 : ℤ) else 0) +
         ∑ t ∈ Finset.range (cosetCard d), if cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d xg ^ t * productCosetRep d xs') = xs' then (1 : ℤ) else 0) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hne (by linarith)
    · linarith
  · have hl : tripleEmbeddingLabel d Gn j T = base d Gn j := by
      funext x; simp only [tripleEmbeddingLabel, T]; rw [if_neg hc]
    rw [hl]
    intro e; apply hc; exact ⟨exists_place_above₆, e⟩

end CharacterSeparation
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace WeightDifferenceDivisibility
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible PositiveEmbeddingWeights NegativeEmbeddingWeights MultisetSumWeights GridWeightNodup EmbeddingLabelOrder WeightClusterBound CharacterWeightClusters
  CharacterSeparation

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b)

theorem exists_common_multiple_of_invariant (dv : Ideal Zb → ℕ) (hpos : ∀ P, 0 < dv P) (hinv : ∀ P, ∀ g ∈ Gal d.L, dv (g • P) = dv P) :
    ∃ N : ℕ, 0 < N ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → dv P ∣ N := by
  have : FiniteDimensional ℚ d.L := d.fdL.1.fd
  have hf := fin_range d.L (fun j : Qb →+* Ql p => dv (idealOfEmbedding j)) (fun j g hg => by
    show dv (idealOfEmbedding (j.comp (g : Qb →+* Qb))) = dv (idealOfEmbedding j); rw [idealOfEmbedding_comp]; exact hinv _ _ (inv_mem hg))
  refine ⟨∏ v ∈ hf.toFinset, v, Finset.prod_pos fun v hv => ?_, fun P hP hp => ?_⟩
  · obtain ⟨j, rfl⟩ := hf.mem_toFinset.1 hv; exact hpos _
  · obtain ⟨j, hj⟩ := LarsenPink.exists_ind hP hp
    have : dv P ∈ hf.toFinset := hf.mem_toFinset.2 ⟨j, by show dv (idealOfEmbedding j) = dv P; rw [idealOfEmbedding_eq hj]⟩
    exact Finset.dvd_prod_of_mem _ this

theorem dvd_dfun_mul [NeZero n] (N m : ℕ) (h : Fin 2) (j : Qb →+* Ql p) : (N : ℤ) ∣ dfun d (N * m) h j := by
  have h1 : (N : ℤ) ∣ clusterDistance d (N * m) := ⟨(gridLength d + 1) * m, by unfold clusterDistance; push_cast; ring⟩
  have h2 : (N : ℤ) ∣ (((gridLength d - 1) * (N * m) : ℕ) : ℤ) := ⟨((gridLength d - 1) * m : ℕ), by push_cast; ring⟩
  have h3 : ∀ r0, (N : ℤ) ∣ clusterOffset d (N * m) r0 h := by
    intro r0; unfold clusterOffset; split_ifs <;> first | exact h1 | exact dvd_zero _
  unfold dfun; split_ifs
  · exact h3 _
  · exact (dvd_neg.2 (h3 _)).sub h2

end WeightDifferenceDivisibility

open MultisetWeightProduct EmbeddingIndexInjective ConjugateEmbeddingLabel CharacterWeightAdmissible MultisetSumWeights GridWeightNodup EmbeddingLabelOrder WeightClusterBound CharacterWeightClusters CharacterSeparation WeightDifferenceDivisibility in
theorem existsGridWeights_holds : SemistableCompatibility.T.ExistsGridWeights := by
  intro p n _ ι K Y e μ r b d dv G₀ hn hμ hpos hinv
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨N, hN, hdv⟩ := exists_common_multiple_of_invariant d dv hpos hinv
  set m := 2 * (G₀ (shiftAtPlace d) + (2 * shiftedWeightBound d).toNat + 1) with hm
  set Gn := N * m with hGn
  have hw0 : 0 ≤ shiftedWeightBound d := by
    have := two_mul_abs_bndW_le_shiftedWeightBound d; have := abs_nonneg (weightMultisetBound d); linarith
  have hG : 2 * shiftedWeightBound d < Gn := by
    have h1 : 2 * shiftedWeightBound d ≤ ((2 * shiftedWeightBound d).toNat : ℤ) := Int.self_le_toNat _
    have h2 : (m : ℤ) ≤ (Gn : ℤ) := by
      rw [hGn]; push_cast; have : (1 : ℤ) ≤ N := by exact_mod_cast hN
      nlinarith [show (0 : ℤ) ≤ m by positivity]
    have h3 : ((2 * shiftedWeightBound d).toNat : ℤ) + 1 ≤ (m : ℤ) := by rw [hm]; push_cast; linarith [show (0 : ℤ) ≤ G₀ (shiftAtPlace d) by positivity]
    linarith
  refine ⟨⟨Gn, thetaSecondWeight d, thetaSecondWeights d Gn, thetaPrimeWeights d Gn, inducedThetaPrimeWeights d Gn, shiftAtPlace d,
      ⟨N * (G₀ (shiftAtPlace d) + (2 * shiftedWeightBound d).toNat + 1), by rw [hGn, hm]; ring⟩,
      fun j g hg => thetaSecondWeights_comp_of_mem_gal d Gn j hg,
      fun j g hg => thetaPrimeWeights_comp d Gn j hg,
      thetaSecondWeights_admissible d Gn,
      wOk_thetaPrimeWeights d Gn,
      by unfold thetaSecondWeight; ring,
      weightsSeparateCycles_thetaSecondWeights d Gn hμ hG,
      fun j => rfl,
      fun j => ⟨wt_eq d Gn hμ j, nodup_all d Gn hμ hG j⟩,
      fun P hP hp => ⟨dfun d Gn 0, dfun d Gn 1,
        fun j g hg => ⟨dfun_comp_of_mem_gal d Gn 0 j hg, dfun_comp_of_mem_gal d Gn 1 j hg⟩,
        fun j => ⟨(Int.natCast_dvd_natCast.2 (hdv P hP hp)).trans (dvd_dfun_mul d N m 0 j),
          (Int.natCast_dvd_natCast.2 (hdv P hP hp)).trans (dvd_dfun_mul d N m 1 j)⟩,
        fun j hj => ⟨fun i => by have := fibre_all d Gn hμ j i; rw [idealOfEmbedding_eq hj] at this; exact this,
          by have := nu_all d Gn j; rw [idealOfEmbedding_eq hj] at this; exact this⟩,
        gridWeights_cluster_separated d Gn hG hP hp⟩,
      fun P hP hp i => cl_theta d Gn hμ hG hP hp i,
      fun P hP hp => cl_eta d Gn hG hP hp⟩, ?_⟩
  show G₀ (shiftAtPlace d) ≤ N * m
  have : G₀ (shiftAtPlace d) ≤ m := by rw [hm]; omega
  exact this.trans (Nat.le_mul_of_pos_left m hN)

end SemistableCompatibility
end
end
section

namespace SemistableCompatibility.Top
open RegularReciprocity (W0)
variable (hL : T.LocalGlobalIwahoriDefinite) (hT : ∀ (p : ℕ) [Fact p.Prime], T.Tri p) (h4 : T.GlobalHalfStatement) (h5 : T.WeightsAndCharactersStep) (hW : T.ExistsGridWeights)
include hL in
theorem stF : T.StF := FMain2.stF_of_localGlobalIwahoriDefinite hL DeRhamReciprocity.Top.potentialAutomorphy_zero_potCrystalline
include hL hT h4 h5 hW
theorem filSt : T.FilSt := FiltrationLubinTateAssembly.filSt_of h4 h5 hW DeRhamReciprocity.F.yStep_holds NonPolarizableAndCovers.Top.geoPol2 (fun p _ => D.semistablePotentialDiagonalization_of_tri p (hT p))
  (stF hL) Main2.matX
theorem pa0 : W0.PotentialAutomorphyPolarised .dR ∧ W0.PotentialAutomorphyPolarised .pst :=
  Main2.pa0 A.weilDeligneOfPeriodMatrix_holds BlockC.semistable_tangentBound hL FramedDeformation.pZeroC (filSt hL hT h4 h5 hW).1
theorem fontaineMazur_polarised_potSemistable_and_deRham : RegularReciprocity.St.FontaineMazurPotSemistableCases ∧ RegularReciprocity.St.FontaineMazurDeRhamCases := RegularReciprocity.ReciprocityAssembly₂.l2' (pa0 hL hT h4 h5 hW).1
theorem potential_automorphy_deRham_and_potSemistable (gal : W0.GaloisRepOfForms False) (hD : T.IwahoriSemistableGaloisRep) : W0.PAe .dR ∧ W0.PAe .pst :=
  Main2.deRham_and_potentiallySemistable_cases A.weilDeligneOfPeriodMatrix_holds BlockC.semistable_tangentBound hL gal hD (filSt hL hT h4 h5 hW).2
end SemistableCompatibility.Top
end
section

namespace SemistableCompatibility.Top1
open RegularReciprocity (W0)
variable (h5 : T.WeightsAndCharactersStep) (hW : T.ExistsGridWeights)
include h5 hW
theorem filSt : T.FilSt := Top.filSt BlockE.localGlobalIwahoriDefinite_holds D.triC globalHalfStatement_holds h5 hW
theorem pa0 : W0.PotentialAutomorphyPolarised .dR ∧ W0.PotentialAutomorphyPolarised .pst := Top.pa0 BlockE.localGlobalIwahoriDefinite_holds D.triC globalHalfStatement_holds h5 hW
theorem fontaineMazur_polarised_potSemistable_and_deRham : RegularReciprocity.St.FontaineMazurPotSemistableCases ∧ RegularReciprocity.St.FontaineMazurDeRhamCases := Top.fontaineMazur_polarised_potSemistable_and_deRham BlockE.localGlobalIwahoriDefinite_holds D.triC globalHalfStatement_holds h5 hW
theorem potential_automorphy_of_iwahoriSemistable (gal : W0.GaloisRepOfForms False) (hD : T.IwahoriSemistableGaloisRep) : W0.PAe .dR ∧ W0.PAe .pst :=
  Top.potential_automorphy_deRham_and_potSemistable BlockE.localGlobalIwahoriDefinite_holds D.triC globalHalfStatement_holds h5 hW gal hD
end SemistableCompatibility.Top1
end
section

namespace SemistableCompatibility.End
open RegularReciprocity (W0)
theorem filSt : T.FilSt := Top1.filSt fh5 existsGridWeights_holds
theorem pa0 : W0.PotentialAutomorphyPolarised .dR ∧ W0.PotentialAutomorphyPolarised .pst := Top1.pa0 fh5 existsGridWeights_holds
theorem fontaineMazur_polarised_potSemistable_and_deRham : RegularReciprocity.St.FontaineMazurPotSemistableCases ∧ RegularReciprocity.St.FontaineMazurDeRhamCases := Top1.fontaineMazur_polarised_potSemistable_and_deRham fh5 existsGridWeights_holds
theorem potential_automorphy_of_galoisRep (gal : W0.GaloisRepOfForms False) (hD : T.IwahoriSemistableGaloisRep) : W0.PAe .dR ∧ W0.PAe .pst := Top1.potential_automorphy_of_iwahoriSemistable fh5 existsGridWeights_holds gal hD
theorem stF : T.StF := Top.stF BlockE.localGlobalIwahoriDefinite_holds
end SemistableCompatibility.End
end
