import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.ProductPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PairPurityAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PairConstruction
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.SeparationOfBlocks
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.SL2Triples
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem jTp_holds' (hL : SemistableCompatibility.T.SemistableLocalLaws) : JTp :=
  jTp_of hL JordanTypeOverP.galoisConj_jordanType_holds JordanTypeOverP.tensor_jordanType_holds JordanTypeOverP.symJ_holds
    (JordanTypeOverP.twistedSymPowerProductType_of JordanTypeOverP.tensor_jordanType_holds JordanTypeOverP.crJ_holds)

end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamClosure

theorem deRhamSymProduct_of (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) : DeRhamSymProduct := deRhamSymProduct_of_pure hL hX (SymProductPurity.symProductIsPure_of hL)

example : DeRhamSymPower := deRhamSymPower_holds
example (hL : SemistableCompatibility.T.SemistableLocalLaws) : DeRhamTensor := deRhamTensor_of hL

end DeRhamClosure
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace BlockExistenceAwayFromP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility.I (RankTwoBlockWithMonodromy)
variable {p : ℕ} [Fact p.Prime]

def rk0 : Rep 0 (Ol p) := fun _ => 1

theorem isRep_rankZero (K : Fld) : IsRep (Gal K) (rk0 (p := p)) := by
  refine ⟨fun a _ b _ => by simp [rk0], ?_⟩
  have : (fun g => ((gen (rk0 (p := p)) g : GL (Fin 0) (Ql p)) : Matrix (Fin 0) (Fin 0) (Ql p))) = fun _ => 0 :=
    funext fun g => Subsingleton.elim _ _
  rw [this]
  exact continuousOn_const

theorem unramifiedAe_rankZero (K : Fld) : AutomorphyLifting.UnrAe K (rk0 (p := p)) := ⟨∅, fun _ _ _ _ _ => rfl⟩

theorem blkOffS_of (i : DeRhamReciprocity.N.In) (hB : SemistableCompatibility.I.T.BlkSOf) : DeRhamBlockExistence.BlkOffS := by
  intro p _ ι M₀ L M Yv _ _ I _ σ B₀ U κ _ _ _ hF hS hAv hMY _
  obtain ⟨hDv, hOff⟩ := hS
  have hab : (-(κ.toNat : ℤ)) ≠ (κ.toNat : ℤ) + 1 := by omega
  have hab1 : (-(κ.toNat : ℤ)) + ((κ.toNat : ℤ) + 1) = 1 := by ring
  obtain ⟨L', _, hNML', Yn, πn, secondTower, -, fdML', disj', blk, -, sep⟩ :=
    i.ystep p 0 ι L M Yv I σ B₀ U _ _ rk0 hF.fdL hF.fdM hF.mu hF.twr hF.gal hF.gal' hF.cosetRepresentatives hF.np hF.spl
      hDv hOff hab hab1 hAv hMY (isRep_rankZero M) (unramifiedAe_rankZero M)
  have ext1 : Ext L L' Yv := i.sharedTransfer.avoidFieldsTransfer.2.2.1 L L' Yv hF.fdL secondTower disj'
  have hUp : ∀ P ∈ U, (p : Zb) ∉ P := fun P hP => hDv.ne P hP
  have blkN := (i.blkL i.crystallineExactWeights₂ i.sphericalLocalCompatibility₃ i.transferHypothesis i.sharedTransfer.jd0 i.sharedTransfer.jd1 i.sharedTransfer.relT i.jordanTypeFirst p ι (M ⊔ L') U _ _ Yn πn
    fdML').1 B₀ hUp blk
  have blkS := (hB p ι (M ⊔ L') fdML').1 B₀ U _ _ Yn πn hUp blk blkN
  exact ⟨L', hNML', _, _, Yn, πn, πn, ext1, fdML', hab1, by omega, blkS, blk.aut, sep⟩

end BlockExistenceAwayFromP
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem density_of_adjointSubquotient (hJ : DeRhamReciprocity.JointDensityDichotomy) (hQ : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.AdjointSubquotientSpread.AdSubQ p) : IndependenceByHodgeTateWeights :=
  WeightDensity.density_of_adjointSubquotient_aux hJ hQ

theorem blkEx_of (i : DeRhamReciprocity.N.In) (hB : SemistableCompatibility.I.T.BlkSOf) (hSt : DeRhamBlockExistence.BlkStS) : BlkEx :=
  DeRhamBlockExistence.blkEx_of (BlockExistenceAwayFromP.blkOffS_of i hB) hSt (BlockBaseChange.blkUpS_of i.transferHypothesis i.sharedTransfer.jd0 i.sharedTransfer.jd1)

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace CrystallineRestrictSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

variable {p : ℕ} [Fact p.Prime]

theorem crysRes {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} (h : PadicHodge.Crys H ρ) (hH : H' ≤ H)
    (hop : IsOpen (H' : Set (PadicHodge.Γ p))) : PadicHodge.Crys H' ρ := by
  obtain ⟨W, hW⟩ := h.2
  exact ⟨⟨hop, fun a ha b hb => h.1.2.1 a (hH ha) b (hH hb), h.1.2.2.mono fun _ hx => hH hx⟩, W,
    fun g hg => hW g (hH hg)⟩

theorem separated_conjugates (hSL : SemistableCompatibility.T.SeparationByMonodromyOrWeightGap) (ι : Ql p ≃+* ℂ) {L M : Fld} [NumberField M] (hM : Fd M) (hG : GalOver L M)
    {U : Set (Ideal Zb)} {a b : ℤ} {Y : Rep 2 (Ol p)} {π : Cusp M (Fin 2)} (hB : RankTwoBlockWithMonodromy ι M U a b Y π)
    {x x' : G} (hx : x ∈ Gal L) (hx' : x' ∈ Gal L) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q)
    (hin : x⁻¹ • Q ∈ U) (hout : x'⁻¹ • Q ∉ U) : Sep M (cjR x Y) (cjR x' Y) := by
  have fdM : FiniteDimensional ℚ M := hM.1.fd
  have nr : ∀ s ∈ Gal L, ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M := fun s hs => SemistableCompatibility.AllBlocksSeparated.nrmGal hG hs
  have repY : IsRep (Gal M) Y := hB.aut.att.1
  obtain ⟨j, hj⟩ := LocalLiftingRing.B.exists_j hQ hp
  have mQ : ∀ s : G, (s • Q).IsMaximal := fun s => SemistableCompatibility.PrimeCover.maxSmul s hQ
  have pQ : ∀ s : G, (p : Zb) ∈ s • Q := fun s => SemistableCompatibility.PrimeCover.natSmul s hp
  have hjx : PadicHodge.Ind (j.comp (x : Qb →+* Qb)) (x⁻¹ • Q) := by simpa using LarsenPink.Ind.comp hj x
  have hjx' : PadicHodge.Ind (j.comp (x' : Qb →+* Qb)) (x'⁻¹ • Q) := by simpa using LarsenPink.Ind.comp hj x'
  obtain ⟨H1, hH1, o1, t1⟩ := (hB.nzp _ (mQ _) (pQ _)).2 hin (j.comp (x : Qb →+* Qb)) hjx
  obtain ⟨H2, hH2, o2, -, hc⟩ := hB.pure_over_p _ (mQ _) (pQ _) (j.comp (x' : Qb →+* Qb)) hjx'
  have c2 := (hc hout).1
  rw [SemistableCompatibility.ConjugateBlockSeparation.locH_comp_conj_smul j x (nr x hx) Q] at hH1
  rw [SemistableCompatibility.ConjugateBlockSeparation.locH_comp_conj_smul j x' (nr x' hx') Q] at hH2
  rw [← SemistableCompatibility.ConjugateBlockSeparation.pullback_conj] at t1 c2
  have o : IsOpen ((H1 ⊓ H2 : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact o1.inter o2
  have t := SemistableCompatibility.I.RankTwoMonodromyRestriction.tyL_jordanBlock_restrict o inf_le_left t1
  have c := crysRes c2 inf_le_right o
  obtain ⟨r1, b1, -⟩ := cjL_holds p 2 M x Y fdM (nr x hx) repY
  obtain ⟨r2, b2, -⟩ := cjL_holds p 2 M x' Y fdM (nr x' hx') repY
  exact (SemistableCompatibility.ConjugateBlockSeparation.sepMon hSL fdM r1 r2 (b1 hB.big) (b2 hB.big) hQ j hj (le_trans inf_le_left hH1) t c).1

end CrystallineRestrictSeparation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamJordanType
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

theorem stF_of (h2 : SemistableCompatibility.T.SteinbergBlockTwoEmbeddings) (hMD : SemistableCompatibility.T.MuDeg) : SemistableCompatibility.T.StF :=
  fun p _ ι M _ P₀ hBf hMu hP hp => h2 p ι M P₀ hBf hMu (hMD p M hBf.fd.1.fd hMu) hP hp

end DeRhamJordanType

namespace DeRhamBlockExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

theorem blkStS_of (hStF : SemistableCompatibility.T.StF) (hBS : SemistableCompatibility.I.T.BlkSOf) (hUp : BlkUpS) (hBc : DeRhamReciprocity.BcX) (hSL : SemistableCompatibility.T.SeparationByMonodromyOrWeightGap) :
    BlkStS := by
  intro p _ ι M₀ L M Yv _ _ I _ σ B₀ U κ hBf hMu hle hF hS hAv hMY hsep
  obtain ⟨P₀, hP₀m, hP₀p, rfl⟩ := hS
  have fd0 : Fd M₀ := hBf.fd
  have : FiniteDimensional ℚ M₀ := fd0.1.fd
  let _ : NumberField M₀ := CharactersWithLocalConditions.nf M₀
  obtain ⟨m₀, hm₀⟩ := hStF p ι M₀ P₀ hBf hMu hP₀m hP₀p
  obtain ⟨ε, Y, π, hSt⟩ := hm₀ (m₀ + κ.toNat) (Nat.le_add_right _ _)
  obtain ⟨π₁, hB₀⟩ := (hBS p ι M₀ fd0).2 P₀ (m₀ + κ.toNat) ε Y π hP₀m hP₀p hSt
  have hLM : L ≤ M := DworkFamily.BrauerDescentCMFields.le_of_tower₁₃ hF.twr
  obtain ⟨π₂, hB⟩ := hUp p ι M₀ _ _ _ Y π₁ fd0 hB₀ M hF.fdM hle
  have hirr := DeRhamReciprocity.F.IrreducibleBigImage.irrBig_holds p M Y hB.big
  obtain ⟨π₃, hA, -⟩ := hBc p 2 ι M₀ M 1 (SemistableCompatibility.stW p (m₀ + κ.toNat)) Y π two_pos fd0 hF.fdM hle hSt.aut hirr
  have galU : ∀ h ∈ Gal M, ∀ P ∈ {P : Ideal Zb | P.IsMaximal ∧ Same (kp M₀) P₀ P},
      h • P ∈ {P : Ideal Zb | P.IsMaximal ∧ Same (kp M₀) P₀ P} := by
    intro h hh P hP
    exact ⟨SemistableCompatibility.PrimeCover.maxSmul h hP.1, Same.trans hP.2 ⟨h, Gal_anti (le_trans inf_le_left hle) hh, rfl⟩⟩
  have e : M ⊔ L = M := sup_eq_left.2 hLM
  refine ⟨L, ?_⟩
  rw [e]
  refine ⟨inferInstance, -((m₀ + κ.toNat : ℕ) : ℤ), ((m₀ + κ.toNat : ℕ) : ℤ) + 1, Y, π₂, π₃,
    ⟨hF.fdL, Relation.ReflTransGen.refl, fun g hg => ⟨g, hg, by rw [inv_mul_cancel]; exact one_mem _⟩⟩,
    hF.fdM, by ring, by push_cast; omega, hB, hA, ?_⟩
  intro x hx x' hx' hxx
  obtain ⟨i, hi, -⟩ := hF.cosetRepresentatives.2 x hx
  obtain ⟨i', hi', -⟩ := hF.cosetRepresentatives.2 x' hx'
  have hne : i ≠ i' := by
    rintro rfl
    apply hxx
    have e2 : ((σ i)⁻¹ * x)⁻¹ * ((σ i)⁻¹ * x') = x⁻¹ * x' := by group
    rw [← e2]; exact mul_mem (inv_mem hi) hi'
  obtain ⟨Q, hQm, hQin, hQuotientSolutionExists⟩ := hsep P₀ ⟨hP₀m, Same.refl _ _⟩ hP₀p i i' hne
  have hQp : (p : Zb) ∈ Q := by
    have := SemistableCompatibility.PrimeCover.natSmul (σ i) (Same.nat hQin.2 hP₀p)
    simpa [smul_smul] using this
  have hin : x⁻¹ • Q ∈ {P : Ideal Zb | P.IsMaximal ∧ Same (kp M₀) P₀ P} := by
    have e3 : x⁻¹ • Q = ((σ i)⁻¹ * x)⁻¹ • ((σ i)⁻¹ • Q) := by rw [smul_smul]; congr 1; group
    rw [e3]; exact galU _ (inv_mem hi) _ hQin
  have hout : x'⁻¹ • Q ∉ {P : Ideal Zb | P.IsMaximal ∧ Same (kp M₀) P₀ P} := by
    intro hc
    apply hQuotientSolutionExists
    have e4 : (σ i')⁻¹ • Q = ((σ i')⁻¹ * x') • (x'⁻¹ • Q) := by rw [smul_smul]; congr 1; group
    rw [e4]; exact galU _ hi' _ hc
  exact CrystallineRestrictSeparation.separated_conjugates hSL ι hF.fdM hF.gal hB hx hx' hQm hQp hin hout

end DeRhamBlockExistence
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace DeRhamBaseFrame
variable {p n : ℕ} [Fact p.Prime]

structure FramePartOverSubfield (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (L M₁ : Fld) [NumberField M₁] (σ₁ : Fin D.c → G) :
    Prop where
  c1 : 1 < D.c
  fl1 : SplitFieldPair p L M₁ σ₁ D.B₀
  lab : LabelledPlacesWithP r D.M₀ L M₁ σ₁ D.B₀ D.k D.Ub D.Uw
  blk : ∀ t, D.ab t ≠ D.bb t ∧ ∃ π, RankTwoBlockWithMonodromy ι M₁ (D.Ub t) (D.ab t) (D.bb t) (D.Yb t) π
  sep : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M₁ (cjR (σ₁ i) (D.Yb t)) (cjR (σ₁ i') (D.Yb t'))
  nod : ∀ j : Qb →+* Ql p, (symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (curveFirstExponents n D.k) j).Nodup

def BaseFrameExists : Prop := In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), 1 < n →
  Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DrW K μ r →
  ∃ (D : DeRhamFrameParameters p n) (L M₁ Y₁ : Fld) (_ : NumberField M₁) (σ₁ : Fin D.c → G), Ext K L Y ∧ Ext K M₁ Y ∧ IsAvoidField L Y₁ ∧ Y ≤ Y₁ ∧ M₁ ≤ Y₁ ∧
    FramePartOverSubfield ι r D L M₁ σ₁

end DeRhamBaseFrame
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace BaseFrameConstruction
variable {p n : ℕ} [Fact p.Prime]

theorem rps_sup_of_inv_mul_mem_gal {I : Type} {A B M L₀ : Fld} {σ τ : I → G} (hσ : IsCosetRepresentativeSystem A M σ) (hBA : Gal B ≤ Gal A)
    (hBL : Gal B ≤ Gal L₀) (hτ : ∀ i, τ i ∈ Gal B) (hc : ∀ i, (τ i)⁻¹ * σ i ∈ Gal M) : IsCosetRepresentativeSystem B (M ⊔ L₀) τ := by
  refine ⟨hτ, fun g hg => ?_⟩
  have key : ∀ j, (τ j)⁻¹ * g ∈ Gal (M ⊔ L₀) ↔ (σ j)⁻¹ * g ∈ Gal M := by
    intro j
    have e1 : (σ j)⁻¹ * g = ((τ j)⁻¹ * σ j)⁻¹ * ((τ j)⁻¹ * g) := by group
    have e2 : (τ j)⁻¹ * g = ((τ j)⁻¹ * σ j) * ((σ j)⁻¹ * g) := by group
    rw [mem_Gal_sup]
    constructor
    · rintro ⟨h1, -⟩
      rw [e1]; exact mul_mem (inv_mem (hc j)) h1
    · intro h1
      refine ⟨?_, hBL (mul_mem (inv_mem (hτ j)) hg)⟩
      rw [e2]; exact mul_mem (hc j) h1
  obtain ⟨i, hi, huniq⟩ := hσ.2 g (hBA hg)
  exact ⟨i, (key i).2 hi, fun j hj => huniq j ((key j).1 hj)⟩

theorem fieldConditions_compositum {L M L' : Fld} {I : Type} {σ σ' : I → G} {B₀ : Finset ℕ} (fl : SplitFieldPair p L M σ B₀) (fL' : Fd L')
    (LL : L ≤ L') (fML : Fd (M ⊔ L')) (rps' : IsCosetRepresentativeSystem L' (M ⊔ L') σ')
    (cyc' : ∀ g ∈ Gal L', ∃ h ∈ CyclotomicTowerGalois p L', h⁻¹ * g ∈ Gal (M ⊔ L')) : SplitFieldPair p L' (M ⊔ L') σ' B₀ := by
  refine ⟨fL', fML, fun z hz => LL (fl.mu z hz), GaloisChainAscent.tower_sup_of_le fl.fdL fL' LL fl.twr, CosetRepresentativeAscent.galOver_L fl.gal LL,
    CosetRepresentativeAscent.galOver_realSubfield_sup_of_le fl.gal' fL' LL, rps', cyc', fl.np, ?_⟩
  intro P hP h
  obtain ⟨a, b⟩ := fl.spl P hP h
  exact ⟨PolarisedDeformation.hu.spl_mono fl.fdL fL' LL a,
    fun x hx => mem_Gal_sup.2 ⟨b (PolarisedDeformation.hu.loc_anti LL P hx), (Subgroup.mem_inf.1 hx).2⟩⟩

theorem spec_inv {M₀ M : Fld} {B₀ : Finset ℕ} {U : Set (Ideal Zb)} (h : Spec p M₀ M B₀ U) (le : M₀ ≤ M) :
    ∀ m ∈ Gal M, ∀ P ∈ U, m • P ∈ U := by
  rcases h with ⟨d, -⟩ | ⟨P₀, -, -, rfl⟩
  · intro m hm P hP; exact d.inv P hP m (Gal_anti (CosetRepresentativeAscent.plusField_le M) hm)
  · rintro m hm P ⟨hP, hs⟩
    exact ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb m),
      PolarisedDeformation.ke.same_trans hs ⟨m, Gal_anti ((CosetRepresentativeAscent.plusField_le M₀).trans le) hm, rfl⟩⟩

theorem spec_up {M₀ M L' : Fld} {B₀ : Finset ℕ} {U : Set (Ideal Zb)} (h : Spec p M₀ M B₀ U) (fM : Fd M)
    (fML : Fd (M ⊔ L')) : Spec p M₀ (M ⊔ L') B₀ U := by
  rcases h with ⟨d, o⟩ | h
  · exact Or.inl ⟨CosetRepresentativeAscent.placeSetCondition_sup fM fML d, o⟩
  · exact Or.inr h

theorem inv_iff {M : Fld} {U : Set (Ideal Zb)} (hU : ∀ m ∈ Gal M, ∀ P ∈ U, m • P ∈ U) {m : G} (hm : m ∈ Gal M)
    (Q : Ideal Zb) : m⁻¹ • Q ∈ U ↔ Q ∈ U :=
  ⟨fun h => by simpa using hU m hm _ h, fun h => hU _ (inv_mem hm) _ h⟩

theorem move {M : Fld} {U : Set (Ideal Zb)} (hU : ∀ m ∈ Gal M, ∀ P ∈ U, m • P ∈ U) {a b : G}
    (h : a⁻¹ * b ∈ Gal M) (Q : Ideal Zb) : b⁻¹ • Q ∈ U ↔ a⁻¹ • Q ∈ U := by
  rw [CosetRepresentativeAscent.smul_eq a b]; exact inv_iff hU h _

theorem isRep_mono' {m : ℕ} {H H' : Subgroup G} {r : Rep m (Ol p)} (h : IsRep H r) (hle : H' ≤ H) : IsRep H' r :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono hle⟩

theorem hasMonodromyCharacter_descend (hJ : JTa) (hJp : JTp) {m : ℕ} {L L' : Fld} {r : Rep m (Ol p)} (hr : IsRep (Gal L) r) (fL : Fd L)
    (fL' : Fd L') (LL : L ≤ L') {P : Ideal Zb} (hP : P.IsMaximal) {x : Multiset ℤ} (hx : HasMonodromyCharacter L' P r x) :
    HasMonodromyCharacter L P r x := by
  unfold HasMonodromyCharacter at hx ⊢
  split_ifs at hx ⊢ with hp
  · exact (((hJp p L P (CosetRepresentativeAscent.fd_fin fL) hP hp).1 m r hr).2.2.1 L' LL (CosetRepresentativeAscent.fd_fin fL') x).2 hx
  · obtain ⟨β, hβ, rfl⟩ := hx
    have hrL : IsRep (loc L P) r := isRep_mono' hr inf_le_right
    exact ⟨β, ((hJ p).2.2.1 m L L' P r β (CosetRepresentativeAscent.fd_fin fL) LL (CosetRepresentativeAscent.fd_fin fL') hP hp hrL).2 hβ, rfl⟩

end BaseFrameConstruction
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
