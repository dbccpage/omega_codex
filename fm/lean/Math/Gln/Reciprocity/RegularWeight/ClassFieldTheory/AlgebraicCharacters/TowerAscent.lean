import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorPolarisation
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace DisjointPolarisedMonotone

theorem disj_trans {K K₁ L Y Y' : Fld} (h1 : LinearlyDisjointFromGalois K K₁ Y) (h2 : LinearlyDisjointFromGalois K₁ L Y') (le : Y ≤ Y') :
    LinearlyDisjointFromGalois K L Y := by
  intro g hg
  obtain ⟨h, hh, e⟩ := h1 g hg
  obtain ⟨k, hk, e'⟩ := h2 h hh
  refine ⟨k, hk, ?_⟩
  have := mul_mem (Gal_anti le e') e
  simpa [mul_assoc] using this

theorem polS_of_le {p : ℕ} [Fact p.Prime] {K L : Fld} {e : ℤ} {n : ℕ} {r : Rep n (Ol p)} (le : K ≤ L)
    (h : IsSymmetricallyPolarised K e r) : IsSymmetricallyPolarised L e r := by
  unfold IsSymmetricallyPolarised AutomorphicRepresentationsGL.PolOddE at *
  intro c hc
  obtain ⟨J, h1, h2, h3⟩ := h c hc
  exact ⟨J, h1, h2, fun g hg => h3 g (Gal_anti le hg)⟩

theorem notOff {p : ℕ} [Fact p.Prime] {P : Ideal Zb} (hp : (p : Zb) ∈ P) : ¬ Off {p} P :=
  fun o => o p (Finset.mem_singleton_self p) Fact.out hp

theorem kp_le_self_field (K : Fld) : kp K ≤ K := by
  unfold kp
  exact inf_le_left

end DisjointPolarisedMonotone

theorem characterOverSplitTower_holds : CharacterOverSplitTower := by
  intro H cp c0 p _ ι K Y e a hK hav hW
  obtain ⟨-, -, -, -, -, -, hFl, -, -, -, -, -, hPH, hBc⟩ := H
  let S : Set (Ideal Zb) := {P | P.IsMaximal ∧ (p : Zb) ∈ P}
  have hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off {p} P := fun P hP => ⟨hP.1, DisjointPolarisedMonotone.notOff hP.2⟩
  have inv : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S := fun P hP g _ =>
    ⟨LocalLiftingRing.smul_max g hP.1, PolarisedDeformation.mh1.nat_mem_smul.2 hP.2⟩
  obtain ⟨K₁, t1, f1, -, d1, sp1, -⟩ := PolarisedDeformation.mm1.enlarge2 hFl hK hav.fin hav.gal
    (inferInstance : FiniteDimensional ℚ (⊥ : Fld)) PolarisedDeformation.mt2.galOver_bot (Z := ∅) hS (fun P h => by simp at h) inv
  have le1 : K ≤ K₁ := PolarisedDeformation.hu.le_of_fieldTower₂ t1
  haveI : FiniteDimensional ℚ K₁ := f1.1.fd
  letI : NumberField K₁ := CharactersWithLocalConditions.nf K₁
  have spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K₁ P := fun P hP hp => (sp1 P ⟨hP, hp⟩).1
  obtain ⟨θ, χ₁, N, hA1, hPS, hPc, hN, hcl⟩ := c0 p ι K₁ e a f1 spl (AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le hW hK f1 le1)
  haveI := hN
  obtain ⟨N', hNN', fN', gN'⟩ := PolarisedDeformation.kb.gal_closure N
  obtain ⟨Y', fY', gY', hYY', hKY'⟩ := DworkFamily.M.MonodromyResidueSums.gal_closure Y K₁ hav.fin inferInstance
  have gX : GalOver (kp K₁) Y' :=
    ⟨(DisjointPolarisedMonotone.kp_le_self_field K₁).trans hKY', fun g _ h hh => gY'.2 g (Gal_bot g) h hh⟩
  obtain ⟨L, t2, fL, -, d2, -, lz⟩ := PolarisedDeformation.mm1.enlarge2 hFl f1 fY' gX fN' gN' (S := ∅) (Z := S)
    (fun P h => by simp at h) hS (fun P h => by simp at h)
  have le2 : K₁ ≤ L := PolarisedDeformation.hu.le_of_fieldTower₂ t2
  haveI : FiniteDimensional ℚ L := fL.1.fd
  letI nfL : NumberField L := CharactersWithLocalConditions.nf L
  obtain ⟨χ, hA, -⟩ := hBc p 1 ι K₁ L e (fun j => {a j}) (c1 θ) χ₁ one_pos f1 fL le2 hA1 (PolarisedDeformation.hi.irr_one _ _)
  have hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L P ≤ Gal N := fun P hP hp =>
    (lz P ⟨hP, hp⟩ (by simp)).trans (Gal_anti hNN')
  refine ⟨L, nfL, θ, χ, t1.trans t2, fL, DisjointPolarisedMonotone.disj_trans d1 d2 hYY', hA,
    fun P hP hp => (hcl L χ t2 hA P hP hp (hloc P hP hp)).1, DisjointPolarisedMonotone.polS_of_le le2 hPS,
    fun P hP hp => ⟨(hcl L χ t2 hA P hP hp (hloc P hP hp)).2, ?_⟩⟩
  exact PadicHodge.deRham_restrict_iso (hPH p).1 inferInstance (loc_mono le2) ⟨1, fun h _ => by simp⟩ (hPc P hP hp).2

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
namespace SplitCharacterConstruction

theorem exists_principalSeries_of_unitary_gl1 {K : Fld} [NumberField K] (χ : Cusp K (Fin 1)) (u : χ.Unitary) (P : Ideal Zb)
    (hP : P.IsMaximal) : ∃ X, IsUnlinkedPrincipalSeries χ P X := by
  obtain ⟨κ, hκ⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  subst hκ
  exact ⟨_, PolarisedDeformation.quotientKrullDim.isUnlinkedPrincipalSeries_heckeChar κ u P hP _ fun _ _ => rfl⟩

theorem algebraicCharactersSplitOverP_of (H : Hyp) (h2 : DeRhamCharacterAutomorphic) (h3 : GaloisCharacterExists) : AlgebraicCharactersSplitOverP := by
  have H' := H
  obtain ⟨-, -, -, -, -, hAt, -, -, -, hKill, -, -, -, -⟩ := H'
  intro p _ ι K _ e a hK hS hW
  obtain ⟨θ, N₁, hR, hU, hP, hT, hS', hN₁, hC⟩ := h3 H p K e a hK hS hW
  obtain ⟨χ, hχ⟩ := h2 H p ι K e a θ hK hR hU hP hT
  have uχ : χ.Unitary := hχ.conjSelfDual₂.1
  obtain ⟨N₂, fN₂, -, hk⟩ := hKill 1 K χ {P | P.IsMaximal ∧ (p : Zb) ∈ P} {p} hK uχ
    (fun P hP => DisjointPolarisedMonotone.notOff hP.2)
  haveI := hN₁
  haveI := fN₂
  refine ⟨θ, χ, N₁ ⊔ N₂, hχ, hS', hP, inferInstance, fun K' _ χ' hKK' hA P hPm hpP hl => ?_⟩
  have l1 : loc K' P ≤ Gal N₁ := hl.trans (Gal_anti le_sup_left)
  have l2 : loc K' P ≤ Gal N₂ := hl.trans (Gal_anti le_sup_right)
  have le : K ≤ K' := PolarisedDeformation.hu.le_of_fieldTower₂ hKK'
  have bc : IsWeakBaseChangeOf χ χ' := (((hAt p 1 K ι χ e (c1 θ)).2 one_pos uχ hχ.att).1 K' χ' le).2 hA.att
  exact ⟨(hk K' χ' hKK' hA.conjSelfDual₂.1 bc P ⟨hPm, hpP⟩ l2).1 (exists_principalSeries_of_unitary_gl1 χ uχ P hPm), hC K' hKK' P hPm hpP l1⟩

end SplitCharacterConstruction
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

theorem characterTransfer_of_splitTower (h1 : CharacterPurityAwayFromP) (h2 : DeRhamCharacterAutomorphic) (h3 : GaloisCharacterExists) (h5 : CharacterOverSplitTower) : TrC := by
  intro a b c d e f g h i j k l m n
  have H : Hyp := ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩
  have cp : AlgebraicCharacterPure := fun p _ ι K _ e w θ hK => ⟨h1 H p ι K e w θ hK, h2 H p ι K e w θ hK⟩
  have c0 : AlgebraicCharactersSplitOverP := SplitCharacterConstruction.algebraicCharactersSplitOverP_of H h2 h3
  exact ⟨cp, c0, h5 H cp c0⟩

theorem characterTransfer_of_purity_automorphic_exists (h1 : CharacterPurityAwayFromP) (h2 : DeRhamCharacterAutomorphic) (h3 : GaloisCharacterExists) : TrC := characterTransfer_of_splitTower h1 h2 h3 characterOverSplitTower_holds

end AlgebraicCharacterPurity
end DeRhamReciprocity.F

end
end
section

namespace DeRhamReciprocity.F.AlgebraicCharacterPurity

theorem deRhamCharacterAutomorphic_holds : DeRhamCharacterAutomorphic := CharacterAutomorphy.deRhamCharacterAutomorphic₂

theorem GaloisCharacterFromLocal.galoisCharacterOfLocal_holds : GaloisCharacterFromLocal.GaloisCharacterOfLocal := GaloisCharacterExistence.galoisCharacterOfLocal_holds

theorem galoisCharacterExists_of_locCh (hl : GaloisCharacterFromLocal.LocalCrystallineCharacterExists) : GaloisCharacterExists := GaloisCharacterFromLocal.galCh_of GaloisCharacterFromLocal.galoisCharacterOfLocal_holds hl

theorem trC_of_pur_of_locCh (h1 : CharacterPurityAwayFromP) (hl : GaloisCharacterFromLocal.LocalCrystallineCharacterExists) : TrC := characterTransfer_of_purity_automorphic_exists h1 deRhamCharacterAutomorphic_holds (galoisCharacterExists_of_locCh hl)

end DeRhamReciprocity.F.AlgebraicCharacterPurity

end
