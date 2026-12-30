import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Crystallinity
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
section
open NumberField Matrix MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula SimpleTraceFormula.Iw
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.RefinementOfIwahoriFixedVector
theorem hasIwahoriEigenvector_of_fix (E : CharactersWithLocalConditions.Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)) (g : ρ.Good)
    (hf : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw w N)) : ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ρ α := by
  let m : MeasurableSpace (GLv (Fin N) w) := borel _
  have : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
  have : LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := SimpleTraceFormula.exists_isTwoSidedHaarMeasure_generalLinear (v := w) (n := N)
  have O := SimpleTraceFormula.operatorDatum
  have hs := g.1
  have := fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w ρ.π g.1 g.2) (I_open (v := w) (n := N))
  obtain ⟨y, y0, hy⟩ := hf
  have : Nontrivial (fx ρ.π (AutomorphicRepresentationsGL.Iw w N)) := ⟨⟨⟨y, hy⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨χ, x, x0, hx⟩ := SimpleTraceFormula.Iw.eig (V := fx ρ.π (AutomorphicRepresentationsGL.Iw w N))
    (fun a : {a : Fin N → ℤ // Antitone a} => IwahoriHeckeOperator₃ hs a.1) (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs)
  obtain ⟨α, hα, -⟩ := NonPolarizableAndCovers.IwahoriCharacterEigenvector.ev_of_char μ O hs x x0 χ hx
  exact ⟨α, hα⟩
end EichlerShimuraIwahori.RefinementOfIwahoriFixedVector
end
end
section
open scoped NumberField Matrix Classical
open Polynomial
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AutomorphicRepresentationsGL (Cusp)
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace EichlerShimuraIwahori.IwahoriInertiaUnipotent₂
theorem pow_eq_zero_of_nil {F : Type} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (h : IsNilpotent M) :
    M ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have h2 : M.charpoly = X ^ n := by
    have := sub_eq_zero.1 (h1.eq_zero)
    simpa using this
  have h3 := Matrix.aeval_self_charpoly M
  rw [h2] at h3
  simpa using h3
theorem inertia_sub_one_pow_eq_zero_of_iwahori (h : EichlerShimuraIwahori.EichlerShimuraIwahoriAnyRank) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (n : ℕ) (hn : 0 < n)
    (π : Cusp K (Fin n)) (r : Rep n (Ol p)) (P : Ideal Zb) (_hF : PolarisedDeformation.Fd K) (hc : PolarisedDeformation.IsUnitaryConjSelfDual π) (hra : π.IsRegularAlgebraic)
    (ha : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) (hP : P.IsMaximal) (hsp : PolarisedDeformation.Spl K P)
    (hp : (p : Zb) ∉ P) (hI : PolarisedDeformation.HasIwahoriFixedVector π P) : ∀ g ∈ Ine P ⊓ Gal K, ((gen r g).val - 1) ^ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, hcm, hcj⟩ := hc
  let _ := hcm
  let w : AdelicSymplecticBasics.Pl K := (PolarisedDeformation.pt K P hP).v
  obtain ⟨rep, B, hB⟩ := ha
  have fr := AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB
  let v : UnitarySimilitudeShimura.Over K w := ⟨P, hP, rfl⟩
  have hw : w ∉ UnitaryTraceFormula.ovP K p := fun h' => hp ((UnitarySimilitudeShimura.Cg.nat_over v p).1 h')
  have hcw : UnitaryLift.cP w ≠ w := (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists w P).2 ⟨hP, rfl⟩)).1 hsp
  obtain ⟨hP', hfix⟩ := hI
  have hfix' : AutomorphicRepresentationsGL.Fixes (π.loc w) (AutomorphicRepresentationsGL.Iw w (m + 1)) := hfix
  obtain ⟨α, hα⟩ := EichlerShimuraIwahori.RefinementOfIwahoriFixedVector.hasIwahoriEigenvector_of_fix K w (m + 1) (π.loc w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _) hfix'
  have E := h K p ι m π r ⟨hra, hcj⟩ rep hs fr w v α hw hcw hα
  intro g hg
  exact pow_eq_zero_of_nil _ (E.2 g hg)
end EichlerShimuraIwahori.IwahoriInertiaUnipotent₂
end
end
