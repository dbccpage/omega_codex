import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.EndFamilyBlock
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.WeightRangeChoice
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Approximation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.LocalBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.TracesOfPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.InjectiveChart
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.OperatorRelation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.RelativeTangentSpace
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.AntidiagonalInvolutions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.BoundedTangentVectors
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.TangentDimensionBound
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.JordanBases
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.HodgeTypeIntersection
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.DefiniteGroupConstituents
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.HeckeModuleExtension
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.SphericalEigenvalues
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.AutomorphicData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.BaseExistence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.IsotypicDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.IwahoriFixedVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.IntegralEigenvalues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.CyclotomicSplitting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.SatakeMultiset
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Nilpotence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.LocalComponentEmbedding
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.DoubleCosetLevelChange
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.Main
import Gln.Reciprocity.RegularWeight.Algebra.Patching.LimitOfModels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.Algebra.Patching.FirstOrderDeterminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.RepresentationFromTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.HeckePolynomialCongruence
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.IntegralExtensionHomomorphism
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.ZAsLm
variable {m : ℕ}

theorem blk_mul {A : Type} [CommRing A] {pol : Prop} {L : Fld} {K : Subgroup G} {a : G → A} {ρ : G → BlockMatrix₃ m A}
    (hG : IsBlockInducedHom pol L K a ρ) {g h : G} (hg : g ∈ K) (hh : h ∈ K) (hgL : g ∈ Gal L) :
    (ρ (g * h)).toBlocks₁₁ = (ρ g).toBlocks₁₁ * (ρ h).toBlocks₁₁ := by
  rw [hG.hom g hg h hh]
  have h0 := (hG.ev g hg hgL).1
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (ρ g), ← Matrix.fromBlocks_toBlocks (ρ h)]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, h0, Matrix.zero_mul, add_zero]

theorem blk_pow {A : Type} [CommRing A] {pol : Prop} {L : Fld} {K : Subgroup G} {a : G → A} {ρ : G → BlockMatrix₃ m A}
    (hG : IsBlockInducedHom pol L K a ρ) {g : G} (hg : g ∈ K) (hgL : g ∈ Gal L) :
    ∀ j : ℕ, (ρ (g ^ j)).toBlocks₁₁ = (ρ g).toBlocks₁₁ ^ j
  | 0 => by
    rw [pow_zero, pow_zero, hG.one]
    ext i i'; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  | j + 1 => by
    rw [pow_succ, pow_succ, blk_mul hG (K.pow_mem hg j) hg ((Gal L).pow_mem hgL j), blk_pow hG hg hgL j]

def sdM {R : Type} [CommRing R] (f : R[X]) (n : ℕ) : Matrix (Fin (n - 1 + n)) (Fin (n - 1 + n)) R :=
  if hn : n = 0 then 0
  else (f.derivative.sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by lia⟩
    (fun j ↦ if ↑j = n - 2 then 1 else (if ↑j = 2 * n - 2 then n else 0))

theorem sdM_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : R[X]) (n : ℕ) :
    sdM (f.map φ) n = (sdM f n).map φ := by
  unfold sdM
  split_ifs with hn
  · ext i j; simp
  · rw [derivative_map, Polynomial.sylvester_map_map]
    ext i j
    simp only [Matrix.updateRow_apply, Matrix.map_apply]
    split_ifs <;> simp

theorem discr_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : Function.Injective φ)
    (f : R[X]) : (f.map φ).discr = φ f.discr := by
  have hd : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective hφ f
  have e1 : (f.map φ).discr = (sdM (f.map φ) (f.map φ).natDegree).det *
      (-1) ^ ((f.map φ).natDegree * ((f.map φ).natDegree - 1) / 2) := rfl
  have e2 : f.discr = (sdM f f.natDegree).det * (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) := rfl
  rw [e1, e2, hd, sdM_map, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

end FramedDeformation.ZAsLm
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.ZAsFn
open FramedDeformation.IwahoriSelfPatching FramedDeformation.ZAsSt2

theorem trace_map' {n A C : Type} [Fintype n] [CommRing A] [CommRing C] (f : A →+* C) (M : Matrix n n A) :
    (M.map f).trace = f M.trace := by
  simp [Matrix.trace, map_sum]

theorem finalStep_of (hA : FramedDeformation.IwahoriSelfPatching.T.Alg) : FramedDeformation.ZAsSt2.FinalAlgebraicStep := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h apx hd
  have := h.dom
  let F' := FractionRing Ω.R
  let P : D.T := ⟨P₀, h.pt⟩
  have hGF : Gal K ≤ Gal D.F := by
    rw [h.hF]; exact IntermediateField.fixingSubgroup_le inf_le_left
  have hφK : φ⁻¹ ∈ Gal K := (Subgroup.mem_inf.1 (inv_mem h.fl)).2
  have hφloc : φ⁻¹ ∈ AutomorphyLiftingStatement.loc D.F P₀ :=
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (inv_mem h.fl)).1, hGF hφK⟩
  have hφL : φ⁻¹ ∈ Gal D.L := by rw [h.hL]; exact hφK
  have gρ := (h.ok.locR.1 (Sum.inl P)).gh
  have gR := h.ok.lift.gh
  choose γ hγ hz using fun k : ℕ => apx (φ⁻¹ ^ k) (pow_mem hφK k)
  let z : B.R →+* Ql l := (algebraMap (OE E) (Ql l)).comp z₀.toRingHom
  have hzv : ∀ x, z x = ((z₀ x : OE E) : Ql l) := fun x => rfl
  let g' : B.R →+* F' := (algebraMap Ω.R F').comp ι'.toRingHom
  have hg' : Function.Injective g' := (IsFractionRing.injective Ω.R F').comp h.inj
  let ψ : D.R₀.R →+* F' := (algebraMap Ω.R F').comp ph.toRingHom
  let M' := (D.ρ (Sum.inl P) φ⁻¹).toBlocks₁₁.map ψ
  have hu : ∀ i : Fin m, z (ub i) ≠ 0 := fun i => by
    obtain ⟨y, -, -, hy⟩ := h.ie
    rw [hzv, h.hz (i : ℕ) i.2.le]
    exact (hy i i.2.le).1
  have hg'u : ∀ i : Fin m, g' (ub i) ≠ 0 := fun i e => hu i (by
    rw [show ub i = 0 from hg' (by rw [e, map_zero]), map_zero])
  have htr : ∀ k, (M' ^ k).trace = g' (X (γ k)) := fun k => by
    have e1 := h.tr P (φ⁻¹ ^ k) (pow_mem hφloc k) (γ k) fun n => ⟨(hγ k n).1, (hγ k n).2.2⟩
    rw [← Matrix.map_pow, ← FramedDeformation.ZAsLm.blk_pow gρ hφloc hφL k, trace_map']
    show algebraMap Ω.R F' (ph _) = algebraMap Ω.R F' (ι' _)
    rw [e1]
  have hM' : M' = ((D.ρ (Sum.inl P) φ⁻¹).toBlocks₁₁.map ph).map (algebraMap Ω.R F') := by
    ext i j; rfl
  have : CharZero B.R := RingHom.charZero z
  have : CharZero Ω.R := (RingHom.charZero_iff (ϕ := ι'.toRingHom) h.inj).1 inferInstance
  have : CharZero F' :=
    (RingHom.charZero_iff (ϕ := algebraMap Ω.R F') (IsFractionRing.injective Ω.R F')).1 inferInstance
  have hdisc : M'.charpoly.discr ≠ 0 := by
    rw [hM', Matrix.charpoly_map, FramedDeformation.ZAsLm.discr_map _ (IsFractionRing.injective Ω.R F')]
    exact fun e => hd ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective Ω.R F') _ e)
  let nn : Fin m → B.R := fun i => ((Ideal.absNorm w.asIdeal : ℕ) : B.R) ^ i.val * ub (i + 1)
  let a : Fin m → F' := fun i => g' (nn i) / g' (ub i)
  have hrel : ∀ j, 0 < j →
      (((∏ i, (Polynomial.X - Polynomial.C (a i))) ^ j).sum fun k c => c * (M' ^ k).trace) = 0 := by
    intro j hj
    have e := congrArg g' (h.auxTermOne γ (fun k n => ⟨(hγ k n).1, (hγ k n).2.1⟩) j hj)
    rw [map_zero, FramedDeformation.ZAsLm2.psum_map, Polynomial.map_pow, FramedDeformation.ZAsLm2.map_iwahoriLinearFactorProduct_eq_C_mul_prod g' m _ ub hg'u, mul_pow,
      ← Polynomial.C_pow, FramedDeformation.ZAsLm2.psum_C_mul] at e
    simp_rw [htr]
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hg'u i))
  have hpow := (hA m F' M' a).2 hdisc hrel
  have hQl : ∀ k, (((D.R' (φ⁻¹ ^ k)).toBlocks₁₁.trace : OE E) : Ql l) = ∑ i, (aU w u i) ^ k := fun k => by
    have e := FramedDeformation.ZAsLm2.tr_div g' hg' z k (X (γ k)) nn (fun i => ub i) hu (by rw [← htr k]; exact hpow k)
    rw [hzv, hz k] at e
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    show z (nn i) / z (ub i) = aU w u i
    rw [map_mul, map_pow, map_natCast, hzv, hzv, h.hz _ i.2.le, h.hz _ (by omega : (i : ℕ) + 1 ≤ m)]
    rfl
  have hM0 : (gen r φ⁻¹).val = (D.R' φ⁻¹).toBlocks₁₁.map (algebraMap (OE E) (Ql l)) := (h.hR φ⁻¹ hφK).symm
  refine (hA m (Ql l) (gen r φ⁻¹).val (aU w u)).1 fun k hk => ?_
  rw [hM0, ← Matrix.map_pow, ← FramedDeformation.ZAsLm.blk_pow gR (hGF hφK) hφL k, trace_map', ← hQl k]
  rfl

end FramedDeformation.ZAsFn
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.ZAsPre

theorem multiplicitiesOfEichlerShimura_of_representativeNear (hG : FramedDeformation.IwahoriSelfPatching.T.GlobalDataWithPrescribedPlace) (hW : FramedDeformation.IwahoriSelfPatching.T.TaylorWilesDataExist) (hA : FramedDeformation.IwahoriSelfPatching.T.AutEndU) (hP : FramedDeformation.IwahoriSelfPatching.T.LargePrimeWithTraces)
    (hAl : FramedDeformation.IwahoriSelfPatching.T.Alg) (hB : FramedDeformation.T.BoxLaw) (hC : FramedDeformation.CrystallineBox.CrystallineAnyWeight) (h1 : FramedDeformation.ZAsSt2.IwahoriApproximation) (h2 : FramedDeformation.ZAsSt2.Uni)
    (h3 : FramedDeformation.ZAsSt2.DiscriminantDimensionCount) : FramedDeformation.IwahoriSelfPatching.T.MultiplicitiesOfEichlerShimura :=
  FramedDeformation.ZAsSt.assemble (FramedDeformation.BoxChoice.weightRangeChoice_of_boxLaw_of_crystallineAnyWeight hB hC) FramedDeformation.ZAsTw.taylorWilesHypotheses_holds
    (FramedDeformation.ZAsSt2.core_of h1 h2 h3 (FramedDeformation.ZAsFn.finalStep_of hAl)) hG hW hA hP

end FramedDeformation.ZAsPre
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false

theorem FramedDeformation.IwahoriSelfPatching.multiplicitiesOfEichlerShimura_of_boxLaw (hG : FramedDeformation.IwahoriSelfPatching.T.GlobalDataWithPrescribedPlace) (hW : FramedDeformation.IwahoriSelfPatching.T.TaylorWilesDataExist) (hA : FramedDeformation.IwahoriSelfPatching.T.AutEndU) (hP : FramedDeformation.IwahoriSelfPatching.T.LargePrimeWithTraces)
    (hDS : FramedDeformation.IwahoriSelfPatching.T.DimSum) (hDU : FramedDeformation.IwahoriSelfPatching.T.UnipotentLiftDimensionBound) (hBD : FramedDeformation.IwahoriSelfPatching.T.BoxDim) (hAl : FramedDeformation.IwahoriSelfPatching.T.Alg)
    (hFR : FramedDeformation.IwahoriSelfPatching.T.FrobRc) (hBL : FramedDeformation.T.BoxLaw) (hC : FramedDeformation.CrystallineBox.CrystallineAnyWeight) (hTD : AutomorphyLifting.X.TameLiftingRingDimension) : FramedDeformation.IwahoriSelfPatching.T.MultiplicitiesOfEichlerShimura :=
  FramedDeformation.ZAsPre.multiplicitiesOfEichlerShimura_of_representativeNear hG hW hA hP hAl hBL hC FramedDeformation.ZAsSt2.iwahoriApproximation_holds (FramedDeformation.ZAsSt2.uni_holds hAl)
    (FramedDeformation.ZAsSt2.discriminantDimensionCount_of_boxDim hDS hDU hFR hTD hBD hBL)

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.BoxFrobenius

theorem frob : FramedDeformation.IwahoriSelfPatching.T.FrobRc := by
  intro K _ w P ϖ φ hov hu _ hrc
  have hmax : P.IsMaximal := hov.1
  have hW : φ⁻¹ ∈ (WeilDeligneTheory.Pt.mk K inferInstance w P hov.1 hov.2).W := by
    by_contra hn
    have e : TameTaylorWilesSystems.rc w P φ⁻¹ = 0 := by
      simp only [TameTaylorWilesSystems.rc, dif_pos hov, WeilDeligneTheory.subgroupExtendByZero₃, dif_neg hn]
    rw [e] at hrc
    exact ϖ.ne_zero hrc.symm
  have e1 : ((WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk K inferInstance w P hov.1 hov.2) ⟨φ⁻¹, hW⟩ : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) = ϖ := by
    rw [← hrc]
    simp only [TameTaylorWilesSystems.rc, dif_pos hov, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hW]
  have e2 := WeilDeligneTheory.F.rec_val ClassFieldsTheory.reciprocity_main_statements.classFieldTheory_of_inputs (WeilDeligneTheory.Pt.mk K inferInstance w P hov.1 hov.2) ⟨φ⁻¹, hW⟩
  rw [e1, hu] at e2
  have e3 : WeilDeligneTheory.deg K P φ⁻¹ = -1 := (WithZero.exp_injective e2).symm
  have h1 := (WeilDeligneTheory.isDeg_deg hW)
  rw [e3] at h1
  have h2 := h1.inv
  rw [inv_inv, neg_neg] at h2
  exact Or.inl (WeilDeligneTheory.frob_iff.2 h2)

end FramedDeformation.BoxFrobenius
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.BoxDimension

theorem boxDim : FramedDeformation.IwahoriSelfPatching.T.BoxDim := by
  intro l n _ E k P ρb R ρ 𝔭 lo hi S hp hl hbox
  obtain ⟨J, hcut, hJ, -⟩ := AutomorphyLifting.X.TameUnipotentConjugacy.box PerfectRingCohomology.dimLe S lo hi
  have hle : J ≤ 𝔭 := by
    intro r hr
    by_contra hr'
    obtain ⟨x, hx, hxr⟩ := (LocalLiftingRing.dens l E R S.fd).1 𝔭 hp hl r hr'
    obtain ⟨⟨σ, hσ⟩, hL⟩ := (LocalLiftingRing.ptInt l E R x S.fd).2.2 n (loc k P) ρb ρ S.univ.1
    have hσ' : IsPt (loc k P) ρ (x : R.R →+* Ql l) (cj 1 σ) := by rw [LocalLiftingRing.conjRep_one₂]; exact hσ
    exact hxr (hcut σ 1 x (hbox x hx σ hσ) (hL σ hσ) hσ' hr)
  exact (PolarisedDeformation.ca1.quotientKrullDim_antitone (sup_le_sup_right hle _)).trans hJ

end FramedDeformation.BoxDimension
end
end
section

namespace FramedDeformation.IwahoriSelfPatching
theorem boxDim_holds : T.BoxDim := FramedDeformation.BoxDimension.boxDim
theorem alg_holds : T.Alg := FramedDeformation.PowerTracesOfDiscriminant.alg_all
theorem frobRc_holds : T.FrobRc := FramedDeformation.BoxFrobenius.frob
end FramedDeformation.IwahoriSelfPatching

end
section

open FramedDeformation.PatchedFullnessStatements FramedDeformation.GlobalPatchedRing

theorem FramedDeformation.IwahoriSelfPatching.fullInjective_holds : FramedDeformation.IwahoriSelfPatching.T.FullInjective :=
  FramedDeformation.FullInjectiveAssembly.fullInjective_of_chart tangentCount_holds uLm_holds patchedRingMapShape_holds seed_holds dilatedPointsGivePatchedPoints_holds congruenceImpliesNear_holds pointsDetectZero_holds FramedDeformation.NearPointGluing.glue
    FramedDeformation.FramedLiftFibre.fib conjugationFrameVariableCount_holds FramedDeformation.PatchedFullnessTrace.trC ptGlue_holds copDom_holds chart_holds blockGroupRigidity_holds
    (blockRepresentationFromTraces_of_generalLinear repOne_holds) centraliserOverDomain_holds (FramedDeformation.GlobalPatchedRing.dilInj_of FramedDeformation.dilate_holds FramedDeformation.fibDim_holds) FramedDeformation.fibDim_holds

theorem FramedDeformation.IwahoriSelfPatching.fastConvergence_holds : FramedDeformation.IwahoriSelfPatching.T.FastConvergence := FramedDeformation.CosetFastApproximation.fast_convergence

theorem FramedDeformation.IwahoriSelfPatching.largePrimeWithTraces_holds (hE : FramedDeformation.IwahoriSelfPatching.T.RelativeDimensionBound) : FramedDeformation.IwahoriSelfPatching.T.LargePrimeWithTraces :=
  FramedDeformation.KernelCompositionRelation.largePrimeWithTraces_of (existsPatchedRing_holds (existsUniversalFramedLift_holds FramedDeformation.repr_holds)) patchedRingGeneration_holds
    (patchedRingTangent_of_derivationsEqSelmer_qTr (derivationsEqSelmer_holds FramedDeformation.GreenbergWiles₄.qTr_holds) FramedDeformation.GreenbergWiles₄.qTr_holds) patchedRingPoints_holds FramedDeformation.IwahoriSelfPatching.fullInjective_holds FramedDeformation.IwahoriSelfPatching.fastConvergence_holds hE
    FramedDeformation.poitouTateModPrimePow_holds

end
section

namespace FramedDeformation.IwahoriSelfPatching
theorem multiplicitiesOfEichlerShimura_of_autEnd (h : T.AutEndU) : T.MultiplicitiesOfEichlerShimura :=
  multiplicitiesOfEichlerShimura_of_boxLaw (globalDataWithPrescribedPlace_holds AutomorphicTensorProduct.TensorProductFromCohomology.fieldConstructions_unconditional) taylorWilesDataExist_holds h (largePrimeWithTraces_holds relativeDimensionBound_holds) dimSum_holds
    (unipotentLiftDimensionBound_of_algTan (algTan_holds jordanForm_valid regEx_holds minRel_holds)) boxDim_holds alg_holds frobRc_holds
    boxLaw_holds CrystallineBox.crystallineAnyWeight₂ (AutomorphyLifting.X.tameLiftingRingDimension_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
end FramedDeformation.IwahoriSelfPatching
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace FramedDeformation.NilpotentPowerTrace

theorem psum_trace {F : Type} [Field F] {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (p : F[X]) :
    (p.sum fun k c => c * (M ^ k).trace) = (aeval M p).trace := by
  rw [aeval_eq_sum_range, Matrix.trace_sum,
    sum_over_range' p (f := fun k c => c * (M ^ k).trace) (fun n => zero_mul _) (p.natDegree + 1) (Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]

theorem aeval_pow_card_zero {F : Type} [Field F] [IsAlgClosed F] {m : ℕ} (M : Matrix (Fin m) (Fin m) F)
    (P : F[X]) (hP : ∀ r, M.charpoly.IsRoot r → P.IsRoot r) :
    (aeval M P) ^ M.charpoly.roots.card = 0 := by
  have hmon := M.charpoly_monic
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree
  have hdvd : M.charpoly ∣ P ^ M.charpoly.roots.card := by
    have h1 := Multiset.prod_dvd_prod_of_dvd (S := M.charpoly.roots) (fun a => X - C a) (fun _ => P)
      (fun a ha => dvd_iff_isRoot.mpr (hP a (isRoot_of_mem_roots ha)))
    rw [hsplit, Multiset.map_const', Multiset.prod_replicate] at h1
    exact h1
  obtain ⟨c, hc⟩ := hdvd
  rw [← map_pow, hc, map_mul, Matrix.aeval_self_charpoly, zero_mul]

theorem trace_pow_zero {F : Type} [Field F] [IsAlgClosed F] {m : ℕ} (M : Matrix (Fin m) (Fin m) F)
    (P : F[X]) (hP : ∀ r, M.charpoly.IsRoot r → P.IsRoot r) (j : ℕ) (hj : 0 < j) :
    ((P ^ j).sum fun k c => c * (M ^ k).trace) = 0 := by
  rw [psum_trace, map_pow]
  have hn : IsNilpotent (aeval M P) := ⟨_, aeval_pow_card_zero M P hP⟩
  exact (Matrix.isNilpotent_trace_of_isNilpotent (hn.pow_of_pos hj.ne')).eq_zero

theorem isRoot_iwahoriLinearFactorProduct {F : Type} [Field F] (m q : ℕ) (lam : ℕ → F) (hl : ∀ i ≤ m, lam i ≠ 0) (x : F)
    (hx : ∃ i : Fin m, x = (q : F) ^ i.val * lam (i + 1) / lam i) : (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q lam).IsRoot x := by
  obtain ⟨i, rfl⟩ := hx
  unfold FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct
  rw [IsRoot, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have h0 : lam (i : ℕ) ≠ 0 := hl i i.isLt.le
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [mul_div_cancel₀ _ h0, sub_self]

end FramedDeformation.NilpotentPowerTrace
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.TraceNilpotentStatement

theorem trNil_holds : T.TrNil := by
  intro l _ m q M lam j hj hl hroot
  exact FramedDeformation.NilpotentPowerTrace.trace_pow_zero M _ (fun r hr => FramedDeformation.NilpotentPowerTrace.isRoot_iwahoriLinearFactorProduct m q lam hl r (hroot r hr)) j hj

end FramedDeformation.TraceNilpotentStatement

end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.EichlerShimuraBaseChange
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.HeckeModuleExtensionStatements FramedDeformation.IwahoriOperatorCoefficients FramedDeformation.EichlerShimuraPolynomialAction FramedDeformation.EndomorphismPowerBaseChange FramedDeformation.EigenvaluePullback FramedDeformation.UnipotentBaseChange

theorem sum_map' {A B N : Type} [CommRing A] [CommRing B] [AddCommMonoid N] (f : A →+* B) (P : Polynomial A)
    (g : ℕ → B → N) (hg : ∀ k, g k 0 = 0) : (P.map f).sum g = P.sum fun k c => g k (f c) := by
  rw [Polynomial.sum_over_range' _ hg (P.natDegree + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)),
    Polynomial.sum_over_range' _ (fun k => by simp [hg]) (P.natDegree + 1) (Nat.lt_succ_self _)]
  simp [Polynomial.coeff_map]

theorem baseChange_end_sum {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] {κ : Type}
    (s : Finset κ) (F : κ → Module.End R M) : (∑ k ∈ s, F k).baseChange S = ∑ k ∈ s, (F k).baseChange S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.baseChange_add, ih]

section es
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ}
  {H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)}
  {act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M}
  {eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)} {ix : H.Xc → 𝒜.A.X} {U₀ : Set (Ideal Zb)} {u : ℕ → Ql l} {φ : G} {e : ℕ}

def eigenvaluesExtendedByOne (m : ℕ) (lam : ℕ → Ql l) (i : ℕ) : Ql l := if i < m + 1 then lam i else 1

theorem ev_uV' (lam : ℕ → Ql l) :
    (MvPolynomial.eval₂Hom (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k)) ∘ uV' (E := E) m =
      eigenvaluesExtendedByOne m lam := by
  funext i
  simp only [Function.comp_apply, uV', eigenvaluesExtendedByOne]
  split_ifs <;> simp

theorem esR (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hQ : Q.Ok l n D.F D.L D.T) (hL : LevelActionRealisesUVia 𝒜 w ϖ Q n H act eM)
    (hinj : Function.Injective (baseChangeToForms 𝒜 Q n eM))
    (hrng : LinearMap.range (baseChangeToForms 𝒜 Q n eM) = FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)))
    (hix : ∀ x, H.r x = 𝒜.A.r (ix x) ∧ H.W x = (𝒜.A.V (ix x)).comap (baseChangeToForms 𝒜 Q n eM))
    (hstab : ∀ p x, ∀ v ∈ H.W x, (act p).baseChange (Ql l) v ∈ H.W x)
    (x : H.Xc) (hirr : Irr (Gal D.L) (gen (H.r x))) (j : ℕ) (hj : 0 < j) :
    ∀ v ∈ H.W x, ((act (∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV k) *
      (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m (Ideal.absNorm w.asIdeal) FramedDeformation.IwahoriSelfPatching.uV ^ j).sum fun k c => act c * H.t (φ⁻¹ ^ k)) ^ e).baseChange
        (Ql l) v = 0 := by
  have hirr' : Irr (Gal D.L) (gen (𝒜.A.r (ix x))) := by rw [← (hix x).1]; exact hirr
  set q₀ := Ideal.absNorm w.asIdeal with hq₀
  set P' := (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (uV' (E := E) m)) ^ j with hP'
  have hP : (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := PlacesAwayFromTaylorWiles D Q) (q := q) (m := m))) ^ j =
      P'.map (rU E q m (PlacesAwayFromTaylorWiles D Q)).toRingHom := by
    rw [iwahoriLinearFactorProduct_variables, Polynomial.map_pow]
  have hsum : ((FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ FramedDeformation.IwahoriSelfPatching.uV) ^ j).sum (fun k c => act c * H.t (φ⁻¹ ^ k)) =
      P'.sum (fun k c => act (rU E q m (PlacesAwayFromTaylorWiles D Q) c) * H.t (φ⁻¹ ^ k)) := by
    rw [hP, sum_map' _ _ _ (fun k => by simp)]
    rfl
  have hφG : φ⁻¹ ∈ Gal D.L := inv_mem hW.gal
  set tk : ℕ → Ql l := fun k => (gen (H.r x) (φ⁻¹ ^ k)).val.trace with htk
  choose T hTadj hTe using fun p => act_op 𝒜 w ϖ Q n H act eM hL p
  set Pi' : MvPolynomial (Fin (m + 1)) (OE E) := ∏ k : Fin (m + 1), MvPolynomial.X k with hPi'
  have hΦ : ∀ v ∈ H.W x, (act (∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV k) *
      P'.sum (fun k c => act (rU E q m (PlacesAwayFromTaylorWiles D Q) c) * H.t (φ⁻¹ ^ k))).baseChange (Ql l) v =
      ∑ k ∈ P'.support, tk k • (act (rU E q m (PlacesAwayFromTaylorWiles D Q) (Pi' * P'.coeff k))).baseChange (Ql l) v := by
    intro v hv
    rw [LinearMap.baseChange_mul, Module.End.mul_apply, prod_iwahoriVariables, Polynomial.sum_def, baseChange_end_sum,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.baseChange_mul, Module.End.mul_apply, H.tr _ (pow_mem hφG k) x v hv, map_smul, map_smul,
      ← Module.End.mul_apply, ← LinearMap.baseChange_mul, ← map_mul, ← map_mul]
  refine nilpotent_baseChange_of_intertwining hW hQ hinj hrng hix x hirr' _ (∑ k ∈ P'.support, tk k • T (Pi' * P'.coeff k))
    (Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hTadj _) _) ?_ ?_
  · intro v hv
    rw [hsum, hΦ v hv]
    refine ⟨Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hstab _ x v hv), ?_⟩
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hTe, LinearMap.smul_apply]
  · intro f hf lam hlam
    obtain ⟨v, hv, rfl, hev⟩ := eigPull hL hinj hrng hix x f hf lam hlam
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, ← hTe, act_eig act (fun k => lam k) v hev, map_smul, smul_smul]
    rw [← Finset.sum_smul]
    by_cases hv0 : baseChangeToForms 𝒜 Q n eM v = 0
    · rw [hv0, smul_zero]
    suffices hs : ∑ k ∈ P'.support, tk k * MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k)
        (Pi' * P'.coeff k) = 0 by rw [hs, zero_smul]
    simp only [MvPolynomial.eval₂_mul]
    by_cases hall : ∀ i ≤ m, lam i ≠ 0
    · have hES := hW.es q Q n hQ (ix x) hirr' _ hf hv0 (eigenvaluesExtendedByOne m lam) (fun i hi =>
        ⟨by simp only [eigenvaluesExtendedByOne, if_pos (Nat.lt_succ_of_le hi)]; exact hall i hi,
         by simp only [eigenvaluesExtendedByOne, if_pos (Nat.lt_succ_of_le hi)]; exact hlam i hi⟩)
      have hTr := FramedDeformation.TraceNilpotentStatement.trNil_holds l m q₀ (gen (𝒜.A.r (ix x)) φ⁻¹).val (eigenvaluesExtendedByOne m lam) j hj
        (fun i hi => by simp only [eigenvaluesExtendedByOne, if_pos (Nat.lt_succ_of_le hi)]; exact hall i hi) (fun y hy => hES y hy)
      have hmap : (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (eigenvaluesExtendedByOne m lam)) ^ j =
          P'.map (MvPolynomial.eval₂Hom (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k)) := by
        rw [hP', Polynomial.map_pow, iwahoriLinearFactorProduct_map_comp, ev_uV']
      rw [hmap, sum_map' _ _ _ (fun k => by simp), Polynomial.sum_def] at hTr
      simp only [MvPolynomial.coe_eval₂Hom] at hTr
      have htkM : ∀ k, tk k = ((gen (𝒜.A.r (ix x)) φ⁻¹).val ^ k).trace := fun k => by
        rw [htk]
        simp only
        rw [gen_pow (H.cont x).1 hφG k, (hix x).1]
      calc ∑ k ∈ P'.support, tk k * (MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k) Pi' *
            MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k) (P'.coeff k))
          = MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k) Pi' *
            ∑ k ∈ P'.support, MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k)
              (P'.coeff k) * ((gen (𝒜.A.r (ix x)) φ⁻¹).val ^ k).trace := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [htkM]
            ring
        _ = 0 := by rw [hTr, mul_zero]
    · push_neg at hall
      obtain ⟨i, hi, h0⟩ := hall
      have hz : MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k) Pi' = 0 := by
        rw [hPi', MvPolynomial.eval₂_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, by omega⟩) (by simpa using h0)
      simp [hz]
end es
end FramedDeformation.EichlerShimuraBaseChange
end
end
section

theorem FramedDeformation.HeckeModuleExtensionStatements.extendedActionRelations_holds : FramedDeformation.HeckeModuleExtensionStatements.T.ExtendedActionRelations := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ e q Q n 𝒜 hW hOk polarization_condition hm hRc hCI hQ hDec H act eM hL hWL hext hcomm
  obtain ⟨hinj, hrng, ix, hix⟩ := hWL
  have hstab := fun p x => FramedDeformation.UnipotentBaseChange.stabAll hW hQ hL hrng hix hext p x
  exact ⟨hext, hcomm, hstab, fun x hirr P hP s hs => FramedDeformation.UnipotentBaseChange.baseChange_trace_sub_rank_pow_eq_zero hW hQ hL hinj hrng hix hstab x hirr P hP s hs,
    fun x hirr j hj => FramedDeformation.EichlerShimuraBaseChange.esR hW hQ hL hinj hrng hix hstab x hirr j hj⟩

end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriOperatorAction
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.TWHeckeAlgebra
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L}
  {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {e : ℕ}
  (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (hTop : TameSemisimpleStatements.T.Top) (hTw : FramedDeformation.LevelCoinductionStatements.T.TwEx) (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e)

def operatorUOnLevel (j : ℕ) : Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n) :=
  (opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j).restrict fun f hf => hW.mem q Q n hy.2.2.2.2.2.1 j f hf

def extendedGeneratorOperator : (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n)
  | Sum.inl (Sum.inl i) => genOp hy hTop hTw (Sum.inl i)
  | Sum.inl (Sum.inr k) => operatorUOnLevel hy hW k
  | Sum.inr z => genOp hy hTop hTw (Sum.inr z)

theorem operatorUOnLevel_comm (j j' : ℕ) : operatorUOnLevel hy hW j * operatorUOnLevel hy hW j' = operatorUOnLevel hy hW j' * operatorUOnLevel hy hW j :=
  LinearMap.ext fun v => Subtype.ext ((hW.comm q Q n hy.2.2.2.2.2.1 j v v.2).1 j')

theorem operatorUOnLevel_gen (j : ℕ) (s : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) :
    operatorUOnLevel hy hW j * genOp hy hTop hTw s = genOp hy hTop hTw s * operatorUOnLevel hy hW j :=
  LinearMap.ext fun v => Subtype.ext ((hW.comm q Q n hy.2.2.2.2.2.1 j v v.2).2 s)

theorem extendedGeneratorOperator_comm (s t : (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) :
    extendedGeneratorOperator hy hTop hTw hW s * extendedGeneratorOperator hy hTop hTw hW t = extendedGeneratorOperator hy hTop hTw hW t * extendedGeneratorOperator hy hTop hTw hW s := by
  rcases s with (i | k) | z <;> rcases t with (i' | k') | z'
  · exact genOp_comm hy hTop hTw _ _
  · exact (operatorUOnLevel_gen hy hTop hTw hW k' _).symm
  · exact genOp_comm hy hTop hTw _ _
  · exact operatorUOnLevel_gen hy hTop hTw hW k _
  · exact operatorUOnLevel_comm hy hW k k'
  · exact operatorUOnLevel_gen hy hTop hTw hW k _
  · exact genOp_comm hy hTop hTw _ _
  · exact (operatorUOnLevel_gen hy hTop hTw hW k' _).symm
  · exact genOp_comm hy hTop hTw _ _

def extendedHeckeAction : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n) :=
  letI := generatedSubalgebraCommRing (OE E) (extendedGeneratorOperator hy hTop hTw hW) (extendedGeneratorOperator_comm hy hTop hTw hW)
  (sAlg (OE E) (extendedGeneratorOperator hy hTop hTw hW)).val.comp (MvPolynomial.aeval (sGen (OE E) (extendedGeneratorOperator hy hTop hTw hW)))

theorem extendedHeckeAction_X (s : (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) :
    extendedHeckeAction hy hTop hTw hW (MvPolynomial.X s) = extendedGeneratorOperator hy hTop hTw hW s := by
  simp [extendedHeckeAction, sGen]
end FramedDeformation.IwahoriOperatorAction
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.HeckeModuleExtendedExists
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.HeckeModuleExtensionStatements FramedDeformation.TWHeckeAlgebra FramedDeformation.IwahoriOperatorAction FramedDeformation.HeckeModuleAssembly

theorem heckeModuleExtendedAction_of (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (h1 : TameSemisimpleStatements.T.TaylorWilesFormsFiniteFree) (h2 : TameSemisimpleStatements.T.Kap) (h4 : TameSemisimpleStatements.T.Stab)
    (h5 : TameSemisimpleStatements.T.Top) (h6 : TameSemisimpleStatements.T.TrX) (h7 : TameSemisimpleStatements.T.Unr) (h8 : TameSemisimpleStatements.T.LocalConditionAtEll) (h9 : TameSemisimpleStatements.T.Tame)
    (h10 : TameSemisimpleStatements.T.Semi) (h11 : TameSemisimpleStatements.T.DenseCl) (h12 : TameSemisimpleStatements.T.UniformOpenSubgroupOfContinuous) (h13 : TameSemisimpleStatements.T.ScalarOnPiecesCommutes)
    (h14 : TameSemisimpleStatements.T.DenseQ) (hTw : FramedDeformation.LevelCoinductionStatements.T.TwEx) : FramedDeformation.HeckeModuleExtensionStatements.T.HeckeModuleExtendedAction := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ e q Q n 𝒜 hW hOk polarization_condition hm hR hC hQ hDec
  have hy : HeckeModuleLevelHypotheses 𝒜 Q n := ⟨hOk, polarization_condition, hm, hR, hC, hQ, hDec⟩
  let actX := extendedHeckeAction hy h5 hTw hW
  let act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n) :=
    actX.comp (MvPolynomial.rename (Sum.map Sum.inl id))
  have hact : Real 𝒜 Q n act := by
    intro s v
    show (actX (MvPolynomial.rename (Sum.map Sum.inl id) (MvPolynomial.X s)) v : 𝒜.Γ → 𝒜.ι₀ → OE E) = _
    rw [MvPolynomial.rename_X, extendedHeckeAction_X]
    rcases s with i | z <;> rfl
  obtain ⟨hfree, hfin⟩ := h1 l E m D C False ι wt R' q Q n 𝒜 hy
  have := hOk.fd
  obtain ⟨s, hs⟩ := fin_sub (K := Ql l) (ConstituentAtLevel 𝒜 Q n) (h5 l E m D C False ι wt R' q Q n 𝒜 hy)
  let Xc := {x // x ∈ s ∧ ConstituentAtLevel 𝒜 Q n x ≠ ⊥}
  have hXc : Finite Xc := Finite.of_injective (fun x : Xc => (⟨x.1, x.2.1⟩ : {x // x ∈ s}))
    (by
      intro a b h
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      simpa using h')
  let Dn : Set G := Set.range fun i : PlacesAwayFromTaylorWiles D Q => (frb i.1)⁻¹
  let t₀ : G → Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n) := fun g =>
    if h : ∃ i : PlacesAwayFromTaylorWiles D Q, (frb i.1)⁻¹ = g then act (MvPolynomial.X (Sum.inl (Classical.choose h))) else 0
  have ht₀ : ∀ i : PlacesAwayFromTaylorWiles D Q, t₀ (frb i.1)⁻¹ = act (MvPolynomial.X (Sum.inl i)) := by
    intro i
    have h : ∃ j : PlacesAwayFromTaylorWiles D Q, (frb j.1)⁻¹ = (frb i.1)⁻¹ := ⟨i, rfl⟩
    simp only [t₀, dif_pos h, eq_of_frobenius_inv_eq (Classical.choose_spec h)]
  have hDn : Dn ⊆ Gal D.L := by
    rintro _ ⟨i, rfl⟩
    exact (Gal D.L).inv_mem (frobenius_mem_gal i.1)
  have hcl : (Gal D.L : Set G) ⊆ closure Dn := h11 D.L Dn fun g hg N hN => by
    obtain ⟨w, hw⟩ := h14 l E m D C False ι wt R' q Q n 𝒜 hy g hg N hN
    exact ⟨_, ⟨w, rfl⟩, hw⟩
  have htr₀ : ∀ g ∈ Dn, ∀ x : Xc, ∀ w ∈ ConstituentAtLevel 𝒜 Q n x.1,
      (t₀ g).baseChange (Ql l) w = (gen (𝒜.A.r x.1) g).val.trace • w := by
    rintro _ ⟨i, rfl⟩ x w hw
    rw [ht₀ i]
    exact h6 l E m D C False ι wt R' q Q n 𝒜 hy act hact i x.1 w hw
  obtain ⟨t', ht'D, ht'tr, ht'c⟩ := hHM l m E D.L (TaylorWilesIntegralForms 𝒜 Q n) Xc (fun x => 𝒜.A.r x.1) (fun x => ConstituentAtLevel 𝒜 Q n x.1)
    t₀ Dn hOk.fd hDn hcl (fun x => 𝒜.A.cont x.1) hs htr₀
  let t : G → Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n) := fun g => if g ∈ Gal D.L then t' g else 0
  let rfam : Xc → Rep m (Ol l) := fun x => 𝒜.A.r x.1
  let Wfam : Xc → Submodule (Ql l) (Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) := fun x => ConstituentAtLevel 𝒜 Q n x.1
  have hcommT : ∀ g p, t g * act p = act p * t g := by
    intro g p
    by_cases hg : g ∈ Gal D.L
    · simp only [t, if_pos hg]
      exact h13 l E (TaylorWilesIntegralForms 𝒜 Q n) Xc (fun x => ConstituentAtLevel 𝒜 Q n x.1) (t' g) (act p)
        (fun x => (gen (𝒜.A.r x.1) g).val.trace) hs (ht'tr g hg)
        (fun x w hw => h4 l E m D C False ι wt R' q Q n 𝒜 hy act hact p x.1 w hw)
    · simp only [t, if_neg hg, zero_mul, mul_zero]
  have htrT : ∀ g ∈ Gal D.L, ∀ x : Xc, ∀ w ∈ Wfam x, (t g).baseChange (Ql l) w = (gen (rfam x) g).val.trace • w := by
    intro g hg x w hw
    simp only [t, if_pos hg]
    exact ht'tr g hg x w hw
  have htc : ∀ b : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal D.L, ∀ h ∈ Gal D.L ⊓ Gal N, ∀ v : TaylorWilesIntegralForms 𝒜 Q n,
      ∃ v' : TaylorWilesIntegralForms 𝒜 Q n, t (g * h) v - t g v = (l : OE E) ^ b • v' := by
    refine h12 l E D.L (TaylorWilesIntegralForms 𝒜 Q n) t fun g hg k => ?_
    obtain ⟨U, hU, hU'⟩ := ht'c g hg k
    refine ⟨U, hU, fun g' hg'U hg'L v => ?_⟩
    simp only [t, if_pos hg, if_pos hg'L]
    exact hU' g' hg'U hg'L v
  have hfrob : ∀ i, frb i.1 ∈ Gal D.L ∧ act (MvPolynomial.X (Sum.inl i)) = t (frb i.1)⁻¹ := by
    intro i
    refine ⟨frobenius_mem_gal i.1, ?_⟩
    have hi : (frb i.1)⁻¹ ∈ Gal D.L := (Gal D.L).inv_mem (frobenius_mem_gal i.1)
    simp only [t, if_pos hi, ht'D _ ⟨i, rfl⟩, ht₀ i]
  let H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val) :=
    { M := TaylorWilesIntegralForms 𝒜 Q n, act := act, Xc := Xc, r := rfam, W := Wfam,
      top := hs, t := t, comm := hcommT, tr := htrT,
      stab := fun p x w hw => h4 l E m D C False ι wt R' q Q n 𝒜 hy act hact p x.1 w hw,
      tcont := htc, frob := hfrob,
      dense := fun g hg N hN => h14 l E m D C False ι wt R' q Q n 𝒜 hy g hg N hN,
      cont := (fun x => 𝒜.A.cont x.1), pol := (fun x => 𝒜.A.pol x.1),
      unr := (fun x => h7 l E m D C False ι wt R' q Q n 𝒜 hy x.1 x.2.2),
      loc := (fun x hx => h8 l E m D C False ι wt R' q Q n 𝒜 hy x.1 hx x.2.2),
      tame := (fun x hx => h9 l E m D C False ι wt R' q Q n 𝒜 hy act hact x.1 hx),
      semi := (fun x hx => h10 l E m D C False ι wt R' q Q n 𝒜 hy act hact x.1 hx) }
  have hkap : baseChangeToForms 𝒜 Q n (H := H) (LinearEquiv.refl (OE E) (TaylorWilesIntegralForms 𝒜 Q n)) = TameSemisimpleStatements.kap 𝒜 Q n := by
    unfold baseChangeToForms
    rw [show (LinearEquiv.refl (OE E) (TaylorWilesIntegralForms 𝒜 Q n)).toLinearMap = LinearMap.id from rfl, LinearMap.baseChange_id,
      LinearMap.comp_id]
  obtain ⟨hki, hkr⟩ := h2 l E m D C False ι wt R' q Q n 𝒜 hy
  have hLev : LevelActionRealisesUVia 𝒜 w ϖ Q n H actX (LinearEquiv.refl _ _) :=
    ⟨fun i v => hact (Sum.inl i) v, fun z v => hact (Sum.inr (Sum.inl z)) v,
      fun z v => hact (Sum.inr (Sum.inr z)) v, fun k v => by
        show ((actX (MvPolynomial.X (Sum.inl (Sum.inr k)))) v : 𝒜.Γ → 𝒜.ι₀ → OE E) = _
        rw [extendedHeckeAction_X]
        rfl⟩
  have hWL : HeckeModuleConstituentsMatch 𝒜 Q n H (LinearEquiv.refl _ _) :=
    ⟨by rw [hkap]; exact hki, by rw [hkap]; exact hkr, fun x => x.1, fun x => ⟨rfl, by rw [hkap]; rfl⟩⟩
  have hext : ∀ p, actX (MvPolynomial.rename (Sum.map Sum.inl id) p) = H.act p := fun p => rfl
  refine ⟨H, actX, LinearEquiv.refl _ _, hLev, hWL, hext, ?_⟩
  obtain ⟨-, hrng, ix, hix⟩ := hWL
  intro g p
  by_cases hg : g ∈ Gal D.L
  · show t g * actX p = actX p * t g
    simp only [t, if_pos hg]
    exact h13 l E (TaylorWilesIntegralForms 𝒜 Q n) Xc (fun x => ConstituentAtLevel 𝒜 Q n x.1) (t' g) (actX p)
      (fun x => (gen (𝒜.A.r x.1) g).val.trace) hs (ht'tr g hg)
      (fun x w hw => FramedDeformation.UnipotentBaseChange.stabAll hW hQ hLev hrng hix hext p x w hw)
  · show t g * actX p = actX p * t g
    simp only [t, if_neg hg, zero_mul, mul_zero]
end FramedDeformation.HeckeModuleExtendedExists
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.IwahoriHeckeMembership
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.LocalFactorTranslation FramedDeformation.IwahoriLocalHeckeOperators FramedDeformation.IwahoriHeckeCommutation₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
  (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ) (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T)
  {A : Type} [CommRing A] (σ : OE E →+* A)

theorem auxiliaryLevel_le_baseLevel : Ulv 𝒜 Q ≤ 𝒜.U := inf_le_left

include hR hD hQ in
theorem iwahoriLocalFactor_auxiliaryLevel : LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) (Ulv 𝒜 Q) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) where
  pi := hR.pi
  cm := hR.cm
  iK k hk := ⟨hR.iU k hk, Subgroup.mem_iInf.2 fun k' => MonoidHom.mem_ker.2
    ((hR.po _ (FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ k')).1 k)⟩
  pK u hu := hR.projMemIwahoriOfMem u hu.1

theorem repOn_baseLevel_map : TameTaylorWilesSystems.RepOn 𝒜.U (fun g => (𝒜.τ g).map σ) :=
  ⟨by simp [𝒜.A.rep.1], fun a ha b hb => by simp only [𝒜.A.rep.2 a ha b hb, Matrix.map_mul]⟩

theorem repOn_auxiliaryLevel_map : TameTaylorWilesSystems.RepOn (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) :=
  ⟨by simp [𝒜.A.rep.1], fun a ha b hb => by simp only [𝒜.A.rep.2 a ha.1 b hb.1, Matrix.map_mul]⟩

include hR in
theorem map_weight_mul_iwahori : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m,
    (fun g => (𝒜.τ g).map σ) (g * 𝒜.Fc.i w h) = (fun g => (𝒜.τ g).map σ) g :=
  fun g hg h hh => by simp only [hR.iwahori_invariant g hg h hh]

include hR hD hQ in
theorem hkW (d : TameTaylorWilesSystems.Gv w m) {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ FormsOfLevelOverRing 𝒜 Q σ) :
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (𝒜.Fc.i w d) f =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d f :=
  hecke_eq_localHecke hR auxiliaryLevel_le_baseLevel (iwahoriLocalFactor_auxiliaryLevel hR hD hQ) (repOn_baseLevel_map σ) (map_weight_mul_iwahori hR σ) hf d

include hR hD hQ in
theorem localHecke_mem_auxiliaryForms (d : TameTaylorWilesSystems.Gv w m) {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ FormsOfLevelOverRing 𝒜 Q σ) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d f ∈ FormsOfLevelOverRing 𝒜 Q σ :=
  localHecke_mem_forms hR auxiliaryLevel_le_baseLevel (iwahoriLocalFactor_auxiliaryLevel hR hD hQ) (repOn_baseLevel_map σ) (map_weight_mul_iwahori hR σ) hf d

include hR hD hQ in
theorem auxiliaryForms_mem_iwahoriFixed {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ FormsOfLevelOverRing 𝒜 Q σ) : f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 :=
  mem_iwahoriFixed hR auxiliaryLevel_le_baseLevel (iwahoriLocalFactor_auxiliaryLevel hR hD hQ) (repOn_baseLevel_map σ) (map_weight_mul_iwahori hR σ) hf
end FramedDeformation.IwahoriHeckeMembership
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.IwahoriHeckeCommutation
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.LocalFactorTranslation FramedDeformation.IwahoriLocalHeckeOperators FramedDeformation.IwahoriHeckeCommutation₂ FramedDeformation.IwahoriHeckeMembership
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
  (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ) (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T)
  {A : Type} [CommRing A] (σ : OE E →+* A)
include hR hD hQ

theorem memW (j : ℕ) {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ FormsOfLevelOverRing 𝒜 Q σ) :
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f ∈ FormsOfLevelOverRing 𝒜 Q σ := by
  unfold gam; rw [hkW hR hD hQ σ _ hf]; exact localHecke_mem_auxiliaryForms hR hD hQ σ _ hf

theorem auxiliaryLevel_iwahoriHecke_comm (j j' : ℕ) {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ FormsOfLevelOverRing 𝒜 Q σ) :
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j)
      (TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j') f) =
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j')
      (TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f) := by
  unfold gam
  rw [hkW hR hD hQ σ _ hf, hkW hR hD hQ σ _ (localHecke_mem_auxiliaryForms hR hD hQ σ _ hf), hkW hR hD hQ σ _ hf,
    hkW hR hD hQ σ _ (localHecke_mem_auxiliaryForms hR hD hQ σ _ hf)]
  exact localHecke_diagonalPower_comm hR (auxiliaryForms_mem_iwahoriFixed hR hD hQ σ hf) j j'

theorem auxiliaryLevel_iwahoriHecke_comm_hecke (hdec : ∀ i, Dec (Q.P i) ≤ Gal D.L) (j : ℕ) (i : PlacesAwayFromTaylorWiles D Q) {f : 𝒜.Γ → 𝒜.ι₀ → A}
    (hf : f ∈ FormsOfLevelOverRing 𝒜 Q σ) :
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) (FramedDeformation.LevelHeckeStatements.hkI 𝒜 Q σ i f) =
      FramedDeformation.LevelHeckeStatements.hkI 𝒜 Q σ i (TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f) := by
  have hP := FramedDeformation.LevelHeckePreservation.heckePreservesLevelForms_holds l E m D C False ι wt R' q Q n 𝒜 hD hQ hdec A σ i f hf
  have hw := FramedDeformation.LevelTranslationCommutation.goodPlace_plc i
  have hL : LocalLevelFactor (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.p (frobeniusPlace i.1)) (Ulv 𝒜 Q) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) :=
    { pi := 𝒜.Fc.pi _ hw
      cm := 𝒜.Fc.cm _ hw
      iK := fun k hk => ⟨𝒜.Fc.iU _ hw k hk, Subgroup.mem_iInf.2 fun k' => MonoidHom.mem_ker.2
        (𝒜.Fc.po _ _ hw (FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ k') (FramedDeformation.LevelTranslationCommutation.heckePlace_apart_taylorWilesPlace hD hQ i k') k)⟩
      pK := fun u hu => 𝒜.Fc.pU _ hw u hu.1 }
  have hinv : ∀ g h, (fun g => (𝒜.τ g).map σ) (g * 𝒜.Fc.i (frobeniusPlace i.1) h) = (fun g => (𝒜.τ g).map σ) g :=
    fun g h => by simp only [𝒜.A.inv _ hw g h]
  have : Finite (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m)
      (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) :=
    (TameTaylorWilesSystems.finIdx _ (frobeniusPlace i.1) m (fun _ => 0) (fun _ => 0) _).1
  unfold gam
  rw [hkW hR hD hQ σ _ hP, hkW hR hD hQ σ _ hf]
  unfold FramedDeformation.LevelHeckeStatements.hkI
  rw [FramedDeformation.LocalFactorHecke.hk_eq hL (repOn_auxiliaryLevel_map σ) hinv hf _, FramedDeformation.LocalFactorHecke.hk_eq hL (repOn_auxiliaryLevel_map σ) hinv (localHecke_mem_auxiliaryForms hR hD hQ σ _ hf) _]
  exact LinearMap.congr_fun (localHecke_comm_localHecke hR hw A _ _ _) f

theorem auxiliaryLevel_iwahoriHecke_comm_translation (j : ℕ) (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) :
    Commute (FramedDeformation.LevelTranslationCommutation.trF (ι := 𝒜.ι₀) (A := A) (FramedDeformation.LevelCoinductionStatements.prI 𝒜 Q g))
      (TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j)) := by
  refine FramedDeformation.LevelTranslationCommutation.commute_translate_hecke _ _ (fun u hu => FramedDeformation.LevelTranslationCommutation.projector_commU hD hQ 𝒜 g hu) ?_
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  exact hR.cm _ _ ((hR.po _ (FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ k)).2 (g k))
end FramedDeformation.IwahoriHeckeCommutation

open FramedDeformation.IwahoriHeckeCommutation in
theorem FramedDeformation.IwahoriPlaceData.iwahoriOperatorsPreserveFormsAnyRing_holds : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorsPreserveFormsAnyRing := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ hdec A _ σ j
  exact ⟨fun f hf => ⟨memW hR hD hQ σ j hf, fun j' => auxiliaryLevel_iwahoriHecke_comm hR hD hQ σ j j' hf,
    fun i => auxiliaryLevel_iwahoriHecke_comm_hecke hR hD hQ σ hdec j i hf⟩, fun g => auxiliaryLevel_iwahoriHecke_comm_translation hR hD hQ σ j g⟩

end
end
section

theorem FramedDeformation.IwahoriSelfPatching.defSysU_of (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) : FramedDeformation.IwahoriSelfPatching.T.DefSysU :=
  FramedDeformation.DefiniteIwahoriSystem.defSysU_asm
    (FramedDeformation.IwahoriAutomorphicData.autExU_asm
      (FramedDeformation.AutomorphicDataAtIwahoriPlace.autExW_asm hU
        (AutomorphyLifting.X.autOfW hGal TameTaylorWilesSystems.finIdx (TameTaylorWilesSystems.uComm TameTaylorWilesSystems.finIdx) TameTaylorWilesSystems.jac TameTaylorWilesSystems.T.psi TameTaylorWilesSystems.T.principalSeriesOfTraces_holds AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds) FramedDeformation.DefiniteSystemInputs.autLvl_holds hGal (FramedDeformation.AtS3.sphGdF FramedDeformation.DefiniteUnitaryForms.sphericalHeckeAction_holds hGal) TameTaylorWilesSystems.jac TameTaylorWilesSystems.T.principalSeriesOfTraces_holds
        AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂ FramedDeformation.IwahoriLocalChoice.localChoiceIwahoriPlaces_holds FramedDeformation.IwahoriPlaceInputs.iwahoriPlaceFactor_holds FramedDeformation.IwahoriPlaceInputs.iwahoriJointEigenformExists_holds
        (FramedDeformation.IwahoriPlaceInputs.intU_holds hU FramedDeformation.IwahoriPlaceInputs.localChoiceIwahoriPlace_holds FramedDeformation.IwahoriPlaceInputs.iwahoriJointEigenformExists_holds AutomorphicTensorProduct.TensorProductFromCohomology.fieldConstructions_unconditional))
      FramedDeformation.IwahoriPlaceData.wMem_holds FramedDeformation.IwahoriPlaceData.wStab_holds FramedDeformation.IwahoriPlaceData.wUni_holds FramedDeformation.IwahoriPlaceData.wEs_holds
      FramedDeformation.IwahoriPlaceData.wNil_holds FramedDeformation.IwahoriPlaceData.iwahoriOperatorsPreserveFormsAnyRing_holds FramedDeformation.IwahoriPlaceData.wOk_holds)
    FramedDeformation.DefiniteUnitaryForms.idx_final FramedDeformation.DefiniteIwahoriStatements.baseExU_holds FramedDeformation.DefiniteIwahoriStatements.seedEndU_holds (FramedDeformation.HeckeModuleExtensionStatements.heckeModuleWithUExists_asm
      (FramedDeformation.HeckeModuleExtendedExists.heckeModuleExtendedAction_of PolarisedDeformation.D.hMext FramedDeformation.TameSemisimpleStatements.taylorWilesFormsFiniteFree_holds FramedDeformation.TameSemisimpleStatements.kap_holds FramedDeformation.TameSemisimpleStatements.stab_holds
        (FramedDeformation.TameSemisimpleStatements.top_holds FramedDeformation.TameSemisimpleStatements.kap_holds) (FramedDeformation.TameSemisimpleStatements.trX_holds FramedDeformation.TameSemisimpleStatements.kap_holds)
        (FramedDeformation.TameSemisimpleStatements.unr_holds FramedDeformation.TameSemisimpleStatements.kap_holds) (FramedDeformation.TameSemisimpleStatements.localConditionAtEll_holds FramedDeformation.TameSemisimpleStatements.kap_holds)
        (FramedDeformation.TameSemisimpleStatements.tame_holds FramedDeformation.IwahoriEigenformStatements.place_holds FramedDeformation.IwahoriEigenformStatements.iwEig_holds)
        (FramedDeformation.TameSemisimpleStatements.semi_holds FramedDeformation.TameSemisimpleStatements.taylorWilesFormsFiniteFree_holds FramedDeformation.TameSemisimpleStatements.stab_holds FramedDeformation.DefiniteUnitaryForms.genEig_final)
        FramedDeformation.TameSemisimpleStatements.denseCl_holds FramedDeformation.TameSemisimpleStatements.tcontU_holds FramedDeformation.TameSemisimpleStatements.commG_holds FramedDeformation.TameSemisimpleStatements.denseQ_holds
        FramedDeformation.LevelCoinductionStatements.twEx_holds)
      FramedDeformation.HeckeModuleExtensionStatements.extendedActionRelations_holds) FramedDeformation.DefiniteIwahoriStatements.levExU_holds

end
section

namespace FramedDeformation.IwahoriSelfPatching
theorem defSysU (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) : T.DefSysU := defSysU_of hU hGal
theorem autEndU (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) : T.AutEndU :=
  autEndU_of_relU iwahoriGeneratorRelations_holds (defSysU hU hGal) NormFunctor.C.midA_holds (NormFunctor.C.galOfM NormFunctor.C.tame_commutation_holds NormFunctor.C.twLinM) (DefiniteSystemTruncation.lg0_of_representationFromTraces DefiniteSystemTruncation.representationFromTraces_holds) DefiniteSystemTruncation.torsionConditionClosed_holds NormFunctor.C.complete_noetherian_local_of_finite_domain
theorem nZD (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) : T.MultiplicitiesOfEichlerShimura := multiplicitiesOfEichlerShimura_of_autEnd (autEndU hU hGal)
end FramedDeformation.IwahoriSelfPatching
end
section

namespace FramedDeformation.IwahoriSelfPatching
theorem multiplicitiesOfEichlerShimura_holds : T.MultiplicitiesOfEichlerShimura := nZD (AutomorphyLifting.X.udX AutomorphyLifting.spec) AutomorphyLifting.E.gal0Main
end FramedDeformation.IwahoriSelfPatching
end
