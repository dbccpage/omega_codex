import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.IsogenyBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.GenericFibreDense
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.GenericPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.ParahoricCosets
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.OrderLemma
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.GoodReductionPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.InfiniteLevelSubspaces
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.FieldExtensionPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.CorrespondenceFibreCount
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Transversality
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.CellSmoothness
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.CellOpenSets
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.MarkedPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.Similarity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.FamilyFibres
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.EndStatementAssembly
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.SelfInjectiveDuality
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.VerschiebungKernel
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.CompositeDeterminants
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectsAtPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OrdinaryLocus
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.EtaleDualExclusion
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.SpecialisationMaps
import Gln.Reciprocity.RegularWeight.Lattices.Flags.FlagAdaptedLatticeBasis
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.AdjointComputation
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.IntegralPointLifts
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.DeterminantKernelCriterion
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.KernelPointCounts
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.KernelComparison
import Gln.Reciprocity.RegularWeight.Schemes.SmoothSchemes.GenericResidueField
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.PointsAsRoots
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.PrimaryParts
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.FiniteAlgebraLocalisation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.SubgroupSchemeMap
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.FirstOrderPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.OrbitSumsSubspaceCount
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.IwahoriTracesCommute
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.HeckeRelations
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.CorrespondenceCounts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.LevelMapOnCharts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.CentralHeckeElement
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem statement_of_hypotheses (L : LocalIsogenyTheory) : DK :=
  ⟨L.frCalc, L.frEx, L.conjugatePlaceDvdReversal₂, L.genK, L.spPts, L.degC, L.monoC, L.sameC, L.stepTypeClassification₂, L.stepTypeBaseChange₂, L.chnRig, L.rsysQ, L.smC, L.smP,
    L.smZ, L.smE, L.hasseW, L.smoothOfTangentBound₂, L.tanEx, L.etCrit, L.assOf⟩
theorem mk_all (hd : DK) : ModelSchemeHypotheses :=
  mk_of hd (kerPt_of rkAll) (grpM_of rkAll) (levelModelExists_all rkAll) (correspondenceModelExists_all rkAll) (levelModelPoints_of rkAll (grpM_of rkAll))
theorem pointHypotheses_of (hd : DK) (hr : InfiniteLevelPointReductions) (hs : SimP) : PointHypotheses₃ :=
  have hm := mk_all hd
  have hh := HDone.hecke_coset_statements_hold
  have h5 := typP_of_rk_dk_mk_hk rkAll hd hm hh
  ⟨ptEx_of rkAll hm, infiniteLevelSubspacesExist_of rkAll hm, ptS_of rkAll hm hh, cntG_of rkAll hm hh,
    cntM_of rkAll hm hh (cntG_of rkAll hm hh) (ptS_of rkAll hm hh), h5, degP_of rkAll hd hm h5, monoP_of rkAll hd hm hh,
    hr, hs, limP_of hd⟩
theorem modelSystemExists_of_dk_pk (hd : DK) (hp : PointHypotheses₃) : ModelSystemExists := modelSystem_exists rkAll hd (mk_all hd) hp HDone.hecke_coset_statements_hold HDone.wordF
theorem genericFibrePointsExist_of_dk_pk (hd : DK) (hp : PointHypotheses₃) : GenericFibrePointsExist := iwahori_generic_points rkAll (mk_all hd) hp HDone.hecke_coset_statements_hold
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem pointData_all (L : LocalIsogenyTheory) : PointHypotheses₃ :=
  have hd := statement_of_hypotheses L
  have hm := mk_all hd
  have hv := vertexIsogeniesAreReductions_of rkAll hd hm
  pointHypotheses_of hd (redP_of rkAll hd hm (infiniteLevelSubspacesExist_of rkAll hm) hv L.factorizationOfReductionSystem₂)
    (similarity_of_hypotheses rkAll hd hm HDone.hecke_coset_statements_hold (infiniteLevelSubspacesExist_of rkAll hm) hv HDone.liftK)
theorem van_ofC (L : LocalIsogenyTheory) (hE : EndAbs) (hA : IwahoriModel.HeckeCorrMapExists) (xt : IwahoriModel.StepTypesPreserved)
    (hC : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.UniformAbstractVanishing (ZMod (p ^ k)) p) : Van :=
  IwahoriModel.van_ofA hA xt UnitaryCusps.mainZ (statement_of_hypotheses L) (mk_all (statement_of_hypotheses L)) (modelSystemExists_of_dk_pk (statement_of_hypotheses L) (pointData_all L)) (genericFibrePointsExist_of_dk_pk (statement_of_hypotheses L) (pointData_all L)) HDone.rotationChainOfWords_holds hE
    HDone.restAll hC (fun p k hp hk => have := NearbyCycles.coef_zmod_prime_pow₂ p k hp hk; NearbyCycles.genEqM _)
    (fun p k hp hk => have := NearbyCycles.coef_zmod_prime_pow₂ p k hp hk; NearbyCycles.mdApi _ p) NearbyCycles.liftQ NearbyCycles.spreadPhi NearbyCycles.spcDeep_holds NearbyCycles.spcMdl
    (fun p _ => NearbyCycles.extRotM p) NearbyCycles.extFin_all
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace TangentKernelIsomorphism
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem tangentKernel_eq_bot_of_degree_zero (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {w : W} {X Y : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} (hf : IsLinearQuasiInvertible f)
    (h0 : L.HasKernelDegreeAtPlace w f 0) (d : X.X.Lie) : L.TangentKernelAt w X d f = ⊥ := by
  have hG : (L.KernelAtPlace w f).IsGrp := IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp (L := L) X w f
  have hfs := (K.fs κ g X.X d (L.KernelAtPlace w f) (L.l ^ 0) h0).2.2.2.1 hG
  have hc : Nat.card {x : X.X.P κ // L.KernelAtPlace w f κ x} = L.l ^ 0 := by
    rw [pow_zero, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.triv_of L K hf h0 a.2).trans
      (IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.triv_of L K hf h0 b.2).symm)⟩, ⟨⟨0, (hG κ).1⟩⟩⟩
  rw [eq_bot_iff]
  intro v hv
  exact (Submodule.mem_bot κ).2 (hfs.1 hc v ((IwahoriModel.DifferentialTangentAction.mem_tangentKernelAt_iff L hl X d f w v).1 hv))
variable {R : Type} [CommRing R]
theorem map_comp {n : ℕ} {X X' Y Y' Z Z' : AbelianSchemeWithAction O R g} {τ : L.FrobeniusTwistData₃ n X X'} {τ₂ : L.FrobeniusTwistData₃ n Y Y'} {τ₃ : L.FrobeniusTwistData₃ n Z Z'}
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} {h : Hom Y.X Z.X} {h' : Hom Y'.X Z'.X} (e₁ : τ.Map τ₂ f f')
    (e₂ : τ₂.Map τ₃ h h') : τ.Map τ₃ (Hom.comp h f) (Hom.comp h' f') := by
  unfold SplitPlaceIdempotents.FrobeniusTwistData₃.Map at *
  rw [Hom.comp_m, Hom.comp_m, Category.assoc, e₂, ← Category.assoc, e₁, Category.assoc]
theorem map_act {n : ℕ} {X X' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (b : O) :
    τ.Map τ (End.h (X.i b)) (End.h (X'.i b)) := τ.lin b
theorem map_unique (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X')
    (τ' : L.FrobeniusTwistData₃ n Y Y') {f : Hom X.X Y.X} {f₁ f₂ : Hom X'.X Y'.X} (h₁ : τ.Map τ' f f₁) (h₂ : τ.Map τ' f f₂) :
    f₁ = f₂ := by
  have T := ((K.tw O W L g κ hl).2.2 n X X' τ)
  have e₁ := ((T.2.2.2.2.2.2.2 Y Y' τ').2.2 f f₁ h₁).1
  have e₂ := ((T.2.2.2.2.2.2.2 Y Y' τ').2.2 f f₂ h₂).1
  exact IwahoriModel.OrderActionQuasiInverse.cancel T.1.2 (e₁.symm.trans e₂)
theorem map_ex (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X')
    (τ' : L.FrobeniusTwistData₃ n Y Y') (f : Hom X.X Y.X) : ∃ f', τ.Map τ' f f' :=
  ((((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').1 f)
theorem map_rel (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X')
    (τ' : L.FrobeniusTwistData₃ n Y Y') {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (h : τ.Map τ' f f') :
    Hom.comp τ'.F f = Hom.comp f' τ.F ∧ Hom.comp f τ.V = Hom.comp τ'.V f' :=
  let r := ((((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' h)
  ⟨r.1, r.2.1⟩
theorem twist_map_preserves_linear_isQ_degree (K : IwahoriModel.LocalIsogenyCalculus) {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y')
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (h : τ.Map τ' f f') :
    (IsOrderLinearHom X.i Y.i f → IsOrderLinearHom X'.i Y'.i f') ∧ (IsLinearQuasiInvertible f → IsLinearQuasiInvertible f') ∧ (∀ u d, L.HasKernelDegreeAtPlace u f d → L.HasKernelDegreeAtPlace u f' d) := by
  have e : τ'.σ = τ.σ := RingHom.ext fun y => by rw [τ.hσ, τ'.hσ]
  have hX : IsActionBaseChange τ.σ X X' τ.gA := ⟨τ.bc, τ.lin⟩
  have hY : IsActionBaseChange τ.σ Y Y' τ'.gA := ⟨e ▸ τ'.bc, τ'.lin⟩
  have hbc := ((K.bc O W L g κ κ τ.σ).2 X Y Y X' Y' Y' τ.gA τ'.gA τ'.gA hX hY hY).2.2 f f' h
  exact ⟨hbc.1, hbc.2.1, fun u d hd => hbc.2.2.2.1 u d inferInstance hd⟩
variable {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}
theorem core_m (K : IwahoriModel.LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (b : O)
    (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X) (ht : ¬ L.l ∣ t) (ha : a ∈ J) (ha' : a + 1 ∈ J) (hb : L.IsUnitAtPlace w b)
    (hc : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hM : C.StM κ a (a + 1))
    (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 (C.y a).Y Y') (Z' : AbelianSchemeWithAction O κ g) (τ' : L.FrobeniusTwistData₃ 1 (C.y (a + 1)).Y Z')
    (ρ' : Hom Y'.X Z'.X) (hm : τ.Map τ' ρ ρ') (d : Y'.X.Lie) : L.TangentKernelAt w Y' d ρ' ⊓ L.TangentKernelAt w Y' d τ.V = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hv0
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
  have hdv := K.dv O W L g κ
  obtain ⟨hρ, hdg, -⟩ := StepDegreeTangentBound.chain_step_isogeny_degree K C b ρ ha ha' hb hc
  have hρ' : IsLinearQuasiInvertible ρ' := (twist_map_preserves_linear_isQ_degree K τ τ' hm).2.1 hρ
  have hdg' : L.HasKernelDegreeAtPlace w ρ' 1 := by simpa using (twist_map_preserves_linear_isQ_degree K τ τ' hm).2.2 w _ hdg
  have hTw := (K.tw O W L g κ hl).2.2 1 _ Y' τ
  have hVl : IsOrderLinearHom Y'.i (C.y a).Y.i τ.V := hTw.2.1.1
  have hD := MultiplicativeStepInjective.kill_of_tan K hl w Y' Z' (C.y a).Y ρ' hρ' hdg' τ.V hVl d v hv0 hv1 hv2
  have hQ : ∀ a ∈ J, IsLinearQuasiInvertible (C.y a).f := fun a ha =>
    ((K.atPlace₃ O W L g κ w X (C.y a).Y X c (C.y a).c c).2 1 _ (C.typ a ha).2.toAtW).1
  have hFaQ : IsLinearQuasiInvertible (Hom.comp τ.F (C.y a).f) := hdv.2.2.1 _ _ _ _ _ (hQ a ha) hTw.1
  have hTw' := (K.tw O W L g κ hl).2.2 1 _ Z' τ'
  have hgQ : IsLinearQuasiInvertible (Hom.comp τ'.F (C.y (a + 1)).f) := hdv.2.2.1 _ _ _ _ _ (hQ (a + 1) ha') hTw'.1
  have hP := IwahoriModel.OrderActionQuasiInverse.dividesAt_comp_right L hFaQ.1 hD
  have hmap := (map_rel K hl τ τ' hm).1
  have eV : Hom.comp τ.V (Hom.comp τ.F (C.y a).f) = L.l ^ 1 • (C.y a).f := by
    rw [← Hom.comp_assoc, τ.VF, SplitPlaceIdempotents.mul, Hom.nsmul_id_comp]
  have eR : Hom.comp ρ' (Hom.comp τ.F (C.y a).f) =
      Hom.comp (Hom.comp τ'.F (C.y (a + 1)).f) (End.h (X.i b)) := by
    rw [← Hom.comp_assoc, ← hmap, Hom.comp_assoc, ← hc, Hom.comp_assoc]
  rw [eV, eR] at hP
  have hstep : L.DividesAtPlace w (Hom.comp τ'.F (C.y (a + 1)).f)
      (Hom.comp (Hom.comp τ'.F (C.y (a + 1)).f) (End.h (X.i b))) :=
    ⟨1, End.h (Z'.i b), (hdv.1 w).1, by rw [IwahoriModel.OrderActionQuasiInverse.act_one, Hom.comp_id, hgQ.1 b]⟩
  have hP' := IwahoriModel.OrderActionQuasiInverse.dividesAt_trans L hstep hP
  rw [pow_one] at hP'
  have hAtc : ∀ a ∈ J, L.AtW (L.c w) 1 c (C.y a).c (C.y a).f := fun a ha =>
    ((K.atPlace₃ O W L g κ w X (C.y a).Y X c (C.y a).c c).2 1 _ (C.typ a ha).2.toAtW).2.1
  have hAd := (hA O W L g κ (L.c w) t X c (C.y (a + 1)) (C.y a) ht C.pol (hAtc (a + 1) ha') (hAtc a ha)).2 hl Z' τ'
  rw [L.cc] at hAd
  have hDc := hAd.2 hP'
  obtain ⟨x₀, hPr, hfa, hfa1⟩ := hM
  have hle := IwahoriModel.OrderActionQuasiInverse.kernelAt_le_of_dividesAt L hgQ.1 hDc
  have h0 := (hle κ x₀ ⟨hfa, hPr⟩).1
  rw [Hom.comp_app] at h0
  exact hfa1 (IwahoriModel.EtaleTwistKernel.frob_inj (L := L) τ' h0)
theorem tangentKernel_eq_bot_of_kernel_point (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {w : W} {Y Z : AbelianSchemeWithAction O κ g} {ρ : Hom Y.X Z.X}
    (hdg : L.HasKernelDegreeAtPlace w ρ 1) {x : Y.X.P κ} (hx : L.KernelAtPlace w ρ κ x) (hx0 : x ≠ 0) (d : Y.X.Lie) :
    L.TangentKernelAt w Y d ρ = ⊥ := by
  have hG : (L.KernelAtPlace w ρ).IsGrp := IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp (L := L) Y w ρ
  have hfs := K.fs κ g Y.X d (L.KernelAtPlace w ρ) (L.l ^ 1) hdg
  have := hfs.2.1
  have hsm : ∀ k : ℕ, L.KernelAtPlace w ρ κ (k • x) := by
    intro k
    induction k with
    | zero => rw [zero_smul]; exact (hG κ).1
    | succ k ih =>
      have h1 := (hG κ).2 0 x (hG κ).1 hx
      have h2 := (hG κ).2 _ _ ih h1
      rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul] at h2
  obtain ⟨n, hn, -⟩ := hx.2
  have hdvd : addOrderOf x ∣ L.l ^ n := addOrderOf_dvd_of_nsmul_eq_zero hn
  obtain ⟨k, -, hk'⟩ := (Nat.dvd_prime_pow L.prime).1 hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk'
    have := addOrderOf_nsmul_eq_zero x
    rw [hk', one_smul] at this
    exact hx0 this
  have hle : L.l ≤ addOrderOf x := by rw [hk']; exact Nat.le_self_pow hk0 _
  have hcard : L.l ≤ Nat.card {y : Y.X.P κ // L.KernelAtPlace w ρ κ y} := by
    have hinj : Function.Injective
        (fun i : Fin L.l => (⟨(i : ℕ) • x, hsm i⟩ : {y : Y.X.P κ // L.KernelAtPlace w ρ κ y})) := by
      intro i j hij
      have := congrArg Subtype.val hij
      exact Fin.ext (nsmul_injOn_Iio_addOrderOf (Set.mem_Iio.2 (lt_of_lt_of_le i.2 hle))
        (Set.mem_Iio.2 (lt_of_lt_of_le j.2 hle)) this)
    simpa using Nat.card_le_card_of_injective _ hinj
  have heq : Nat.card {y : Y.X.P κ // L.KernelAtPlace w ρ κ y} = L.l ^ 1 :=
    le_antisymm hfs.2.2.1 (by rw [pow_one]; exact hcard)
  rw [eq_bot_iff]
  intro v hv
  exact (Submodule.mem_bot κ).2 ((hfs.2.2.2.1 hG).1 heq v ((IwahoriModel.DifferentialTangentAction.mem_tangentKernelAt_iff L hl Y d ρ w v).1 hv))
theorem dif_id {Y : AbS κ g} (d : Y.Lie) : IsogenyCorrespondence.HomDifferentials.dif d d (Hom.id Y) = LinearMap.id :=
  IwahoriModel.DifferentialTangentAction.isDifferential_unique₃ (IsogenyCorrespondence.HomDifferentials.dif_spec d d (Hom.id Y)) (IwahoriModel.DifferentialTangentAction.isDifferential_id₂ d)
theorem iso_bot (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {n : ℕ} {Y Y₁ Y₂ Z Z₁ Z₂ : AbelianSchemeWithAction O κ g} {ρ : Hom Y.X Z.X}
    (τ₁ : L.FrobeniusTwistData₃ n Y Y₁) (τ₂ : L.FrobeniusTwistData₃ n Y Y₂) (σ₁ : L.FrobeniusTwistData₃ n Z Z₁) (σ₂ : L.FrobeniusTwistData₃ n Z Z₂) {ρ₁ : Hom Y₁.X Z₁.X}
    {ρ₂ : Hom Y₂.X Z₂.X} (h₁ : τ₁.Map σ₁ ρ ρ₁) (h₂ : τ₂.Map σ₂ ρ ρ₂)
    (H : ∀ d : Y₂.X.Lie, L.TangentKernelAt w Y₂ d ρ₂ ⊓ L.TangentKernelAt w Y₂ d τ₂.V = ⊥) (d : Y₁.X.Lie) :
    L.TangentKernelAt w Y₁ d ρ₁ ⊓ L.TangentKernelAt w Y₁ d τ₁.V = ⊥ := by
  obtain ⟨θ, hiso, hlin, hgA, -, hV⟩ := ((K.tw O W L g κ hl).2.2 n Y Y₁ τ₁).2.2.2.2.1 Y₂ τ₂
  obtain ⟨θZ, -, -, hgZ, -, -⟩ := ((K.tw O W L g κ hl).2.2 n Z Z₁ σ₁).2.2.2.2.1 Z₂ σ₂
  have hrel : Hom.comp ρ₂ θ = Hom.comp θZ ρ₁ := by
    refine map_unique (f := ρ) K hl τ₁ σ₂ ?_ ?_
    · unfold SplitPlaceIdempotents.FrobeniusTwistData₃.Map at *
      rw [Hom.comp_m, Category.assoc, h₂, ← Category.assoc, hgA]
    · unfold SplitPlaceIdempotents.FrobeniusTwistData₃.Map at *
      rw [Hom.comp_m, Category.assoc, hgZ, h₁]
  obtain ⟨ψ, hψ, -⟩ := IwahoriModel.ModuliPoints.ClosedPointObjects.inv_hom θ hiso
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
  obtain ⟨d₂⟩ := (lieEx_holds κ g Y₂.X).1
  obtain ⟨eZ⟩ := (lieEx_holds κ g Z₂.X).1
  obtain ⟨eY⟩ := (lieEx_holds κ g Y.X).1
  obtain ⟨eZ₁⟩ := (lieEx_holds κ g Z₁.X).1
  rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y₁ d eZ₁ ρ₁] at hv1
  rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y₁ d eY τ₁.V] at hv2
  have hu : IsogenyCorrespondence.HomDifferentials.dif d d₂ θ v ∈ L.TangentKernelAt w Y₂ d₂ ρ₂ ⊓ L.TangentKernelAt w Y₂ d₂ τ₂.V := by
    have hW := IwahoriModel.KernelTangentVectors.lie_map L hl hlin (IsogenyCorrespondence.HomDifferentials.dif_spec d d₂ θ) hv1.1
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y₂ d₂ eZ ρ₂]
      refine ⟨hW, ?_⟩
      show IsogenyCorrespondence.HomDifferentials.dif d₂ eZ ρ₂ (IsogenyCorrespondence.HomDifferentials.dif d d₂ θ v) = 0
      rw [← LinearMap.comp_apply, ← IsogenyCorrespondence.HomDifferentials.dif_comp, hrel, IsogenyCorrespondence.HomDifferentials.dif_comp d eZ₁ eZ,
        LinearMap.comp_apply, hv1.2, map_zero]
    · rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y₂ d₂ eY τ₂.V]
      refine ⟨hW, ?_⟩
      show IsogenyCorrespondence.HomDifferentials.dif d₂ eY τ₂.V (IsogenyCorrespondence.HomDifferentials.dif d d₂ θ v) = 0
      rw [← LinearMap.comp_apply, ← IsogenyCorrespondence.HomDifferentials.dif_comp, hV]
      exact hv2.2
  rw [H d₂, Submodule.mem_bot] at hu
  have := congrArg (IsogenyCorrespondence.HomDifferentials.dif d₂ d ψ) hu
  rw [map_zero, ← LinearMap.comp_apply, ← IsogenyCorrespondence.HomDifferentials.dif_comp, hψ, dif_id] at this
  exact (Submodule.mem_bot κ).2 this
end TangentKernelIsomorphism
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace FrobeniusTwistOfChain
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel UnitaryVanishing.TangentKernelIsomorphism
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem baseChange_twists_same_length (K : IwahoriModel.LocalIsogenyCalculus) {n : ℕ} {X X' Y Y' Z Z' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') (τ₂ : L.FrobeniusTwistData₃ n Y Y')
    (τ₃ : L.FrobeniusTwistData₃ n Z Z') :
    (∀ c t, IsPol X c t → IsPol X' (Cl.pbc τ.gA c) t) ∧ ∀ (f : Hom X.X Y.X) (f' : Hom X'.X Y'.X), τ.Map τ₂ f f' →
      (∀ u r c c', L.AtW u r c c' f → L.AtW u r (Cl.pbc τ.gA c) (Cl.pbc τ₂.gA c') f') ∧
      ∀ (u : W) (h : Hom X.X Z.X) (h' : Hom X'.X Z'.X), τ.Map τ₃ h h' → L.DividesAtPlace u f h → L.DividesAtPlace u f' h' := by
  have H := (K.bc O W L g κ κ τ.σ).2 X Y Z X' Y' Z' τ.gA τ₂.gA τ₃.gA ⟨τ.bc, τ.lin⟩
    (IwahoriModel.IsogenyDegreeFrobenius.isActionBaseChange_of_frobeniusTwist L K τ₂ τ.σ τ.hσ) (IwahoriModel.IsogenyDegreeFrobenius.isActionBaseChange_of_frobeniusTwist L K τ₃ τ.σ τ.hσ)
  exact ⟨H.1, fun f f' hm => ⟨(H.2.2 f f' hm).2.2.2.2.1, fun u h h' hm' => ((H.2.2 f f' hm).2.2.2.2.2 u h h' hm').1⟩⟩
theorem map_mul (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {n : ℕ} {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') (r : ℕ) :
    τ.Map τ (L.mul X r) (L.mul X' r) := by
  obtain ⟨f', hf'⟩ := map_ex K hl τ τ (L.mul X r)
  have e := (map_rel K hl τ τ hf').1
  rw [← IwahoriModel.IsogenyDegreeFrobenius.mul_left L τ.F r] at e
  have : f' = L.mul X' r := IwahoriModel.OrderActionQuasiInverse.cancel ((K.tw O W L g κ hl).2.2 n X X' τ).1.2 e.symm
  rwa [this] at hf'
variable {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}
structure ChainTwist (C : IsogenyChainAtPlace L w t X c J) {n : ℕ} {X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') : Type 1 where
  C' : IsogenyChainAtPlace L w t X' (Cl.pbc τ.gA c) J
  τa : ∀ a, L.FrobeniusTwistData₃ n (C.y a).Y (C'.y a).Y
  map : ∀ a, τ.Map (τa a) (C.y a).f (C'.y a).f
theorem nonempty_chainTwist (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) {n : ℕ} {X' : AbelianSchemeWithAction O κ g}
    (τ : L.FrobeniusTwistData₃ n X X') : Nonempty (ChainTwist C τ) := by
  choose Ya hYa using fun a => (K.tw O W L g κ hl).1 n (C.y a).Y
  let τa := fun a => (hYa a).some
  choose fa hfa using fun a => map_ex K hl τ (τa a) (C.y a).f
  have pol : ∀ a, IsPol (Ya a) (Cl.pbc (τa a).gA (C.y a).c) t := fun a =>
    (baseChange_twists_same_length K (τa a) (τa a) (τa a)).1 _ _ (C.y a).pol
  exact ⟨{
    C' := {
      y := fun a => ⟨Ya a, _, pol a, fa a⟩
      pol := (baseChange_twists_same_length K τ τ τ).1 _ _ C.pol
      hgt := (twist_map_preserves_linear_isQ_degree K τ τ (map_mul K hl τ 1)).2.2 w _ C.hgt
      bot := C.bot
      top := C.top
      typ := fun a ha => ⟨(C.typ a ha).1, {
        toAtW := ((baseChange_twists_same_length K τ (τa a) τ).2 _ _ (hfa a)).1 w 1 _ _ (C.typ a ha).2.toAtW
        dv := ((baseChange_twists_same_length K τ (τa a) τ).2 _ _ (hfa a)).2 w _ _ (map_mul K hl τ 1) (C.typ a ha).2.dv
        dg := (twist_map_preserves_linear_isQ_degree K τ (τa a) (hfa a)).2.2 w _ (C.typ a ha).2.dg
        dgc := (twist_map_preserves_linear_isQ_degree K τ (τa a) (hfa a)).2.2 (L.c w) _ (C.typ a ha).2.dgc }⟩
      dv := fun a ha b hb hab => ((baseChange_twists_same_length K τ (τa a) (τa b)).2 _ _ (hfa a)).2 w _ _ (hfa b) (C.dv a ha b hb hab) }
    τa := τa
    map := hfa }⟩
variable {C : IsogenyChainAtPlace L w t X c J} {n : ℕ} {X' : AbelianSchemeWithAction O κ g} {τ : L.FrobeniusTwistData₃ n X X'}
theorem chainTwist_app_comm (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (T : ChainTwist C τ) (a : ℕ) (x : X.X.P κ) :
    Hom.app (T.C'.y a).f _ (Hom.app τ.F _ x) = Hom.app (T.τa a).F _ (Hom.app (C.y a).f _ x) := by
  have e := congrArg (fun h => Hom.app h _ x) (map_rel K hl τ (T.τa a) (T.map a)).1
  simp only [Hom.comp_app] at e
  exact e.symm
theorem chainTwist_exists_kernel_point (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (T : ChainTwist C τ) {u : W} {a b : ℕ}
    (h : ∃ x : X.X.P κ, L.IsPrimaryPoint X u x ∧ Hom.app (C.y a).f _ x = 0 ∧ Hom.app (C.y b).f _ x ≠ 0) :
    ∃ x : X'.X.P κ, L.IsPrimaryPoint X' u x ∧ Hom.app (T.C'.y a).f _ x = 0 ∧ Hom.app (T.C'.y b).f _ x ≠ 0 := by
  obtain ⟨x, hP, h1, h2⟩ := h
  have hF : IsOrderLinearHom X.i X'.i τ.F := ((K.tw O W L g κ hl).2.2 n X X' τ).1.1
  refine ⟨Hom.app τ.F _ x, IwahoriModel.EtaleTwistKernel.primaryAt_hom_apply (L := L) hF hP, ?_, ?_⟩
  · rw [chainTwist_app_comm K hl T a x, h1, map_zero]
  · rw [chainTwist_app_comm K hl T b x]
    exact fun h0 => h2 (IwahoriModel.EtaleTwistKernel.frob_inj (L := L) (T.τa b) h0)
theorem chainTwist_wdP (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (T : ChainTwist C τ) {i : ℕ} {I : Finset ℕ} (h : C.WdP κ i I) :
    T.C'.WdP κ i I := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun a ha hai hai' => ⟨fun hI => ?_, fun hI => ?_⟩⟩
  · obtain ⟨x, hP, hx1, hx2⟩ := (h7 a ha hai hai').1 hI
    exact chainTwist_exists_kernel_point K hl T ⟨x, hP, hx1, hx2⟩
  · obtain ⟨x, hP, hx1, hx2⟩ := (h7 a ha hai hai').2 hI
    obtain ⟨y, hy⟩ := chainTwist_exists_kernel_point K hl T (a := a + 1) (b := a) ⟨x, hP, hx1, hx2⟩
    exact ⟨y, hy⟩
theorem chainTwist_multiplicative_step (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (T : ChainTwist C τ) {a b : ℕ} (h : C.StM κ a b) : T.C'.StM κ a b := by
  obtain ⟨x, hP, hx1, hx2⟩ := h
  exact chainTwist_exists_kernel_point K hl T ⟨x, hP, hx1, hx2⟩
theorem chainTwist_etale_step (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (T : ChainTwist C τ) {a b : ℕ} (h : C.StE κ a b) : T.C'.StE κ a b := by
  obtain ⟨x, hP, hx1, hx2⟩ := h
  exact chainTwist_exists_kernel_point K hl T (a := b) (b := a) ⟨x, hP, hx1, hx2⟩
theorem chainTwist_step_relation (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (T : ChainTwist C τ) {a a' : ℕ} {b : O}
    {ρ : Hom (C.y a).Y.X (C.y a').Y.X} (hc : Hom.comp (C.y a').f (End.h (X.i b)) = Hom.comp ρ (C.y a).f)
    {ρ' : Hom (T.C'.y a).Y.X (T.C'.y a').Y.X} (hm : (T.τa a).Map (T.τa a') ρ ρ') :
    Hom.comp (T.C'.y a').f (End.h (X'.i b)) = Hom.comp ρ' (T.C'.y a).f := by
  have h1 := map_comp (T.map a) hm
  rw [← hc] at h1
  exact map_unique K hl τ (T.τa a') (map_comp (map_act τ b) (T.map a')) h1
end FrobeniusTwistOfChain
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace VerschiebungIterateStep
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel UnitaryVanishing.TangentKernelIsomorphism UnitaryVanishing.FrobeniusTwistOfChain
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
variable (L : SplitPlaceIdempotents O W) (κ) in
def TwistLengthStepProperty (w : W) (t M : ℕ) : Prop := ∀ (X : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A) (J : Finset ℕ) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ)
  (b : O) (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X), a ∈ J → a + 1 ∈ J → L.IsUnitAtPlace w b →
  Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f → C.StM κ a (a + 1) →
  ∀ (Y' Z' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ M (C.y a).Y Y') (τ' : L.FrobeniusTwistData₃ M (C.y (a + 1)).Y Z') (ρ' : Hom Y'.X Z'.X),
  τ.Map τ' ρ ρ' → ∀ d : Y'.X.Lie, L.TangentKernelAt w Y' d ρ' ⊓ L.TangentKernelAt w Y' d τ.V = ⊥
variable {L : SplitPlaceIdempotents O W}
theorem twistLengthStepProperty_zero (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) (t : ℕ) : TwistLengthStepProperty (g := g) (L := L) (κ := κ) w t 0 := by
  intro X c J C a b ρ ha ha' hb hc hM Y' Z' τ τ' ρ' hm d
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨-, hv2⟩ := Submodule.mem_inf.1 hv
  obtain ⟨eY⟩ := (lieEx_holds κ g (C.y a).Y.X).1
  rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y' d eY τ.V] at hv2
  have hFV := ((K.tw O W L g κ hl).2.2 0 _ Y' τ).2.2.1
  have := congrArg (IsogenyCorrespondence.HomDifferentials.dif eY d τ.F) hv2.2
  rw [map_zero, ← LinearMap.comp_apply, ← IsogenyCorrespondence.HomDifferentials.dif_comp, hFV, SplitPlaceIdempotents.mul, pow_zero, one_smul, dif_id] at this
  exact (Submodule.mem_bot κ).2 this
theorem twistLengthStepProperty_succ (K : IwahoriModel.LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (w : W) {t : ℕ} (ht : ¬ L.l ∣ t) (M : ℕ)
    (hQ : TwistLengthStepProperty (g := g) (L := L) (κ := κ) w t M) : TwistLengthStepProperty (g := g) (L := L) (κ := κ) w t (M + 1) := by
  intro X c J C a b ρ ha ha' hb hc hM Y' Z' τ τ' ρ' hm d
  obtain ⟨X1, ⟨τX⟩⟩ := (K.tw O W L g κ hl).1 M X
  obtain ⟨T⟩ := nonempty_chainTwist K hl C τX
  obtain ⟨ρ1, hm1⟩ := map_ex K hl (T.τa a) (T.τa (a + 1)) ρ
  have hc1 := chainTwist_step_relation K hl T hc hm1
  obtain ⟨Y2, ⟨τ2⟩⟩ := (K.tw O W L g κ hl).1 1 (T.C'.y a).Y
  obtain ⟨Z2, ⟨τ2'⟩⟩ := (K.tw O W L g κ hl).1 1 (T.C'.y (a + 1)).Y
  obtain ⟨ρ2, hm2⟩ := map_ex K hl τ2 τ2' ρ1
  obtain ⟨τc, hcg, -, hcV⟩ := ((K.tw O W L g κ hl).2.2 M _ _ (T.τa a)).2.2.2.2.2.1 1 Y2 τ2
  obtain ⟨τcZ, hzg, -, -⟩ := ((K.tw O W L g κ hl).2.2 M _ _ (T.τa (a + 1))).2.2.2.2.2.1 1 Z2 τ2'
  have hmc : τc.Map τcZ ρ ρ2 := by
    unfold SplitPlaceIdempotents.FrobeniusTwistData₃.Map at *
    rw [hzg, hcg, ← Category.assoc, hm2, Category.assoc, hm1, Category.assoc]
  have Hc : ∀ d : Y2.X.Lie, L.TangentKernelAt w Y2 d ρ2 ⊓ L.TangentKernelAt w Y2 d τc.V = ⊥ := by
    intro d
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
    obtain ⟨d1⟩ := (lieEx_holds κ g (T.C'.y a).Y.X).1
    obtain ⟨eZ1⟩ := (lieEx_holds κ g (T.C'.y (a + 1)).Y.X).1
    obtain ⟨eZ2⟩ := (lieEx_holds κ g Z2.X).1
    obtain ⟨eY0⟩ := (lieEx_holds κ g (C.y a).Y.X).1
    rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y2 d eZ2 ρ2] at hv1
    rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y2 d eY0 τc.V] at hv2
    have lV : IsOrderLinearHom Y2.i (T.C'.y a).Y.i τ2.V := ((K.tw O W L g κ hl).2.2 1 _ Y2 τ2).2.1.1
    have hW := IwahoriModel.KernelTangentVectors.lie_map L hl lV (IsogenyCorrespondence.HomDifferentials.dif_spec d d1 τ2.V) hv1.1
    have hu : IsogenyCorrespondence.HomDifferentials.dif d d1 τ2.V v ∈ L.TangentKernelAt w (T.C'.y a).Y d1 ρ1 ⊓ L.TangentKernelAt w (T.C'.y a).Y d1 (T.τa a).V := by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w _ d1 eZ1 ρ1]
        refine ⟨hW, ?_⟩
        show IsogenyCorrespondence.HomDifferentials.dif d1 eZ1 ρ1 (IsogenyCorrespondence.HomDifferentials.dif d d1 τ2.V v) = 0
        rw [← LinearMap.comp_apply, ← IsogenyCorrespondence.HomDifferentials.dif_comp, (map_rel K hl τ2 τ2' hm2).2,
          IsogenyCorrespondence.HomDifferentials.dif_comp d eZ2 eZ1, LinearMap.comp_apply, hv1.2, map_zero]
      · rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w _ d1 eY0 (T.τa a).V]
        refine ⟨hW, ?_⟩
        show IsogenyCorrespondence.HomDifferentials.dif d1 eY0 (T.τa a).V (IsogenyCorrespondence.HomDifferentials.dif d d1 τ2.V v) = 0
        rw [← LinearMap.comp_apply, ← IsogenyCorrespondence.HomDifferentials.dif_comp, ← hcV]
        exact hv2.2
    rw [hQ X c J C a b ρ ha ha' hb hc hM _ _ (T.τa a) (T.τa (a + 1)) ρ1 hm1 d1, Submodule.mem_bot] at hu
    have H2 := core_m K hA hl T.C' a b ρ1 ht ha ha' hb hc1 (chainTwist_multiplicative_step K hl T hM) Y2 τ2 Z2 τ2' ρ2 hm2 d
    rw [← H2]
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y2 d eZ2 ρ2]; exact hv1
    · rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Y2 d d1 τ2.V]; exact ⟨hv1.1, hu⟩
  exact iso_bot K hl τ τc τ' τcZ hm hmc Hc d
theorem twistLengthStepProperty_all (K : IwahoriModel.LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (w : W) {t : ℕ} (ht : ¬ L.l ∣ t) :
    ∀ M, TwistLengthStepProperty (g := g) (L := L) (κ := κ) w t M
  | 0 => twistLengthStepProperty_zero K hl w t
  | M + 1 => twistLengthStepProperty_succ K hA hl w ht M (twistLengthStepProperty_all K hA hl w ht M)
end VerschiebungIterateStep
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace VerschiebungLevelTwist
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace UnitaryVanishing.TangentKernelTwoVectors UnitaryVanishing.OrderMonotoneFrobeniusTwist
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem app_V {n : ℕ} {X X' : AbelianSchemeWithAction O κ g} (K : _root_.IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (τ : L.FrobeniusTwistData₃ n X X') (T : Type) [CommRing T]
    [Algebra κ T] (x : X'.X.P T) (b : O) (h : _root_.UnitaryShimuraModels.AbS.Hom.app τ.V _ x = 0) : _root_.UnitaryShimuraModels.AbS.Hom.app τ.V _ (_root_.UnitaryShimuraModels.orderActionOnPoints X'.i b x) = 0 := by
  rw [IwahoriModel.KernelSplittingProjector.app_act (_root_.IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung.twist_verschiebung_linear L K hl τ) b x, h]; simp [_root_.UnitaryShimuraModels.orderActionOnPoints]
theorem lev_tw (K : _root_.IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {u : W} {j k M n n' : ℕ} {A A₁ B B' C C' : AbelianSchemeWithAction O κ g} (hR : L.HasHeightAndDimension A)
    (α : L.FrobeniusTwistData₃ j A A₁) (τk : L.FrobeniusTwistData₃ (M * k) A B) (φk : L.FrobeniusTwistData₃ k B B') (τ1 : L.FrobeniusTwistData₃ (M * k) A₁ C) (φ1 : L.FrobeniusTwistData₃ k C C')
    (hO : Ord B.X ((L.KernelAtPlace u τk.V).ker φk.F) n) (hO' : Ord C.X ((L.KernelAtPlace u τ1.V).ker φ1.F) n') : n ≤ n' := by
  have TW := K.tw O W L g κ hl
  have rkq : ∀ {X Y : AbelianSchemeWithAction O κ g} (f : _root_.UnitaryShimuraModels.AbS.Hom X.X Y.X), L.HasHeightAndDimension X → _root_.IwahoriModel.IsLinearQuasiInvertible f → L.HasHeightAndDimension Y := fun f hX hf =>
    ((rank_calculus_of_localIsogenyCalculus K O W L g κ hl _).2 hX).1 _ f hf
  have dgF : ∀ {m : ℕ} {X Y : AbelianSchemeWithAction O κ g} (t : L.FrobeniusTwistData₃ m X Y), L.HasHeightAndDimension X → L.HasKernelDegreeAtPlace u t.F (_root_.IwahoriModel.Rank.r * m) := fun t hX =>
    (((rank_calculus_of_localIsogenyCalculus K O W L g κ hl _).2 hX).2.2 u _ _ t).1
  obtain ⟨Q, π, e, qπ, hker, hd, hne⟩ :=
    quot_lev K τk.V φk (_root_.IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung.twist_frobenius_linear L K hl φk) hO (fun T _ _ x b h => VerschiebungLevelTwist.app_V K hl τk T x b h)
  obtain ⟨B1, ⟨β⟩⟩ := TW.1 j B
  obtain ⟨Q1, ⟨βQ⟩⟩ := TW.1 j Q
  obtain ⟨B'1, ⟨βB'⟩⟩ := TW.1 j B'
  obtain ⟨π', mπ⟩ := _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.existenceProperty L K hl β βQ π
  obtain ⟨Vt, mV⟩ := _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.existenceProperty L K hl β α τk.V
  obtain ⟨Ft, mF⟩ := _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.existenceProperty L K hl β βB' φk.F
  obtain ⟨t1, -, hF1, -⟩ := (TW.2.2 (M * k) A B τk).2.2.2.2.2.1 j B1 β
  obtain ⟨t2, -, hF2, -⟩ := (TW.2.2 j A A₁ α).2.2.2.2.2.1 (M * k) C τ1
  obtain ⟨t2', hF2', -⟩ := tw_cast (Nat.add_comm j (M * k)) t2
  obtain ⟨θ, -, hθl, -, hθF, -⟩ := (TW.2.2 (M * k + j) A C t2').2.2.2.2.1 B1 t1
  have keyV : _root_.UnitaryShimuraModels.AbS.Hom.comp Vt θ = τ1.V := by
    refine _root_.IwahoriModel.OrderActionQuasiInverse.cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t2').2 ?_
    have hv : _root_.UnitaryShimuraModels.AbS.Hom.comp Vt (_root_.UnitaryShimuraModels.AbS.Hom.comp β.F τk.F) = _root_.UnitaryShimuraModels.AbS.Hom.comp α.F (_root_.UnitaryShimuraModels.AbS.Hom.comp τk.V τk.F) := by
      rw [← Hom.comp_assoc, ← (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.map_comm_frobenius_verschiebung L K hl mV).1, Hom.comp_assoc]
    have l1 : _root_.UnitaryShimuraModels.AbS.Hom.comp (_root_.UnitaryShimuraModels.AbS.Hom.comp Vt θ) t2'.F = L.l ^ (M * k) • α.F := by
      rw [Hom.comp_assoc, hθF, hF1, hv, τk.VF, _root_.IwahoriModel.SplitPlaceIdempotents.mul, Hom.comp_nsmul_id]
    have l2 : _root_.UnitaryShimuraModels.AbS.Hom.comp τ1.V t2'.F = L.l ^ (M * k) • α.F := by
      rw [hF2', hF2, ← Hom.comp_assoc, τ1.VF, _root_.IwahoriModel.SplitPlaceIdempotents.mul, Hom.nsmul_id_comp]
    exact l1.trans l2.symm
  obtain ⟨s1, -, hS1, -⟩ := (TW.2.2 (M * k + j) A C t2').2.2.2.2.2.1 k C' φ1
  obtain ⟨s0, -, hS0, -⟩ := (TW.2.2 (M * k) A B τk).2.2.2.2.2.1 k B' φk
  obtain ⟨s2, -, hS2, -⟩ := (TW.2.2 (M * k + k) A B' s0).2.2.2.2.2.1 j B'1 βB'
  obtain ⟨s2', hS2', -⟩ := tw_cast (by ring : M * k + k + j = M * k + j + k) s2
  obtain ⟨Θ, -, -, -, hΘF, -⟩ := (TW.2.2 (M * k + j + k) A B'1 s2').2.2.2.2.1 C' s1
  have keyF : _root_.UnitaryShimuraModels.AbS.Hom.comp (_root_.UnitaryShimuraModels.AbS.Hom.comp Θ Ft) θ = φ1.F := by
    refine _root_.IwahoriModel.OrderActionQuasiInverse.cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t2').2 ?_
    have hv : _root_.UnitaryShimuraModels.AbS.Hom.comp Ft (_root_.UnitaryShimuraModels.AbS.Hom.comp β.F τk.F) = _root_.UnitaryShimuraModels.AbS.Hom.comp βB'.F (_root_.UnitaryShimuraModels.AbS.Hom.comp φk.F τk.F) := by
      rw [← Hom.comp_assoc, ← (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.map_comm_frobenius_verschiebung L K hl mF).1, Hom.comp_assoc]
    have l1 : _root_.UnitaryShimuraModels.AbS.Hom.comp (_root_.UnitaryShimuraModels.AbS.Hom.comp (_root_.UnitaryShimuraModels.AbS.Hom.comp Θ Ft) θ) t2'.F = s1.F := by
      rw [Hom.comp_assoc, hθF, hF1, Hom.comp_assoc, hv, ← hS0, ← hS2, ← hS2', hΘF]
    rw [l1, hS1]
  have hRB : L.HasHeightAndDimension B := rkq τk.F hR (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl τk)
  obtain ⟨qπ', hdπ'⟩ := twist_isQ_and_degree K hl hRB mπ qπ hd
  have qθ : _root_.IwahoriModel.IsLinearQuasiInvertible θ := IwahoriModel.OrderActionQuasiInverse.q_cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t2') (hθF ▸ _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t1)
  have qVt : _root_.IwahoriModel.IsLinearQuasiInvertible Vt := IwahoriModel.OrderActionQuasiInverse.q_cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl β)
    ((_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.map_comm_frobenius_verschiebung L K hl mV).1 ▸ IwahoriModel.OrderActionQuasiInverse.q_comp (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tv L K hl τk) (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl α))
  have qFt : _root_.IwahoriModel.IsLinearQuasiInvertible Ft := IwahoriModel.OrderActionQuasiInverse.q_cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl β)
    ((_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.map_comm_frobenius_verschiebung L K hl mF).1 ▸ IwahoriModel.OrderActionQuasiInverse.q_comp (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl φk) (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl βB'))
  obtain ⟨b1, ρV, hb1, e1⟩ := IwahoriModel.OrderActionQuasiInverse.dividesAt_of_kernelAt_le L qπ
    (fun T _ _ x hx => ⟨((hker T x).1 hx.1).1.1, hx.2⟩ : (L.KernelAtPlace u π).le (L.KernelAtPlace u τk.V))
  obtain ⟨b2, ρF, hb2, e2⟩ := IwahoriModel.OrderActionQuasiInverse.dividesAt_of_kernelAt_le L qπ
    (fun T _ _ x hx => ⟨((hker T x).1 hx.1).2, hx.2⟩ : (L.KernelAtPlace u π).le (L.KernelAtPlace u φk.F))
  obtain ⟨ρV', mρV⟩ := _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.existenceProperty L K hl βQ α ρV
  obtain ⟨ρF', mρF⟩ := _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.existenceProperty L K hl βQ βB' ρF
  have kV := IwahoriModel.OrderActionQuasiInverse.kernelAt_le_of_dividesAt L qVt.1 ⟨b1, ρV', hb1, _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tw_fac L K hl mV mπ mρV e1⟩
  have kF := IwahoriModel.OrderActionQuasiInverse.kernelAt_le_of_dividesAt L qFt.1 ⟨b2, ρF', hb2, _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tw_fac L K hl mF mπ mρF e2⟩
  obtain ⟨eθ, hdθ⟩ := exists_degreeAt₂ L K u θ qθ
  have hθ0 : eθ = 0 := by
    have hRA₁ : L.HasHeightAndDimension A₁ := rkq α.F hR (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl α)
    have a1 := (K.dg O W L g κ u A C B1 t2'.F (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t2')).2.2.1 θ _ _ qθ (dgF t2' hR) hdθ
    rw [hθF] at a1
    have := (K.dg O W L g κ u A B1 B1 t1.F (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t1)).2.1 _ _ a1 (dgF t1 hR)
    omega
  subst hθ0
  have hdG := (K.dg O W L g κ u C B1 Q1 θ qθ).2.2.1 π' _ _ qπ' hdθ hdπ'
  have hsub : (L.KernelAtPlace u (_root_.UnitaryShimuraModels.AbS.Hom.comp π' θ)).le ((L.KernelAtPlace u τ1.V).ker φ1.F) := by
    intro T _ _ x hx
    have hy : L.KernelAtPlace u π' T (_root_.UnitaryShimuraModels.AbS.Hom.app θ _ x) := ⟨by simpa only [Hom.comp_app] using hx.1, _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.primaryAt_map_over_field L qθ.1 hx.2⟩
    refine ⟨⟨?_, hx.2⟩, ?_⟩
    · rw [← keyV, Hom.comp_app]; exact (kV T _ hy).1
    · rw [← keyF]; simp only [Hom.comp_app]; rw [(kF T _ hy).1, map_zero]
  rw [hne]
  have hdG' : L.HasKernelDegreeAtPlace u (_root_.UnitaryShimuraModels.AbS.Hom.comp π' θ) e := by simpa using hdG
  exact ord_mono hsub hdG' hO'
theorem exists_twist_order_ge_mul_pow (K : _root_.IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {u : W} {M s : ℕ} {A A' : AbelianSchemeWithAction O κ g} (hR : L.HasHeightAndDimension A) (τ : L.FrobeniusTwistData₃ M A A')
    (d : A'.X.Lie) (_hM : 1 ≤ M) (hs : s ≤ _root_.Module.finrank κ (L.TangentKernelAt u A' d τ.V)) {k : ℕ} {B B' : AbelianSchemeWithAction O κ g}
    (τk : L.FrobeniusTwistData₃ (M * k) A B) (φk : L.FrobeniusTwistData₃ k B B') {n : ℕ} (hO : Ord B.X ((L.KernelAtPlace u τk.V).ker φk.F) n) :
    ∃ (C C' : AbelianSchemeWithAction O κ g) (τk' : L.FrobeniusTwistData₃ (M * (k + 1)) A C) (φk' : L.FrobeniusTwistData₃ (k + 1) C C') (n' : ℕ),
      Ord C.X ((L.KernelAtPlace u τk'.V).ker φk'.F) n' ∧ n * L.l ^ s ≤ n' := by
  have TW := K.tw O W L g κ hl
  have rkq : ∀ {X Y : AbelianSchemeWithAction O κ g} (f : _root_.UnitaryShimuraModels.AbS.Hom X.X Y.X), L.HasHeightAndDimension X → _root_.IwahoriModel.IsLinearQuasiInvertible f → L.HasHeightAndDimension Y := fun f hX hf =>
    ((rank_calculus_of_localIsogenyCalculus K O W L g κ hl _).2 hX).1 _ f hf
  have dgF : ∀ {m : ℕ} {X Y : AbelianSchemeWithAction O κ g} (t : L.FrobeniusTwistData₃ m X Y), L.HasHeightAndDimension X → L.HasKernelDegreeAtPlace u t.F (_root_.IwahoriModel.Rank.r * m) := fun t hX =>
    (((rank_calculus_of_localIsogenyCalculus K O W L g κ hl _).2 hX).2.2 u _ _ t).1
  have hRA' : L.HasHeightAndDimension A' := rkq τ.F hR (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl τ)
  obtain ⟨A'', ⟨ρ⟩⟩ := TW.1 1 A'
  have hRA'' : L.HasHeightAndDimension A'' := rkq ρ.F hRA' (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl ρ)
  obtain ⟨dA⟩ := (lieEx_holds κ g A'.X).1
  obtain ⟨n1, -, hn1⟩ := (K.fs κ g A'.X dA _ _ (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.degreeAt_verschiebung L K hl hR u τ)).1 g A''.X ρ.F
  have hs1 : L.l ^ s ≤ n1 := _root_.UnitaryVanishing.OrderMonotoneFrobeniusTwist.pow_le_order_ker_verschiebung_inf_ker_frobenius K hl τ d hs ρ hn1
  obtain ⟨D, π1, e1, qπ1, hker1, hd1, hn1e⟩ :=
    quot_lev K τ.V ρ (_root_.IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung.twist_frobenius_linear L K hl ρ) hn1 (fun T _ _ x b h => VerschiebungLevelTwist.app_V K hl τ T x b h)
  have hse : s ≤ e1 := (Nat.pow_le_pow_iff_right L.prime.one_lt).1 (hn1e ▸ hs1)
  obtain ⟨b, σ, hb, eσ⟩ := IwahoriModel.OrderActionQuasiInverse.dividesAt_of_kernelAt_le L qπ1
    (fun T _ _ x hx => ⟨((hker1 T x).1 hx.1).2, hx.2⟩ : (L.KernelAtPlace u π1).le (L.KernelAtPlace u ρ.F))
  have qσ : _root_.IwahoriModel.IsLinearQuasiInvertible σ := IwahoriModel.OrderActionQuasiInverse.q_cancel qπ1
    (eσ ▸ IwahoriModel.OrderActionQuasiInverse.q_comp (_root_.IwahoriModel.OrderActionQuasiInverse.q_act A' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u hb)) (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl ρ))
  obtain ⟨eσ', hσ⟩ := exists_degreeAt₂ L K u σ qσ
  have hr1 : e1 + eσ' = 0 + _root_.IwahoriModel.Rank.r * 1 := by
    have a1 := (K.dg O W L g κ u A' D A'' π1 qπ1).2.2.1 σ _ _ qσ hd1 hσ
    have a2 := (K.dg O W L g κ u A' A' A'' _ (_root_.IwahoriModel.OrderActionQuasiInverse.q_act A' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u hb))).2.2.1 ρ.F _ _
      (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl ρ) ((K.dg O W L g κ u A' A' A' _ (_root_.IwahoriModel.OrderActionQuasiInverse.q_act A' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u hb))).2.2.2.2.2 b hb)
      (dgF ρ hRA')
    rw [eσ] at a2
    exact (K.dg O W L g κ u A' A'' A'' _ (IwahoriModel.OrderActionQuasiInverse.q_comp qπ1 qσ)).2.1 _ _ a1 a2
  obtain ⟨C, ⟨τ''⟩⟩ := TW.1 (M * k) A'
  obtain ⟨τc, -, -, hVc⟩ := (TW.2.2 M A A' τ).2.2.2.2.2.1 (M * k) C τ''
  obtain ⟨τk', -, hVk'⟩ := tw_cast (by ring : M + M * k = M * (k + 1)) τc
  obtain ⟨C1, ⟨F'⟩⟩ := TW.1 1 C
  obtain ⟨C', ⟨φC⟩⟩ := TW.1 k C1
  obtain ⟨φc, -, hFc, -⟩ := (TW.2.2 1 C C1 F').2.2.2.2.2.1 k C' φC
  obtain ⟨φk', hFk', -⟩ := tw_cast (by ring : 1 + k = k + 1) φc
  obtain ⟨E, ⟨τ3⟩⟩ := TW.1 (M * k) A''
  obtain ⟨E', ⟨φ3⟩⟩ := TW.1 k E
  obtain ⟨dE⟩ := (lieEx_holds κ g E.X).1
  obtain ⟨n3, -, hn3⟩ := (K.fs κ g E.X dE _ _ (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.degreeAt_verschiebung L K hl hRA'' u τ3)).1 g E'.X φ3.F
  obtain ⟨αc, -, -, -⟩ := (TW.2.2 M A A' τ).2.2.2.2.2.1 1 A'' ρ
  have hn3' : n ≤ n3 := VerschiebungLevelTwist.lev_tw K hl hR αc τk φk τ3 φ3 hO hn3
  obtain ⟨Q3, π3, e3, qπ3, hker3, hd3, hn3e⟩ :=
    quot_lev K τ3.V φ3 (_root_.IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung.twist_frobenius_linear L K hl φ3) hn3 (fun T _ _ x b h => VerschiebungLevelTwist.app_V K hl τ3 T x b h)
  obtain ⟨t1, -, hF1, -⟩ := (TW.2.2 (M * k) A' C τ'').2.2.2.2.2.1 1 C1 F'
  obtain ⟨t2, -, hF2, -⟩ := (TW.2.2 1 A' A'' ρ).2.2.2.2.2.1 (M * k) E τ3
  obtain ⟨t2', hF2', -⟩ := tw_cast (Nat.add_comm 1 (M * k)) t2
  obtain ⟨θ, -, -, -, hθF, -⟩ := (TW.2.2 (M * k + 1) A' C1 t1).2.2.2.2.1 E t2'
  have key1 : _root_.UnitaryShimuraModels.AbS.Hom.comp τ3.V (_root_.UnitaryShimuraModels.AbS.Hom.comp θ F'.F) = _root_.UnitaryShimuraModels.AbS.Hom.comp ρ.F τ''.V := by
    refine _root_.IwahoriModel.OrderActionQuasiInverse.cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl τ'').2 ?_
    rw [Hom.comp_assoc, Hom.comp_assoc, ← hF1, hθF, hF2', hF2, ← Hom.comp_assoc, τ3.VF, Hom.comp_assoc, τ''.VF,
      _root_.IwahoriModel.SplitPlaceIdempotents.mul, _root_.IwahoriModel.SplitPlaceIdempotents.mul, Hom.nsmul_id_comp, Hom.comp_nsmul_id]
  obtain ⟨t3, -, hF3, -⟩ := (TW.2.2 (M * k + 1) A' C1 t1).2.2.2.2.2.1 k C' φC
  obtain ⟨t4, -, hF4, -⟩ := (TW.2.2 (M * k + 1) A' E t2').2.2.2.2.2.1 k E' φ3
  obtain ⟨θ2, -, -, -, hθ2F, -⟩ := (TW.2.2 (M * k + 1 + k) A' E' t4).2.2.2.2.1 C' t3
  have key2 : _root_.UnitaryShimuraModels.AbS.Hom.comp (_root_.UnitaryShimuraModels.AbS.Hom.comp θ2 φ3.F) θ = φC.F := by
    refine _root_.IwahoriModel.OrderActionQuasiInverse.cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t1).2 ?_
    rw [Hom.comp_assoc, hθF, Hom.comp_assoc, ← hF4, hθ2F, hF3]
  have qθ : _root_.IwahoriModel.IsLinearQuasiInvertible θ := IwahoriModel.OrderActionQuasiInverse.q_cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t1) (hθF ▸ _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t2')
  have hRC : L.HasHeightAndDimension C := rkq τ''.F hRA' (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl τ'')
  obtain ⟨eθ, hdθ⟩ := exists_degreeAt₂ L K u θ qθ
  have hθ0 : eθ = 0 := by
    have a1 := (K.dg O W L g κ u A' C1 E t1.F (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t1)).2.2.1 θ _ _ qθ (dgF t1 hRA') hdθ
    rw [hθF] at a1
    have := (K.dg O W L g κ u A' E E t2'.F (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl t2')).2.1 _ _ a1 (dgF t2' hRA')
    omega
  subst hθ0
  have qθF : _root_.IwahoriModel.IsLinearQuasiInvertible (_root_.UnitaryShimuraModels.AbS.Hom.comp θ F'.F) := IwahoriModel.OrderActionQuasiInverse.q_comp (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl F') qθ
  have hdθF := (K.dg O W L g κ u C C1 E F'.F (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl F')).2.2.1 θ _ _ qθ (dgF F' hRC) hdθ
  have hdG := (K.dg O W L g κ u C E Q3 _ qθF).2.2.1 π3 _ _ qπ3 hdθF hd3
  have qτV : _root_.IwahoriModel.IsLinearQuasiInvertible τ''.V := _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tv L K hl τ''
  have hST : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : C.X.P T), L.KernelAtPlace u (_root_.UnitaryShimuraModels.AbS.Hom.comp π3 (_root_.UnitaryShimuraModels.AbS.Hom.comp θ F'.F)) T x →
      L.KernelAtPlace u σ T (_root_.UnitaryShimuraModels.AbS.Hom.app (_root_.UnitaryShimuraModels.AbS.Hom.comp π1 τ''.V) _ x) := by
    intro T _ _ x hx
    have h3 := (hker3 T _).1 (by simpa only [Hom.comp_app] using hx.1)
    have hy : _root_.UnitaryShimuraModels.AbS.Hom.app ρ.F _ (_root_.UnitaryShimuraModels.AbS.Hom.app τ''.V _ x) = 0 := by
      have e := congrArg (fun f => _root_.UnitaryShimuraModels.AbS.Hom.app f _ x) key1
      simp only [Hom.comp_app] at e
      rw [← e]; exact h3.1.1
    refine ⟨?_, _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.primaryAt_map_over_field L (IwahoriModel.OrderActionQuasiInverse.q_comp qτV qπ1).1 hx.2⟩
    have e := congrArg (fun f => _root_.UnitaryShimuraModels.AbS.Hom.app f _ (_root_.UnitaryShimuraModels.AbS.Hom.app τ''.V _ x)) eσ
    simp only [Hom.comp_app] at e ⊢
    rw [← e]
    have hlin := _root_.IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung.twist_frobenius_linear L K hl ρ b
    first
      | (rw [← Hom.comp_app, ← hlin, Hom.comp_app, hy, map_zero])
      | (rw [← Hom.comp_app, hlin, Hom.comp_app, hy, map_zero])
  have hsub : ((L.KernelAtPlace u (_root_.UnitaryShimuraModels.AbS.Hom.comp π3 (_root_.UnitaryShimuraModels.AbS.Hom.comp θ F'.F))).ker (_root_.UnitaryShimuraModels.AbS.Hom.comp π1 τ''.V)).le ((L.KernelAtPlace u τk'.V).ker φk'.F) := by
    intro T _ _ x hx
    have h3 := (hker3 T _).1 (by simpa only [Hom.comp_app] using hx.1.1)
    have h1 := (hker1 T _).1 (by simpa only [Hom.comp_app] using hx.2)
    refine ⟨⟨?_, hx.1.2⟩, ?_⟩
    · rw [hVk', hVc, Hom.comp_app]; exact h1.1.1
    · rw [hFk', hFc, ← key2]; simp only [Hom.comp_app] at h3 ⊢; rw [h3.2, map_zero]
  obtain ⟨dC⟩ := (lieEx_holds κ g C.X).1
  obtain ⟨m, -, hm⟩ := (K.fs κ g C.X dC _ _ hdG).1 g D.X (_root_.UnitaryShimuraModels.AbS.Hom.comp π1 τ''.V)
  obtain ⟨n', -, hn'⟩ := (K.fs κ g C.X dC _ _ (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.degreeAt_verschiebung L K hl hR u τk')).1 g C'.X φk'.F
  have hup := order_le (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u _) (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u σ) _ hST hdG hm hσ
  have hmn := ord_mono hsub hm hn'
  refine ⟨C, C', τk', φk', n', hn', ?_⟩
  have hpos : 0 < L.l ^ eσ' := pow_pos L.prime.pos _
  have hE : L.l ^ (_root_.IwahoriModel.Rank.r * 1 + 0 + e3) = L.l ^ (e3 + e1) * L.l ^ eσ' := by rw [← pow_add]; congr 1; omega
  have h5 : L.l ^ (e3 + e1) ≤ m := Nat.le_of_mul_le_mul_right (hE ▸ hup) hpos
  calc n * L.l ^ s ≤ L.l ^ e3 * L.l ^ e1 := Nat.mul_le_mul (hn3e ▸ hn3') (Nat.pow_le_pow_right L.prime.pos hse)
    _ = L.l ^ (e3 + e1) := (pow_add _ _ _).symm
    _ ≤ n' := h5.trans hmn
end VerschiebungLevelTwist
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace TangentBoundAtTwist
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace UnitaryVanishing.TangentKernelTwoVectors UnitaryVanishing.OrderMonotoneFrobeniusTwist
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
variable (L) in
def TanAt0 (u : W) (X₀ : AbelianSchemeWithAction O κ g) : Prop := ∀ (M : ℕ) (X₀' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ M X₀ X₀') (d : X₀'.X.Lie),
  1 ≤ M → _root_.Module.finrank κ (L.TangentKernelAt u X₀' d τ.V) ≤ 1
theorem verschiebung_frobenius_ker_order_succ_lower_bound (K : _root_.IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {u : W} {M s : ℕ} {A A' : AbelianSchemeWithAction O κ g} (hR : L.HasHeightAndDimension A) (τ : L.FrobeniusTwistData₃ M A A')
    (d : A'.X.Lie) (hM : 1 ≤ M) (hs : s ≤ _root_.Module.finrank κ (L.TangentKernelAt u A' d τ.V)) {k : ℕ} {B B' : AbelianSchemeWithAction O κ g}
    (τk : L.FrobeniusTwistData₃ (M * k) A B) (φk : L.FrobeniusTwistData₃ k B B') {n : ℕ} (hO : Ord B.X ((L.KernelAtPlace u τk.V).ker φk.F) n) :
    ∃ (C C' : AbelianSchemeWithAction O κ g) (τk' : L.FrobeniusTwistData₃ (M * (k + 1)) A C) (φk' : L.FrobeniusTwistData₃ (k + 1) C C') (n' : ℕ),
      Ord C.X ((L.KernelAtPlace u τk'.V).ker φk'.F) n' ∧ n * L.l ^ s ≤ n' :=
  VerschiebungLevelTwist.exists_twist_order_ge_mul_pow K hl hR τ d hM hs τk φk hO
theorem verschiebung_frobenius_ker_order_lower_bound (K : _root_.IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {u : W} {M s : ℕ} {A A' : AbelianSchemeWithAction O κ g} (hR : L.HasHeightAndDimension A) (τ : L.FrobeniusTwistData₃ M A A')
    (d : A'.X.Lie) (hM : 1 ≤ M) (hs : s ≤ _root_.Module.finrank κ (L.TangentKernelAt u A' d τ.V)) (N : ℕ) :
    ∃ (B B' : AbelianSchemeWithAction O κ g) (τN : L.FrobeniusTwistData₃ (M * N) A B) (φ : L.FrobeniusTwistData₃ N B B') (n : ℕ),
      Ord B.X ((L.KernelAtPlace u τN.V).ker φ.F) n ∧ L.l ^ (s * N) ≤ n := by
  induction N with
  | zero =>
    obtain ⟨B, ⟨τ0⟩⟩ := (K.tw O W L g κ hl).1 (M * 0) A
    obtain ⟨B', ⟨φ0⟩⟩ := (K.tw O W L g κ hl).1 0 B
    obtain ⟨dB⟩ := (lieEx_holds κ g B.X).1
    obtain ⟨n, -, hn⟩ := (K.fs κ g B.X dB _ _ (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.degreeAt_verschiebung L K hl hR u τ0)).1 g B'.X φ0.F
    refine ⟨B, B', τ0, φ0, n, hn, ?_⟩
    rw [Nat.mul_zero, pow_zero]
    exact ord_pos ⟨IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L u _ κ, map_zero _⟩ hn
  | succ k ih =>
    obtain ⟨B, B', τk, φk, n, hO, hle⟩ := ih
    obtain ⟨C, C', τk', φk', n', hO', hn'⟩ := _root_.UnitaryVanishing.TangentBoundAtTwist.verschiebung_frobenius_ker_order_succ_lower_bound K hl hR τ d hM hs τk φk hO
    refine ⟨C, C', τk', φk', n', hO', ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact (Nat.mul_le_mul_right _ hle).trans hn'
theorem tanAt_of_tanAt_twists (K : _root_.IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {u : W} {X₀ : AbelianSchemeWithAction O κ g} (hR₀ : L.HasHeightAndDimension X₀) (h0 : _root_.UnitaryVanishing.TangentBoundAtTwist.TanAt0 L u X₀) :
    TangentChainFactorization.TanAt L u X₀ := by
  intro M A A' π τ d hM hq
  by_contra hlt
  have h2 : 2 ≤ _root_.Module.finrank κ (L.TangentKernelAt u A' d τ.V) := by omega
  obtain ⟨π', N₀, hN₀, hπ'⟩ := hq.2
  have hq' : _root_.IwahoriModel.IsLinearQuasiInvertible π' := (IwahoriModel.OrderActionQuasiInverse.q_flip hN₀ hq.1 hπ').1
  have hRA : L.HasHeightAndDimension A := ((rank_calculus_of_localIsogenyCalculus K O W L g κ hl X₀).2 hR₀).1 A π hq
  obtain ⟨c, hc⟩ := exists_degreeAt₂ L K u π' hq'
  obtain ⟨B, B', τN, φ, n, hn, hlow⟩ := verschiebung_frobenius_ker_order_lower_bound K hl hRA τ d hM h2 (c + 1)
  obtain ⟨Z, ⟨σN⟩⟩ := (K.tw O W L g κ hl).1 (M * (c + 1)) X₀
  obtain ⟨Z', ⟨φ₀⟩⟩ := (K.tw O W L g κ hl).1 (c + 1) Z
  obtain ⟨Z₁, ⟨ρ₁⟩⟩ := (K.tw O W L g κ hl).1 1 Z
  obtain ⟨ψ, mψ⟩ := _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.existenceProperty L K hl τN σN π'
  obtain ⟨ψ', mψ'⟩ := _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.existenceProperty L K hl φ φ₀ ψ
  have qψ : _root_.IwahoriModel.IsLinearQuasiInvertible ψ := IwahoriModel.OrderActionQuasiInverse.q_cancel (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl τN) ((_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.map_comm_frobenius_verschiebung L K hl mψ).1 ▸ IwahoriModel.OrderActionQuasiInverse.q_comp hq' (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl σN))
  have hS : ((L.KernelAtPlace u τN.V).ker φ.F).IsGrp := grp_ker (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u τN.V) φ.F
  have hT : ((L.KernelAtPlace u σN.V).ker φ₀.F).IsGrp := grp_ker (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u σN.V) φ₀.F
  obtain ⟨dB⟩ := (lieEx_holds κ g B.X).1
  obtain ⟨dZ⟩ := (lieEx_holds κ g Z.X).1
  obtain ⟨k, -, hk⟩ := (K.fs κ g Z.X dZ _ _ (_root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.degreeAt_verschiebung L K hl hR₀ u σN)).1 g Z'.X φ₀.F
  obtain ⟨m, -, hm⟩ := (K.fs κ g B.X dB _ _ hn).1 g Z.X ψ
  have hST : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : B.X.P T), (L.KernelAtPlace u τN.V).ker φ.F T x →
      (L.KernelAtPlace u σN.V).ker φ₀.F T (_root_.UnitaryShimuraModels.AbS.Hom.app ψ _ x) := by
    intro T _ _ x hx
    refine ⟨⟨?_, _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.primaryAt_map_over_field L qψ.1 hx.1.2⟩, ?_⟩
    · rw [← Hom.comp_app, ← (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.map_comm_frobenius_verschiebung L K hl mψ).2, Hom.comp_app, hx.1.1, map_zero]
    · rw [← Hom.comp_app, (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.map_comm_frobenius_verschiebung L K hl mψ').1, Hom.comp_app, hx.2, map_zero]
  have hk' : k ≤ L.l ^ (c + 1) := by
    have hf : _root_.Module.finrank κ (L.TangentKernelAt u Z dZ σN.V) ≤ 1 := h0 _ Z σN dZ (Nat.one_le_iff_ne_zero.2 (by positivity))
    have mem : ∀ v, TanIn dZ ((L.KernelAtPlace u σN.V).ker φ₀.F) v → v ∈ L.TangentKernelAt u Z dZ σN.V := fun v hv =>
      (((K.dz O W L g κ hl u Z Z₁ ρ₁ dZ).2.1 X₀ σN.V (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tv L K hl σN).1).1 v).2 fun h => (hv h).1
    exact ((K.fs κ g Z.X dZ _ _ hk).2.2.2.2.1 ⟨IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L u _ κ, map_zero _⟩
      (fun x hx => _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.fr_inj L φ₀ hx.2)).2 L.l (c + 1) φ₀.σ Z'.X φ₀.gA φ₀.F L.prime hl φ₀.hσ φ₀.bc φ₀.frob |>.2
      (fun v v' hv hv' => _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.ind_no L K hl hf (mem v hv) (mem v' hv')) (fun _ _ _ x hx => ⟨hx, hx.2⟩)
  have hm' : m ≤ L.l ^ c := by
    obtain ⟨cψ, hcψ⟩ := exists_degreeAt₂ L K u ψ qψ
    have hFA := (((rank_calculus_of_localIsogenyCalculus K O W L g κ hl A).2 hRA).2.2 u _ B τN).1
    have hFX := (((rank_calculus_of_localIsogenyCalculus K O W L g κ hl X₀).2 hR₀).2.2 u _ Z σN).1
    have e1 := (K.dg O W L g κ u A B Z τN.F (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl τN)).2.2.1 ψ _ _ qψ hFA hcψ
    have e2 := (K.dg O W L g κ u A X₀ Z π' hq').2.2.1 σN.F _ _ (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl σN) hc hFX
    rw [(_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.map_comm_frobenius_verschiebung L K hl mψ).1] at e2
    have := (K.dg O W L g κ u A Z Z (_root_.UnitaryShimuraModels.AbS.Hom.comp ψ τN.F) (IwahoriModel.OrderActionQuasiInverse.q_comp (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.tq L K hl τN) qψ)).2.1 _ _ e1 e2
    have hcc : cψ = c := by omega
    subst hcc
    exact ord_mono (fun _ _ _ x hx => ⟨hx.2, hx.1.1.2⟩) hm hcψ
  have hup := order_le hS hT ψ hST hn hm hk
  have h3 : L.l ^ (2 * (c + 1)) ≤ L.l ^ (c + (c + 1)) := by
    rw [pow_add]; exact hlow.trans (hup.trans (Nat.mul_le_mul hm' hk'))
  have := (Nat.pow_le_pow_iff_right L.prime.one_lt).1 h3
  omega
end TangentBoundAtTwist
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
def TangentBoundAtTwists : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (K' : Type) [Field K'] [NumberField K'] (v : AutomorphyLiftingStatement.Pl K') (w : W) (t : ℕ) (S : ReductionSystem κ g L w v t), DegOne v L.l →
  ¬ L.l ∣ t → ∀ p : S.P, ¬ L.IsOrdinaryAtPlace₂ w (S.ob p) → L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w (S.ob p) κ →
  L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c w) (S.ob p) κ → MultiplicativeTangentKernel.TanAt0 L w (S.ob p)
theorem tanQRn_of_tangentBoundAtTwists (K : IwahoriModel.LocalIsogenyCalculus) (_rk : IwahoriModel.RkCalc) (_nc : IwahoriModel.NilCalc) (_hA : ConjugatePlaceDvdReversal) (h0 : TangentBoundAtTwists) : TanQRn := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl K' _ _ v w t S hdeg ht p hO hE' hE
  exact TangentBoundAtTwist.tanAt_of_tanAt_twists K hl (S.rk p) (h0 O W L g κ hl K' v w t S hdeg ht p hO hE' hE)
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
def NonordinaryChainExists : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (K' : Type) [Field K'] [NumberField K'] (v : AutomorphyLiftingStatement.Pl K') (w : W) (t : ℕ) (S : ReductionSystem κ g L w v t), DegOne v L.l →
  ¬ L.l ∣ t → ∀ p : S.P, ¬ L.IsOrdinaryAtPlace₂ w (S.ob p) → L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w (S.ob p) κ →
  L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c w) (S.ob p) κ →
  ∃ C : IsogenyChainAtPlace L w t (S.ob p) (S.c p) (jP (Rank.r - 1 + 1)), C.WdP κ (Rank.r - 1) (Finset.range (Rank.r - 1))
def ChainBoundsVerschiebungKernel : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (w : W) (t i : ℕ) (I J : Finset ℕ) (X : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A) (C : IsogenyChainAtPlace L w t X c J), ¬ L.l ∣ t → L.HasHeightAndDimension X →
  C.WdP κ i I → MultiplicativeTangentKernel.TanAt0 L w X
theorem tangentBoundAtTwists_of (h₁ : NonordinaryChainExists) (h₂ : ChainBoundsVerschiebungKernel) : TangentBoundAtTwists := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl K' _ _ v w t S hdeg ht p hO hE hE'
  obtain ⟨C, hC⟩ := h₁ O W L g κ hl K' v w t S hdeg ht p hO hE hE'
  exact h₂ O W L g κ hl w t _ _ _ _ _ C ht (S.rk p) hC
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel UnitaryVanishing.TangentKernelIsomorphism
theorem chainBoundsVerschiebungKernel_of_stepType (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (nc : IwahoriModel.NilCalc) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) (hT : StepTypeClassification)
    (_hB : StepTypeBaseChange) (_hO : StepCorankLeOne) : ChainBoundsVerschiebungKernel := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w t i I J X c C ht hR hW M X' τ d _
  obtain ⟨T⟩ := FrobeniusTwistOfChain.nonempty_chainTwist K hl C τ
  have hW' := FrobeniusTwistOfChain.chainTwist_wdP K hl T hW
  have hR' : L.HasHeightAndDimension X' := ((rk O W L g κ hl X).2 hR).1 X' τ.F ((K.tw O W L g κ hl).2.2 M X X' τ).1
  have da : ∀ a, (T.C'.y a).Y.X.Lie := fun a => ((lieEx_holds κ g (T.C'.y a).Y.X).1).some
  obtain ⟨eX⟩ := (lieEx_holds κ g X.X).1
  have hmem : ∀ a, a ∈ J ↔ a ≠ i + 1 ∧ a < 2 * Rank.r + 1 := fun a => by
    rw [hW.1, Finset.mem_erase, Finset.mem_range]
  have hi2 : i + 2 ≤ 2 * Rank.r := hW.2.1
  have hvN : ∀ v ∈ L.TangentKernelAt w X' d τ.V, v ∈ L.LieAlgebraPart w X' d ∧ IsogenyCorrespondence.HomDifferentials.dif d eX τ.V v = 0 := fun v hv => by
    rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w X' d eX τ.V] at hv
    exact hv
  have hlie : ∀ a ∈ J, ∀ v ∈ L.TangentKernelAt w X' d τ.V,
      IsogenyCorrespondence.HomDifferentials.dif d (da a) (T.C'.y a).f v ∈ L.LieAlgebraPart w (T.C'.y a).Y (da a) := fun a ha v hv =>
    IwahoriModel.KernelTangentVectors.lie_map L hl (T.C'.typ a ha).2.lin (IsogenyCorrespondence.HomDifferentials.dif_spec d (da a) _) (hvN v hv).1
  have hrel : ∀ a ∈ J, ∀ a' ∈ J, a ≤ a' → ∃ (b : O) (ρ : Hom (C.y a).Y.X (C.y a').Y.X)
      (ρ' : Hom (T.C'.y a).Y.X (T.C'.y a').Y.X), L.IsUnitAtPlace w b ∧
      Hom.comp (C.y a').f (End.h (X.i b)) = Hom.comp ρ (C.y a).f ∧ (T.τa a).Map (T.τa a') ρ ρ' ∧
      Hom.comp (T.C'.y a').f (End.h (X'.i b)) = Hom.comp ρ' (T.C'.y a).f ∧
      ∀ v ∈ L.TangentKernelAt w X' d τ.V, IsogenyCorrespondence.HomDifferentials.dif d (da a') (T.C'.y a').f v = 0 →
        IsogenyCorrespondence.HomDifferentials.dif d (da a) (T.C'.y a).f v ∈ L.TangentKernelAt w (T.C'.y a).Y (da a) ρ' := by
    intro a ha a' ha' hle
    obtain ⟨b, ρ, hb, hc⟩ := C.dv a ha a' ha' hle
    obtain ⟨ρ', hm⟩ := map_ex K hl (T.τa a) (T.τa a') ρ
    have hc' := FrobeniusTwistOfChain.chainTwist_step_relation K hl T hc hm
    refine ⟨b, ρ, ρ', hb, hc, hm, hc', fun v hv h0 => ?_⟩
    rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w _ (da a) (da a') ρ']
    refine ⟨hlie a ha v hv, ?_⟩
    show IsogenyCorrespondence.HomDifferentials.dif (da a) (da a') ρ' (IsogenyCorrespondence.HomDifferentials.dif d (da a) (T.C'.y a).f v) = 0
    rw [← LinearMap.comp_apply, ← IsogenyCorrespondence.HomDifferentials.dif_comp, ← hc', (T.C'.typ a' ha').2.lin b,
      IsogenyCorrespondence.HomDifferentials.dif_comp d (da a') (da a'), LinearMap.comp_apply, h0, map_zero]
  have hstep : ∀ a, a < 2 * Rank.r → a ≠ i → a ≠ i + 1 → ∀ v ∈ L.TangentKernelAt w X' d τ.V,
      IsogenyCorrespondence.HomDifferentials.dif d (da (a + 1)) (T.C'.y (a + 1)).f v = 0 → IsogenyCorrespondence.HomDifferentials.dif d (da a) (T.C'.y a).f v = 0 := by
    intro a ha hai hai1 v hv h0
    have haJ : a ∈ J := (hmem a).2 ⟨by omega, by omega⟩
    have haJ' : a + 1 ∈ J := (hmem (a + 1)).2 ⟨by omega, by omega⟩
    obtain ⟨b, ρ, ρ', hb, hc, hm, hc', hK⟩ := hrel a haJ (a + 1) haJ' (by omega)
    have hk := hK v hv h0
    by_cases hI : a ∈ I
    · have hSt := (hW.2.2.2.2.2.2 a ha hai hai1).1 hI
      have hQ := VerschiebungIterateStep.twistLengthStepProperty_all K hA hl w ht M X c J C a b ρ haJ haJ' hb hc hSt _ _ (T.τa a) (T.τa (a + 1)) ρ' hm (da a)
      obtain ⟨eY0⟩ := (lieEx_holds κ g (C.y a).Y.X).1
      have hV : IsogenyCorrespondence.HomDifferentials.dif d (da a) (T.C'.y a).f v ∈ L.TangentKernelAt w (T.C'.y a).Y (da a) (T.τa a).V := by
        rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w _ (da a) eY0 (T.τa a).V]
        refine ⟨hlie a haJ v hv, ?_⟩
        show IsogenyCorrespondence.HomDifferentials.dif (da a) eY0 (T.τa a).V (IsogenyCorrespondence.HomDifferentials.dif d (da a) (T.C'.y a).f v) = 0
        rw [← LinearMap.comp_apply, ← IsogenyCorrespondence.HomDifferentials.dif_comp, ← (map_rel K hl τ (T.τa a) (T.map a)).2,
          IsogenyCorrespondence.HomDifferentials.dif_comp d eX eY0, LinearMap.comp_apply, (hvN v hv).2, map_zero]
      have := Submodule.mem_inf.2 ⟨hk, hV⟩
      rw [hQ] at this
      exact (Submodule.mem_bot κ).1 this
    · obtain ⟨x, hPx, hx1, hx2⟩ := (hW'.2.2.2.2.2.2 a ha hai hai1).2 hI
      obtain ⟨-, hρd, -⟩ := StepDegreeTangentBound.chain_step_isogeny_degree K T.C' b ρ' haJ haJ' hb hc'
      have hρd1 : L.HasKernelDegreeAtPlace w ρ' 1 := by simpa using hρd
      have hker : L.KernelAtPlace w ρ' κ (Hom.app (T.C'.y a).f _ x) := by
        refine ⟨?_, IwahoriModel.EtaleTwistKernel.primaryAt_hom_apply (L := L) (T.C'.typ a haJ).2.lin hPx⟩
        rw [← Hom.comp_app, ← hc', (T.C'.typ (a + 1) haJ').2.lin b, Hom.comp_app, hx1, map_zero]
      have hb0 := tangentKernel_eq_bot_of_kernel_point K hl hρd1 hker hx2 (da a)
      rw [hb0] at hk
      exact (Submodule.mem_bot κ).1 hk
  have htop : 2 * Rank.r ∈ J := C.top
  have h2r : ∀ v ∈ L.TangentKernelAt w X' d τ.V, IsogenyCorrespondence.HomDifferentials.dif d (da (2 * Rank.r)) (T.C'.y (2 * Rank.r)).f v = 0 := by
    intro v hv
    have hty := (T.C'.typ _ htop).2
    have hq : IsLinearQuasiInvertible (T.C'.y (2 * Rank.r)).f := IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace hty.toAtW
    have hdg : L.HasKernelDegreeAtPlace w (T.C'.y (2 * Rank.r)).f (2 * Rank.r) := by simpa using hty.dg
    obtain ⟨b, ρ, hb, he⟩ := ((K.dg O W L g κ w X' (T.C'.y _).Y X' (T.C'.y _).f hq).2.2.2.1 (L.mul X' 1) _ _
      (IwahoriModel.IsogenyDegreeFrobenius.q_mul L X' 1) hdg T.C'.hgt hty.dv).2 rfl
    have h1 : IsogenyCorrespondence.HomDifferentials.dif d (da (2 * Rank.r)) (Hom.comp (T.C'.y (2 * Rank.r)).f (End.h (X'.i b))) v = 0 := by
      have hD : IsogenyCorrespondence.HomDifferentials.dif d d (L.mul X' 1) = (L.l ^ 1) • LinearMap.id :=
        IwahoriModel.DifferentialTangentAction.isDifferential_unique₃ (IsogenyCorrespondence.HomDifferentials.dif_spec _ _ _) (by unfold SplitPlaceIdempotents.mul; exact IwahoriModel.KernelTangentVectors.isDerivative_nsmul (IwahoriModel.DifferentialTangentAction.isDifferential_id₂ d) _)
      rw [he, IsogenyCorrespondence.HomDifferentials.dif_comp d d, LinearMap.comp_apply, hD, LinearMap.smul_apply, LinearMap.id_apply,
        ← Nat.cast_smul_eq_nsmul κ, Nat.cast_pow, hl, zero_pow one_ne_zero, zero_smul, map_zero]
    rw [(T.C'.typ _ htop).2.lin b, IsogenyCorrespondence.HomDifferentials.dif_comp d (da _) (da _), LinearMap.comp_apply] at h1
    have qb := IwahoriModel.OrderActionQuasiInverse.q_act (T.C'.y (2 * Rank.r)).Y (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L w hb)
    have hb0 := tangentKernel_eq_bot_of_degree_zero K hl qb ((K.dg O W L g κ w (T.C'.y (2 * Rank.r)).Y (T.C'.y (2 * Rank.r)).Y (T.C'.y (2 * Rank.r)).Y _ qb).2.2.2.2.2 b hb) (da (2 * Rank.r))
    have hin : IsogenyCorrespondence.HomDifferentials.dif d (da (2 * Rank.r)) (T.C'.y (2 * Rank.r)).f v ∈
        L.TangentKernelAt w (T.C'.y (2 * Rank.r)).Y (da (2 * Rank.r)) (End.h ((T.C'.y (2 * Rank.r)).Y.i b)) := by
      rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w _ (da _) (da _)]
      exact ⟨hlie _ htop v hv, h1⟩
    rw [hb0] at hin
    exact (Submodule.mem_bot κ).1 hin
  have h0 : ∀ v ∈ L.TangentKernelAt w X' d τ.V, IsogenyCorrespondence.HomDifferentials.dif d (da 0) (T.C'.y 0).f v = 0 → v = 0 := by
    intro v hv hz
    have hty := (T.C'.typ 0 C.bot).2
    have hdg0 : L.HasKernelDegreeAtPlace w (T.C'.y 0).f 0 := by simpa using hty.dg
    have hb0 := tangentKernel_eq_bot_of_degree_zero K hl (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace hty.toAtW) hdg0 d
    have hin : v ∈ L.TangentKernelAt w X' d (T.C'.y 0).f := by
      rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w X' d (da 0)]
      exact ⟨(hvN v hv).1, hz⟩
    rw [hb0] at hin
    exact (Submodule.mem_bot κ).1 hin
  have hdown : ∀ v ∈ L.TangentKernelAt w X' d τ.V, ∀ k a, a + k = 2 * Rank.r → i + 2 ≤ a →
      IsogenyCorrespondence.HomDifferentials.dif d (da a) (T.C'.y a).f v = 0 := by
    intro v hv k
    induction k with
    | zero =>
      intro a hak _
      obtain rfl : a = 2 * Rank.r := by omega
      exact h2r v hv
    | succ k ih =>
      intro a hak hia
      exact hstep a (by omega) (by omega) (by omega) v hv (ih (a + 1) (by omega) (by omega))
  have hup : ∀ v ∈ L.TangentKernelAt w X' d τ.V, ∀ a, a ≤ i → IsogenyCorrespondence.HomDifferentials.dif d (da a) (T.C'.y a).f v = 0 → v = 0 := by
    intro v hv a
    induction a with
    | zero => intro _ h; exact h0 v hv h
    | succ a ih => intro ha h; exact ih (by omega) (hstep a (by omega) (by omega) (by omega) v hv h)
  have hiJ : i ∈ J := (hmem i).2 ⟨by omega, by omega⟩
  have hi2J : i + 2 ∈ J := (hmem (i + 2)).2 ⟨by omega, by omega⟩
  obtain ⟨b, ρ, ρ', hb, hc, hm, hc', hK⟩ := hrel i hiJ (i + 2) hi2J (by omega)
  have hblk := BlockConjugatePlaceBound.block_le K rk nc hF hA hT hl T.C' i b ρ' (da i) I ht hR' hiJ hi2J hb hc' hW'
  have := (da i).fin
  let gm : L.TangentKernelAt w X' d τ.V →ₗ[κ] L.TangentKernelAt w (T.C'.y i).Y (da i) ρ' :=
    LinearMap.codRestrict _ ((IsogenyCorrespondence.HomDifferentials.dif d (da i) (T.C'.y i).f).comp (L.TangentKernelAt w X' d τ.V).subtype)
      (fun v => hK v.1 v.2 (hdown v.1 v.2 (2 * Rank.r - (i + 2)) (i + 2) (by omega) le_rfl))
  have hinj : Function.Injective gm := by
    refine (injective_iff_map_eq_zero gm).2 fun v hv0 => Subtype.ext ?_
    have := congrArg Subtype.val hv0
    exact hup v.1 v.2 i le_rfl this
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hblk
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace FlagDimensions
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem dims (hR : ReductionSystemSubspaces) (hl : (L.l : κ) = 0) (hd : DegOne u L.l) {w : W} {t : ℕ} (S : ReductionSystem κ g L w u t)
    (ht : ¬ L.l ∣ t) (p : S.P) (hO : ¬ L.IsOrdinaryAtPlace₂ w (S.ob p)) (hE : L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w (S.ob p) κ)
    (hE' : L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c w) (S.ob p) κ) :
    S.W₁ p ≤ S.W₂ p ∧ Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) = Rank.r - 1 ∧
      Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₂ p) = Rank.r + 1 := by
  have hw := hR O W L g κ E u w t S hl hd ht p
  have e2 : primaryTorsionPointCard L w (S.ob p) κ = L.l ^ (2 * Rank.r - Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₂ p)) :=
    UnitaryCusps.KernelLatticeInclusion.primaryTorsionPointCard_eq_pow_sub_finrank_conn hd (S.sp₁ p)
  have e1 : primaryTorsionPointCard L (L.c w) (S.ob p) κ = L.l ^ Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) :=
    UnitaryCusps.KernelLatticeInclusion.primaryTorsionPointCard_eq_pow_finrank_perp hd (S.sp₂ p)
  obtain ⟨hle, h1, h2⟩ := hw.2.2.2.2.2 hO
  have hl2 : 1 < L.l := L.prime.one_lt
  rw [e2, Nat.pow_le_pow_iff_right hl2] at hE
  rw [e1, Nat.pow_le_pow_iff_right hl2] at hE'
  have hW2 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₂ p) ≤ 2 * Rank.r := by
    have := Submodule.finrank_le (S.W₂ p)
    rwa [Module.finrank_fin_fun] at this
  refine ⟨hle, by omega, by omega⟩

end FlagDimensions
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace DiagonalStepTypes
open IwahoriModel (Rank)
variable [Rank]
open IwahoriModel
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

def stepDiagonalEntry (l : ℕ) (a : ℕ) (i : Fin (2 * Rank.r)) : DefiniteUnitaryGroup.Ew E u := if i.val < a then 1 else (l : DefiniteUnitaryGroup.Ew E u)

theorem diagEntry_ne {l : ℕ} (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (a : ℕ) (i : Fin (2 * Rank.r)) :
    stepDiagonalEntry (u := u) l a i ≠ 0 := by
  unfold stepDiagonalEntry
  split_ifs
  · exact one_ne_zero
  · intro h
    rw [h, map_zero] at hl
    exact WithZero.zero_ne_coe hl

def stepDiagonalMatrix₂ {l : ℕ} (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (a : ℕ) : LocalGL₃ u where
  val := Matrix.diagonal (stepDiagonalEntry l a)
  inv := Matrix.diagonal fun i => (stepDiagonalEntry l a i)⁻¹
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [mul_inv_cancel₀ (diagEntry_ne hl a _)]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [inv_mul_cancel₀ (diagEntry_ne hl a _)]

structure IsAdaptedToFlag (k : LocalGL₃ u) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)) : Prop where
  i1 : ∀ i j, Valued.v (k.val i j) ≤ 1
  i2 : ∀ i j, Valued.v ((k⁻¹).val i j) ≤ 1
  m1 : ∀ x, x ∈ W₁ ↔ (k⁻¹).val *ᵥ x ∈ UnitarySimilitudeShimura.CC.FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E u) (2 * Rank.r) (Rank.r - 1)
  m2 : ∀ x, x ∈ W₂ ↔ (k⁻¹).val *ᵥ x ∈ UnitarySimilitudeShimura.CC.FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E u) (2 * Rank.r) (Rank.r + 1)

theorem exists_flg_of_finrank (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)) (h : W₁ ≤ W₂)
    (h1 : Module.finrank (DefiniteUnitaryGroup.Ew E u) W₁ = Rank.r - 1) (h2 : Module.finrank (DefiniteUnitaryGroup.Ew E u) W₂ = Rank.r + 1) :
    ∃ k, IsAdaptedToFlag k W₁ W₂ := by
  have hr := Rank.pos
  obtain ⟨e, he1, he2⟩ := FlagAdaptedIwasawa.flag_equiv (UnitarySimilitudeShimura.CC.FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E u) (2 * Rank.r) (Rank.r - 1))
    (UnitarySimilitudeShimura.CC.FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E u) (2 * Rank.r) (Rank.r + 1)) W₁ W₂
    (fun x hx => UnitarySimilitudeShimura.CC.mem_Wd.2 fun i hi => UnitarySimilitudeShimura.CC.mem_Wd.1 hx i (by omega)) h
    (by rw [UnitarySimilitudeShimura.CC.finrank_Wd (by omega), h1]) (by rw [UnitarySimilitudeShimura.CC.finrank_Wd (by omega), h2])
  obtain ⟨k, hk, H⟩ := FlagAdaptedIwasawa.iwasawa_decomposition_flag e
  obtain ⟨i1, i2⟩ := UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hk
  exact ⟨k, i1, i2, fun x => by rw [← he1]; exact H _ (by omega) x, fun x => by rw [← he2]; exact H _ (by omega) x⟩

variable {l : ℕ} (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) {k : LocalGL₃ u} {W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)}


include hl in
theorem v_l_le : Valued.v (l : DefiniteUnitaryGroup.Ew E u) ≤ 1 := by
  rw [hl, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)

include hl in
theorem no_inv {y : DefiniteUnitaryGroup.Ew E u} (hy : Valued.v y ≤ 1) (h : (l : DefiniteUnitaryGroup.Ew E u) * y = 1) : False := by
  have h1 := congrArg Valued.v h
  rw [map_mul, map_one, hl] at h1
  have h2 : WithZero.exp (-1 : ℤ) * Valued.v y ≤ WithZero.exp (-1 : ℤ) := mul_le_of_le_one_right' hy
  rw [h1] at h2
  exact absurd h2 (by rw [← WithZero.exp_zero]; exact not_le.2 (WithZero.exp_lt_exp.2 (by norm_num)))

include hl in
theorem valuation_diagEntry (a : ℕ) (i : Fin (2 * Rank.r)) : Valued.v (stepDiagonalEntry (u := u) l a i) ≤ 1 := by
  unfold stepDiagonalEntry; split_ifs
  · rw [map_one]
  · exact v_l_le hl

theorem dgm_val_eq_diagonal (a : ℕ) : (stepDiagonalMatrix₂ hl a).val = Matrix.diagonal (stepDiagonalEntry l a) := rfl
theorem dgm_inv_val_eq_diagonal (a : ℕ) : (stepDiagonalMatrix₂ hl a)⁻¹.val = Matrix.diagonal fun i => (stepDiagonalEntry (u := u) l a i)⁻¹ := rfl

theorem ent (a : ℕ) (i j : Fin (2 * Rank.r)) : (k * stepDiagonalMatrix₂ hl a).val i j = k.val i j * stepDiagonalEntry l a j := by
  rw [Units.val_mul, dgm_val_eq_diagonal, Matrix.mul_diagonal]

theorem ent_inv (a : ℕ) (i j : Fin (2 * Rank.r)) :
    (k * stepDiagonalMatrix₂ hl a)⁻¹.val i j = (stepDiagonalEntry (u := u) l a i)⁻¹ * (k⁻¹).val i j := by
  rw [mul_inv_rev, Units.val_mul, dgm_inv_val_eq_diagonal, Matrix.diagonal_mul]

theorem back (a : ℕ) (y : VLf u) : (k⁻¹).val *ᵥ ((k * stepDiagonalMatrix₂ hl a).val *ᵥ y) = Matrix.diagonal (stepDiagonalEntry l a) *ᵥ y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_left, dgm_val_eq_diagonal]

theorem intg (hk : IsAdaptedToFlag k W₁ W₂) (a : ℕ) : ∀ i j, Valued.v ((k * stepDiagonalMatrix₂ hl a).val i j) ≤ 1 := fun i j => by
  rw [ent, map_mul]; exact mul_le_one' (hk.i1 i j) (valuation_diagEntry hl a j)

theorem bounded_mul_stepDiagonalMatrix (hk : IsAdaptedToFlag k W₁ W₂) (a : ℕ) : HasBoundedDenominators l 1 (k * stepDiagonalMatrix₂ hl a) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [pow_one, map_mul]; exact mul_le_one' (v_l_le hl) (intg hl hk a i j)
  · rw [pow_one, ent_inv, ← mul_assoc, map_mul]
    refine mul_le_one' ?_ (hk.i2 i j)
    unfold stepDiagonalEntry; split_ifs
    · rw [inv_one, mul_one]; exact v_l_le hl
    · rw [mul_inv_cancel₀ (diagEntry_ne hl a i |> fun h => by unfold stepDiagonalEntry at h; rwa [if_neg (by assumption)] at h), map_one]

theorem det (hk : IsAdaptedToFlag k W₁ W₂) (a : ℕ) (ha : a ≤ 2 * Rank.r) :
    Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * 1) * (k * stepDiagonalMatrix₂ hl a)⁻¹.val.det) = WithZero.exp (-(a : ℤ)) := by
  have hK : Valued.v (k⁻¹).val.det = 1 := by
    have h1 := IwahoriModel.DualReductionSystem.int_det (u := u) hk.i1
    have h2 := IwahoriModel.DualReductionSystem.int_det (u := u) hk.i2
    have h3 : Valued.v k.val.det * Valued.v (k⁻¹).val.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, map_one]
    refine le_antisymm h2 (not_lt.1 fun hc => ?_)
    have h4 : Valued.v k.val.det * Valued.v (k⁻¹).val.det ≤ Valued.v (k⁻¹).val.det := mul_le_of_le_one_left' h1
    rw [h3] at h4
    exact absurd (lt_of_le_of_lt h4 hc) (lt_irrefl _)
  have hv : ∀ i, Valued.v ((stepDiagonalEntry (u := u) l a i)⁻¹) = if i.val < a then 1 else WithZero.exp (1 : ℤ) := by
    intro i; unfold stepDiagonalEntry
    split_ifs
    · simp
    · rw [map_inv₀, hl, ← WithZero.exp_neg, neg_neg]
  rw [mul_inv_rev, Units.val_mul, Matrix.det_mul, dgm_inv_val_eq_diagonal, Matrix.det_diagonal, map_mul, map_mul, hK, mul_one,
    map_pow, hl, map_prod, Finset.prod_congr rfl (fun i _ => hv i), Finset.prod_ite, Finset.prod_const_one,
    Finset.prod_const, one_mul]
  have hc : (Finset.univ.filter fun i : Fin (2 * Rank.r) => ¬ i.val < a).card = 2 * Rank.r - a := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * Rank.r))))
      (p := fun i : Fin (2 * Rank.r) => i.val < a)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [hc, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
  congr 1
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub ha]
  push_cast
  ring

theorem stE (hk : IsAdaptedToFlag k W₁ W₂) (a : ℕ) (ha : Rank.r + 1 ≤ a) (ha' : a < 2 * Rank.r) :
    ¬ (W₂.mkQ '' UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * stepDiagonalMatrix₂ hl (a + 1)) ⊆ W₂.mkQ '' UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * stepDiagonalMatrix₂ hl a)) := by
  intro H
  let ia : Fin (2 * Rank.r) := ⟨a, ha'⟩
  have hx : (k * stepDiagonalMatrix₂ hl (a + 1)).val *ᵥ Pi.single ia 1 ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * stepDiagonalMatrix₂ hl (a + 1)) :=
    ⟨Pi.single ia 1, fun i => by by_cases h : i = ia <;> simp [h], rfl⟩
  obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := H ⟨_, hx, rfl⟩
  have hm := (hk.m2 _).1 ((Submodule.Quotient.eq _).1 hz)
  have h0 := UnitarySimilitudeShimura.CC.mem_Wd.1 hm ia (by simp [ia]; omega)
  rw [Matrix.mulVec_sub, back, back, Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at h0
  simp only [stepDiagonalEntry, ia, lt_irrefl, if_false, Nat.lt_succ_self, if_true, Pi.single_eq_same, mul_one] at h0
  exact no_inv hl (hy ia) (sub_eq_zero.1 h0)

theorem stM (hk : IsAdaptedToFlag k W₁ W₂) (a : ℕ) (ha : a + 1 < Rank.r) :
    ¬ (UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * stepDiagonalMatrix₂ hl (a + 1)) ∩ W₁ ⊆ UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * stepDiagonalMatrix₂ hl a) ∩ W₁) := by
  intro H
  let ia : Fin (2 * Rank.r) := ⟨a, by omega⟩
  have hx : (k * stepDiagonalMatrix₂ hl (a + 1)).val *ᵥ Pi.single ia 1 ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * stepDiagonalMatrix₂ hl (a + 1)) :=
    ⟨Pi.single ia 1, fun i => by by_cases h : i = ia <;> simp [h], rfl⟩
  have hw : (k * stepDiagonalMatrix₂ hl (a + 1)).val *ᵥ Pi.single ia 1 ∈ W₁ := by
    rw [hk.m1, back]
    refine UnitarySimilitudeShimura.CC.mem_Wd.2 fun i hi => ?_
    rw [Matrix.mulVec_diagonal]
    have : i ≠ ia := fun h => by rw [h] at hi; simp [ia] at hi; omega
    simp [this]
  obtain ⟨⟨y, hy, hyx⟩, -⟩ := H ⟨hx, hw⟩
  have h0 := congrArg (fun z => ((k⁻¹).val *ᵥ z) ia) hyx
  simp only [back, Matrix.mulVec_diagonal] at h0
  simp only [stepDiagonalEntry, ia, lt_irrefl, if_false, Nat.lt_succ_self, if_true, Pi.single_eq_same, mul_one] at h0
  exact no_inv hl (hy ia) h0.symm

end DiagonalStepTypes
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
namespace PointsSuffice
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem ptsSuff (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) {X Y Z : AbelianSchemeWithAction O κ g} (f₁ : Hom X.X Y.X) (f₂ : Hom X.X Z.X)
    (ψ : Hom Z.X X.X) (e : ℕ) (hq : IsLinearQuasiInvertible f₁) (hlin : IsOrderLinearHom X.i Z.i f₂) (hE : L.HasKernelDegreeAtPlace w ψ e)
    (hc : Nat.card {z : Z.X.P κ // L.KernelAtPlace w ψ κ z} = L.l ^ e) (hmap : (L.KernelAtPlace w f₁).le (L.KernelAtPlace w (Hom.comp ψ f₂)))
    (hpt : ∀ x : X.X.P κ, L.IsPrimaryPoint X w x → Hom.app f₁ _ x = 0 → Hom.app f₂ _ x = 0) : L.DividesAtPlace w f₁ f₂ := by
  obtain ⟨d₁, hd₁⟩ := (K.dg O W L g κ w X Y Y f₁ hq).1
  obtain ⟨Z', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 d₁ Z
  obtain ⟨dX⟩ := (_root_.UnitaryShimuraModels.lieEx_holds κ g X.X).1
  obtain ⟨dZ⟩ := (_root_.UnitaryShimuraModels.lieEx_holds κ g Z.X).1
  have hp := L.prime
  have hF := (K.fs κ g X.X dX (L.KernelAtPlace w f₁) _ hd₁).2.2.2.2.2 L.l d₁ τ.σ g Z.X Z'.X τ.gA τ.F f₂ hp hl τ.hσ τ.bc τ.frob
    le_rfl (fun x hx => hpt x hx.2 hx.1)
  have fsE := K.fs κ g Z.X dZ (L.KernelAtPlace w ψ) _ hE
  have hgE : (L.KernelAtPlace w ψ).IsGrp := IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L w ψ
  have tanE := (fsE.2.2.2.1 hgE).1 hc
  obtain ⟨n', hn', hS'⟩ := fsE.1 g Z'.X τ.F
  have fsS := K.fs κ g Z.X dZ ((L.KernelAtPlace w ψ).ker τ.F) _ hS'
  have hgS : ((L.KernelAtPlace w ψ).ker τ.F).IsGrp := IwahoriModel.FrobeniusKernelOrder.ker_grp hgE τ.F
  have hcard : Nat.card {z : Z.X.P κ // ((L.KernelAtPlace w ψ).ker τ.F) κ z} = n' :=
    (fsS.2.2.2.1 hgS).2 fun v hv => tanE v fun h => (hv h).1
  have h1 : Nat.card {z : Z.X.P κ // ((L.KernelAtPlace w ψ).ker τ.F) κ z} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨0, (hgS κ).1⟩⟩⟩
    rw [IwahoriModel.EtaleTwistKernel.frob_inj τ a.2.2, IwahoriModel.EtaleTwistKernel.frob_inj τ b.2.2]
  have hS1 : Ord Z.X ((L.KernelAtPlace w ψ).ker τ.F) 1 := by rw [← h1, hcard]; exact hS'
  have triv := IwahoriModel.IsogenyDegreeAtPlace.ord_one_triv (fun T _ _ => (hgS T).1) hS1
  have hle : (L.KernelAtPlace w f₁).le (L.KernelAtPlace w f₂) := fun T _ _ x hx => by
    have hm := hmap T x hx
    have hFx := (hF T x hx).2
    refine ⟨triv T _ ⟨⟨hm.1, IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.primaryAt_map_over_field L hlin hx.2⟩, hFx⟩, hx.2⟩
  exact (((K.dv O W L g κ).2.2.2.2.2 w X Y Z f₁ f₂ hq hlin).1).2 hle

end PointsSuffice
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace ProjectionCountAtPlace
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

def prj (b : ℕ) : VLf u →+ VLf u where
  toFun y i := if b ≤ i.val then y i else 0
  map_zero' := by funext i; simp
  map_add' y z := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp

theorem key (hd : DegOne u L.l) {w : W} {t : ℕ} (S : ReductionSystem κ g L w u t) (p : S.P) {δ : LocalGL₃ u}
    (φ : Hom (S.ob p).X (S.ob (S.act p δ)).X) (hφ : S.Red p δ 1 φ)
    (ρ : Hom (S.ob (S.act p δ)).X (S.ob p).X) (b₀ : O)
    (hρ : Hom.comp (L.mul (S.ob p) 1) (End.h ((S.ob p).i b₀)) = Hom.comp ρ φ) (v : VLf u) :
    Hom.app ρ _ (S.s₁ (S.act p δ) v) = Hom.app (End.h ((S.ob p).i b₀)) _ (S.s₁ p (δ.val *ᵥ v)) := by
  set v' := ((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • v
  have e := IwahoriModel.ReductionSubspaceTransport.pow_inv_smul hd 1 v
  have e1 : S.s₁ (S.act p δ) v = Hom.app φ _ (S.s₁ p (δ.val *ᵥ v')) := by
    rw [hφ.h₁ v', ← map_nsmul, e]
  have e2 : δ.val *ᵥ v = (L.l ^ 1 : ℕ) • (δ.val *ᵥ v') := by
    rw [← Matrix.mulVec_smul, e]
  rw [e1, ← Hom.comp_app, ← hρ, Hom.comp_app, _root_.UnitaryShimuraModels.Cl.app_nsmul_id, ← map_nsmul, ← map_nsmul, ← e2]


theorem prj_apply (b : ℕ) (y : VLf u) (i : Fin (2 * Rank.r)) : prj b y i = if b ≤ i.val then y i else 0 := rfl

theorem inv_ent {k : LocalGL₃ u} (hd : DegOne u L.l) (b : ℕ) (m : VLf u) (i : Fin (2 * Rank.r)) :
    ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)⁻¹.val *ᵥ m) i = (DiagonalStepTypes.stepDiagonalEntry L.l b i)⁻¹ * ((k⁻¹).val *ᵥ m) i := by
  rw [mul_inv_rev, Units.val_mul, DiagonalStepTypes.dgm_inv_val_eq_diagonal, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

theorem card_kernel_points_eq_pow_sub (hR : ReductionSystemSubspaces) (hl : (L.l : κ) = 0) (hd : DegOne u L.l) {w : W} {t : ℕ}
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P)
    {k : LocalGL₃ u} (hk : DiagonalStepTypes.IsAdaptedToFlag k (S.W₁ p) (S.W₂ p))
    (φ : ∀ a, Hom (S.ob p).X (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X)
    (hφ : ∀ a, S.Red p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a) 1 (φ a)) (b : ℕ) (hb : Rank.r + 1 ≤ b) (hb' : b ≤ 2 * Rank.r)
    (ρ : Hom (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b))).X (S.ob p).X) (b₀ : O) (hb₀ : L.IsUnitAtPlace w b₀)
    (hρ : Hom.comp (L.mul (S.ob p) 1) (End.h ((S.ob p).i b₀)) = Hom.comp ρ (φ b)) :
    Nat.card {z : (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b))).X.P κ // L.KernelAtPlace w ρ κ z} = L.l ^ (2 * Rank.r - b) := by
  have hw := hR O W L g κ E u w t S hl hd ht
  have hz := (hw (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b))).2.1
  have hW := ((hw p).1 (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)).2
  have zero : ∀ v, Hom.app ρ _ (S.s₁ (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)) v) = 0 ↔
      S.s₁ p ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b).val *ᵥ v) = 0 := fun v => by
    rw [key hd S p (φ b) (hφ b) ρ b₀ hρ v]
    exact ⟨fun h => IwahoriModel.EtaleTwistKernel.eq_zero_of_unitAt_of_primaryAt L hb₀ ((S.sp₁ p).pr _) h, fun h => by rw [h, map_zero]⟩
  have memW : ∀ a, a ∈ S.W₂ (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)) ↔
      a ∈ UnitarySimilitudeShimura.CC.FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E u) (2 * Rank.r) (Rank.r + 1) := fun a => by
    rw [hW, Submodule.mem_comap, Matrix.mulVecLin_apply, hk.m2, DiagonalStepTypes.back, UnitarySimilitudeShimura.CC.mem_Wd, UnitarySimilitudeShimura.CC.mem_Wd]
    simp only [Matrix.mulVec_diagonal]
    constructor
    · intro H i hi; exact (mul_eq_zero.1 (H i hi)).resolve_left (DiagonalStepTypes.diagEntry_ne hd.2 b i)
    · intro H i hi; rw [H i hi, mul_zero]
  let I : Finset (Fin (2 * Rank.r)) := Finset.univ.filter fun i => i.val < b
  have hA : IwahoriModel.AdaptedIntegralMatrices.Adapted (UnitarySimilitudeShimura.CC.FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E u) (2 * Rank.r) b) 1 1 I := by
    refine ⟨fun i j => ?_, fun i j => ?_, mul_one 1, fun y => ?_⟩
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · rw [Matrix.one_mulVec, UnitarySimilitudeShimura.CC.mem_Wd]; simp [I]
  have hI : Iᶜ.card = 2 * Rank.r - b := by
    rw [Finset.card_compl, Fintype.card_fin]
    simp only [I]
    rw [Fin.card_filter_val_lt]; omega
  have hint : ∀ y, IwahoriModel.IsIntegralLocalVector y → ((S.s₁ (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b))).comp (prj b)) y = 0 := fun y hy =>
    (S.sp₁ _).int _ fun i => by rw [prj_apply]; split_ifs; exacts [hy i, by simp]
  have hker : ∀ y, ((S.s₁ (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b))).comp (prj b)) y = 0 ↔
      ∃ a ∈ UnitarySimilitudeShimura.CC.FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E u) (2 * Rank.r) b, IwahoriModel.IsIntegralLocalVector (y - a) := by
    intro y
    rw [AddMonoidHom.comp_apply, hz]
    constructor
    · rintro ⟨a, ha, hi⟩
      have ha' := UnitarySimilitudeShimura.CC.mem_Wd.1 ((memW a).1 ha)
      refine ⟨y - prj b y, UnitarySimilitudeShimura.CC.mem_Wd.2 fun i hi' => ?_, fun i => ?_⟩
      · rw [Pi.sub_apply, prj_apply, if_pos (by omega), sub_self]
      · have := hi i
        rw [Pi.sub_apply, prj_apply] at this
        rw [Pi.sub_apply, Pi.sub_apply, prj_apply]
        split_ifs at this ⊢ with hbi
        · rw [ha' i (by omega), sub_zero] at this; simpa using this
        · simp
    · rintro ⟨a, ha, hi⟩
      refine ⟨0, Submodule.zero_mem _, fun i => ?_⟩
      have := hi i
      rw [Pi.sub_apply] at this
      rw [sub_zero, prj_apply]
      split_ifs with hbi
      · rw [UnitarySimilitudeShimura.CC.mem_Wd.1 ha i (by omega), sub_zero] at this; exact this
      · simp
  have H := IwahoriModel.TorsionPointCardinality.tor_card hd L.prime hA hint hker (Q := fun z => L.KernelAtPlace w ρ κ z) ?_ ?_
  · rw [H, hI]
  · intro y hy
    refine ⟨(zero _).2 ((S.sp₁ p).int _ ?_), (S.sp₁ _).pr _⟩
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, DiagonalStepTypes.dgm_val_eq_diagonal]
    refine IwahoriModel.AdaptedIntegralMatrices.int_mulVec hk.i1 fun i => ?_
    rw [Matrix.mulVec_diagonal, prj_apply]
    have := hy i
    simp only [Pi.smul_apply, nsmul_eq_mul, pow_one] at this
    unfold DiagonalStepTypes.stepDiagonalEntry
    split_ifs with h1 h2 <;> first | (exfalso; omega) | exact this | simp
  · intro x hx
    obtain ⟨n, hn, -⟩ := id hx.2
    obtain ⟨v, -, rfl⟩ := (S.sp₁ _).surj n x hx.2 hn
    obtain ⟨a, ha, hia⟩ := ((hw p).2.1 _).1 ((zero v).1 hx.1)
    have hm : IwahoriModel.IsIntegralLocalVector ((k⁻¹).val *ᵥ ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b).val *ᵥ v - a)) := IwahoriModel.AdaptedIntegralMatrices.int_mulVec hk.i2 hia
    refine ⟨(k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)⁻¹.val *ᵥ ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b).val *ᵥ v - a), fun i => ?_, ?_⟩
    · rw [Pi.smul_apply, inv_ent hd, nsmul_eq_mul, pow_one, ← mul_assoc, map_mul]
      refine mul_le_one' ?_ (hm i)
      unfold DiagonalStepTypes.stepDiagonalEntry
      split_ifs
      · rw [inv_one, mul_one]; exact DiagonalStepTypes.v_l_le hd.2
      · rw [mul_inv_cancel₀ (IwahoriModel.DegreeOnePlaceValuation.l_ne hd), map_one]
    · rw [AddMonoidHom.comp_apply, ← sub_eq_zero, ← map_sub, hz]
      refine ⟨-((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)⁻¹.val *ᵥ a), ?_, fun i => ?_⟩
      · rw [hW, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
        exact (S.W₂ p).neg_mem ha
      · have e : (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)⁻¹.val *ᵥ ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b).val *ᵥ v - a) - v -
            -((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)⁻¹.val *ᵥ a) = 0 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]; abel
        have e' := congrFun e i
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at e' ⊢
        rw [prj_apply]
        split_ifs with hbi
        · rw [e']; simp
        · have e2 : (0 : DefiniteUnitaryGroup.Ew E u) - v i - -(((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)⁻¹.val *ᵥ a) i) =
              -(((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b)⁻¹.val *ᵥ ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b).val *ᵥ v - a)) i) := by
            linear_combination e'
          rw [e2, Valuation.map_neg, inv_ent hd]
          unfold DiagonalStepTypes.stepDiagonalEntry
          rw [if_pos (by omega), inv_one, one_mul]
          exact hm i

end ProjectionCountAtPlace
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace ProjectionCountConjugatePlace
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

def projCoordinatesBelow (a : ℕ) : VLf u →+ VLf u where
  toFun y i := if i.val < a then y i else 0
  map_zero' := by funext i; simp
  map_add' y z := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp

theorem projCoordinatesBelow_apply (a : ℕ) (y : VLf u) (i : Fin (2 * Rank.r)) : projCoordinatesBelow a y i = if i.val < a then y i else 0 := rfl

def VanishingCoordSubspace (a : ℕ) : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u) where
  carrier := {y | ∀ i : Fin (2 * Rank.r), i.val < a → y i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  smul_mem' := fun c y hy i hi => by simp [hy i hi]

theorem inv_transpose_mulVec_transpose_mulVec (γ : LocalGL₃ u) (x : VLf u) : (γ⁻¹.val)ᵀ *ᵥ (γ.valᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.transpose_one, Matrix.one_mulVec]

theorem int_tr {A : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} (hA : ∀ i j, Valued.v (A i j) ≤ 1)
    {x : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) : IwahoriModel.IsIntegralLocalVector (Aᵀ *ᵥ x) :=
  IwahoriModel.AdaptedIntegralMatrices.int_mulVec (fun i j => hA j i) hx

theorem kt {l : ℕ} (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (k : LocalGL₃ u) (a : ℕ) (x : VLf u)
    (i : Fin (2 * Rank.r)) :
    (k.valᵀ *ᵥ ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hl a)⁻¹.valᵀ *ᵥ x)) i = (DiagonalStepTypes.stepDiagonalEntry (u := u) l a i)⁻¹ * x i := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_rev, inv_mul_cancel_right,
    DiagonalStepTypes.dgm_inv_val_eq_diagonal, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]

theorem dt {l : ℕ} (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (k : LocalGL₃ u) (a : ℕ) (x : VLf u)
    (i : Fin (2 * Rank.r)) :
    ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hl a).valᵀ *ᵥ x) i = DiagonalStepTypes.stepDiagonalEntry (u := u) l a i * (k.valᵀ *ᵥ x) i := by
  rw [Units.val_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, DiagonalStepTypes.dgm_val_eq_diagonal, Matrix.diagonal_transpose,
    Matrix.mulVec_diagonal]

theorem kc {w : W} {t : ℕ} (S : ReductionSystem κ g L w u t) (p : S.P) {k : LocalGL₃ u}
    {W₂ : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} (hk : DiagonalStepTypes.IsAdaptedToFlag k (S.W₁ p) W₂) {c : VLf u} (hc : c ∈ conn (S.s₂ p))
    (i : Fin (2 * Rank.r)) (hi : i.val + 1 < Rank.r) : (k.valᵀ *ᵥ c) i = 0 := by
  have hm : k.val *ᵥ Pi.single i 1 ∈ S.W₁ p := by
    rw [hk.m1, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    refine UnitarySimilitudeShimura.CC.mem_Wd.2 fun j hj => ?_
    have : j ≠ i := fun h => by rw [h] at hj; omega
    simp [this]
  have h0 : (k.val *ᵥ Pi.single i 1) ⬝ᵥ c = 0 := hm c hc
  rw [Matrix.mulVec_transpose, ← h0, Matrix.mulVec_single_one, dotProduct_comm]
  rfl

theorem cz (hR : ReductionSystemSubspaces) (hl : (L.l : κ) = 0) (hd : DegOne u L.l) {w : W} {t : ℕ}
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) {k : LocalGL₃ u}
    {W₂ : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} (hk : DiagonalStepTypes.IsAdaptedToFlag k (S.W₁ p) W₂) (a : ℕ)
    {c : VLf u} (hc : c ∈ conn (S.s₂ (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))))
    (i : Fin (2 * Rank.r)) (hi : i.val + 1 < Rank.r) : c i = 0 := by
  have hw := hR O W L g κ E u w t S hl hd ht
  have hm : Pi.single i 1 ∈ S.W₁ (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a)) := by
    rw [((hw p).1 _).1, Submodule.mem_comap, Matrix.mulVecLin_apply, hk.m1, DiagonalStepTypes.back]
    refine UnitarySimilitudeShimura.CC.mem_Wd.2 fun j hj => ?_
    have : j ≠ i := fun h => by rw [h] at hj; omega
    simp [Matrix.mulVec_diagonal, Pi.single_apply, this]
  have h0 : Pi.single i 1 ⬝ᵥ c = 0 := hm c hc
  rwa [single_dotProduct, one_mul] at h0

theorem cd (hd : DegOne u L.l) {w : W} {t : ℕ} (S : ReductionSystem κ g L w u t) (p : S.P) {δ : LocalGL₃ u}
    (φ : Hom (S.ob p).X (S.ob (S.act p δ)).X) (hφ : S.Red p δ 1 φ) {c : VLf u} (hc : c ∈ conn (S.s₂ p)) :
    ((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • (δ.valᵀ *ᵥ c) ∈ conn (S.s₂ (S.act p δ)) := by
  intro b
  rw [← IwahoriModel.ReductionSubspaceTransport.pow_inv_smul hd 1 (b • _), map_nsmul, ← hφ.h₂, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, inv_transpose_mulVec_transpose_mulVec, smul_smul, smul_smul, hc, map_zero]

theorem key (hd : DegOne u L.l) {w : W} {t : ℕ} (S : ReductionSystem κ g L w u t) (p : S.P) {δ : LocalGL₃ u}
    (φ : Hom (S.ob p).X (S.ob (S.act p δ)).X) (hφ : S.Red p δ 1 φ)
    (ρ : Hom (S.ob (S.act p δ)).X (S.ob p).X) (hρ : Hom.comp ρ φ = L.mul (S.ob p) (2 * 1)) (v : VLf u) :
    Hom.app ρ _ (S.s₂ (S.act p δ) v) =
      S.s₂ p ((L.l ^ (2 * 1) : ℕ) • ((δ⁻¹.val)ᵀ *ᵥ (((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • v))) := by
  have e1 : S.s₂ (S.act p δ) v = Hom.app φ _ (S.s₂ p ((δ⁻¹.val)ᵀ *ᵥ (((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • v))) := by
    rw [hφ.h₂, ← map_nsmul, IwahoriModel.ReductionSubspaceTransport.pow_inv_smul hd 1 v]
  rw [e1, ← Hom.comp_app, hρ, _root_.UnitaryShimuraModels.Cl.app_nsmul_id, ← map_nsmul]

theorem kt2 (hd : DegOne u L.l) (k : LocalGL₃ u) (a : ℕ) (v : VLf u) (i : Fin (2 * Rank.r)) :
    (k.valᵀ *ᵥ ((L.l ^ (2 * 1) : ℕ) • ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a)⁻¹.valᵀ *ᵥ (((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • v)))) i =
      if i.val < a then (L.l : DefiniteUnitaryGroup.Ew E u) * v i else v i := by
  have l0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  rw [Matrix.mulVec_smul, Pi.smul_apply, kt, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  unfold DiagonalStepTypes.stepDiagonalEntry
  split_ifs
  · push_cast; field_simp
  · push_cast; field_simp

theorem card_conjugate_kernel_points_eq_pow (hR : ReductionSystemSubspaces) (hl : (L.l : κ) = 0) (hd : DegOne u L.l) {w : W} {t : ℕ}
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) (hO : ¬ L.IsOrdinaryAtPlace₂ w (S.ob p))
    (h1 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) = Rank.r - 1) (h2 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₂ p) = Rank.r + 1)
    {k : LocalGL₃ u} (hk : DiagonalStepTypes.IsAdaptedToFlag k (S.W₁ p) (S.W₂ p))
    (φ : ∀ a, Hom (S.ob p).X (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X)
    (hφ : ∀ a, S.Red p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a) 1 (φ a)) (a : ℕ) (ha : a + 1 ≤ Rank.r)
    (ρ : Hom (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X (S.ob p).X) (hρ : Hom.comp ρ (φ a) = L.mul (S.ob p) (2 * 1)) :
    Nat.card {z : (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X.P κ // L.KernelAtPlace (L.c w) ρ κ z} = L.l ^ a := by
  have hw := hR O W L g κ E u w t S hl hd ht
  have hz' := (hw (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).2.2.1
  have hz := (hw p).2.2.1
  let I : Finset (Fin (2 * Rank.r)) := Finset.univ.filter fun i => ¬ i.val < a
  have hA : IwahoriModel.AdaptedIntegralMatrices.Adapted (VanishingCoordSubspace (u := u) a) 1 1 I := by
    refine ⟨fun i j => ?_, fun i j => ?_, mul_one 1, fun y => ?_⟩
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · rw [Matrix.one_mulVec]; simp [I, VanishingCoordSubspace]
  have hI : Iᶜ.card = a := by
    simp only [I]
    rw [Finset.compl_filter]
    simp only [not_not]
    rw [Fin.card_filter_val_lt]; omega
  have hint : ∀ y, IwahoriModel.IsIntegralLocalVector y → ((S.s₂ (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).comp (projCoordinatesBelow a)) y = 0 := fun y hy =>
    (S.sp₂ _).int _ fun i => by rw [projCoordinatesBelow_apply]; split_ifs; exacts [hy i, by simp]
  have hker : ∀ y, ((S.s₂ (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).comp (projCoordinatesBelow a)) y = 0 ↔
      ∃ c ∈ VanishingCoordSubspace a, IwahoriModel.IsIntegralLocalVector (y - c) := by
    intro y
    rw [AddMonoidHom.comp_apply, hz']
    constructor
    · rintro ⟨c', hc', hi⟩
      refine ⟨y - projCoordinatesBelow a y, fun i hi' => ?_, fun i => ?_⟩
      · rw [Pi.sub_apply, projCoordinatesBelow_apply, if_pos hi', sub_self]
      · have := hi i
        rw [Pi.sub_apply, projCoordinatesBelow_apply] at this
        rw [sub_sub_cancel, projCoordinatesBelow_apply]
        split_ifs at this ⊢ with hai
        · rwa [cz hR hl hd S ht p hk a hc' i (by omega), sub_zero] at this
        · simp
    · rintro ⟨c, hc, hi⟩
      refine ⟨0, Submodule.zero_mem _, fun i => ?_⟩
      have := hi i
      rw [Pi.sub_apply] at this
      rw [sub_zero, projCoordinatesBelow_apply]
      split_ifs with hai
      · rwa [hc i hai, sub_zero] at this
      · simp
  have H := IwahoriModel.TorsionPointCardinality.tor_card hd L.prime hA hint hker (Q := fun z => L.KernelAtPlace (L.c w) ρ κ z) ?_ ?_
  · rw [H, hI]
  · intro y hy
    refine ⟨?_, (S.sp₂ _).pr _⟩
    rw [AddMonoidHom.comp_apply, key hd S p (φ a) (hφ a) ρ hρ]
    refine (S.sp₂ p).int _ ?_
    have hh := int_tr hk.i2 (x := k.valᵀ *ᵥ ((L.l ^ (2 * 1) : ℕ) • ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a)⁻¹.valᵀ *ᵥ
      (((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • projCoordinatesBelow a y)))) (fun i => ?_)
    · rwa [inv_transpose_mulVec_transpose_mulVec] at hh
    rw [kt2 hd, projCoordinatesBelow_apply]
    have := hy i
    simp only [Pi.smul_apply, nsmul_eq_mul, pow_one] at this
    split_ifs
    · exact this
    · simp
  · intro x hx
    obtain ⟨n, hn, -⟩ := id hx.2
    obtain ⟨v, -, rfl⟩ := (S.sp₂ _).surj n x hx.2 hn
    have h0 := hx.1
    rw [key hd S p (φ a) (hφ a) ρ hρ] at h0
    obtain ⟨c, hc, hi⟩ := (hz _).1 h0
    have hm := int_tr hk.i1 hi
    have ent : ∀ i, (k.valᵀ *ᵥ ((L.l ^ (2 * 1) : ℕ) • ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a)⁻¹.valᵀ *ᵥ
        (((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • v)) - c)) i =
        (if i.val < a then (L.l : DefiniteUnitaryGroup.Ew E u) * v i else v i) - (k.valᵀ *ᵥ c) i := fun i => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, kt2 hd]
    refine ⟨projCoordinatesBelow a v, fun i => ?_, ?_⟩
    · rw [Pi.smul_apply, projCoordinatesBelow_apply]
      split_ifs with hai
      · have e := ent i
        rw [if_pos hai, kc S p hk hc i (by omega), sub_zero] at e
        rw [nsmul_eq_mul, pow_one, ← e]; exact hm i
      · simp
    · rw [AddMonoidHom.comp_apply, ← sub_eq_zero, ← map_sub, hz']
      refine ⟨-(((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • ((k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a).valᵀ *ᵥ c)),
        Submodule.neg_mem _ (cd hd S p (φ a) (hφ a) hc), fun i => ?_⟩
      have l0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
      have e := ent i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sub_neg_eq_add]
      rw [dt hd.2, projCoordinatesBelow_apply]
      unfold DiagonalStepTypes.stepDiagonalEntry
      split_ifs with hai
      · rw [kc S p hk hc i (by omega)]; simp [projCoordinatesBelow_apply, hai]
      · rw [if_neg hai] at e
        have e2 : (0 : DefiniteUnitaryGroup.Ew E u) - v i + ((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ * ((L.l : DefiniteUnitaryGroup.Ew E u) * (k.valᵀ *ᵥ c) i) =
            -(v i - (k.valᵀ *ᵥ c) i) := by field_simp; ring
        rw [e2, Valuation.map_neg, ← e]
        exact hm i

end ProjectionCountConjugatePlace
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace ChainDivisibility
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]


theorem pr_nsmul₂ {R : Type} [CommRing R] {w : W} {X : AbelianSchemeWithAction O R g} {T : Type} [CommRing T] [Algebra R T] {x : X.X.P T}
    (h : L.IsPrimaryPoint X w x) (n : ℕ) : L.IsPrimaryPoint X w (n • x) := by
  obtain ⟨m, h1, h2⟩ := h
  refine ⟨m, by rw [smul_smul, mul_comm, ← smul_smul, h1, smul_zero], ?_⟩
  show Hom.app (End.h (X.i _)) _ (n • x) = 0
  rw [map_nsmul]
  exact (congrArg (n • ·) h2).trans (smul_zero _)

theorem exists_quasiInverse_etale_kernel_at_place (K : LocalIsogenyCalculus) (hR : ReductionSystemSubspaces) (hl : (L.l : κ) = 0) (hd : DegOne u L.l) {w : W} {t : ℕ}
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) (hO : ¬ L.IsOrdinaryAtPlace₂ w (S.ob p))
    (h1 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) = Rank.r - 1) (h2 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₂ p) = Rank.r + 1)
    {k : LocalGL₃ u} (hk : DiagonalStepTypes.IsAdaptedToFlag k (S.W₁ p) (S.W₂ p))
    (φ : ∀ a, Hom (S.ob p).X (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X)
    (hφ : ∀ a, S.Red p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a) 1 (φ a)) (b : ℕ) (hb : Rank.r + 1 ≤ b) (hb' : b ≤ 2 * Rank.r) :
    ∃ ψ : Hom (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b))).X (S.ob p).X, L.HasKernelDegreeAtPlace w ψ (2 * Rank.r - b) ∧
      Nat.card {z : (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b))).X.P κ // L.KernelAtPlace w ψ κ z} = L.l ^ (2 * Rank.r - b) ∧
      ∀ a, (L.KernelAtPlace w (φ a)).le (L.KernelAtPlace w (Hom.comp ψ (φ b))) := by
  obtain ⟨b₀, ρ, hb₀, hρ⟩ := (hφ b).dv (DiagonalStepTypes.intg hd.2 hk b)
  refine ⟨ρ, ?_, ProjectionCountAtPlace.card_kernel_points_eq_pow_sub hR hl hd S ht p hk φ hφ b hb hb' ρ b₀ hb₀ hρ, fun a T _ _ x hx => ⟨?_, hx.2⟩⟩
  · have dv := K.dv O W L g κ
    have hb0 : b₀ ≠ 0 := (dv.1 w).2.2.2.2.1 b₀ hb₀
    have qm : IsLinearQuasiInvertible (L.mul (S.ob p) 1) :=
      ((K.atPlace₃ O W L g κ w (S.ob p) (S.ob p) (S.ob p) (S.c p) (S.c p) (S.c p)).2 1 _
        ((K.atPlace₃ O W L g κ w (S.ob p) (S.ob p) (S.ob p) (S.c p) (S.c p) (S.c p)).1 1)).1
    have qh : IsLinearQuasiInvertible (X := S.ob p) (Y := S.ob p) (End.h ((S.ob p).i b₀)) := dv.2.1 _ b₀ hb0
    have qb : IsLinearQuasiInvertible (φ b) := ((K.atPlace₃ O W L g κ w (S.ob p) _ (S.ob p) (S.c p) (S.c _) (S.c p)).2 1 (φ b) (hφ b).atPlace₃).1
    have qc : IsLinearQuasiInvertible (Hom.comp ρ (φ b)) := hρ ▸ dv.2.2.1 _ _ _ _ _ qh qm
    have qρ : IsLinearQuasiInvertible ρ := ((dv.2.2.2.2.1 _ _ _ (φ b) ρ ρ qb).2.2.1) qc
    obtain ⟨d', hd'⟩ := (K.dg O W L g κ w _ (S.ob p) (S.ob p) ρ qρ).1
    have dgb := ((hφ b).dg b (DiagonalStepTypes.det hd.2 hk b hb')).1
    have c1 := (K.dg O W L g κ w (S.ob p) _ (S.ob p) (φ b) qb).2.2.1 ρ b d' qρ dgb hd'
    have c2 := (K.dg O W L g κ w (S.ob p) (S.ob p) (S.ob p) _ qh).2.2.1 (L.mul (S.ob p) 1) 0 (2 * Rank.r) qm
      (IwahoriModel.IsogenyDegreeAtPlace.degreeAt_zero_of_unitAt L w (S.ob p) hb₀) (S.rk p w).1
    rw [← hρ] at c1
    have := (K.dg O W L g κ w (S.ob p) (S.ob p) (S.ob p) _ qc).2.1 _ _ (hρ ▸ c1) (hρ ▸ c2)
    have e : d' = 2 * Rank.r - b := by omega
    exact e ▸ hd'
  · obtain ⟨b₁, ρ', hb₁, hρ'⟩ := (hφ a).dv (DiagonalStepTypes.intg hd.2 hk a)
    have e1 := congrArg (fun f => Hom.app f _ x) hρ'
    simp only [Hom.comp_app, hx.1, map_zero] at e1
    rw [_root_.UnitaryShimuraModels.Cl.app_nsmul_id, ← map_nsmul] at e1
    have hlx : L.l ^ 1 • x = 0 :=
      IwahoriModel.IsogenyDegreeAtPlace.ord_one_triv (IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L w _) (by simpa [SplitPlaceIdempotents.HasKernelDegreeAtPlace] using IwahoriModel.IsogenyDegreeAtPlace.degreeAt_zero_of_unitAt L w (S.ob p) hb₁)
        T _ ⟨e1, pr_nsmul₂ hx.2 _⟩
    rw [← hρ, Hom.comp_app, _root_.UnitaryShimuraModels.Cl.app_nsmul_id, ← map_nsmul, hlx, map_zero]

theorem exists_quasiInverse_etale_kernel_at_conjugate (K : LocalIsogenyCalculus) (rk : RkCalc) (hR : ReductionSystemSubspaces) (hl : (L.l : κ) = 0) (hd : DegOne u L.l) {w : W} {t : ℕ}
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) (hO : ¬ L.IsOrdinaryAtPlace₂ w (S.ob p))
    (h1 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) = Rank.r - 1) (h2 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₂ p) = Rank.r + 1)
    {k : LocalGL₃ u} (hk : DiagonalStepTypes.IsAdaptedToFlag k (S.W₁ p) (S.W₂ p))
    (φ : ∀ a, Hom (S.ob p).X (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X)
    (hφ : ∀ a, S.Red p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a) 1 (φ a)) (a : ℕ) (ha : a + 1 ≤ Rank.r) :
    ∃ ψ : Hom (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X (S.ob p).X, L.HasKernelDegreeAtPlace (L.c w) ψ a ∧
      Nat.card {z : (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X.P κ // L.KernelAtPlace (L.c w) ψ κ z} = L.l ^ a ∧
      ∀ b, (L.KernelAtPlace (L.c w) (φ b)).le (L.KernelAtPlace (L.c w) (Hom.comp ψ (φ a))) := by
  obtain ⟨ρ, hρ⟩ := (hφ a).atPlace₃.qi
  refine ⟨ρ, ?_, ProjectionCountConjugatePlace.card_conjugate_kernel_points_eq_pow hR hl hd S ht p hO h1 h2 hk φ hφ a ha ρ hρ, fun b T _ _ x hx => ⟨?_, hx.2⟩⟩
  · have dv := K.dv O W L g κ
    have qa : IsLinearQuasiInvertible (φ a) := ((K.atPlace₃ O W L g κ w (S.ob p) _ (S.ob p) (S.c p) (S.c _) (S.c p)).2 1 (φ a) (hφ a).atPlace₃).1
    have qm : IsLinearQuasiInvertible (L.mul (S.ob p) (2 * 1)) :=
      ((K.atPlace₃ O W L g κ w (S.ob p) (S.ob p) (S.ob p) (S.c p) (S.c p) (S.c p)).2 (2 * 1) _
        ((K.atPlace₃ O W L g κ w (S.ob p) (S.ob p) (S.ob p) (S.c p) (S.c p) (S.c p)).1 (2 * 1))).1
    have qρ : IsLinearQuasiInvertible ρ := ((dv.2.2.2.2.1 _ _ _ (φ a) ρ ρ qa).2.2.1) (hρ ▸ qm)
    obtain ⟨d', hd'⟩ := (K.dg O W L g κ (L.c w) _ (S.ob p) (S.ob p) ρ qρ).1
    have ha2 : a ≤ 2 * Rank.r := by omega
    have dga := ((hφ a).dg a (DiagonalStepTypes.det hd.2 hk a ha2)).2
    have c1 := (K.dg O W L g κ (L.c w) (S.ob p) _ (S.ob p) (φ a) qa).2.2.1 ρ _ d' qρ dga hd'
    obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 (2 * 1) (S.ob p)
    have c2 := ((rk O W L g κ hl (S.ob p)).2 (S.rk p)).2.2 (L.c w) (2 * 1) X' τ |>.2.2
    rw [hρ] at c1
    have := (K.dg O W L g κ (L.c w) (S.ob p) (S.ob p) (S.ob p) _ qm).2.1 _ _ c1 c2
    have e : d' = a := by omega
    exact e ▸ hd'
  · obtain ⟨ρ', hρ'⟩ := (hφ b).atPlace₃.qi
    have e1 := congrArg (fun f => Hom.app f _ x) hρ'
    simp only [Hom.comp_app, hx.1, map_zero] at e1
    rw [Hom.comp_app, ← Hom.comp_app, hρ]
    exact e1.symm

theorem lat_mono (hd : DegOne u L.l) {k : LocalGL₃ u} {W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} (_hk : DiagonalStepTypes.IsAdaptedToFlag k W₁ W₂)
    {a b : ℕ} (hab : a ≤ b) :
    UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a) ⊆ UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 b) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨fun i => (if i.val < b then (if i.val < a then 1 else (L.l : DefiniteUnitaryGroup.Ew E u)) else 1) * y i, fun i => ?_, ?_⟩
  · rw [map_mul]
    refine mul_le_one' ?_ (hy i)
    split_ifs
    · rw [map_one]
    · exact DiagonalStepTypes.v_l_le hd.2
    · rw [map_one]
  · rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, DiagonalStepTypes.dgm_val_eq_diagonal, DiagonalStepTypes.dgm_val_eq_diagonal]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    simp only [DiagonalStepTypes.stepDiagonalEntry]
    split_ifs <;> first | (exfalso; omega) | ring

theorem chain_dvd_of_le (K : LocalIsogenyCalculus) (rk : RkCalc) (hR : ReductionSystemSubspaces) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (hd : DegOne u L.l) {w : W} {t : ℕ}
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) (hO : ¬ L.IsOrdinaryAtPlace₂ w (S.ob p))
    (h1 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) = Rank.r - 1) (h2 : Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₂ p) = Rank.r + 1)
    {k : LocalGL₃ u} (hk : DiagonalStepTypes.IsAdaptedToFlag k (S.W₁ p) (S.W₂ p))
    (φ : ∀ a, Hom (S.ob p).X (S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a))).X)
    (hφ : ∀ a, S.Red p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hd.2 a) 1 (φ a)) (a b : ℕ) (ha : a ∈ jP (Rank.r - 1 + 1))
    (hb : b ∈ jP (Rank.r - 1 + 1)) (hab : a ≤ b) : L.DividesAtPlace w (φ a) (φ b) := by
  have hw := hR O W L g κ E u w t S hl hd ht
  have hr := Rank.pos
  simp only [jP, jA, Finset.mem_erase, Finset.mem_range] at ha hb
  have hq : ∀ (v : W) c, IsLinearQuasiInvertible (φ c) := fun v c =>
    ((K.atPlace₃ O W L g κ w (S.ob p) _ (S.ob p) (S.c p) (S.c _) (S.c p)).2 1 (φ c) (hφ c).atPlace₃).1
  by_cases hb1 : Rank.r + 1 ≤ b
  · obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_quasiInverse_etale_kernel_at_place K hR hl hd S ht p hO h1 h2 hk φ hφ b hb1 (by omega)
    refine PointsSuffice.ptsSuff K hl w (φ a) (φ b) ψ _ (hq w a) (hφ b).atPlace₃.lin hψ1 hψ2 (hψ3 a) ?_
    have H := UnitaryCusps.KernelLatticeInclusion.kernel_le_iff_lattice_image_subset hd (hφ b) (hφ a) (hw _).2.1 (hw _).2.1 ((hw p).1 _).2 ((hw p).1 _).2
    exact H.2 (Set.image_mono (lat_mono hd hk hab))
  · have ha1 : a + 1 ≤ Rank.r := by omega
    obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_quasiInverse_etale_kernel_at_conjugate K rk hR hl hd S ht p hO h1 h2 hk φ hφ a ha1
    have hC : L.DividesAtPlace (L.c w) (φ b) (φ a) := by
      refine PointsSuffice.ptsSuff K hl (L.c w) (φ b) (φ a) ψ _ (hq w b) (hφ a).atPlace₃.lin hψ1 hψ2 (hψ3 b) ?_
      have H := UnitaryCusps.KernelLatticeInclusion.conj_kernel_le_iff_lattice_inter_subset hd (hφ b) (hφ a) (hw _).2.2.1 (hw _).2.2.1 ((hw p).1 _).1 ((hw p).1 _).1
      exact H.2 (Set.inter_subset_inter_left _ (lat_mono hd hk hab))
    exact ((hA O W L g κ w t (S.ob p) (S.c p) ⟨_, _, S.pol _, φ a⟩ ⟨_, _, S.pol _, φ b⟩ ht (S.pol p)
      (hφ a).atPlace₃ (hφ b).atPlace₃).1).2 hC

end ChainDivisibility

open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel

theorem nonordinaryChainExists_of_dvdReversal (K : IwahoriModel.LocalIsogenyCalculus) (_rk : IwahoriModel.RkCalc) (hR : IwahoriModel.ReductionSystemSubspaces) (_hL : IwahoriModel.LatticesOfHeckeType) (hA : ConjugatePlaceDvdReversal) : NonordinaryChainExists := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl K' _ _ v w t S hdeg ht p hO hE hE'
  obtain ⟨hle, h1, h2⟩ := FlagDimensions.dims hR hl hdeg S ht p hO hE hE'
  obtain ⟨k, hk⟩ := DiagonalStepTypes.exists_flg_of_finrank _ _ hle h1 h2
  have hB : ∀ a, HasBoundedDenominators L.l 1 (k * DiagonalStepTypes.stepDiagonalMatrix₂ hdeg.2 a) := fun a => DiagonalStepTypes.bounded_mul_stepDiagonalMatrix hdeg.2 hk a
  choose φ hφ using fun a => S.isog p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hdeg.2 a) 1 (hB a)
  have hw := hR O W L g κ K' v w t S hl hdeg ht
  have hr := Rank.pos
  have mem : ∀ a, a ∈ jP (Rank.r - 1 + 1) ↔ a ≠ Rank.r ∧ a ≤ 2 * Rank.r := fun a => by
    simp only [jP, jA, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h, h'⟩; exact ⟨by omega, by omega⟩
  let C : IsogenyChainAtPlace L w t (S.ob p) (S.c p) (jP (Rank.r - 1 + 1)) :=
    { y := fun a => ⟨S.ob (S.act p (k * DiagonalStepTypes.stepDiagonalMatrix₂ hdeg.2 a)), S.c _, S.pol _, φ a⟩
      pol := S.pol p
      hgt := (S.rk p w).1
      bot := (mem 0).2 ⟨by omega, by omega⟩
      top := (mem _).2 ⟨by omega, le_rfl⟩
      typ := fun a ha => by
        have ha2 := ((mem a).1 ha).2
        obtain ⟨d1, d2⟩ := (hφ a).dg a (DiagonalStepTypes.det hdeg.2 hk a ha2)
        have e1 : 2 * Rank.r - (2 * Rank.r - a) = a := by omega
        have e2 : 2 * Rank.r + (2 * Rank.r - a) = 4 * Rank.r * 1 - a := by omega
        refine ⟨ha2, { toAtW := (hφ a).atPlace₃, dv := (hφ a).dv (DiagonalStepTypes.intg hdeg.2 hk a), dg := ?_, dgc := ?_ }⟩
        · show L.HasKernelDegreeAtPlace w (φ a) _
          rw [e1]; exact d1
        · show L.HasKernelDegreeAtPlace (L.c w) (φ a) _
          rw [e2]; exact d2
      dv := fun a ha b hb hab => ChainDivisibility.chain_dvd_of_le K _rk hR hA hl hdeg S ht p hO h1 h2 hk φ hφ a b ha hb hab }
  refine ⟨C, rfl, by omega, ?_, by simp, by simp, ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
  · rw [Finset.card_range]; omega
  intro a ha2 hne hne'
  constructor
  · intro haI
    have ha' : a + 1 < Rank.r := by simp only [Finset.mem_range] at haI; omega
    have H := UnitaryCusps.KernelLatticeInclusion.conj_kernel_le_iff_lattice_inter_subset hdeg (hφ a) (hφ (a + 1)) (hw _).2.2.1 (hw _).2.2.1 ((hw p).1 _).1 ((hw p).1 _).1
    by_contra hc
    simp only [IsogenyChainAtPlace.StM, not_exists, not_and, not_not] at hc
    exact DiagonalStepTypes.stM hdeg.2 hk a ha' (H.1 fun x hx h0 => hc x hx h0)
  · intro haI
    have ha' : Rank.r + 1 ≤ a := by simp only [Finset.mem_range] at haI; omega
    have H := UnitaryCusps.KernelLatticeInclusion.kernel_le_iff_lattice_image_subset hdeg (hφ a) (hφ (a + 1)) (hw _).2.1 (hw _).2.1 ((hw p).1 _).2 ((hw p).1 _).2
    by_contra hc
    simp only [IsogenyChainAtPlace.StE, not_exists, not_and, not_not] at hc
    exact DiagonalStepTypes.stE hdeg.2 hk a ha' ha2 (H.1 fun x hx h0 => hc x hx h0)

end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem locD_of (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (nc : IwahoriModel.NilCalc) (fp : IwahoriModel.OrdinaryIsogenyDeterminedByPoints) (hR : IwahoriModel.ReductionSystemSubspaces) (hL : IwahoriModel.LatticesOfHeckeType) :
    LocalIsogenyTheory :=
  have hF := frCalc_of
  have hA := conjugatePlaceDvdReversal_holds₂ K
  have hB := stepTypeBaseChange_holds K
  have hG := genK_of K
  have hS := spPts_of
  have hT := stepTypeClassification_of_dvdReversal K rk hF hA
  have hM := stepKernelEtaleOrMonogenic_holds K hF hG hS
  have hD := stepD_of hF hG hS hM
  have hI := stepI_of hF hG hS hM
  have hSS := stepS K hF hG hS hM
  have hV := verschiebung_step_holds K hF hG hS hM
  have hC := degC K hF hA hG hS hM hD hSS hV
  have hX := deformationDataExists_holds K
  have hK := smK K rk
  have hc := smC K hX
  have hO := stepCorankLeOne_of_frames K rk nc hF hA hT
  have hQ := factorizationOfReductionSystem₂_ofN K (tanQRn_of_tangentBoundAtTwists K rk nc hA (tangentBoundAtTwists_of (nonordinaryChainExists_of_dvdReversal K rk hR hL hA) (chainBoundsVerschiebungKernel_of_stepType K rk nc hF hA hT hB hO)))
  { frCalc := hF, frEx := frEx_of, conjugatePlaceDvdReversal₂ := hA, genK := hG, spPts := hS, pointCountSpecializationInvariant₂ := pointCountSpecializationInvariant₂_of K, monoG := hM, stepD := hD,
    stepI := hI, stepS := hSS, stepV := hV, degC := hC, monoC := step_degrees_monotone K hF hG hS hD hI hC, sameC := sameC hF hG,
    stepTypeClassification₂ := hT, stepTypeBaseChange₂ := hB, factorizationOfReductionSystem₂ := hQ, chnRig := chnRig_of K fp hT hA, rsysQ := reductionSystemQ_of_factorization K hR hL hQ, dfmEx := hX,
    smK := hK, smC := hc, corankLeOne := hO, smP := smP K rk hF hT hB hX hK hc hO, smZ := smZ K rk hF hT hB hX hK hc hO,
    smE := smE K rk hF hT hB hX hK hc, hasseW := hasseW K nc hF, smoothOfTangentBound₂ := smPt_holds, tanEx := tanEx_of,
    etCrit := etCrit_of, assOf := assOf_of }
end UnitaryVanishing
end
end
section
namespace UnitaryVanishing.HDone
open IwahoriModel (Rank)
variable [Rank]
theorem relH : IwahoriHeckeRelations := iwahoriHeckeRelations_of_cosU cosU
theorem iwahoriHeckeGenerationCounts_holds : IwahoriHeckeGenerationCounts := UnitaryVanishing.cntH cosU
theorem satakeActionOnSphericalVectors_holds : SatakeActionOnSphericalVectors := UnitaryVanishing.satakeActionOnSphericalVectors_of_commute relH iwahoriHeckeGenerationCounts_holds (uOperator_one_factorisation cosU relH) uOperatorsCommute_holds cosU
theorem sphericalAlgebraCommutative_holds : SphericalAlgebraCommutative := UnitaryVanishing.spherical_commutative cosU uOperatorsCommute_holds iwahoriHeckeGenerationCounts_holds
theorem hFin : HFin := UnitaryVanishing.hFin cosU uOperatorsCommute_holds iwahoriHeckeGenerationCounts_holds satakeActionOnSphericalVectors_holds sphericalAlgebraCommutative_holds
theorem endAbs : EndAbs := endAbs_of cosU sphericalAlgebraCommutative_holds hFin
end UnitaryVanishing.HDone
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel
open IwahoriModel.LocDone IwahoriModel.SG.Done IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.Done
theorem heckeCorrMapExists_holds : HeckeCorrMapExists := heckeCorr_map_exists hkIsogU killsKernelIsClosed_holds objAt' ⟨UnitaryShimuraModels.bcEx_holds, UnitaryShimuraModels.bcHom_holds, UnitaryShimuraModels.isogOf_holds, UnitaryShimuraModels.factor_holds, object_baseChange_holds, relCalc, act, entry, levelStructureCalculus_holds, SG.main_desc,
    UnitaryShimuraModels.rigid_holds₂⟩ dict cjPts'
theorem heckeCorrCompatPrimeToL_holds : HeckeCorrCompatPrimeToL := heckeCorrCompatPrimeToL_of_mapExists heckeCorrMapExists_holds
theorem stepType_preserved_by_primeTo_hecke (hD : UnitaryVanishing.DK) (hM : UnitaryVanishing.ModelSchemeHypotheses) : StepTypesPreserved :=
  step_types_preserved UnitaryVanishing.rkAll hD hM.kerPt hM.grpM hM.chainExists hM.dvrPoint hM.levelModelExists hM.levelModelPoints heckeCorrCompatPrimeToL_holds hkIsogU
theorem van (hZ : UnitaryVanishing.MainZ) (hD : UnitaryVanishing.DK) (hM : UnitaryVanishing.ModelSchemeHypotheses) (hGW : UnitaryVanishing.ModelSystemExists) (hKT : UnitaryVanishing.GenericFibrePointsExist) (hRot : UnitaryVanishing.RotationChainOfWords)
    (hE : UnitaryVanishing.EndAbs) (hR : UnitaryVanishing.RestAll) (hC : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.UniformAbstractVanishing (ZMod (p ^ k)) p)
    (hG : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.GenEq (ZMod (p ^ k)))
    (hMd : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.ModelProperties (ZMod (p ^ k)) p) (hL : NearbyCycles.PointLiftingOverAlgebraicNumbers) (hSP : NearbyCycles.SpreadPhi) (hSD : NearbyCycles.SpecialisationAtGaloisLevel)
    (hSM : NearbyCycles.SpecialisationForSmoothModel) (hER : ∀ p : ℕ, p.Prime → NearbyCycles.ExtRot p) (hEF : NearbyCycles.ExtFin) : UnitaryVanishing.Van :=
  van_ofA heckeCorrMapExists_holds (stepType_preserved_by_primeTo_hecke hD hM) hZ hD hM hGW hKT hRot hE hR hC hG hMd hL hSP hSD hSM hER hEF
end IwahoriModel
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem locD : LocalIsogenyTheory := locD_of rkAll.basicHypotheses rkAll.rkCalc rkAll.nilCalc rkAll.factP rkAll.rsysW rkAll.latT
theorem geometricSystem_exists : ModelSystemExists := modelSystemExists_of_dk_pk (statement_of_hypotheses locD) (pointData_all locD)
theorem van_ofD (hC : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.UniformAbstractVanishing (ZMod (p ^ k)) p) : Van :=
  van_ofC locD HDone.endAbs IwahoriModel.heckeCorrMapExists_holds (IwahoriModel.stepType_preserved_by_primeTo_hecke (statement_of_hypotheses locD) (mk_all (statement_of_hypotheses locD))) hC
end UnitaryVanishing
end
end
