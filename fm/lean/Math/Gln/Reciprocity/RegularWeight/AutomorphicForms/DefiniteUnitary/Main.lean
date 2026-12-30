import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PrincipalSeriesShape
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.SphericalEigenvalues
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ChebotarevSplitPlaces
import Mathlib
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.GeneralisedEigenspaces
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.Invariants
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CommonEigenfunctional
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.IwahoriRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.NeatLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.PrincipalSeries
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.SatakeMultiset
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.SystemFromLevels
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.CyclotomicSplitting
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.MatrixUltralimits
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.ParahoricRadical
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommutingOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.PointsAsLifts
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SegmentTwistSupports
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.ProductGroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
section
open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.GaloisOpenContinuity

theorem nhds_one_fld {s : Set G} (hs : s ∈ nhds (1 : G)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ((Gal N : Subgroup G) : Set G) ⊆ s :=
  (krullTopology_mem_nhds_one_iff ℚ Qb s).1 hs

theorem gal_open (N : Fld) (hN : FiniteDimensional ℚ N) : IsOpen ((Gal N : Subgroup G) : Set G) :=
  IntermediateField.fixingSubgroup_isOpen N

theorem gal_compact (L : Fld) : IsCompact ((Gal L : Subgroup G) : Set G) :=
  (InfiniteGalois.fixingSubgroup_isClosed L).isCompact

theorem denseCl : FramedDeformation.TameSemisimpleStatements.T.DenseCl := by
  intro L Dn hD g hg
  rw [mem_closure_iff_nhds]
  intro U hU
  have ht : Tendsto (fun y : G => y * g) (nhds 1) (nhds g) := by
    simpa using (continuous_mul_const g).tendsto (1 : G)
  obtain ⟨N, hN, hsub⟩ := nhds_one_fld (ht hU)
  obtain ⟨h, hDn, hh⟩ := hD g hg N hN
  refine ⟨h, ?_, hDn⟩
  have := hsub hh
  simpa using this

theorem cong_trans {l : ℕ} [Fact l.Prime] {E : Cf l} {M : Type} [AddCommGroup M] [Module (OE E) M] (b : ℕ)
    (x y z : M) (h1 : ∃ v', x - z = (l : OE E) ^ b • v') (h2 : ∃ v', y - z = (l : OE E) ^ b • v') :
    ∃ v', x - y = (l : OE E) ^ b • v' := by
  obtain ⟨v1, h1⟩ := h1
  obtain ⟨v2, h2⟩ := h2
  exact ⟨v1 - v2, by rw [smul_sub, ← h1, ← h2]; abel⟩

theorem tcontU : FramedDeformation.TameSemisimpleStatements.T.UniformOpenSubgroupOfContinuous := by
  intro l _ E L M _ _ _ _ t ht b
  choose U hU hU' using fun g (hg : g ∈ Gal L) => ht g hg b
  have hA : ∀ g (hg : g ∈ Gal L), {y : G | g * y ∈ U g hg} ∈ nhds (1 : G) := by
    intro g hg
    have hc : Tendsto (fun y : G => g * y) (nhds 1) (nhds g) := by
      simpa using (continuous_const_mul g).tendsto (1 : G)
    exact hc (hU g hg)
  choose N hN hNs using fun g (hg : g ∈ Gal L) => nhds_one_fld (hA g hg)
  have hC : ∀ g (hg : g ∈ Gal L), {y : G | g⁻¹ * y ∈ Gal (N g hg)} ∈ nhds g := by
    intro g hg
    have hc : Continuous fun y : G => g⁻¹ * y := continuous_const_mul g⁻¹
    have ho : IsOpen {y : G | g⁻¹ * y ∈ Gal (N g hg)} := (gal_open _ (hN g hg)).preimage hc
    exact ho.mem_nhds (by simp [one_mem])
  obtain ⟨s, hs⟩ := (gal_compact L).elim_nhds_subcover' _ hC
  have hI : (⋂ x ∈ s, ((Gal (N x.1 x.2) : Subgroup G) : Set G)) ∈ nhds (1 : G) :=
    (Filter.biInter_finset_mem s).2 fun x _ => (gal_open _ (hN x.1 x.2)).mem_nhds (one_mem _)
  obtain ⟨N0, hN0, hN0s⟩ := nhds_one_fld hI
  refine ⟨N0, hN0, ?_⟩
  intro g hg h hh v
  obtain ⟨hhL, hhN⟩ := Subgroup.mem_inf.1 hh
  have hg' := hs hg
  simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hg'
  obtain ⟨x, hx, hgx⟩ := hg'
  have hhx : h ∈ Gal (N x.1 x.2) := by
    have := hN0s hhN
    simp only [Set.mem_iInter] at this
    exact this x hx
  have hmem1 : g ∈ U x.1 x.2 := by
    have := hNs x.1 x.2 hgx
    simpa using this
  have hmem2 : g * h ∈ U x.1 x.2 := by
    have := hNs x.1 x.2 (mul_mem hgx hhx)
    simpa [mul_assoc] using this
  exact cong_trans b _ _ (t x.1 v) (hU' x.1 x.2 (g * h) hmem2 (mul_mem hg hhL) v)
    (hU' x.1 x.2 g hmem1 hg v)

theorem commG : FramedDeformation.TameSemisimpleStatements.T.ScalarOnPiecesCommutes := by
  intro l _ E M _ _ _ _ X W a b c hW ha hb
  have hbc : a.baseChange (Ql l) * b.baseChange (Ql l) = b.baseChange (Ql l) * a.baseChange (Ql l) := by
    have hle : ∀ x, W x ≤ LinearMap.ker (a.baseChange (Ql l) * b.baseChange (Ql l) -
        b.baseChange (Ql l) * a.baseChange (Ql l)) := by
      intro x w hw
      have h1 := hb x w hw
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply]
      rw [ha x _ h1, ha x w hw, LinearMap.map_smul, sub_self]
    have htop := iSup_le hle
    rw [hW, top_le_iff, LinearMap.ker_eq_top] at htop
    exact sub_eq_zero.mp htop
  have inj : Function.Injective (algebraMap (OE E) (Ql l)) := FaithfulSMul.algebraMap_injective _ _
  ext v
  have key : ((1 : Ql l) ⊗ₜ[OE E] ((a * b) v) : Ql l ⊗[OE E] M) = (1 : Ql l) ⊗ₜ[OE E] ((b * a) v) := by
    have := congrArg (fun f : Module.End (Ql l) (Ql l ⊗[OE E] M) => f ((1 : Ql l) ⊗ₜ[OE E] v)) hbc
    simpa [LinearMap.baseChange_tmul] using this
  apply (Module.Free.chooseBasis (OE E) M).repr.injective
  refine Finsupp.ext fun i => ?_
  have hk := congrArg (fun z => ((Module.Free.chooseBasis (OE E) M).baseChange (Ql l)).repr z i) key
  simp only [Module.Basis.baseChange_repr_tmul] at hk
  apply inj
  simpa [Algebra.smul_def] using hk

end FramedDeformation.GaloisOpenContinuity
end
end
section

theorem FramedDeformation.TameSemisimpleStatements.semi_holds (hF : FramedDeformation.TameSemisimpleStatements.T.TaylorWilesFormsFiniteFree) (hS : FramedDeformation.TameSemisimpleStatements.T.Stab) (hG : FramedDeformation.TameHeckeElementStatements.T.GenEig) :
    FramedDeformation.TameSemisimpleStatements.T.Semi :=
  FramedDeformation.SemisimpleOfGeneralizedEigenspace.semi_of hF hS hG

theorem FramedDeformation.TameSemisimpleStatements.denseCl_holds : FramedDeformation.TameSemisimpleStatements.T.DenseCl := FramedDeformation.GaloisOpenContinuity.denseCl

theorem FramedDeformation.TameSemisimpleStatements.tcontU_holds : FramedDeformation.TameSemisimpleStatements.T.UniformOpenSubgroupOfContinuous := FramedDeformation.GaloisOpenContinuity.tcontU

theorem FramedDeformation.TameSemisimpleStatements.commG_holds : FramedDeformation.TameSemisimpleStatements.T.ScalarOnPiecesCommutes := FramedDeformation.GaloisOpenContinuity.commG

end
section

theorem FramedDeformation.AuxiliaryLevelStatements.existsTaylorWilesHeckeModule_of (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (h3 : FramedDeformation.TameSemisimpleStatements.T.OpsEx)
    (hI : FramedDeformation.IwahoriEigenformStatements.T.IwahoriEigenformExists) (hG : FramedDeformation.TameHeckeElementStatements.T.GenEig) : FramedDeformation.AuxiliaryLevelStatements.T.ExistsTaylorWilesHeckeModule :=
  FramedDeformation.HeckeModuleAssembly.existsTaylorWilesHeckeModule_of hHM FramedDeformation.TameSemisimpleStatements.taylorWilesFormsFiniteFree_holds h3 FramedDeformation.TameSemisimpleStatements.stab_holds (FramedDeformation.TameSemisimpleStatements.top_holds FramedDeformation.TameSemisimpleStatements.kap_holds)
    (FramedDeformation.TameSemisimpleStatements.trX_holds FramedDeformation.TameSemisimpleStatements.kap_holds) (FramedDeformation.TameSemisimpleStatements.unr_holds FramedDeformation.TameSemisimpleStatements.kap_holds)
    (FramedDeformation.TameSemisimpleStatements.localConditionAtEll_holds FramedDeformation.TameSemisimpleStatements.kap_holds) (FramedDeformation.TameSemisimpleStatements.tame_holds FramedDeformation.IwahoriEigenformStatements.place_holds hI)
    (FramedDeformation.TameSemisimpleStatements.semi_holds FramedDeformation.TameSemisimpleStatements.taylorWilesFormsFiniteFree_holds FramedDeformation.TameSemisimpleStatements.stab_holds hG) FramedDeformation.TameSemisimpleStatements.denseCl_holds
    FramedDeformation.TameSemisimpleStatements.tcontU_holds FramedDeformation.TameSemisimpleStatements.commG_holds FramedDeformation.TameSemisimpleStatements.denseQ_holds

end
section

noncomputable section
namespace FramedDeformation.RestrictedPowerIntertwining

open Module.End

theorem restrict_pow_coe {Y : Type} [AddCommGroup Y] [Module ℂ Y] (f : Module.End ℂ Y) (Z : Submodule ℂ Y)
    (h : Set.MapsTo f Z Z) (c : ℂ) (n : ℕ) (x : Z) :
    (((f.restrict h - c • 1) ^ n) x : Y) = ((f - c • 1) ^ n) (x : Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    simp
    rfl

theorem inter_pow {k : Type} [Field k] (e : ℂ ≃+* k) {Y M : Type} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup M] [Module k M] (T : Module.End ℂ Y) (A : Module.End k M) (Z : Submodule ℂ Y)
    (h : Set.MapsTo T Z Z) (Φ : Y →ₛₗ[e.toRingHom] M) (hΦ : ∀ z ∈ Z, Φ (T z) = A (Φ z))
    (c : ℂ) (n : ℕ) (x : Z) :
    Φ (((T.restrict h - c • 1) ^ n) x : Y) = ((A - e c • 1) ^ n) (Φ (x : Y)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    set y := ((T.restrict h - c • 1) ^ n) x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub,
      Submodule.coe_smul, map_sub, map_smulₛₗ]
    rw [show ((T.restrict h y : Z) : Y) = T y from rfl, hΦ _ y.2]
    rfl

theorem inter_mem {k : Type} [Field k] (e : ℂ ≃+* k) {S Y M : Type} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup M] [Module k M] (T : S → Module.End ℂ Y) (A : S → Module.End k M) (Z : Submodule ℂ Y)
    (h : ∀ s, Set.MapsTo (T s) Z Z) (Φ : Y →ₛₗ[e.toRingHom] M) (hΦ : ∀ s, ∀ z ∈ Z, Φ (T s z) = A s (Φ z))
    (μ : S → ℂ) (x : Z) (hx : x ∈ ⨅ s, Module.End.maxGenEigenspace ((T s).restrict (h s)) (μ s)) :
    Φ (x : Y) ∈ ⨅ s, (A s).maxGenEigenspace (e (μ s)) := by
  rw [mem_iInf_maxGenEigenspace_iff] at hx ⊢
  intro s
  obtain ⟨n, hn⟩ := hx s
  refine ⟨n, ?_⟩
  rw [← inter_pow e (T s) (A s) Z (h s) Φ (hΦ s) (μ s) n x, hn]
  simp only [Submodule.coe_zero, map_zero]

end FramedDeformation.RestrictedPowerIntertwining
end
end
section

noncomputable section
namespace FramedDeformation.JointEigenspaceSplitting

open Module.End

def Ejt {S Y : Type} [AddCommGroup Y] [Module ℂ Y] (T : S → Module.End ℂ Y) (Z : Submodule ℂ Y)
    (h : ∀ s, Set.MapsTo (T s) Z Z) (μ : S → ℂ) : Submodule ℂ Z :=
  ⨅ s, Module.End.maxGenEigenspace ((T s).restrict (h s)) (μ s)

theorem span_top {S Y : Type} [AddCommGroup Y] [Module ℂ Y] (T : S → Module.End ℂ Y) (Z : Submodule ℂ Y)
    [FiniteDimensional ℂ Z] (h : ∀ s, Set.MapsTo (T s) Z Z)
    (hc : ∀ s t, ∀ z ∈ Z, T s (T t z) = T t (T s z)) :
    ⨆ μ : S → ℂ, Ejt T Z h μ = ⊤ := by
  apply iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
  · intro s t _
    ext x
    exact hc s t x x.2
  · intro s
    exact iSup_maxGenEigenspace_eq_top _

theorem split {S Y : Type} [AddCommGroup Y] [Module ℂ Y] (T : S → Module.End ℂ Y) (Z : Submodule ℂ Y)
    [FiniteDimensional ℂ Z] (h : ∀ s, Set.MapsTo (T s) Z Z)
    (hc : ∀ s t, ∀ z ∈ Z, T s (T t z) = T t (T s z)) (μ0 : S → ℂ) (x : Z) :
    ∃ g b : Z, g ∈ Ejt T Z h μ0 ∧ b ∈ (⨆ μ : {μ : S → ℂ // μ ≠ μ0}, Ejt T Z h μ.1) ∧ x = g + b := by
  have hle : (⨆ μ : S → ℂ, Ejt T Z h μ) ≤
      Ejt T Z h μ0 ⊔ ⨆ μ : {μ : S → ℂ // μ ≠ μ0}, Ejt T Z h μ.1 := by
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = μ0
    · subst hμ
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup (fun μ : {μ : S → ℂ // μ ≠ μ0} => Ejt T Z h μ.1) ⟨μ, hμ⟩)
  have hx : x ∈ Ejt T Z h μ0 ⊔ ⨆ μ : {μ : S → ℂ // μ ≠ μ0}, Ejt T Z h μ.1 :=
    hle (by rw [span_top T Z h hc]; exact Submodule.mem_top)
  obtain ⟨g, hg, b, hb, hgb⟩ := Submodule.mem_sup.mp hx
  exact ⟨g, b, hg, hb, hgb.symm⟩

end FramedDeformation.JointEigenspaceSplitting

theorem FramedDeformation.GeRSt.genE_holds : FramedDeformation.GeRSt.T.CommutingGeneralisedEigenspaces := by
  intro k _ e S Y M _ _ _ _ _ T A Z hfd hA hZ hT N Φ hΦ χ v z hz hv hχ
  have := hfd
  have h : ∀ s, Set.MapsTo (T s) Z Z := fun s x hx => hZ s x hx
  obtain ⟨μ0, hμ0⟩ : ∃ μ0 : S → ℂ, μ0 = fun s => e.symm (χ s) := ⟨_, rfl⟩
  choose g b hg hb hgb using fun j => FramedDeformation.JointEigenspaceSplitting.split T Z h hT μ0 ⟨z j, hz j⟩
  refine ⟨fun j => (g j : Y), fun j => ⟨(g j).2, fun s => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := (Module.End.mem_iInf_maxGenEigenspace_iff (fun s => (T s).restrict (h s)) μ0 (g j)).mp
      (hg j) s
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨n, ?_⟩
    have h2 := congrArg (fun w : Z => (w : Y)) hn
    simp only [FramedDeformation.RestrictedPowerIntertwining.restrict_pow_coe, Submodule.coe_zero, hμ0] at h2
    exact h2
  · have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hA j i) φ)
    have hdisj := hind χ
    have hmemB : ∀ j, Φ j (b j : Y) ∈
        ⨆ c : S → k, ⨆ (_ : c ≠ χ), ⨅ s, (A s).maxGenEigenspace (c s) := by
      intro j
      refine Submodule.iSup_induction _ (motive := fun x : Z => Φ j (x : Y) ∈
        ⨆ c : S → k, ⨆ (_ : c ≠ χ), ⨅ s, (A s).maxGenEigenspace (c s)) (hb j) ?_ ?_ ?_
      · intro μ x hx
        have hne : (fun s => e (μ.1 s)) ≠ χ := by
          intro heq
          refine μ.2 (funext fun s => ?_)
          have h3 : μ0 s = e.symm (χ s) := by rw [hμ0]
          rw [h3, ← congrFun heq s]
          simp
        exact (le_iSup₂ (f := fun (c : S → k) (_ : c ≠ χ) => ⨅ s, (A s).maxGenEigenspace (c s)) _ hne)
          (FramedDeformation.RestrictedPowerIntertwining.inter_mem e T A Z h (Φ j) (hΦ j) μ.1 x hx)
      · simp only [Submodule.coe_zero, map_zero]
        exact Submodule.zero_mem _
      · intro x y hx hy
        simp only [Submodule.coe_add, map_add]
        exact add_mem hx hy
    have hw : (∑ j, Φ j (b j : Y)) ∈ ⨆ c : S → k, ⨆ (_ : c ≠ χ), ⨅ s, (A s).maxGenEigenspace (c s) :=
      Submodule.sum_mem _ fun j _ => hmemB j
    have hg' : ∀ j, Φ j (g j : Y) ∈ ⨅ s, (A s).maxGenEigenspace (χ s) := by
      intro j
      have := FramedDeformation.RestrictedPowerIntertwining.inter_mem e T A Z h (Φ j) (hΦ j) μ0 (g j) (hg j)
      simpa [hμ0] using this
    have hvmem : v ∈ ⨅ s, (A s).maxGenEigenspace (χ s) :=
      (Module.End.mem_iInf_maxGenEigenspace_iff A χ v).mpr hχ
    have hsplitv : v = ∑ j, Φ j (g j : Y) + ∑ j, Φ j (b j : Y) := by
      rw [hv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_add, ← Submodule.coe_add, ← hgb j]
    have hw2 : (∑ j, Φ j (b j : Y)) ∈ ⨅ s, (A s).maxGenEigenspace (χ s) := by
      have heq : (∑ j, Φ j (b j : Y)) = v - ∑ j, Φ j (g j : Y) := by
        rw [hsplitv]
        abel
      rw [heq]
      exact sub_mem hvmem (Submodule.sum_mem _ fun j _ => hg' j)
    have h0 := Submodule.disjoint_def.mp hdisj _ hw2 hw
    rw [hsplitv, h0, add_zero]

end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.EigenlineDimension
open FramedDeformation.GeneralizedEigenvectorStatements FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

section alg
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem iter_comm (W : Submodule ℂ V) (S T : Module.End ℂ V) (hT : ∀ z ∈ W, T z ∈ W)
    (hc : ∀ z ∈ W, S (T z) = T (S z)) (c : ℂ) :
    ∀ n : ℕ, ∀ z ∈ W, ((T - c • 1) ^ n) z ∈ W ∧ ((T - c • 1) ^ n) (S z) = S (((T - c • 1) ^ n) z) := by
  intro n
  induction n with
  | zero => intro z hz; simp [hz]
  | succ n ih =>
    intro z hz
    obtain ⟨h1, h2⟩ := ih z hz
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, h2]
    constructor
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact W.sub_mem (hT _ h1) (W.smul_mem c h1)
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
      rw [hc _ h1]

theorem eig_pow (S : Module.End ℂ V) (a c : ℂ) (y : V) (h : S y = a • y) :
    ∀ n : ℕ, ((S - c • 1) ^ n) y = (a - c) ^ n • y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, h, LinearMap.smul_apply,
      Module.End.one_apply, ← sub_smul, smul_smul, pow_succ]
end alg

theorem two_le {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K) : 2 ≤ Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega

theorem lDim (hD : FramedDeformation.GeLSt.T.DiamondEigenspaceDim) : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalGenEigenspaceDimLeFactorial := by
  intro K _ w m ρ M ϖ u hG hT ψ
  have hM : 0 < M := Nat.pos_of_dvd_of_pos hT.dvd (by have := two_le w; omega)
  refine le_trans (Submodule.rank_mono ?_) (hD K w m ρ M ϖ u hG hT (fun k => ψ (Sum.inl k)))
  intro y hy
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hy
  refine Submodule.mem_inf.2 ⟨h1, (Submodule.mem_iInf _).2 fun k => ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, Module.End.one_apply]
  have hg := (Submodule.mem_iInf _).1 h2 (Sum.inl k)
  rw [Module.End.mem_maxGenEigenspace] at hg
  have hp : (ρ.π (NormFunctor.diagonalUnitAt u k) ^ M) y = y := by
    rw [← map_pow]
    have hk : NormFunctor.diagonalUnitAt u k ^ M ∈ NormFunctor.IwahoriPowerSubgroup w m M := by
      rw [NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_eq_diagonal_mulSingle]; exact NormFunctor.IwahoriNormalityHecke.diagonal_pow_mem_iwahoriPowerSubgroup (NormFunctor.IwahoriNormalityHecke.unit_v hT.unit k)
    rw [NormFunctor.IwahoriNormalityHecke.iso_eq] at h1
    exact (NormFunctor.PowerSubgroupFixedVectors.mem_fixedVectors_iff_forall ρ.π).1 h1 _ hk
  exact FramedDeformation.FiniteOrderGenEigenspace.gen_eig_fin (ρ.π (NormFunctor.diagonalUnitAt u k)) hM _ y hp hg

theorem lLine (hF : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalOperatorsPreserveCommute) (hL : FramedDeformation.GeLSt.T.UOperatorGenEigenspaceLine) : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalRegularGenEigenspaceLine := by
  intro K _ w m ρ M ϖ u hG hT ψ h0 h1 h2 y hy s
  obtain ⟨hs, hc⟩ := hF K w m ρ M ϖ u hG hT
  have hr := hL K w m ρ M ϖ u hG hT ψ h0 h1 h2
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
  have stab : opL ρ M ϖ u s y ∈ JointGeneralisedEigenspace ρ M ϖ u ψ := by
    refine Submodule.mem_inf.2 ⟨hs s y hy1, (Submodule.mem_iInf _).2 fun t => ?_⟩
    have ht := (Submodule.mem_iInf _).1 hy2 t
    rw [Module.End.mem_maxGenEigenspace] at ht ⊢
    obtain ⟨n, hn⟩ := ht
    refine ⟨n, ?_⟩
    rw [(iter_comm _ (opL ρ M ϖ u s) (opL ρ M ϖ u t) (hs t) (fun z hz => hc s t z hz) (ψ t) n y hy1).2, hn,
      map_zero]
  by_cases y0 : y = 0
  · subst y0; simp
  obtain ⟨v₀, hv⟩ := rank_le_one_iff.1 hr
  obtain ⟨r1, e1⟩ := hv ⟨y, hy⟩
  obtain ⟨r2, e2⟩ := hv ⟨_, stab⟩
  have e1' : r1 • (v₀ : ρ.Y) = y := congrArg Subtype.val e1
  have e2' : r2 • (v₀ : ρ.Y) = opL ρ M ϖ u s y := congrArg Subtype.val e2
  have r0 : r1 ≠ 0 := by rintro rfl; rw [zero_smul] at e1'; exact y0 e1'.symm
  have ha : opL ρ M ϖ u s y = (r2 / r1) • y := by
    rw [← e2', ← e1', smul_smul, div_mul_cancel₀ _ r0]
  have hg := (Submodule.mem_iInf _).1 hy2 s
  rw [Module.End.mem_maxGenEigenspace] at hg
  obtain ⟨n, hn⟩ := hg
  rw [eig_pow _ _ _ _ ha n, smul_eq_zero] at hn
  rcases hn with hn | hn
  · rw [ha, sub_eq_zero.1 (pow_eq_zero_iff'.1 hn).1]
  · exact absurd hn y0
end FramedDeformation.EigenlineDimension
end
end
section

theorem FramedDeformation.lFin_holds : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalOperatorsPreserveCommute := FramedDeformation.DiamondCommutation₂.lFin FramedDeformation.uComm_holds

theorem FramedDeformation.lDim_holds (h : FramedDeformation.GeLSt.T.DiamondEigenspaceDim) : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalGenEigenspaceDimLeFactorial := FramedDeformation.EigenlineDimension.lDim h

theorem FramedDeformation.lLine_holds (h : FramedDeformation.GeLSt.T.UOperatorGenEigenspaceLine) : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalRegularGenEigenspaceLine := FramedDeformation.EigenlineDimension.lLine FramedDeformation.lFin_holds h

end
section

theorem FramedDeformation.GeneralizedEigenvectorStatements.red_holds : FramedDeformation.GeneralizedEigenvectorStatements.T.Red :=
  FramedDeformation.IwahoriReductionProof.red_of FramedDeformation.GeRSt.proj_holds FramedDeformation.GeRSt.genE_holds FramedDeformation.lFin_holds

end
section

open scoped Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.LexMaximalPermutation
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters

theorem iso_iff {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Gv v a) V} {U : Subgroup (Gv v a)}
    {ψ : Gv v a → ℂ} {y : V} : y ∈ Iso ρ U ψ ↔ ∀ u ∈ U, ρ u y = ψ u • y := by
  simp [Iso, Submodule.mem_iInf, sub_eq_zero]

theorem mem_proPIwahoriInvariants_of_isotypic {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {m : ℕ}
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)} {χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ} (hχ : ∀ j, TameTaylorWilesSystems.IsTameChar w (χ j)) {y : ρ.Y}
    (hy : y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ)) : y ∈ FramedDeformation.IwahoriRankBound.ProPIwahoriInvariants ρ := by
  refine FramedDeformation.IwahoriRankBound.mem_proPIwahoriInvariants.2 fun g hg => ?_
  have iw : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m := (FramedDeformation.IwahoriBorelFunctional.iwahori_eq_parahoric_m0 K w m) ▸ hg.1
  have h1 : TameTaylorWilesSystems.chB w (fun i => i.val) χ g = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [TameTaylorWilesSystems.ParahoricCharacters.blockDet_eq_diag_entry]
    exact (hχ j).2.2 _ (by simpa using (Valued.toNormedField.norm_lt_one_iff).1 (hg.2 j))
  rw [iso_iff.1 hy g iw, h1, one_smul]

theorem u_iso {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Gv v a) V}
    {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {j : ℕ} (hj : j ≤ a)
    {y : V} (hy : y ∈ Iso ρ (IwahoriSubgroup₃ v a) (ps v χ)) :
    hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (diagonalPowerOnSet ϖ (firstS a j)) y ∈ Iso ρ (IwahoriSubgroup₃ v a) (ps v χ) := by
  have hF := TameTaylorWilesSystems.finIdx
  obtain ⟨X, hX, -, -⟩ := reps_first hF hϖ hj
  have hX' : Reps (IwahoriSubgroup₃ v a) (uniformiserDiagonal₂ ϖ (nj a j)) X := hX
  exact heckeOp_mem_isotypic ρ (chI (v := v) hF hχ) (chT hF hχ ϖ _) hX' hy

theorem lex_irrefl {m : ℕ} (s : Equiv.Perm (Fin m)) : ¬ FramedDeformation.JacquetTriangularityStatements.LexGt s s :=
  fun ⟨_, _, h⟩ => lt_irrefl _ h

theorem lex_trans {m : ℕ} {a b c : Equiv.Perm (Fin m)} (h1 : FramedDeformation.JacquetTriangularityStatements.LexGt a b)
    (h2 : FramedDeformation.JacquetTriangularityStatements.LexGt b c) : FramedDeformation.JacquetTriangularityStatements.LexGt a c := by
  obtain ⟨r1, e1, l1⟩ := h1
  obtain ⟨r2, e2, l2⟩ := h2
  rcases lt_trichotomy r1 r2 with h | rfl | h
  · refine ⟨r2, fun r' hr => (e1 r' (h.trans hr)).trans (e2 r' hr), ?_⟩
    rw [e1 r2 h]; exact l2
  · exact ⟨r1, fun r' hr => (e1 r' hr).trans (e2 r' hr), l2.trans l1⟩
  · refine ⟨r1, fun r' hr => (e1 r' hr).trans (e2 r' (h.trans hr)), ?_⟩
    rw [← e2 r1 h]; exact l1

theorem exists_max {m : ℕ} (P : Equiv.Perm (Fin m) → Prop) (h : ∃ s, P s) :
    ∃ s, P s ∧ ∀ s', FramedDeformation.JacquetTriangularityStatements.LexGt s' s → ¬ P s' := by
  have wf : WellFounded (fun a b : Equiv.Perm (Fin m) => FramedDeformation.JacquetTriangularityStatements.LexGt a b) := by
    haveI : IsTrans _ (fun a b : Equiv.Perm (Fin m) => FramedDeformation.JacquetTriangularityStatements.LexGt a b) := ⟨fun _ _ _ => lex_trans⟩
    haveI : IsIrrefl _ (fun a b : Equiv.Perm (Fin m) => FramedDeformation.JacquetTriangularityStatements.LexGt a b) := ⟨lex_irrefl⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨s, hs, hmin⟩ := wf.has_min {s | P s} h
  exact ⟨s, hs, fun s' h' hp => hmin s' hp h'⟩

end FramedDeformation.LexMaximalPermutation
end
end
section

open scoped Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.HeckeEigenvalueEquality
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {m : ℕ}
  {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ}
  {ql : ρ.Y →ₗ[ℂ] ℂ} {c : AutomorphicComparison.GLv (Fin m) w → ℂ}

def opU (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ) (k : Fin m) :
    Module.End ℂ ρ.Y :=
  TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m (k.val + 1)))

def diagonalCharPermEigenvalue (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (c : AutomorphicComparison.GLv (Fin m) w → ℂ) (s : Equiv.Perm (Fin m)) :
    Fin m → ℂ :=
  FramedDeformation.JacquetTriangularityStatements.permEigenvalue (fun a => c (TameTaylorWilesSystems.diagonalPowerOnSet ϖ {a})) (Ideal.absNorm w.asIdeal : ℂ) s

theorem ev_pow (hU : FramedDeformation.JacquetTriangularityStatements.T.HeckeOperatorTriangularity) (hG : ρ.Good) (hϖ : TameTaylorWilesSystems.Unif ϖ) (hχ : ∀ j, TameTaylorWilesSystems.IsTameChar w (χ j))
    (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (ρ.π b y) = c b * ql y) (s : Equiv.Perm (Fin m))
    (k : Fin m) (φ : ℂ) {y : ρ.Y} (hy : y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ))
    (hv : ∀ s', FramedDeformation.JacquetTriangularityStatements.LexGt s' s → ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s') y) = 0) (n : ℕ) :
    ((opU ρ ϖ χ k - φ • 1) ^ n) y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ) ∧
    (∀ s', FramedDeformation.JacquetTriangularityStatements.LexGt s' s → ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s') (((opU ρ ϖ χ k - φ • 1) ^ n) y)) = 0) ∧
    ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s) (((opU ρ ϖ χ k - φ • 1) ^ n) y)) =
      (diagonalCharPermEigenvalue w ϖ c s k - φ) ^ n * ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s) y) := by
  induction n with
  | zero => exact ⟨by simpa using hy, by simpa using hv, by simp⟩
  | succ n ih =>
    obtain ⟨hz, hzv, hze⟩ := ih
    obtain ⟨h1, h2⟩ := hU K w m ρ ϖ χ ql c s _ hG hϖ hχ q0 hq hz hzv k
    have h1' : ∀ s', FramedDeformation.JacquetTriangularityStatements.LexGt s' s → ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s') (opU ρ ϖ χ k
      (((opU ρ ϖ χ k - φ • 1) ^ n) y))) = 0 := h1
    have h2' : ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s) (opU ρ ϖ χ k (((opU ρ ϖ χ k - φ • 1) ^ n) y))) =
      diagonalCharPermEigenvalue w ϖ c s k * ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s) (((opU ρ ϖ χ k - φ • 1) ^ n) y)) := h2
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨?_, fun s' hs' => ?_, ?_⟩
    · exact sub_mem (FramedDeformation.LexMaximalPermutation.u_iso hχ hϖ k.isLt hz) (Submodule.smul_mem _ _ hz)
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
      rw [h1' s' hs', hzv s' hs', smul_zero, sub_zero]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
      rw [h2', hze, smul_eq_mul, pow_succ']
      ring

theorem lam_eq (hU : FramedDeformation.JacquetTriangularityStatements.T.HeckeOperatorTriangularity) (hG : ρ.Good) (hϖ : TameTaylorWilesSystems.Unif ϖ) (hχ : ∀ j, TameTaylorWilesSystems.IsTameChar w (χ j))
    (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (ρ.π b y) = c b * ql y) {φ : Fin m → ℂ} {y : ρ.Y}
    (hy : y ∈ FramedDeformation.GlLSt.IwahoriHeckeGenEigenspace ρ ϖ χ φ) (y0 : y ≠ 0) :
    ∃ s, ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s) y) ≠ 0 ∧ diagonalCharPermEigenvalue w ϖ c s = φ := by
  have hI := (Submodule.mem_inf.1 hy).1
  have hE := (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hy).2
  have hfix := FramedDeformation.LexMaximalPermutation.mem_proPIwahoriInvariants_of_isotypic hχ hI
  have ex : ∃ s, ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s) y) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : FramedDeformation.IwahoriRankBound.evP ρ ql ⟨y, hfix⟩ = FramedDeformation.IwahoriRankBound.evP ρ ql 0 := by
      ext s; simp [FramedDeformation.IwahoriRankBound.evP, h s]
    exact y0 (congrArg Subtype.val (FramedDeformation.IwahoriRankBound.permEval_injective hG.2 q0 hq this))
  obtain ⟨s, hs, hmax⟩ := FramedDeformation.LexMaximalPermutation.exists_max _ ex
  refine ⟨s, hs, funext fun k => ?_⟩
  obtain ⟨N, hN⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (hE k)
  have hv : ∀ s', FramedDeformation.JacquetTriangularityStatements.LexGt s' s → ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s') y) = 0 :=
    fun s' h => not_not.1 (hmax s' h)
  have := (ev_pow hU hG hϖ hχ q0 hq s k (φ k) hI hv N).2.2
  rw [show ((opU ρ ϖ χ k - φ k • 1) ^ N) y = 0 from hN, map_zero, map_zero] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h)
  · exact absurd h hs

end FramedDeformation.HeckeEigenvalueEquality
end
end
section

open scoped Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.JacquetMultiplicityAssembly

theorem c_ne {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)}
    {ql : ρ.Y →ₗ[ℂ] ℂ} (q0 : ql ≠ 0) {c : AutomorphicComparison.GLv (Fin n) v → ℂ}
    (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (ρ.π b y) = c b * ql y) {b : AutomorphicComparison.GLv (Fin n) v}
    (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b) (hb' : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b⁻¹) : c b ≠ 0 := by
  intro h
  apply q0
  ext y
  have e : ql y = c b⁻¹ * (c b * ql y) := by
    rw [← hq _ hb, ← hq _ hb', ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply]
  rw [e, h, zero_mul, mul_zero, LinearMap.zero_apply]

theorem upperTriangular_diagonalPowerOnSet {K : CharactersWithLocalConditions.Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {m : ℕ} (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (S : Finset (Fin m)) :
    AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S : AutomorphicComparison.GLv (Fin m) w) ∧ AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S : AutomorphicComparison.GLv (Fin m) w)⁻¹ :=
  ⟨fun _ _ h => Matrix.diagonal_apply_ne _ h.ne', fun _ _ h => Matrix.diagonal_apply_ne _ h.ne'⟩

end FramedDeformation.JacquetMultiplicityAssembly

theorem FramedDeformation.JacquetTriangularityStatements.jacMult_of (hS : FramedDeformation.GlDSt.T.SuppOne) (hU : FramedDeformation.JacquetTriangularityStatements.T.HeckeOperatorTriangularity) (hC : FramedDeformation.JacquetTriangularityStatements.T.PermEigenvalueInjective) :
    FramedDeformation.GlLSt.T.JacMult := by
  intro K _ w m ρ ϖ χ ψ hG hϖ hχ hψ hD1 hD2
  refine (rank_map_le _ _).trans ?_
  set G := FramedDeformation.GlLSt.IwahoriHeckeGenEigenspace ρ ϖ χ (fun k => ψ (Sum.inr k)) with hGdef
  by_cases h0 : G = ⊥
  · rw [h0, rank_bot]; exact zero_le_one
  obtain ⟨y0, hy0, y00⟩ := (Submodule.ne_bot_iff _).1 h0
  have hfix := FramedDeformation.LexMaximalPermutation.mem_proPIwahoriInvariants_of_isotypic hχ (Submodule.mem_inf.1 hy0).1
  have hB : FramedDeformation.GlDSt.HasBorelFunctional ρ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨q, q0, hq⟩ := FramedDeformation.BorelFunctionalRankZero.borel_functional_rank_zero hG
      exact ⟨q, q0, _, hq⟩
    · exact FramedDeformation.BorelCuspidalSupport.borelFunctionalOfCharacterSupport_holds (WeilDeligneTheory.ptV K w) m ρ hm hG
        (hS (WeilDeligneTheory.ptV K w) m ρ hG ⟨y0, y00, FramedDeformation.IwahoriRankBound.mem_proPIwahoriInvariants.1 hfix⟩)
  obtain ⟨ql, q0, c, hq⟩ := hB
  obtain ⟨s0, -, hl0⟩ := FramedDeformation.HeckeEigenvalueEquality.lam_eq hU hG hϖ hχ q0 hq hy0 y00
  have qn : (Ideal.absNorm w.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have xi : ∀ a : Fin m, c (TameTaylorWilesSystems.diagonalPowerOnSet ϖ {a}) ≠ 0 := fun a =>
    FramedDeformation.JacquetMultiplicityAssembly.c_ne q0 hq (FramedDeformation.JacquetMultiplicityAssembly.upperTriangular_diagonalPowerOnSet ϖ _).1 (FramedDeformation.JacquetMultiplicityAssembly.upperTriangular_diagonalPowerOnSet ϖ _).2
  refine (LinearMap.rank_le_of_injective (ql ∘ₗ ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s0) ∘ₗ G.subtype) ?_).trans
    (Module.rank_self ℂ).le
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨y, hy⟩ hf
  by_contra hne
  have y0' : y ≠ 0 := fun e => hne (Subtype.ext e)
  obtain ⟨s, hs, hl⟩ := FramedDeformation.HeckeEigenvalueEquality.lam_eq hU hG hϖ hχ q0 hq hy y0'
  have e : s = s0 := hC m _ _ s s0 qn xi (hl.trans hl0.symm) (by
    intro i j hij
    have h1 := hD1 i j hij
    have hl' : FramedDeformation.JacquetTriangularityStatements.permEigenvalue (fun a => c (TameTaylorWilesSystems.diagonalPowerOnSet ϖ {a})) (Ideal.absNorm w.asIdeal : ℂ) s =
      fun k => ψ (Sum.inr k) := hl
    rw [hl']
    exact h1)
  subst e
  exact hs (LinearMap.mem_ker.1 hf)

end
end
section

open scoped Classical

noncomputable section
namespace FramedDeformation.ExponentCounting

def exN {m : ℕ} (s : Equiv.Perm (Fin m)) (t : ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i.val < t ∧ t ≤ j.val ∧ s.symm i < s.symm j then 1 else 0

theorem exN_zero {m : ℕ} (s : Equiv.Perm (Fin m)) : exN s 0 = 0 := by
  simp [exN]

theorem ex_eq {m : ℕ} (s : Equiv.Perm (Fin m)) (k : Fin m) :
    FramedDeformation.JacquetTriangularityStatements.ex s k = exN s (k.val + 1) := by
  unfold FramedDeformation.JacquetTriangularityStatements.ex exN
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine if_congr ?_ rfl rfl
  simp only [Fin.le_iff_val_le_val, Fin.lt_def]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩

theorem ptI (a b t : ℕ) (P : Prop) [Decidable P] :
    ((if a < t + 1 ∧ t + 1 ≤ b ∧ P then 1 else 0) + (if b = t then (if a < t ∧ P then 1 else 0) else 0) : ℕ) =
    (if a < t ∧ t ≤ b ∧ P then 1 else 0) + (if a = t then (if t < b ∧ P then 1 else 0) else 0) := by
  by_cases hP : P
  · simp only [hP, and_true]; split_ifs <;> omega
  · simp [hP]

theorem ite_lt_add_ite_eq (a t : ℕ) (Q R : Prop) [Decidable Q] [Decidable R] (h1 : a ≠ t → (Q ∨ R)) (h2 : ¬(Q ∧ R))
    (h3 : a = t → ¬ Q) :
    ((if a < t then 1 else 0) + (if t < a ∧ Q then 1 else 0) : ℕ) =
    (if a < t ∧ R then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hQ : Q <;> by_cases hR : R
  · exact absurd ⟨hQ, hR⟩ h2
  · have : a ≠ t := fun h => h3 h hQ
    simp only [hQ, hR, and_true, and_false, if_true, if_false]; split_ifs <;> omega
  · simp only [hQ, hR, and_true, and_false, if_false]
  · have : a = t := by by_contra h; rcases h1 h with h | h <;> contradiction
    simp only [hQ, hR, and_false, if_false]; split_ifs <;> omega

theorem exponent_succ_add_count_eq {m : ℕ} (s : Equiv.Perm (Fin m)) (k : Fin m) :
    exN s (k.val + 1) + (∑ x : Fin m, if x.val < k.val ∧ s.symm x < s.symm k then 1 else 0) =
    exN s k.val + (∑ x : Fin m, if k.val < x.val ∧ s.symm k < s.symm x then 1 else 0) := by
  have h1 : (∑ x : Fin m, if x.val < k.val ∧ s.symm x < s.symm k then 1 else 0) =
      ∑ i : Fin m, ∑ j : Fin m, (if j = k then (if i.val < k.val ∧ s.symm i < s.symm j then 1 else 0) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq']; simp
  have h2 : (∑ x : Fin m, if k.val < x.val ∧ s.symm k < s.symm x then 1 else 0) =
      ∑ i : Fin m, ∑ j : Fin m, (if i = k then (if k.val < j.val ∧ s.symm i < s.symm j then 1 else 0) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq']; simp
  rw [h1, h2, exN, exN, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [Fin.ext_iff] using ptI i.val j.val k.val (s.symm i < s.symm j)

theorem stepII {m : ℕ} (s : Equiv.Perm (Fin m)) (k : Fin m) :
    k.val + (∑ x : Fin m, if k.val < x.val ∧ s.symm k < s.symm x then 1 else 0) =
    (∑ x : Fin m, if x.val < k.val ∧ s.symm x < s.symm k then 1 else 0) +
    (∑ x : Fin m, if s.symm k < s.symm x then 1 else 0) := by
  have h0 : (∑ x : Fin m, if x.val < k.val then 1 else 0) = k.val := by
    rw [← Finset.card_filter, Fin.card_filter_val_lt]; exact min_eq_right k.isLt.le
  nth_rewrite 1 [← h0]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine ite_lt_add_ite_eq x.val k.val (s.symm k < s.symm x) (s.symm x < s.symm k) ?_ ?_ ?_
  · intro h
    have hx : x ≠ k := fun e => h (congrArg Fin.val e)
    have : s.symm x ≠ s.symm k := fun e => hx (s.symm.injective e)
    rcases lt_or_gt_of_ne this with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'
  · rintro ⟨a, b⟩; exact lt_asymm a b
  · intro h
    have : x = k := Fin.ext h
    subst this; exact lt_irrefl _

theorem count {m : ℕ} (s : Equiv.Perm (Fin m)) (k : Fin m) :
    k.val + FramedDeformation.JacquetTriangularityStatements.ex s k = (∑ y : Fin m, if s.symm k < y then 1 else 0) + exN s k.val := by
  have e3 : (∑ x : Fin m, if s.symm k < s.symm x then 1 else 0) = ∑ y : Fin m, if s.symm k < y then 1 else 0 :=
    Equiv.sum_comp s.symm (fun y => if s.symm k < y then 1 else 0)
  have h1 := exponent_succ_add_count_eq s k
  have h2 := stepII s k
  rw [ex_eq, ← e3]
  omega

end FramedDeformation.ExponentCounting
end
end
section

open scoped Classical

noncomputable section
namespace FramedDeformation.TriangularWeightNonvanishing

def PartialEigenvalueProduct₂ {m : ℕ} (ξ : Fin m → ℂ) (s : Equiv.Perm (Fin m)) (t : ℕ) : ℂ :=
  ∏ i : Fin m, if i.val < t then ξ (s.symm i) else 1

def wtA {m : ℕ} (ξ : Fin m → ℂ) (q : ℂ) (a : Fin m) : ℂ :=
  ξ a * q ^ (∑ y : Fin m, if a < y then 1 else 0)

theorem partialEigenvalueProduct_succ {m : ℕ} (ξ : Fin m → ℂ) (s : Equiv.Perm (Fin m)) (k : Fin m) :
    PartialEigenvalueProduct₂ ξ s (k.val + 1) = ξ (s.symm k) * PartialEigenvalueProduct₂ ξ s k.val := by
  have hp : ∀ i : Fin m, (if i.val < k.val + 1 then ξ (s.symm i) else 1) =
      (if i = k then ξ (s.symm i) else 1) * (if i.val < k.val then ξ (s.symm i) else 1) := by
    intro i
    by_cases h1 : i = k
    · subst h1; simp
    · have h1' : i.val ≠ k.val := fun e => h1 (Fin.ext e)
      by_cases h2 : i.val < k.val
      · have h3 : i.val < k.val + 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ i.val < k.val + 1 := by omega
        simp [h1, h2, h3]
  unfold PartialEigenvalueProduct₂
  rw [Finset.prod_congr rfl (fun i _ => hp i), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem lam_eq {m : ℕ} (ξ : Fin m → ℂ) (q : ℂ) (s : Equiv.Perm (Fin m)) (k : Fin m) :
    FramedDeformation.JacquetTriangularityStatements.permEigenvalue ξ q s k = PartialEigenvalueProduct₂ ξ s (k.val + 1) * q ^ FramedDeformation.ExponentCounting.exN s (k.val + 1) := by
  unfold FramedDeformation.JacquetTriangularityStatements.permEigenvalue PartialEigenvalueProduct₂
  rw [Finset.prod_filter, FramedDeformation.ExponentCounting.ex_eq]
  congr 1
  refine Finset.prod_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [Fin.le_def]; omega

theorem low_eq {m : ℕ} (ξ : Fin m → ℂ) (q : ℂ) (s : Equiv.Perm (Fin m)) (k : Fin m) :
    FramedDeformation.JacquetModuleStatements.predValue (FramedDeformation.JacquetTriangularityStatements.permEigenvalue ξ q s) k = PartialEigenvalueProduct₂ ξ s k.val * q ^ FramedDeformation.ExponentCounting.exN s k.val := by
  unfold FramedDeformation.JacquetModuleStatements.predValue
  split_ifs with h
  · rw [h, FramedDeformation.ExponentCounting.exN_zero]; simp [PartialEigenvalueProduct₂]
  · rw [lam_eq]
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

theorem key {m : ℕ} (ξ : Fin m → ℂ) (q : ℂ) (s : Equiv.Perm (Fin m)) (k : Fin m) :
    q ^ k.val * FramedDeformation.JacquetTriangularityStatements.permEigenvalue ξ q s k = wtA ξ q (s.symm k) * FramedDeformation.JacquetModuleStatements.predValue (FramedDeformation.JacquetTriangularityStatements.permEigenvalue ξ q s) k := by
  rw [lam_eq, low_eq, partialEigenvalueProduct_succ]
  unfold wtA
  have hc := FramedDeformation.ExponentCounting.count s k
  rw [FramedDeformation.ExponentCounting.ex_eq] at hc
  have hp : q ^ k.val * q ^ FramedDeformation.ExponentCounting.exN s (k.val + 1) =
      q ^ (∑ y : Fin m, if s.symm k < y then 1 else 0) * q ^ FramedDeformation.ExponentCounting.exN s k.val := by
    rw [← pow_add, ← pow_add, hc]
  linear_combination (ξ (s.symm k) * PartialEigenvalueProduct₂ ξ s k.val) * hp

theorem partialEigenvalueProduct_ne_zero {m : ℕ} (ξ : Fin m → ℂ) (s : Equiv.Perm (Fin m)) (hξ : ∀ a, ξ a ≠ 0) (t : ℕ) :
    PartialEigenvalueProduct₂ ξ s t ≠ 0 := by
  unfold PartialEigenvalueProduct₂
  rw [Finset.prod_ne_zero_iff]
  intro i _
  split_ifs
  · exact hξ _
  · exact one_ne_zero

theorem low_ne {m : ℕ} (ξ : Fin m → ℂ) (q : ℂ) (s : Equiv.Perm (Fin m)) (hq : q ≠ 0) (hξ : ∀ a, ξ a ≠ 0)
    (k : Fin m) : FramedDeformation.JacquetModuleStatements.predValue (FramedDeformation.JacquetTriangularityStatements.permEigenvalue ξ q s) k ≠ 0 := by
  rw [low_eq]
  exact mul_ne_zero (partialEigenvalueProduct_ne_zero ξ s hξ _) (pow_ne_zero _ hq)

end FramedDeformation.TriangularWeightNonvanishing

theorem FramedDeformation.JacquetTriangularityStatements.permEigenvalueInjective_holds : FramedDeformation.JacquetTriangularityStatements.T.PermEigenvalueInjective := by
  intro m ξ q s s' hq hξ hlam hdist
  have hA : ∀ k, FramedDeformation.TriangularWeightNonvanishing.wtA ξ q (s.symm k) = FramedDeformation.TriangularWeightNonvanishing.wtA ξ q (s'.symm k) := by
    intro k
    have e1 := FramedDeformation.TriangularWeightNonvanishing.key ξ q s k
    have e2 := FramedDeformation.TriangularWeightNonvanishing.key ξ q s' k
    rw [← hlam] at e2
    exact mul_right_cancel₀ (FramedDeformation.TriangularWeightNonvanishing.low_ne ξ q s hq hξ k) (e1.symm.trans e2)
  have hinj : ∀ i j : Fin m, i ≠ j → FramedDeformation.TriangularWeightNonvanishing.wtA ξ q (s.symm i) ≠ FramedDeformation.TriangularWeightNonvanishing.wtA ξ q (s.symm j) := by
    intro i j hij h
    apply hdist i j hij
    rw [FramedDeformation.TriangularWeightNonvanishing.key ξ q s i, FramedDeformation.TriangularWeightNonvanishing.key ξ q s j, h]
    ring
  have hsymm : s.symm = s'.symm := by
    refine Equiv.ext fun k => ?_
    by_contra hne
    have hi : s (s'.symm k) ≠ k := by
      intro e
      have := congrArg s.symm e
      rw [Equiv.symm_apply_apply] at this
      exact hne this.symm
    apply hinj _ _ hi
    rw [Equiv.symm_apply_apply]
    exact (hA k).symm
  have := congrArg Equiv.symm hsymm
  simpa using this

end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.FiniteConjugateVanishing
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer)
open LocalHarmonicAnalysis.Jac (ej ej_mem_fx ej_eq_self_of_mem_fx ej_eq_zero_of_mem_cv)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (_root_.TameTaylorWilesSystems.Gv v a) V}

theorem finConjGe {ϖ : (_root_.TameTaylorWilesSystems.Fv v)ˣ} (hϖ : _root_.TameTaylorWilesSystems.Unif ϖ) (S : Finset (_root_.TameTaylorWilesSystems.Gv v a)) (hS : (S : Set (_root_.TameTaylorWilesSystems.Gv v a)) ⊆ _root_.TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ v a) :
    ∃ k0 : ℕ, ∀ k ≥ k0, ∀ u ∈ S, _root_.TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (k • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a) * u * (_root_.TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (k • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a))⁻¹ ∈ (_root_.TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (_root_.TameTaylorWilesSystems.Gv v a)) := by
  have : ∀ u : _root_.TameTaylorWilesSystems.Gv v a, ∃ k0 : ℕ, u ∈ _root_.TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ v a → ∀ k ≥ k0,
      _root_.TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (k • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a) * u * (_root_.TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (k • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a))⁻¹ ∈ (_root_.TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (_root_.TameTaylorWilesSystems.Gv v a)) := fun u => by
    by_cases h : u ∈ _root_.TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ v a
    · obtain ⟨k, hk⟩ := conj_big hϖ h; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose k0 hk0 using this
  exact ⟨S.sup k0, fun k hk u hu => hk0 u (hS hu) _ ((Finset.le_sup hu).trans hk)⟩

theorem kill (hs : _root_.SymplecticTransfer.Smooth ρ) {χ : Fin a → _root_.TameTaylorWilesSystems.Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {ϖ : (_root_.TameTaylorWilesSystems.Fv v)ˣ} (hϖ : _root_.TameTaylorWilesSystems.Unif ϖ)
    {y : V} (hy : y ∈ _root_.TameTaylorWilesSystems.Iso ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ)) (hc : y ∈ _root_.SymplecticTransfer.LB.cv ρ (_root_.TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ v a)) :
    ∃ k : ℕ, hkR ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ) (_root_.TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ ((k + 1) • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a)) y = 0 := by
  have hF := TameTaylorWilesSystems.finIdx
  obtain ⟨S, hS, hS2⟩ := exists_finset_mem_coinvariantKernel hc
  obtain ⟨k0, hk0⟩ := finConjGe hϖ S hS
  refine ⟨k0, ?_⟩
  have hk := hk0 (k0 + 1) (by omega)
  set k := k0 + 1
  set t := _root_.TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (k • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a) with ht
  let C : Subgroup (_root_.TameTaylorWilesSystems.Gv v a) := (_root_.TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (_root_.TameTaylorWilesSystems.Gv v a)).map (_root_.MulAut.conj t⁻¹).toMonoidHom
  have mC : ∀ n ∈ (_root_.TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (_root_.TameTaylorWilesSystems.Gv v a)), t⁻¹ * n * t ∈ C := fun n hn =>
    ⟨n, hn, by simp⟩
  have hCc : IsCompact (C : Set (_root_.TameTaylorWilesSystems.Gv v a)) := by
    have := (LocalHarmonicAnalysis.Jac.glD v (Fin a)).tg
    exact (Nn_cpt (v := v) (a := a)).image (by
      show Continuous fun g : _root_.TameTaylorWilesSystems.Gv v a => t⁻¹ * g * t⁻¹⁻¹
      fun_prop)
  have yC : y ∈ _root_.SymplecticTransfer.LB.cv ρ C := hS2 C fun u hu => by
    have := mC _ (hk u hu)
    simpa [mul_assoc] using this
  obtain ⟨X, hX, hN⟩ := reps_N hF hϖ (nsmul_ns_antitone (a := a) k)
  have ch := chI (v := v) hF hχ
  have ct := _root_.TameTaylorWilesSystems.ParahoricBlocks.chT hF hχ ϖ (k • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a)
  have hW := heckeOp_mem_isotypic ρ ch ct hX hy
  have eW := heckeOp_eq_sum_reps ρ ch ct hX hy
  set W := hkR ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ) (_root_.TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (k • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a)) y with hWd
  have eW' : W = ∑ x ∈ X, ρ (x * t) y := by
    rw [eW]
    refine Finset.sum_congr _root_.rfl fun x hx => ?_
    have h1 : _root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ x⁻¹ = 1 := blockChar_eq_one_of_unitriangular hχ (_root_.InvMemClass.inv_mem (hN x hx)).1
    rw [h1, one_smul]
  set Z := ρ t⁻¹ W with hZ
  have fZ : Z ∈ _root_.SymplecticTransfer.LB.fx ρ C := by
    rintro _ ⟨n, hn, rfl⟩
    have e1 : ρ n W = W := by
      have := (_root_.TameTaylorWilesSystems.IwahoriCharacters.mem_Iso ρ).1 hW n (Nn_le hF hn)
      rwa [show _root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ n = 1 from blockChar_eq_one_of_unitriangular hχ hn.1, one_smul] at this
    show ρ (t⁻¹ * n * t⁻¹⁻¹) (ρ t⁻¹ W) = ρ t⁻¹ W
    rw [← Module.End.mul_apply, ← map_mul, show t⁻¹ * n * t⁻¹⁻¹ * t⁻¹ = t⁻¹ * n by group, map_mul,
      Module.End.mul_apply, e1]
  have eZ : Z = ∑ x ∈ X, ρ (t⁻¹ * x * t) y := by
    rw [hZ, eW', map_sum]
    refine Finset.sum_congr _root_.rfl fun x _ => ?_
    rw [← Module.End.mul_apply, ← map_mul, mul_assoc]
  have cZ : Z ∈ _root_.SymplecticTransfer.LB.cv ρ C := by
    rw [eZ]
    refine _root_.sum_mem fun x hx => ?_
    have := action_sub_mem_coinvariantsKer (π := ρ) (mC x (hN x hx)) y
    simpa using add_mem this yC
  have Z0 : Z = 0 := by
    rw [← ej_eq_self_of_mem_fx hs hCc fZ]; exact ej_eq_zero_of_mem_cv hs hCc cZ
  have : ρ t Z = W := by
    rw [hZ, ← Module.End.mul_apply, ← map_mul]; simp
  rw [← this, Z0, map_zero]
end FramedDeformation.FiniteConjugateVanishing
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.GeneralizedSpacePreservation
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks
open SymplecticTransfer.LB (cv)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (_root_.TameTaylorWilesSystems.Gv v a) V)
  (χ : Fin a → _root_.TameTaylorWilesSystems.Fv v → ℂ) (ϖ : (_root_.TameTaylorWilesSystems.Fv v)ˣ)

abbrev IwahoriDiagonalHeckeOperator (n : Fin a → ℤ) : _root_.Module.End ℂ V := hkR ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ) (_root_.TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)

def IwahoriGenEigenspace (φ : Fin a → ℂ) : Submodule ℂ V :=
  _root_.TameTaylorWilesSystems.Iso ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ) ⊓ ⨅ k : Fin a, (IwahoriDiagonalHeckeOperator ρ χ ϖ (_root_.TameTaylorWilesSystems.ParahoricBlocks.nj a (k.val + 1))).maxGenEigenspace (φ k)

variable {ρ χ ϖ}
variable (hχ : ∀ j, IsTameChar v (χ j)) (hϖ : _root_.TameTaylorWilesSystems.Unif ϖ)
include hχ hϖ

theorem iwahoriDiagonalHecke_comp {n n' : Fin a → ℤ} (hn : Antitone n) (hn' : Antitone n') {m : V} (hm : m ∈ _root_.TameTaylorWilesSystems.Iso ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ)) :
    IwahoriDiagonalHeckeOperator ρ χ ϖ n' m ∈ _root_.TameTaylorWilesSystems.Iso ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ) ∧ IwahoriDiagonalHeckeOperator ρ χ ϖ n (IwahoriDiagonalHeckeOperator ρ χ ϖ n' m) = IwahoriDiagonalHeckeOperator ρ χ ϖ (n + n') m :=
  TameTaylorWilesSystems.uComm TameTaylorWilesSystems.finIdx K v a ℂ V ρ χ ϖ n n' hχ hϖ hn hn' m hm

theorem comm {n n' : Fin a → ℤ} (hn : Antitone n) (hn' : Antitone n') {m : V} (hm : m ∈ _root_.TameTaylorWilesSystems.Iso ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ)) :
    IwahoriDiagonalHeckeOperator ρ χ ϖ n (IwahoriDiagonalHeckeOperator ρ χ ϖ n' m) = IwahoriDiagonalHeckeOperator ρ χ ϖ n' (IwahoriDiagonalHeckeOperator ρ χ ϖ n m) := by
  rw [(iwahoriDiagonalHecke_comp hχ hϖ hn hn' hm).2, (iwahoriDiagonalHecke_comp hχ hϖ hn' hn hm).2, add_comm]

theorem powComm {n n' : Fin a → ℤ} (hn : Antitone n) (hn' : Antitone n') (c : ℂ) (N : ℕ) {m : V}
    (hm : m ∈ _root_.TameTaylorWilesSystems.Iso ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ)) :
    ((IwahoriDiagonalHeckeOperator ρ χ ϖ n' - c • 1) ^ N) m ∈ _root_.TameTaylorWilesSystems.Iso ρ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (_root_.TameTaylorWilesSystems.ParahoricBlocks.ps v χ) ∧
      ((IwahoriDiagonalHeckeOperator ρ χ ϖ n' - c • 1) ^ N) (IwahoriDiagonalHeckeOperator ρ χ ϖ n m) = IwahoriDiagonalHeckeOperator ρ χ ϖ n (((IwahoriDiagonalHeckeOperator ρ χ ϖ n' - c • 1) ^ N) m) := by
  induction N with
  | zero => simpa using hm
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, h2]
    refine ⟨?_, ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact _root_.sub_mem (iwahoriDiagonalHecke_comp hχ hϖ hn' hn' h1).1 (Submodule.smul_mem _ c h1)
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
      rw [_root_.FramedDeformation.GeneralizedSpacePreservation.comm hχ hϖ hn' hn h1]

theorem pres {φ : Fin a → ℂ} {n : Fin a → ℤ} (hn : Antitone n) {y : V} (hy : y ∈ _root_.FramedDeformation.GeneralizedSpacePreservation.IwahoriGenEigenspace ρ χ ϖ φ) :
    IwahoriDiagonalHeckeOperator ρ χ ϖ n y ∈ _root_.FramedDeformation.GeneralizedSpacePreservation.IwahoriGenEigenspace ρ χ ϖ φ := by
  have hI := (Submodule.mem_inf.1 hy).1
  have hG := (Submodule.mem_inf.1 hy).2
  refine Submodule.mem_inf.2 ⟨(iwahoriDiagonalHecke_comp hχ hϖ (nj_antitone a 0) hn hI).1, ?_⟩
  rw [Submodule.mem_iInf] at hG ⊢
  intro k
  obtain ⟨N, hN⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (hG k)
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨N, ?_⟩
  rw [(powComm hχ hϖ hn (nj_antitone a (k.val + 1)) (φ k) N hI).2, hN, map_zero]
end FramedDeformation.GeneralizedSpacePreservation
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.JacquetProjectionInjective
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks FramedDeformation.GeneralizedSpacePreservation
open SymplecticTransfer.LB (cv)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (_root_.TameTaylorWilesSystems.Gv v a) V}
  {χ : Fin a → _root_.TameTaylorWilesSystems.Fv v → ℂ} {ϖ : (_root_.TameTaylorWilesSystems.Fv v)ˣ} {φ : Fin a → ℂ}

def HeckeInjectiveOnGenEigenspace (ρ : Representation ℂ (_root_.TameTaylorWilesSystems.Gv v a) V) (χ : Fin a → _root_.TameTaylorWilesSystems.Fv v → ℂ) (ϖ : (_root_.TameTaylorWilesSystems.Fv v)ˣ) (φ : Fin a → ℂ)
    (n : Fin a → ℤ) : Prop := ∀ y ∈ _root_.FramedDeformation.GeneralizedSpacePreservation.IwahoriGenEigenspace ρ χ ϖ φ, IwahoriDiagonalHeckeOperator ρ χ ϖ n y = 0 → y = 0

theorem injBase (hφ : ∀ k, φ k ≠ 0) (k : Fin a) : HeckeInjectiveOnGenEigenspace ρ χ ϖ φ (_root_.TameTaylorWilesSystems.ParahoricBlocks.nj a (k.val + 1)) := by
  intro y hy h0
  have hG := Submodule.mem_iInf _ |>.1 (Submodule.mem_inf.1 hy).2 k
  have h1 : y ∈ (IwahoriDiagonalHeckeOperator ρ χ ϖ (_root_.TameTaylorWilesSystems.ParahoricBlocks.nj a (k.val + 1))).genEigenspace 0 1 :=
    Module.End.mem_genEigenspace_one.2 (by rw [h0, zero_smul])
  have hd := Module.End.disjoint_genEigenspace (IwahoriDiagonalHeckeOperator ρ χ ϖ (_root_.TameTaylorWilesSystems.ParahoricBlocks.nj a (k.val + 1))) (hφ k) ⊤ 1
  exact (Submodule.disjoint_def.1 hd) y hG h1

variable (hχ : ∀ j, IsTameChar v (χ j)) (hϖ : _root_.TameTaylorWilesSystems.Unif ϖ)
include hχ hϖ

theorem injective_add_of_antitone {n n' : Fin a → ℤ} (hn : Antitone n) (hn' : Antitone n') (h : HeckeInjectiveOnGenEigenspace ρ χ ϖ φ n)
    (h' : HeckeInjectiveOnGenEigenspace ρ χ ϖ φ n') : HeckeInjectiveOnGenEigenspace ρ χ ϖ φ (n + n') := by
  intro y hy h0
  have hI := (Submodule.mem_inf.1 hy).1
  rw [← (iwahoriDiagonalHecke_comp hχ hϖ hn hn' hI).2] at h0
  exact h' y hy (h _ (_root_.FramedDeformation.GeneralizedSpacePreservation.pres hχ hϖ hn' hy) h0)
end FramedDeformation.JacquetProjectionInjective

namespace FramedDeformation.JacquetProjectionInjective
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks FramedDeformation.GeneralizedSpacePreservation
open SymplecticTransfer.LB (cv)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (_root_.TameTaylorWilesSystems.Gv v a) V}
  {χ : Fin a → _root_.TameTaylorWilesSystems.Fv v → ℂ} {ϖ : (_root_.TameTaylorWilesSystems.Fv v)ˣ} {φ : Fin a → ℂ}

theorem nj_zero_eq_zero : _root_.TameTaylorWilesSystems.ParahoricBlocks.nj a 0 = 0 := funext fun i => by simp [_root_.TameTaylorWilesSystems.ParahoricBlocks.nj, firstS_mem]

theorem ns_eq_sum_nj : _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a = ∑ j ∈ _root_.Finset.range a, _root_.TameTaylorWilesSystems.ParahoricBlocks.nj a (j + 1) := by
  rw [_root_.TameTaylorWilesSystems.ParahoricBlocks.ns, Finset.sum_range_succ', nj_zero_eq_zero, add_zero]

theorem sumAnti (m : ℕ) : Antitone (∑ j ∈ _root_.Finset.range (m + 1), _root_.TameTaylorWilesSystems.ParahoricBlocks.nj a (j + 1)) := fun i k h => by
  simp only [Finset.sum_apply]
  exact Finset.sum_le_sum fun j _ => nj_antitone a (j + 1) h

variable (hχ : ∀ j, IsTameChar v (χ j)) (hϖ : _root_.TameTaylorWilesSystems.Unif ϖ)
include hχ hϖ

theorem heckeInjectiveOnGenEigenspace_sum (hφ : ∀ k, φ k ≠ 0) (m : ℕ) (hm : m + 1 ≤ a) :
    HeckeInjectiveOnGenEigenspace ρ χ ϖ φ (∑ j ∈ _root_.Finset.range (m + 1), _root_.TameTaylorWilesSystems.ParahoricBlocks.nj a (j + 1)) := by
  induction m with
  | zero => rw [Finset.sum_range_one]; exact injBase hφ ⟨0, by omega⟩
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact injective_add_of_antitone hχ hϖ (sumAnti m) (nj_antitone a _) (ih (by omega)) (injBase hφ ⟨m + 1, by omega⟩)

theorem nsP (hφ : ∀ k, φ k ≠ 0) (ha : 0 < a) : HeckeInjectiveOnGenEigenspace ρ χ ϖ φ (_root_.TameTaylorWilesSystems.ParahoricBlocks.ns a) := by
  have e : _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a = ∑ j ∈ _root_.Finset.range (a - 1 + 1), _root_.TameTaylorWilesSystems.ParahoricBlocks.nj a (j + 1) := by
    rw [ns_eq_sum_nj, Nat.sub_add_cancel ha]
  rw [e]; exact heckeInjectiveOnGenEigenspace_sum hχ hϖ hφ (a - 1) (by omega)

theorem heckeInjectiveOnGenEigenspace_nsmul (hφ : ∀ k, φ k ≠ 0) (ha : 0 < a) (k : ℕ) : HeckeInjectiveOnGenEigenspace ρ χ ϖ φ ((k + 1) • _root_.TameTaylorWilesSystems.ParahoricBlocks.ns a) := by
  induction k with
  | zero => rw [zero_add, one_smul]; exact nsP hχ hϖ hφ ha
  | succ k ih =>
    rw [succ_nsmul]
    exact injective_add_of_antitone hχ hϖ (nsmul_ns_antitone (k + 1)) (ns_antitone a) ih (nsP hχ hϖ hφ ha)

omit hχ hϖ in
theorem coinvariantKernel_eq_bot_of_eq_zero (ha : a = 0) : _root_.SymplecticTransfer.LB.cv ρ (_root_.TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ v a) = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro _ ⟨g, -, ξ, rfl⟩
  have : g = 1 := _root_.Units.ext (_root_.Matrix.ext fun i _ => absurd i.2 (by omega))
  rw [this, map_one]; simp

theorem genEigenspace_inf_coinvariantKernel_eq_bot (hs : _root_.SymplecticTransfer.Smooth ρ) (hφ : ∀ k, φ k ≠ 0) : _root_.FramedDeformation.GeneralizedSpacePreservation.IwahoriGenEigenspace ρ χ ϖ φ ⊓ _root_.SymplecticTransfer.LB.cv ρ (_root_.TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ v a) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
  rw [Submodule.mem_bot]
  rcases Nat.eq_zero_or_pos a with ha | ha
  · rw [coinvariantKernel_eq_bot_of_eq_zero ha] at hy2; exact (Submodule.mem_bot ℂ).1 hy2
  · obtain ⟨k, hk⟩ := _root_.FramedDeformation.FiniteConjugateVanishing.kill hs hχ hϖ (Submodule.mem_inf.1 hy1).1 hy2
    exact heckeInjectiveOnGenEigenspace_nsmul hχ hϖ hφ ha k y hy1 hk
end FramedDeformation.JacquetProjectionInjective
end
end
section

theorem FramedDeformation.jacInj_holds : FramedDeformation.GlLSt.T.JacInj := by
  intro K _ w m ρ ϖ χ φ hg hϖ hχ hφ
  exact FramedDeformation.JacquetProjectionInjective.genEigenspace_inf_coinvariantKernel_eq_bot (ρ := ρ.π) hχ hϖ hg.1 hφ

end
section

theorem FramedDeformation.DefiniteSystemTruncation.defSys_holds (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : AutomorphyLifting.E.At)
    (hG : FramedDeformation.TameHeckeElementStatements.T.GenEig) :
    FramedDeformation.DefiniteSystemTruncation.T.DefSys :=
  FramedDeformation.DefiniteSystemTruncation.defSys_of
    (FramedDeformation.DefiniteUnitaryForms.autEx_final hU
      (AutomorphyLifting.X.autOfW hGal TameTaylorWilesSystems.finIdx (TameTaylorWilesSystems.uComm TameTaylorWilesSystems.finIdx) TameTaylorWilesSystems.jac TameTaylorWilesSystems.T.psi TameTaylorWilesSystems.T.principalSeriesOfTraces_holds AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds) hGal (FramedDeformation.sysFOf_holds hGal (FramedDeformation.AtS3.sphGdF FramedDeformation.DefiniteUnitaryForms.sphericalHeckeAction_holds hGal)
      TameTaylorWilesSystems.jac TameTaylorWilesSystems.T.principalSeriesOfTraces_holds AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds))
    (FramedDeformation.DefiniteSystemAssembly.defSysOf_sub FramedDeformation.DefiniteUnitaryForms.idx_final FramedDeformation.DefiniteUnitaryForms.baseEx_final FramedDeformation.DefiniteUnitaryForms.seedEnd_final
      (NormFunctor.C.hAsm_of_hMany_of_hExact_of_hLevel_of_hCoind (NormFunctor.C.hManyM NormFunctor.C.proP_iwahoriHecke_mod_norms_one_place NormFunctor.C.hExactM) NormFunctor.C.hExactM (NormFunctor.C.hLevelM NormFunctor.C.hExactM)
        (NormFunctor.C.hCoindM NormFunctor.C.hExactM))
      (FramedDeformation.AuxiliaryLevelStatements.existsTaylorWilesHeckeModule_of PolarisedDeformation.D.hMext (FramedDeformation.TameSemisimpleStatements.opsEx_holds (FramedDeformation.TameSemisimpleStatements.top_holds FramedDeformation.TameSemisimpleStatements.kap_holds) FramedDeformation.LevelCoinductionStatements.twEx_holds)
        FramedDeformation.IwahoriEigenformStatements.iwEig_holds hG)
      (FramedDeformation.LevelCoinductionStatements.nDatEx_holds FramedDeformation.LevelHeckeStatements.heckeCommutesOnLevelForms_holds) FramedDeformation.LevelCoinductionStatements.twEx_holds FramedDeformation.LevelCoinductionStatements.coindN_holds FramedDeformation.FormComparisonStatements.formComparison_holds
      (FramedDeformation.taylorWilesLevelFormsComparison_holds FramedDeformation.LevelCoinductionStatements.trivCoh_holds FramedDeformation.LevelReduction.red_holds))
    hAt

theorem FramedDeformation.DefiniteUnitaryForms.genEig_of (hR : FramedDeformation.GeneralizedEigenvectorStatements.T.Red) (hS : FramedDeformation.GlDSt.T.SuppOne) (hJ : FramedDeformation.GlLSt.T.JacMult) :
    FramedDeformation.TameHeckeElementStatements.T.GenEig :=
  FramedDeformation.genEig_holds' (FramedDeformation.TameSemisimpleStatements.trX_holds FramedDeformation.TameSemisimpleStatements.kap_holds) hR FramedDeformation.lFin_holds
    (FramedDeformation.lDim_holds (FramedDeformation.GeLSt.diamondEigenspaceDim_holds hS))
    (FramedDeformation.lLine_holds (FramedDeformation.uLine_holds FramedDeformation.iwahoriReduction_holds FramedDeformation.jacInj_holds hJ))

theorem FramedDeformation.DefiniteUnitaryForms.genEig_of_heckeOperatorTriangularity (hU : FramedDeformation.JacquetTriangularityStatements.T.HeckeOperatorTriangularity) : FramedDeformation.TameHeckeElementStatements.T.GenEig :=
  FramedDeformation.DefiniteUnitaryForms.genEig_of FramedDeformation.GeneralizedEigenvectorStatements.red_holds FramedDeformation.GlDSt.suppOne_holds
    (FramedDeformation.JacquetTriangularityStatements.jacMult_of FramedDeformation.GlDSt.suppOne_holds hU FramedDeformation.JacquetTriangularityStatements.permEigenvalueInjective_holds)

theorem FramedDeformation.DefiniteUnitaryForms.genEig_final : FramedDeformation.TameHeckeElementStatements.T.GenEig := FramedDeformation.DefiniteUnitaryForms.genEig_of_heckeOperatorTriangularity (FramedDeformation.JacquetTriangularityStatements.triU_of FramedDeformation.triB_holds)

theorem FramedDeformation.DefiniteSystemTruncation.defSys_final (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : AutomorphyLifting.E.At) : FramedDeformation.DefiniteSystemTruncation.T.DefSys :=
  FramedDeformation.DefiniteSystemTruncation.defSys_holds hU hGal hAt FramedDeformation.DefiniteUnitaryForms.genEig_final

end
