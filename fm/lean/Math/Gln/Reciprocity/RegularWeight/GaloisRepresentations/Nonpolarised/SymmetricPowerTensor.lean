import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.RankTwoIdentities
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.SplittingTower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.EigenvaluesOfPowers
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.LocalCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerProductRep
open DeRhamReciprocity.F.InducedBlockMatrix DeRhamReciprocity.F.InducedUnitContinuity DeRhamReciprocity.F.SymmetricPowerProductContinuity

variable {p s D : ℕ} [Fact p.Prime] {M : Fld} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} (k : Fin s → ℕ)
  (e : Fin D ≃ ∀ t, Fin (k t + 1))

def pm (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (g : G) : Matrix (Fin D) (Fin D) (Ol p) :=
  (θ g : Ol p) • symmetricPowerProduct₂ k e (fun t => (Y t g).val)

theorem chr_val (g : G) : (PolarisedDeformation.c1 θ g).val 0 0 = (θ g : Ol p) := by
  simp [PolarisedDeformation.c1, TensorProductLifting.dg]

theorem chr_mul (hθ : IsRep (Gal M) (PolarisedDeformation.c1 θ)) {a b : G} (ha : a ∈ Gal M) (hb : b ∈ Gal M) :
    (θ (a * b) : Ol p) = θ a * θ b := by
  have h := congrArg (fun x : GL (Fin 1) (Ol p) => x.val 0 0) (hθ.1 a ha b hb)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, chr_val] at h
  exact h

theorem chr_one (hθ : IsRep (Gal M) (PolarisedDeformation.c1 θ)) : (θ 1 : Ol p) = 1 := by
  have h := congrArg (fun x : GL (Fin 1) (Ol p) => x.val 0 0) (hom_one _ _ hθ.1)
  simpa only [chr_val, Units.val_one, Matrix.one_apply_eq] using h

theorem symmetricPowerTensorMatrix_mul (hθ : IsRep (Gal M) (PolarisedDeformation.c1 θ)) (hY : ∀ t, IsRep (Gal M) (Y t)) {a b : G} (ha : a ∈ Gal M)
    (hb : b ∈ Gal M) : pm k e θ Y (a * b) = pm k e θ Y a * pm k e θ Y b := by
  have hy : (fun t => (Y t (a * b)).val) = (fun t => (Y t a).val) * (fun t => (Y t b).val) := by
    funext t
    rw [(hY t).1 a ha b hb, Units.val_mul, Pi.mul_apply]
  rw [pm, pm, pm, hy, symmetricPowerProduct_mul, chr_mul hθ ha hb, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem pm_one (hθ : IsRep (Gal M) (PolarisedDeformation.c1 θ)) (hY : ∀ t, IsRep (Gal M) (Y t)) : pm k e θ Y 1 = 1 := by
  have hy : (fun t => (Y t 1).val) = 1 := by
    funext t
    rw [hom_one _ _ (hY t).1, Units.val_one, Pi.one_apply]
  rw [pm, hy, symmetricPowerProduct_one, chr_one hθ, one_smul]

theorem exists_isPrd_and_isRep (hθ : IsRep (Gal M) (PolarisedDeformation.c1 θ)) (hY : ∀ t, IsRep (Gal M) (Y t)) :
    ∃ Z : Rep D (Ol p), DeRhamReciprocity.F.IsPrd (Gal M) θ Y k e Z ∧ IsRep (Gal M) Z := by
  have hm : ∀ a ∈ Gal M, ∀ b ∈ Gal M, pm k e θ Y (a * b) = pm k e θ Y a * pm k e θ Y b :=
    fun a ha b hb => symmetricPowerTensorMatrix_mul k e hθ hY ha hb
  have hv : ∀ g ∈ Gal M, (mkU (pm k e θ Y) g).val = pm k e θ Y g :=
    fun g hg => mkUnit_val (Gal M) hm (pm_one k e hθ hY) hg
  refine ⟨mkU (pm k e θ Y), fun g hg u v => by rw [hv g hg]; rfl, isHom_mkUnit (Gal M) hm (pm_one k e hθ hY), ?_⟩
  refine continuousOn_pi.2 fun u => continuousOn_pi.2 fun v => ?_
  have hθc : ContinuousOn (fun g => algebraMap (Ol p) (Ql p) (θ g : Ol p)) (Gal M) := by
    have := continuousOn_pi.1 (continuousOn_pi.1 hθ.2 0) 0
    simpa only [gen_apply, chr_val] using this
  have hc : ContinuousOn (fun g => algebraMap (Ol p) (Ql p) (θ g : Ol p) *
      ∏ t, symMat (k t) (gen (Y t) g).val (e u t) (e v t)) (Gal M) :=
    hθc.mul (continuousOn_finsetProd _ fun t _ => sym_cont (k t) (hY t).2 (e u t) (e v t))
  refine hc.congr fun g hg => ?_
  have hs : ∀ t, algebraMap (Ol p) (Ql p) (symMat (k t) (Y t g).val (e u t) (e v t)) =
      symMat (k t) (gen (Y t) g).val (e u t) (e v t) := fun t => by
    rw [show (gen (Y t) g).val = (Y t g).val.map (algebraMap (Ol p) (Ql p)) from rfl, ← SymPowerTensorBasics.symMat_map']
    rfl
  simp only [gen_apply, hv g hg, pm, symmetricPowerProduct₂, Matrix.smul_apply, smul_eq_mul, map_mul, map_prod, hs]

end DeRhamReciprocity.F.SymmetricPowerProductRep
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F

theorem symmetricPowerTensor_rep_exists : ProductAndInducedRepsExist := by
  intro p s D N c _ L M I _ σ θ Y k eZ eB σ' _ _ hM hσ hθ hY
  have := hM
  obtain ⟨Z, hZp, hZ⟩ := SymmetricPowerProductRep.exists_isPrd_and_isRep k eZ hθ hY
  refine ⟨⟨Z, hZp, hZ, InducedRepresentation.ind_rep L M σ eB Z hσ hZ⟩, fun hσ' => ?_⟩
  obtain ⟨W, hW, hWr⟩ := InducedRepresentation.ind_rep L M σ' (Equiv.prodUnique (Fin c) (Fin 1)).symm (PolarisedDeformation.c1 θ) hσ' hθ
  refine ⟨W, fun g hg i j => ?_, hWr⟩
  rw [hW g hg i j]
  simp only [Equiv.prodUnique_symm_apply, Fin.default_eq_zero, SymmetricPowerProductRep.chr_val]

end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.TowerDecompositionInertia
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.FieldAndWeightBounds DeRhamReciprocity.F.WeightChoice DeRhamReciprocity.F.WeightChoice.LastTowerStatements

theorem smul_max' (g : G) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem smul_p' {p : ℕ} (g : G) {P : Ideal Zb} (h : (p : Zb) ∈ P) : (p : Zb) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
  rw [this]
  exact h

theorem mem_decomposition_of_mem_inertia {P : Ideal Zb} {g : G} (hg : g ∈ Ine P) : g ∈ Dec P :=
  CharactersWithLocalConditions.Ine_le_Dec P hg

theorem lastTowerData_of (hFl : PolarisedDeformation.K.Fl) (hBc : BcX) (hJ : DeRhamReciprocity.JointDensityDichotomy) (hFr : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) {p n : ℕ} [Fact p.Prime]
    {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} (hav : IsAvoidField K Y) (hr : IsRep (Gal K) r)
    (c : FieldWeightCharacterData ι K Y e μ r) (x : TowerCrystallineData c.q) : Nonempty (LastTowerData c) := by
  haveI := c.q.nL; haveI := c.q.nM; haveI := c.nM₀; haveI := c.nM'
  have hL0 : Fd c.q.L := c.q.extL.fd
  have hM0 : Fd c.q.M := fd_of_tower hL0 x.fieldTower₄
  have hM0' : Fd c.q.M' := c.q.fd'
  have lLM : c.q.L ≤ c.q.M := c.q.gal.1
  have lLM' : c.q.L ≤ c.q.M' := chain_le (chain_of_tower₂ c.q.secondTower)
  have lKM' : K ≤ c.q.M' := chain_le c.q.extM.chain
  have hrM' : IsRep (Gal c.q.M') r :=
    ⟨fun a ha b hb => hr.1 a (Gal_anti lKM' ha) b (Gal_anti lKM' hb), hr.2.mono fun g hg => Gal_anti lKM' hg⟩
  have := fd_of hM0; have := fd_of hM0'; have := hav.fin
  obtain ⟨Y₂, hY₂, -, hF₂⟩ := hFr p c.q.M' Unit (fun _ => n) (fun _ => r) ⊥ hM0' (fun _ => hrM') inferInstance
  obtain ⟨Y₁, hY₁, hMY₁, hF₁⟩ := hFr p c.q.L Empty (fun _ => 0) (fun i => i.elim) (c.q.M ⊔ c.q.M') hL0
    (fun i => i.elim) inferInstance
  have := hY₁.fin; have := hY₂.fin
  obtain ⟨Yv, hYv, hXYv, -⟩ := exists_normal_isAvoidField hL0 (X := Y ⊔ Y₁ ⊔ Y₂) inferInstance
  have lY : Y ≤ Yv := le_sup_left.trans (le_sup_left.trans hXYv)
  have lY₁ : Y₁ ≤ Yv := le_sup_right.trans (le_sup_left.trans hXYv)
  have lY₂ : Y₂ ≤ Yv := le_sup_right.trans hXYv
  have lMY : c.q.M ≤ Yv := le_sup_left.trans (hMY₁.trans lY₁)
  have lM'Y : c.q.M' ≤ Yv := le_sup_right.trans (hMY₁.trans lY₁)
  obtain ⟨Z, hZ, hYZ, hup⟩ := BlockFamilyStatements.blkUp_holds hBc (BigImageJointAscent.bigUpJ_holds hJ) BigImagePurityAscent.purityAscends_holds p (n - 1) ι
    c.q.L c.q.M Yv c.q.B₀ c.q.U (fun _ => 1) c.q.an c.q.bn c.q.Yb c.q.«πY» hL0 hM0 c.q.gal hYv lMY c.q.blk
  have := c.ch.fdN; have := c.ch'.fdN
  obtain ⟨Nf, hNf, hNN, hNml⟩ := closure_ex (c.N ⊔ c.N') inferInstance
  obtain ⟨L', hTw, hFd, hD, hloc⟩ := ConditionAtP.atP hFl p hL0 hZ hNf hNml
  have lL : c.q.L ≤ L' := chain_le (chain_of_tower₂ hTw)
  have hFM : Fd (c.q.M ⊔ L') := PolarisedDeformation.ke.fd_sup hL0 hM0 hFd lLM lL
  have hFM' : Fd (c.q.M' ⊔ L') := PolarisedDeformation.ke.fd_sup hL0 hM0' hFd lLM' lL
  haveI nL : NumberField L' := { to_charZero := inferInstance, to_finiteDimensional := fd_of hFd }
  haveI nM : NumberField (c.q.M ⊔ L' : Fld) := { to_charZero := inferInstance, to_finiteDimensional := fd_of hFM }
  haveI nM' : NumberField (c.q.M' ⊔ L' : Fld) :=
    { to_charZero := inferInstance, to_finiteDimensional := fd_of hFM' }
  obtain ⟨piY, hπ⟩ := hup L' nM hTw hFd hFM hD
  have hs : ∀ i, ∃ h ∈ Gal L', h⁻¹ * c.q.σ i ∈ Gal c.q.M := fun i => by
    obtain ⟨h, hh, hm⟩ := hD _ (c.q.cosetRepresentatives.1 i)
    exact ⟨h, hh, Gal_anti (lMY.trans hYZ) hm⟩
  choose σ hσL hσM using hs
  have hσc : ∀ i, (c.q.σ i)⁻¹ * σ i ∈ Gal c.q.M := fun i => by simpa using inv_mem (hσM i)
  have hD₁ : LinearlyDisjointFromGalois c.q.L L' Y₁ := disj_mono' hD (lY₁.trans hYZ)
  have hs' : ∀ i, ∃ h ∈ Gal L', eps p h = 1 ∧ h⁻¹ * c.q.σ' i ∈ Gal (c.q.M ⊔ c.q.M') := fun i => by
    obtain ⟨h, hh, he, hm, -⟩ := hF₁ L' lL (fd_of hFd) hD₁ _ (c.q.mem' i).1
    exact ⟨h, hh, he.trans (c.q.mem' i).2, hm⟩
  choose σ' hσ'L hσ'e hσ'M using hs'
  have hσc' : ∀ i, (c.q.σ' i)⁻¹ * σ' i ∈ Gal c.q.M' := fun i => by
    simpa using inv_mem (Gal_anti le_sup_right (hσ'M i))
  have twM : FieldTower₃ c.q.M (c.q.M ⊔ L') := hFl.2.2.2.1 _ _ _ hL0 hTw x.fieldTower₄
  have twM' : FieldTower₃ c.q.M' (c.q.M' ⊔ L') := hFl.2.2.2.1 _ _ _ hL0 hTw c.q.secondTower
  have secondTower : FieldTower₃ L' (c.q.M' ⊔ L') := by rw [sup_comm]; exact hFl.2.2.2.1 _ _ _ hL0 c.q.secondTower hTw
  have galLM' : GalOver c.q.L c.q.M' := ⟨lLM', fun g hg => c.q.gal'.2 g (Gal_anti (plusField_le_self _) hg)⟩
  have cyc : ∀ g ∈ Gal L', ∃ h ∈ CyclotomicTowerGalois p L', h⁻¹ * g ∈ Gal (c.q.M ⊔ L') := by
    intro g hg
    obtain ⟨h, hh, hm⟩ := c.q.cyc g (Gal_anti lL hg)
    obtain ⟨h', hh', he, hm', -⟩ := hF₁ L' lL (fd_of hFd) hD₁ h hh.1
    refine ⟨h', ⟨hh', he.trans hh.2⟩, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem hh') hg⟩⟩
    have := mul_mem (Gal_anti le_sup_left hm') hm
    simpa [mul_assoc] using this
  have sep : ∀ i i' t t', (i, t) ≠ (i', t') →
      Sep (c.q.M ⊔ L') (cjR (σ i) (c.q.Yb t)) (cjR (σ i') (c.q.Yb t')) := by
    intro i i' t t' hne
    have := BlockFamilyStatements.sepCj_holds p c.q.L c.q.M L' (c.q.σ i) (c.q.σ i') _ _ (c.q.Yb t) (c.q.Yb t') c.q.gal
      (c.q.cosetRepresentatives.1 i) (c.q.cosetRepresentatives.1 i') (hσc i) (hσc i') (c.q.blk t).aut.att.1 (c.q.blk t').aut.att.1 (fd_of hFd)
      (c.q.sep i i' t t' hne)
    simpa using this
  have eL : Ext K L' Y := ext_trans c.q.extL ⟨hFd, chain_of_tower₂ hTw, hD⟩ (lY.trans hYZ)
  have hDM' : LinearlyDisjointFromGalois c.q.M' (c.q.M' ⊔ L') Z := disj_sup lLM' (lM'Y.trans hYZ) hD
  have eM : Ext K (c.q.M' ⊔ L') Y := ext_trans c.q.extM ⟨hFM', chain_of_tower₂ twM', hDM'⟩ (lY.trans hYZ)
  have hD₂ : LinearlyDisjointFromGalois c.q.M' (c.q.M' ⊔ L') Y₂ := disj_mono' hDM' (lY₂.trans hYZ)
  have irr : IsIrreducibleOnCyclotomicTower (c.q.M' ⊔ L') r := GaloisOverTower.irrH_of_image_subset c.q.irr' fun g hg => by
    obtain ⟨h, hh, he, -, hρ⟩ := hF₂ _ le_sup_left (fd_of hFM') hD₂ g hg.1
    exact ⟨h, ⟨hh, he.trans hg.2⟩, hρ ()⟩
  have hlN : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal c.N ⊓ Gal c.N' := fun P hP hp =>
    (hloc P hP hp).2.trans (le_inf (Gal_anti (le_sup_left.trans hNN)) (Gal_anti (le_sup_right.trans hNN)))
  have inertiaConditionAtP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ Gal L',
      Ine (g • P) ⊓ Gal L' ≤ Gal (c.q.M ⊔ L') ∧ ∀ t, Sph (piY t) (g • P) := by
    intro P hP hp g _
    have hgP := smul_max' g hP
    have hpg : (p : Zb) ∈ g • P := smul_p' g hp
    refine ⟨fun y hy => mem_Gal_sup.2 ⟨?_, (Subgroup.mem_inf.1 hy).2⟩,
      fun t => (hπ t).sph _ hgP fun hU => (x.notOffAndPrimeToP t _ hU).2 hpg⟩
    exact (c.q.splitAboveP _ hgP hpg).2 (Subgroup.mem_inf.2 ⟨mem_decomposition_of_mem_inertia (Subgroup.mem_inf.1 hy).1,
      Gal_anti lL (Subgroup.mem_inf.1 hy).2⟩)
  have spl' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L' P ∧ Spl (c.q.M' ⊔ L') P ∧
      AutomorphyLiftingStatement.loc L' P ≤ Gal (c.q.M' ⊔ L') := fun P hP hp => by
    have hs := (hloc P hP hp).1
    have h2 := c.q.splM' P hP hp (c.q.splitAboveP P hP hp).1
    refine ⟨hs, fun y hy => mem_Gal_sup.2 ⟨h2.1 (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hy).1,
      Gal_anti (inf_le_inf_right _ le_sup_left) (Subgroup.mem_inf.1 hy).2⟩), hs (Subgroup.mem_inf.2
      ⟨(Subgroup.mem_inf.1 hy).1, Gal_anti (inf_le_inf_right _ le_sup_right) (Subgroup.mem_inf.1 hy).2⟩)⟩,
      fun y hy => mem_Gal_sup.2 ⟨h2.2 (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hy).1,
      Gal_anti lL (Subgroup.mem_inf.1 hy).2⟩), (Subgroup.mem_inf.1 hy).2⟩⟩
  exact ⟨LastTowerData.mk L' (c.q.M ⊔ L') (c.q.M' ⊔ L') σ σ' piY lL twM twM' hσc hσc' hFd hFM
    (GaloisOverTower.galOver_up c.q.gal lL) (GaloisOverTower.galOver_realSubfield_sup₃ c.q.galoisOverBase hFd lL)
    ⟨hσL, GaloisOverTower.reps_up lL hσL hσc c.q.cosetRepresentatives.2⟩ cyc hπ sep eL eM hFM' secondTower
    (GaloisOverTower.galOver_realSubfield_sup₃ c.q.gal' hFd lL) (GaloisOverTower.galOver_up galLM' lL) (fun i => ⟨hσ'L i, hσ'e i⟩)
    (GaloisOverTower.reps_up lL hσ'L hσc' c.q.reps') irr
    (fun P hP hp => (GaloisOverTower.loc_mono le_sup_right).trans ((hlN P hP hp).trans inf_le_left))
    (fun P hP hp => (GaloisOverTower.loc_mono le_sup_right).trans ((hlN P hP hp).trans inf_le_right)) inertiaConditionAtP spl'⟩

end DeRhamReciprocity.F.TowerDecompositionInertia
end
end
section

namespace DeRhamReciprocity.F.WeightChoice.LastTowerStatements

theorem lastTowerExists_holds : LastTowerExists := by
  intro hH p n _ ι K Y e μ r _ _ _ hav hr _ c x
  exact TowerDecompositionInertia.lastTowerData_of hH.fl hH.bcx hH.jd0 hH.fratx hav hr c x

end DeRhamReciprocity.F.WeightChoice.LastTowerStatements

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p n : ℕ} [Fact p.Prime]

def blockWeights₃ (β : Multiset ℕ) : Multiset ℤ := β.bind fun b => (Multiset.range b).map fun i : ℕ => (b : ℤ) - 1 - 2 * i
def symPowerCharacterAtPlace (U : Set (Ideal Zb)) (k : ℕ) (Q : Ideal Zb) : Multiset ℤ :=
  if Q ∈ U then blockWeights₃ {k + 1} else Multiset.replicate (k + 1) 0
def characterListProd (l : List (Multiset ℤ)) : Multiset ℤ := l.foldr multisetSumset {0}
def wz {s : ℕ} (U : Fin s → Set (Ideal Zb)) (k : Fin s → ℕ) (Q : Ideal Zb) : Multiset ℤ :=
  characterListProd (List.ofFn fun t => symPowerCharacterAtPlace (U t) (k t) Q)
def HasJordanCharacter {m : ℕ} (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (x : Multiset ℤ) : Prop := ∃ β, HasJordanType K P r β ∧ blockWeights₃ β = x
def UnipotentClebschGordan : Prop := (∀ β β' : Multiset ℕ, 0 ∉ β → 0 ∉ β' → blockWeights₃ β = blockWeights₃ β' → β = β') ∧
  ∀ (p m m' : ℕ) [Fact p.Prime] (u : Matrix (Fin m) (Fin m) (Ql p)) (u' : Matrix (Fin m') (Fin m') (Ql p)) (β β' : Multiset ℕ),
    JT u β → JT u' β' → ∃ γ, JT (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) u u')) γ ∧
      blockWeights₃ γ = multisetSumset (blockWeights₃ β) (blockWeights₃ β')
def JTt : Prop := JTa → UnipotentClebschGordan → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb), FiniteDimensional ℚ K → P.IsMaximal →
  (p : Zb) ∉ P →
  (∀ (m m' : ℕ) (r : Rep m (Ol p)) (r' : Rep m' (Ol p)) x x', IsRep (loc K P) r → IsRep (loc K P) r' → HasJordanCharacter K P r x →
    HasJordanCharacter K P r' x' → HasJordanCharacter K P (tn r r') (multisetSumset x x')) ∧
  (∀ (m : ℕ) (r r' : Rep m (Ol p)) x, IsRep (loc K P) r → IsRep (loc K P) r' → HasJordanCharacter K P r x → HasJordanCharacter K P r' x →
    MonEq K P r r') ∧
  (∀ (m : ℕ) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ) x, IsRep (loc K P) r → IsRep (loc K P) (c1 θ) → HasJordanCharacter K P r x →
    HasJordanCharacter K P (TensorProductLifting.tw r θ) x ∧ HasJordanCharacter K P (c1 θ) {0}) ∧
  ∀ (s D : ℕ) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (Z : Rep D (Ol p)) (U : Fin s → Set (Ideal Zb)), IsRep (Gal K) (c1 θ) → (∀ t, IsRep (Gal K) (Y t)) → IsRep (Gal K) Z →
    IsPrd (Gal K) θ Y k e Z → (∀ t, InertiaImageInfinite K P (Y t) ↔ P ∈ U t) → HasJordanCharacter K P Z (wz U k P)
def GenericityFromPurityAnyMonodromy : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G)
  (Y : Fin s → Rep 2 (Ol p)) (w : Fin s → ℤ) (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (P : Ideal Zb), Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ →
  P.IsMaximal → (p : Zb) ∉ P → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) →
  (∀ i, (∀ t, IsPureOfWeightAt ι M ((σ i)⁻¹ • P) (Y t) (w t)) ∧ ChW ι M ((σ i)⁻¹ • P) θ wθ) → IsGenericAfterTensoring ι L P B
def lab (s : ℕ) (t : Option (Fin s)) : Multiset ℤ :=
  characterListProd (List.ofFn fun t' : Fin s => if t = some t' then blockWeights₃ {t'.val + 2} else Multiset.replicate (t'.val + 2) 0)
def symPowerPlaceCharacter (n : ℕ) (b : Bool) : Multiset ℤ := if b then blockWeights₃ {n} else Multiset.replicate n 0
def Comb : Prop := ∀ n : ℕ, 1 < n → ∃ (c s : ℕ), n < c ∧ 0 < s ∧
  (∀ β β' : Multiset ℕ, 0 ∉ β → 0 ∉ β' → β.sum = n → β'.sum = n →
    ∃ (ε ε' : Fin c → Bool) (t t' : Fin c → Option (Fin s)),
      ∑ i, multisetSumset (blockWeights₃ β) (lab s (t' i)) = ∑ i, multisetSumset (symPowerPlaceCharacter n (ε i)) (lab s (t i)) ∧
      ∑ i, multisetSumset (blockWeights₃ β') (lab s (t' i)) = ∑ i, multisetSumset (symPowerPlaceCharacter n (ε' i)) (lab s (t i))) ∧
  ∀ i₀ i₁ : Fin c, i₀ ≠ i₁ → ∃ (ε : Fin c → Bool) (t' : Fin c → Option (Fin s)), ε i₀ = true ∧ ε i₁ = false ∧
    ∑ i, multisetSumset (Multiset.replicate n 0) (lab s (t' i)) = ∑ i, multisetSumset (symPowerPlaceCharacter n (ε i)) (lab s none)

def TrN : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K], Fd K →
  (∀ (n : ℕ) (L : Fld) [NumberField L] (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd L → K ≤ L →
    IsAttachedToUnitaryCuspForm False K ι e μ r π → Irr (Gal L) (gen r) →
    ∃ π' : Cusp L (Fin n), IsAttachedToUnitaryCuspForm False L ι e μ r π' ∧ ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P) ∧
  (∀ (n m : ℕ) (e e' : ℤ) (μ μ' : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (r' : Rep m (Ol p)) (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)),
    0 < n → 0 < m → IsAttachedToUnitaryCuspForm False K ι e μ r π → IsAttachedToUnitaryCuspForm False K ι e' μ' r' π' → (∀ j, (multisetSumset (μ j) (μ' j)).Nodup) →
    Irr (Gal K) (gen (tn r r')) → ∃ Ψ : Cusp K (Fin (n * m)),
      IsAttachedToUnitaryCuspForm False K ι (e + e') (fun j => multisetSumset (μ j) (μ' j)) (tn r r') Ψ ∧
      ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P → Sph Ψ P) ∧
  (∀ (k : ℕ) (w : ℤ) (a b : (Qb →+* Ql p) → ℤ) (Y : Rep 2 (Ol p)) (S : Rep (k + 1) (Ol p)) (π : Cusp K (Fin 2)),
    IsAttachedToUnitaryCuspForm False K ι w (fun j => {a j, b j}) Y π → IsSym k (Gal K) Y S → IsRep (Gal K) S → Irr (Gal K) (gen S) →
    ∃ Ψ : Cusp K (Fin (k + 1)), IsAttachedToUnitaryCuspForm False K ι (k * w) (fun j => symPowerWeights k (a j) (b j)) S Ψ ∧
      ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph Ψ P) ∧
  ∀ (N d : ℕ) (M : Fld) [NumberField M] (I : Type) [Fintype I] (σ : I → G) (e : Fin N ≃ I × Fin d) (w : ℤ) (ν : HodgeTateWeightFamily p)
    (Z : Rep d (Ol p)) (B : Rep N (Ol p)) (π : Cusp M (Fin d)), 0 < d → Fd M → GalOver K M → IsCosetRepresentativeSystem K M σ →
    IsInducedInBasis K M σ e Z B → IsRep (Gal K) B → IsAttachedToUnitaryCuspForm False M ι w ν Z π → (∀ j, (inducedWeights σ ν j).Nodup) → Irr (Gal K) (gen B) →
    ∃ Ψ : Cusp K (Fin N), IsAttachedToUnitaryCuspForm False K ι w (inducedWeights σ ν) B Ψ ∧
      ∀ P : Ideal Zb, P.IsMaximal → (∀ g ∈ Gal K, Ine (g • P) ⊓ Gal K ≤ Gal M ∧ Sph π (g • P)) → Sph Ψ P
def NonpolarisedTransferImplication : Prop := AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → SymIn → RegularReciprocity.W0.GaloisRepOfForms False → TrN

structure IsRankTwoBlock (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (a b : ℤ) (Y : Rep 2 (Ol p))
    (π : Cusp M (Fin 2)) : Prop where
  aut : IsAttachedToUnitaryCuspForm False M ι 1 (fun _ => {a, b}) Y π
  big : HasBigAdjointImage M Y
  nz : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (InertiaImageInfinite M P Y ↔ P ∈ U)
  sph : IsSphericalOverP p π
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι M P Y 1
  pcr : IsPotCrystallineWithWeights M (fun _ => {a, b}) Y
structure IsInvariantPlaceSetAwayFromP (p : ℕ) (M : Fld) (U : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ U, P.IsMaximal ∧ (p : Zb) ∉ P
  fin : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P
  inv : ∀ P ∈ U, ∀ g ∈ Gal M, g • P ∈ U
def ExistsEllipticBlockOverCMField : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb)), Fd M →
  IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → ∃ (E : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), IsRankTwoBlock ι M U 0 1 E π
def RankTwoBlockInclusionAndAscent : Prop := CrystallineExactWeights (fun n => n = 2) → SphericalLocalCompatibility₂ → TrN → JointDensityDichotomy → JointDensityByDimension → PotentiallyCrystallineLaws → JTa → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (a b : ℤ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), Fd M →
  (∀ B₀, (∀ P ∈ U, (p : Zb) ∉ P) → Blk ι M B₀ U 1 (fun _ => a) (fun _ => b) Y π → IsRankTwoBlock ι M U a b Y π) ∧
  (IsRankTwoBlock ι M U a b Y π → ∀ (M' : Fld) [NumberField M'], Fd M' → M ≤ M' → ∃ π', IsRankTwoBlock ι M' U a b Y π')
def YStepD : Prop := ∀ (p d : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Yv : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (Un : Set (Ideal Zb)) (a b : ℤ) (ρ₀ : Rep d (Ol p)),
  Fd L → Fd M → ContainsTwoPRootsOfUnity p L → FieldTower₃ L M → GalOver L M → GalOver (kp L) M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → a ≠ b → a + b = 1 → IsAvoidField L Yv → M ≤ Yv → IsRep (Gal M) ρ₀ → AutomorphyLifting.UnrAe M ρ₀ →
  ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (Yn : Rep 2 (Ol p)) (πn : Cusp (M ⊔ L' : Fld) (Fin 2)),
    FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Yv ∧ Blk ι (M ⊔ L') B₀ Un 1 (fun _ => a) (fun _ => b) Yn πn ∧
    Dens (M ⊔ L') Yn ρ₀ ∧ ∀ x ∈ Gal L', ∀ x' ∈ Gal L', x⁻¹ * x' ∉ Gal M → Sep (M ⊔ L') (cjR x Yn) (cjR x' Yn)
def IsStronglyCyclotomicIrreducible {m : ℕ} (K : Fld) (A : Rep m (Ol p)) : Prop := ∀ N : Fld, K ≤ N → FiniteDimensional ℚ N → IsIrreducibleOnCyclotomicTower N A
def TensorPreservesIrreducible {m d : ℕ} (K : Fld) (A : Rep m (Ol p)) (σ : Rep d (Ol p)) : Prop :=
  ∀ N : Fld, K ≤ N → FiniteDimensional ℚ N → IsIrreducibleOnCyclotomicTower N σ → IsIrreducibleOnCyclotomicTower N (tn σ A)
def SeparationAndDensity : Prop := JointDensityDichotomy → JointDensityByDimension → SymmetricPowerBlockAlgebra → ∀ (p : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  (∀ (A A' : Rep 2 (Ol p)) (P : Ideal Zb), IsRep (Gal K) A → IsRep (Gal K) A' → HasBigAdjointImage K A → HasBigAdjointImage K A' → P.IsMaximal →
    (p : Zb) ∉ P → InertiaImageInfinite K P A → ¬ InertiaImageInfinite K P A' → Sep K A A' ∧ Sep K A' A) ∧
  (∀ A A' : Rep 2 (Ol p), IsRep (Gal K) A → IsRep (Gal K) A' → HasBigAdjointImage K A → HasBigAdjointImage K A' → Dens K A A' →
    Sep K A A' ∧ Sep K A' A) ∧
  (∀ (m d : ℕ) (A : Rep m (Ol p)) (ρ : Rep d (Ol p)) (N : Fld), IsRep (Gal K) A → IsRep (Gal K) ρ → K ≤ N →
    FiniteDimensional ℚ N → Dens K A ρ → Dens N A ρ) ∧
  (∀ (J : Type) [Fintype J] (d : J → ℕ) (ρ : ∀ j, Rep (d j) (Ol p)), (∀ j, IsRep (Gal K) (ρ j) ∧ AutomorphyLifting.UnrAe K (ρ j)) →
    ∃ (D : ℕ) (ρ₀ : Rep D (Ol p)), IsRep (Gal K) ρ₀ ∧ AutomorphyLifting.UnrAe K ρ₀ ∧
      ∀ (N : Fld) (m : ℕ) (A : Rep m (Ol p)), Dens N A ρ₀ → ∀ j, Dens N A (ρ j)) ∧
  ∀ (d k : ℕ) (Y : Rep 2 (Ol p)) (S : Rep (k + 1) (Ol p)) (σ : Rep d (Ol p)), IsRep (Gal K) Y → IsRep (Gal K) σ →
    IsSym k (Gal K) Y S → Dens K Y σ → TensorPreservesIrreducible K S σ ∧ IsStronglyCyclotomicIrreducible K S
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
namespace CurveWithPrescribedPoles
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

structure IsCurveWithJPolesAt (p : ℕ) [Fact p.Prime] (M : Fld) (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) : Prop where
  ovr : EllipticTateModule.IsEllipticCurveOver M W
  mul : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (¬ TotallyRealModularity.IsJIntegralAt W P ↔ P ∈ U)
  ord : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ a : ℤ, EllipticTateModule.GoodAt M W P a

def ExistsCurveWithJPoles : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)), Fd M → IsInvariantPlaceSetAwayFromP p M U →
  U.Nonempty → ∃ W : WeierstrassCurve Qb, IsCurveWithJPolesAt p M U W

def EllipticModularitySphericalOverP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → IsCurveWithJPolesAt p M U W → EllipticTateModule.Tate M W e ρ →
  ∃ π : Cusp M (Fin 2), IsAttachedToUnitaryCuspForm False M ι 1 (fun _ => ({0, 1} : Multiset ℤ)) (EllipticTateModule.du ρ) π ∧ IsSphericalOverP p π

def EllipticBigImage₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → IsCurveWithJPolesAt p M U W → EllipticTateModule.Tate M W e ρ →
  HasBigAdjointImage M (EllipticTateModule.du ρ)

def ENz : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → IsCurveWithJPolesAt p M U W → EllipticTateModule.Tate M W e ρ →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (InertiaImageInfinite M P (EllipticTateModule.du ρ) ↔ P ∈ U)

def EllipticPurityWeightOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → IsCurveWithJPolesAt p M U W → EllipticTateModule.Tate M W e ρ →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι M P (EllipticTateModule.du ρ) 1

def EllipticCrystallineOverP : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → IsCurveWithJPolesAt p M U W → EllipticTateModule.Tate M W e ρ →
  IsPotCrystallineWithWeights M (fun _ => ({0, 1} : Multiset ℤ)) (EllipticTateModule.du ρ)

theorem existsEllipticBlockOverCMField_of (hX : EllipticTateModule.T.TateModuleExistence) (hC : ExistsCurveWithJPoles) (hA : EllipticModularitySphericalOverP) (hB : EllipticBigImage₂) (hN : ENz) (hP : EllipticPurityWeightOne) (hR : EllipticCrystallineOverP) : ExistsEllipticBlockOverCMField := by
  intro p _ ι M _ U hM hU hne
  obtain ⟨W, hW⟩ := hC p M U hM hU hne
  obtain ⟨e, ρ, hρ⟩ := ((hX M W hW.ovr).2.2.2.2 p).1
  obtain ⟨π, ha, hs⟩ := hA p ι M U W e ρ hM hU hne hW hρ
  exact ⟨EllipticTateModule.du ρ, π, ⟨ha, hB p M U W e ρ hM hU hne hW hρ, hN p M U W e ρ hM hU hne hW hρ, hs,
    hP p ι M U W e ρ hM hU hne hW hρ, hR p M U W e ρ hM hU hne hW hρ⟩⟩

end CurveWithPrescribedPoles
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace AdjointUnipotentIrreducibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def EllipticStronglyIrreducible : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → CurveWithPrescribedPoles.IsCurveWithJPolesAt p M U W →
  EllipticTateModule.Tate M W e ρ → StrIrr M (EllipticTateModule.du ρ)

def AdU : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup G) (r : Rep 2 (Ql p)), IsHom H r → Irr H r →
  (∃ u ∈ H, (r u).val ≠ 1 ∧ ((r u).val - 1) ^ 2 = 0) → AdIrr H r

end AdjointUnipotentIrreducibility
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace TateModuleNonzeroMonodromy

theorem gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem curve_definedOver_mono {k K : Fld} {W : WeierstrassCurve Qb} (h : EllipticTateModule.IsEllipticCurveOver k W) (hk : k ≤ K)
    (fd : FiniteDimensional ℚ K) : EllipticTateModule.IsEllipticCurveOver K W :=
  ⟨fd, hk h.a₁, hk h.a₂, hk h.a₃, hk h.a₄, hk h.a₆, h.ne⟩

theorem tate_mono {l : ℕ} [Fact l.Prime] {k K : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W}
    {ρ : Rep 2 ℤ_[l]} (h : EllipticTateModule.Tate k W e ρ) (hk : k ≤ K) : EllipticTateModule.Tate K W e ρ :=
  ⟨h.1, fun g hg => h.2 g (gal_anti hk hg)⟩

theorem padicInt_embedding_injective (l : ℕ) [Fact l.Prime] : Function.Injective (EllipticTateModule.zO l) := by
  intro a b h
  have h1 : algebraMap ℚ_[l] (Ql l) (a : ℚ_[l]) = algebraMap ℚ_[l] (Ql l) (b : ℚ_[l]) := congrArg Subtype.val h
  exact Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective h1)

theorem du_eq_one_iff {l : ℕ} [Fact l.Prime] (ρ : Rep 2 ℤ_[l]) (g : G) : EllipticTateModule.du ρ g = 1 ↔ ρ g = 1 := by
  constructor
  · intro h
    have h2 : ((ρ g)⁻¹).val = 1 := by
      ext i j
      have t := congrArg (fun X : GL (Fin 2) (Ol l) => X.val j i) h
      change EllipticTateModule.zO l (((ρ g)⁻¹).val i j) = (1 : Matrix (Fin 2) (Fin 2) (Ol l)) j i at t
      have t2 : (1 : Matrix (Fin 2) (Fin 2) (Ol l)) j i = EllipticTateModule.zO l ((1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j) := by
        rw [Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg (Ne.symm hij), if_neg hij, map_zero]
      rw [t2] at t
      exact padicInt_embedding_injective l t
    exact inv_eq_one.1 (Units.ext h2)
  · intro h
    ext i j
    simp [EllipticTateModule.du, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

def cM (M : Fld) (W : WeierstrassCurve Qb) (h : EllipticTateModule.IsEllipticCurveOver M W) : WeierstrassCurve M :=
  ⟨⟨W.a₁, h.a₁⟩, ⟨W.a₂, h.a₂⟩, ⟨W.a₃, h.a₃⟩, ⟨W.a₄, h.a₄⟩, ⟨W.a₆, h.a₆⟩⟩

theorem cM_map (M : Fld) (W : WeierstrassCurve Qb) (h : EllipticTateModule.IsEllipticCurveOver M W) :
    (cM M W h).map (algebraMap M Qb) = W := rfl

theorem cM_ell (M : Fld) (W : WeierstrassCurve Qb) (h : EllipticTateModule.IsEllipticCurveOver M W) : (cM M W h).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 fun h0 => h.ne ?_⟩
  rw [← cM_map M W h, WeierstrassCurve.map_Δ, h0, map_zero]

theorem jInvariant_integral_of_under {k : Fld} [NumberField k] (W : WeierstrassCurve k) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k))
    (hj : TotallyRealModularity.IsJIntegralAt₂ W v) {P : Ideal Zb} (hv : P.under (𝓞 k) = v.asIdeal) :
    TotallyRealModularity.IsJIntegralAt (W.map (algebraMap k Qb)) P := by
  intro O hO
  obtain ⟨n, d, e⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := k) v _ hj
  have hd : algebraMap (𝓞 k) Zb d ∉ P := fun h => d.2 (by
    have t : (d : 𝓞 k) ∈ P.under (𝓞 k) := h
    rw [hv] at t; exact t)
  have v1 : O.valuation ((algebraMap (𝓞 k) Zb d : Zb) : Qb) = 1 := le_antisymm
    ((O.valuation_le_one_iff _).2 (hO _).1) (not_lt.1 fun h => hd ((hO _).2.2 h))
  have c : ((algebraMap (𝓞 k) Zb (d : 𝓞 k) : Zb) : Qb) = algebraMap k Qb (algebraMap (𝓞 k) k d) := rfl
  have c' : ((algebraMap (𝓞 k) Zb n : Zb) : Qb) = algebraMap k Qb (algebraMap (𝓞 k) k n) := rfl
  have e2 := congrArg (algebraMap k Qb) e
  rw [map_mul, ← c, ← c'] at e2
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, ← map_pow, ← map_div₀, ← O.valuation_le_one_iff]
  have e3 := congrArg O.valuation e2
  rw [map_mul, v1, mul_one] at e3
  rw [e3]
  exact (O.valuation_le_one_iff _).2 (hO _).1

theorem not_jInt_of_not_jIntP {M : Fld} [NumberField M] {W : WeierstrassCurve Qb} (h : EllipticTateModule.IsEllipticCurveOver M W) {P : Ideal Zb}
    (hP : P.IsMaximal) (hj : ¬ TotallyRealModularity.IsJIntegralAt W P) : ¬ TotallyRealModularity.IsJIntegralAt₂ (cM M W h) (TotallyRealModularity.pl M P hP) :=
  fun t => hj (jInvariant_integral_of_under (cM M W h) _ t rfl)

theorem exists_goodAt_of_jInvariant_integral (pG : TotallyRealModularity.PotentiallyGoodReduction) {M : Fld} {W : WeierstrassCurve Qb} (h : EllipticTateModule.IsEllipticCurveOver M W) {P : Ideal Zb}
    (hP : P.IsMaximal) (hj : TotallyRealModularity.IsJIntegralAt W P) : ∃ K : Fld, M ≤ K ∧ FiniteDimensional ℚ K ∧ ∃ a, EllipticTateModule.GoodAt K W P a := by
  obtain ⟨N, hN, -, hg⟩ := pG M W P h hP hj
  have := h.fd
  refine ⟨M ⊔ N, le_sup_left, inferInstance, hg _ le_sup_left inferInstance ?_⟩
  exact le_trans inf_le_right (gal_anti le_sup_right)

theorem nz_of_mul (mZ : TotallyRealModularity.TateModuleNonIntegralJ) {p : ℕ} [Fact p.Prime] {M : Fld} [NumberField M] {W : WeierstrassCurve Qb}
    {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} (h : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) {P : Ideal Zb}
    (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hj : ¬ TotallyRealModularity.IsJIntegralAt W P) : DeRhamReciprocity.F.InertiaImageInfinite M P (EllipticTateModule.du ρ) := by
  haveI := cM_ell M W h
  obtain ⟨δ, -, -, -, -, hl⟩ := mZ M (cM M W h) P hP (not_jInt_of_not_jIntP h hP hj)
  obtain ⟨-, hK⟩ := hl p e ρ hp hρ
  intro N hN
  have := h.fd
  obtain ⟨g, hg, hne⟩ := hK (M ⊔ N) le_sup_left inferInstance
  have hg' := Subgroup.mem_inf.1 hg
  exact ⟨g, Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hg'.1, gal_anti le_sup_left hg'.2⟩,
    gal_anti le_sup_right hg'.2⟩, fun t => hne ((du_eq_one_iff ρ g).1 t)⟩

theorem not_nz (pG : TotallyRealModularity.PotentiallyGoodReduction) (tG : EllipticTateModule.T.TateModuleGoodReduction) {p : ℕ} [Fact p.Prime] {M : Fld} {W : WeierstrassCurve Qb}
    {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} (h : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) {P : Ideal Zb}
    (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hj : TotallyRealModularity.IsJIntegralAt W P) : ¬ DeRhamReciprocity.F.InertiaImageInfinite M P (EllipticTateModule.du ρ) := by
  intro hN
  obtain ⟨K, hMK, hK, a, ha⟩ := exists_goodAt_of_jInvariant_integral pG h hP hj
  have hu := (tG p K W e ρ P a (curve_definedOver_mono h hMK hK) (tate_mono hρ hMK) hP ha hp).1
  obtain ⟨g, hg, hne⟩ := hN K hK
  have hg' := Subgroup.mem_inf.1 hg
  exact hne ((du_eq_one_iff ρ g).2 (hu g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg'.1).1, hg'.2⟩)))

theorem eNz_of (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (pG : TotallyRealModularity.PotentiallyGoodReduction) (tG : EllipticTateModule.T.TateModuleGoodReduction) : CurveWithPrescribedPoles.ENz := by
  intro p _ M _ U _ _ _ W e ρ hW hρ P hP hp
  constructor
  · intro hN
    by_contra hU
    exact not_nz pG tG hW.ovr hρ hP hp (by_contra fun t => hU ((hW.mul P hP hp).1 t)) hN
  · intro hU
    exact nz_of_mul mZ hW.ovr hρ hP hp fun t => ((hW.mul P hP hp).2 hU) t

end TateModuleNonzeroMonodromy
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
namespace DualTateModuleCharpoly

def curveCondition {M : Fld} {W : WeierstrassCurve Qb} (h : EllipticTateModule.IsEllipticCurveOver M W) : WeierstrassCurve M :=
  { a₁ := ⟨W.a₁, h.a₁⟩, a₂ := ⟨W.a₂, h.a₂⟩, a₃ := ⟨W.a₃, h.a₃⟩, a₄ := ⟨W.a₄, h.a₄⟩, a₆ := ⟨W.a₆, h.a₆⟩ }

theorem crv_map_algebraMap {M : Fld} {W : WeierstrassCurve Qb} (h : EllipticTateModule.IsEllipticCurveOver M W) : (curveCondition h).map (algebraMap M Qb) = W := by
  cases W; rfl

theorem crv_discriminant_ne_zero {M : Fld} {W : WeierstrassCurve Qb} (h : EllipticTateModule.IsEllipticCurveOver M W) : (curveCondition h).Δ ≠ 0 := by
  intro h0
  apply h.ne
  rw [← crv_map_algebraMap h, WeierstrassCurve.map_Δ, h0, map_zero]

theorem hom_one {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  exact (mul_left_cancel (a := r 1) (b := 1) (c := r 1) (by rw [mul_one, ← this, mul_one])).symm

theorem hom_inv {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h _ (H.inv_mem hg) _ hg, inv_mul_cancel, hom_one h]

theorem charpoly_frobenius_dual_tateModule {l : ℕ} [Fact l.Prime] {M : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[l]}
    {P : Ideal Zb} {a : ℤ} {f : G} (hX : EllipticTateModule.T.TateModuleExistence) (hT : EllipticTateModule.T.TateModuleGoodReduction) (hW : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ)
    (hP : P.IsMaximal) (hg : EllipticTateModule.GoodAt M W P a) (hl : (l : Zb) ∉ P) (hf : IsFrob M P f) :
    (gen (EllipticTateModule.du ρ) f⁻¹).val.charpoly = X ^ 2 - C (a : Ql l) * X + C ((EllipticTateModule.normOfPlaceUnder M P : ℕ) : Ql l) := by
  obtain ⟨hom, -⟩ := ((hX M W hW).2.2.2.2 l).2 e ρ hρ
  obtain ⟨htr, hdet, -⟩ := (hT l M W e ρ P a hW hρ hP hg hl).2 f hf
  have hi : ρ f⁻¹ = (ρ f)⁻¹ := hom_inv hom hf.1
  set φ : ℤ_[l] →+* Ql l := (algebraMap (Ol l) (Ql l)).comp (EllipticTateModule.zO l) with hφ
  have hm : (gen (EllipticTateModule.du ρ) f⁻¹).val = ((ρ f).val.map φ)ᵀ := by
    ext i j
    simp [gen, EllipticTateModule.du, hi, Matrix.GeneralLinearGroup.map, hφ]
  rw [hm, Matrix.charpoly_transpose, Matrix.charpoly_map, Matrix.charpoly_fin_two, htr, hdet]
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

theorem satakePair_polynomial_eq {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (q : ℕ) (a : ℤ) {α β : ℂ} (ab : α * β = 1)
    (tr : ((Real.sqrt q : ℝ) : ℂ) * (α + β) = a) :
    ((({α, β} : Multiset ℂ).map fun z => X - C (((Real.sqrt q : ℝ) : ℂ) ^ (1 : ℤ) * z)).prod).map ι.symm.toRingHom =
      X ^ 2 - C (a : Ql l) * X + C ((q : ℕ) : Ql l) := by
  have hs : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; simp
  have e : (({α, β} : Multiset ℂ).map fun z => X - C (((Real.sqrt q : ℝ) : ℂ) ^ (1 : ℤ) * z)).prod =
      X ^ 2 - C (a : ℂ) * X + C (q : ℂ) := by
    simp only [zpow_one, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    rw [← tr, ← hs]
    have : (C (((Real.sqrt q : ℝ) : ℂ) ^ 2) : ℂ[X]) = C (((Real.sqrt q : ℝ) : ℂ) * α) * C (((Real.sqrt q : ℝ) : ℂ) * β) := by
      rw [← C_mul]; congr 1; linear_combination (-(((Real.sqrt q : ℝ) : ℂ) ^ 2)) * ab
    rw [this]; simp only [C_mul, C_add, mul_add]; ring
  rw [e]
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

end DualTateModuleCharpoly
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
namespace DualTateModuleGoodPlaces

theorem matches_dual_tateModule_of_satakePairs {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {M : Fld} {W : WeierstrassCurve Qb}
    {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} (A : RegularReciprocity.W0.I M) (hX : EllipticTateModule.T.TateModuleExistence) (hT : EllipticTateModule.T.TateModuleGoodReduction) (hG : EllipticTateModule.T.GoodReductionBasics)
    (hW : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ)
    (hA : ∀ (P : Ideal Zb) (a : ℤ), P.IsMaximal → (p : Zb) ∉ P → EllipticTateModule.GoodAt M W P a → ∃ α β : ℂ,
      RegularReciprocity.World.satI A P = {α, β} ∧ α * β = 1 ∧ ((Real.sqrt (EllipticTateModule.normOfPlaceUnder M P) : ℝ) : ℂ) * (α + β) = a) :
    RegularReciprocity.World.FrobeniusSatakeMatch ι A 1 (gen (EllipticTateModule.du ρ)) := by
  obtain ⟨B, hB⟩ := (hG M W hW).1
  refine ⟨insert p B, fun P hP hoff f hf => ?_⟩
  have hpP : (p : Zb) ∉ P := hoff p (Finset.mem_insert_self _ _) Fact.out
  obtain ⟨a, ha⟩ := hB P hP (fun q hq => hoff q (Finset.mem_insert_of_mem hq))
  obtain ⟨α, β, hs, ab, tr⟩ := hA P a hP hpP ha
  rw [hs, DualTateModuleCharpoly.charpoly_frobenius_dual_tateModule hX hT hW hρ hP ha hpP hf]
  exact (DualTateModuleCharpoly.satakePair_polynomial_eq ι _ a ab tr).symm

theorem isRep_and_unramified_ae_dual_tateModule {p : ℕ} [Fact p.Prime] {M : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W}
    {ρ : Rep 2 ℤ_[p]} (hX : EllipticTateModule.T.TateModuleExistence) (hT : EllipticTateModule.T.TateModuleGoodReduction) (hG : EllipticTateModule.T.GoodReductionBasics) (hW : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) :
    IsRep (Gal M) (EllipticTateModule.du ρ) ∧ AutomorphyLifting.UnrAe M (EllipticTateModule.du ρ) := by
  refine ⟨(((hX M W hW).2.2.2.2 p).2 e ρ hρ).2.1, ?_⟩
  obtain ⟨B, hB⟩ := (hG M W hW).1
  refine ⟨insert p B, fun P hP hoff g hg => ?_⟩
  have hpP : (p : Zb) ∉ P := hoff p (Finset.mem_insert_self _ _) Fact.out
  obtain ⟨a, ha⟩ := hB P hP (fun q hq => hoff q (Finset.mem_insert_of_mem hq))
  have h1 : ρ g = 1 := (hT p M W e ρ P a hW hρ hP ha hpP).1 g hg
  ext i j
  simp [EllipticTateModule.du, h1, Matrix.GeneralLinearGroup.map]

theorem mem_iff_mem_placeBelow {M : Fld} [NumberField M] (P : Ideal Zb) (hP : P.IsMaximal) (x : 𝓞 M) (z : Zb)
    (hz : (z : Qb) = algebraMap M Qb x) : z ∈ P ↔ x ∈ (TotallyRealModularity.pl M P hP).asIdeal := by
  have e : z = algebraMap (𝓞 M) Zb x := RingOfIntegers.ext hz
  rw [e]; rfl

theorem goodAt_trace_and_residueCard_eq (hB : EllipticTateModule.T.MinimalModelComparison) (hG : EllipticTateModule.T.GoodReductionBasics) {M : Fld} [NumberField M] {W : WeierstrassCurve Qb} (hW : EllipticTateModule.IsEllipticCurveOver M W)
    (P : Ideal Zb) (hP : P.IsMaximal) (a : ℤ) (ha : EllipticTateModule.GoodAt M W P a) :
    TotallyRealModularity.Good (DualTateModuleCharpoly.curveCondition hW) (TotallyRealModularity.pl M P hP) ∧ TotallyRealModularity.a (DualTateModuleCharpoly.curveCondition hW) (TotallyRealModularity.pl M P hP) = a ∧
      EllipticTateModule.normOfPlaceUnder M P = TotallyRealModularity.q (TotallyRealModularity.pl M P hP) := by
  have h := hB M (algebraMap M Qb) M (DualTateModuleCharpoly.curveCondition hW) (TotallyRealModularity.pl M P hP) P
    (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩) (DualTateModuleCharpoly.crv_discriminant_ne_zero hW) hP (mem_iff_mem_placeBelow P hP)
  rw [DualTateModuleCharpoly.crv_map_algebraMap hW] at h
  obtain ⟨-, hq, h1, h2⟩ := h
  have hg := h2 a ha
  exact ⟨hg, (((hG M W hW).2 P _ hP (h1 hg)).1 a ha), hq⟩

end DualTateModuleGoodPlaces
end DeRhamReciprocity.N
end
end
