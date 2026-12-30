import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
section

open scoped Matrix Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace DualBlockOrthogonality
open OrbitCosetFiniteness BlockPropertyStatements

section
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem gal_le_gal_kp (L : Fld) : Gal L ≤ Gal (kp L) := IntermediateField.fixingSubgroup_antitone inf_le_left

theorem block_mul_transpose_eq_smul_one {pol : Prop} {L : Fld} {a : G → Ql l} {r' : G → BlockMatrix₃ m (Ql l)} {R' S' : Rep m (Ol l)}
    (hp : pol) (hg : IsBlockInducedHom pol L (Gal (kp L)) a r') (hE : Ext L r' R')
    (hB : ∀ g ∈ Gal L, (r' g).toBlocks₂₂ = (gen S' g).val) :
    ∀ g ∈ Gal L, (gen R' g).val * (gen S' g).valᵀ = a g • 1 := by
  intro g hgL
  have e := hg.orth hp g (gal_le_gal_kp L hgL)
  have ev := hg.ev g (gal_le_gal_kp L hgL) hgL
  rw [← Matrix.fromBlocks_toBlocks (r' g), ev.1, ev.2, hE g hgL, hB g hgL] at e
  unfold SplitSymmetricForm at e
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] at e
  have := (Matrix.fromBlocks_inj.1 e).2.1
  simpa using this

end

section
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem one_le (i j : Fin m) : ‖(1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem ent_le {D : Matrix (Fin m) (Fin m) (Ql l)} {c : ℝ} (hc : c ≤ 1) (hD : ∀ i j, ‖(D - 1) i j‖ ≤ c)
    (i j : Fin m) : ‖D i j‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max ((D - 1) i j) ((1 : Matrix (Fin m) (Fin m) (Ql l)) i j)
  rw [Matrix.sub_apply, sub_add_cancel] at this
  exact this.trans (max_le ((hD i j).trans hc) (one_le i j))

theorem aBound {A D : Matrix (Fin m) (Fin m) (Ql l)} {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1)
    (hA : ∀ i j, ‖(A - 1) i j‖ ≤ c) (hD : ∀ i j, ‖(D - 1) i j‖ ≤ c) (i : Fin m) :
    ‖(A * Dᵀ) i i - 1‖ ≤ c := by
  have key : (A * Dᵀ) i i - 1 = ∑ k, ((A - 1) i k * D i k +
      (1 : Matrix (Fin m) (Fin m) (Ql l)) i k * (D - 1) i k) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, sub_mul, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [Matrix.one_apply]
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ => ?_
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul (hA i k) (ent_le hc hD i k) (norm_nonneg _) h0).trans (by simp)
  · rw [norm_mul]
    exact (mul_le_mul (one_le i k) (hD i k) (norm_nonneg _) zero_le_one).trans (by simp)

end

section
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem genMul {H : Subgroup G} {R' : Rep m (Ol l)} (hR : IsRep H R') {g g' : G} (hg : g ∈ H) (hg' : g' ∈ H) :
    (gen R' (g * g')).val = (gen R' g).val * (gen R' g').val := by
  simp only [gen, hR.1 g hg g' hg', map_mul, Units.val_mul]

theorem genOne {H : Subgroup G} {R' : Rep m (Ol l)} (hR : IsRep H R') : (gen R' 1).val = 1 := by
  have h := hR.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  have h2 : R' 1 = 1 := by
    have := congrArg (fun y => (R' 1)⁻¹ * y) h
    simpa using this.symm
  simp [gen, h2]

variable {pol : Prop} {L : Fld} {a : G → Ql l} {r' : G → BlockMatrix₃ m (Ql l)} {R' S' : Rep m (Ol l)}

theorem aMul (hm : 0 < m) (hp : pol) (hg : IsBlockInducedHom pol L (Gal (kp L)) a r') (hE : Ext L r' R')
    (hB : ∀ g ∈ Gal L, (r' g).toBlocks₂₂ = (gen S' g).val) (hR' : IsRep (Gal L) R') (hS' : IsRep (Gal L) S')
    {g g' : G} (h1 : g ∈ Gal L) (h2 : g' ∈ Gal L) : a (g * g') = a g * a g' := by
  have e := block_mul_transpose_eq_smul_one hp hg hE hB (g * g') (mul_mem h1 h2)
  rw [genMul hR' h1 h2, genMul hS' h1 h2, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (gen R' g').val, block_mul_transpose_eq_smul_one hp hg hE hB g' h2, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, block_mul_transpose_eq_smul_one hp hg hE hB g h1, smul_smul] at e
  have := congrFun (congrFun e ⟨0, hm⟩) ⟨0, hm⟩
  simp at this
  rw [← this, mul_comm]

theorem aCont (hm : 0 < m) (hp : pol) (hg : IsBlockInducedHom pol L (Gal (kp L)) a r') (hE : Ext L r' R')
    (hB : ∀ g ∈ Gal L, (r' g).toBlocks₂₂ = (gen S' g).val) (hR' : IsRep (Gal L) R') (hS' : IsRep (Gal L) S')
    (ε : ℝ) (hε : 0 < ε) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal L, g ∈ Gal N → ‖a g - 1‖ < ε := by
  let i0 : Fin m := ⟨0, hm⟩
  let f : G → Ql l := fun g => ((gen R' g).val * (gen S' g).valᵀ) i0 i0
  have hf : ContinuousOn f (Gal L) := by
    simp only [f, Matrix.mul_apply, Matrix.transpose_apply]
    refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ ?_
    · exact ((continuous_apply k).comp (continuous_apply i0)).comp_continuousOn hR'.2
    · exact ((continuous_apply k).comp (continuous_apply i0)).comp_continuousOn hS'.2
  have h1 : f 1 = 1 := by simp [f, genOne hR', genOne hS']
  have hfa : ∀ g ∈ Gal L, f g = a g := fun g hgL => by
    simp only [f]; rw [block_mul_transpose_eq_smul_one hp hg hE hB g hgL]; simp
  have hU : f ⁻¹' Metric.ball 1 ε ∈ 𝓝[(Gal L : Set G)] 1 := by
    have := hf 1 (one_mem _) (Metric.ball_mem_nhds (f 1) hε)
    rwa [h1] at this
  obtain ⟨U, hU1, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨N, fN, hN⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU1
  refine ⟨N, fN, fun g hg hgN => ?_⟩
  have := hUs ⟨hN hgN, hg⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
  rwa [hfa g hg] at this

end

section
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem toBlocks11_sub_one_apply₂ (M : BlockMatrix₃ m (Ql l)) (i j : Fin m) : (M.toBlocks₁₁ - 1) i j = (M - 1) (Sum.inl i) (Sum.inl j) := by
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem toBlocks22_sub_one_apply₂ (M : BlockMatrix₃ m (Ql l)) (i j : Fin m) : (M.toBlocks₂₂ - 1) i j = (M - 1) (Sum.inr i) (Sum.inr j) := by
  simp [Matrix.toBlocks₂₂, Matrix.one_apply]

theorem yIdeal {A : Type} [CommRing A] (I : Ideal A) (X : Matrix (Fin m) (Fin m) A) (c : A)
    (hX : IsUnit X.det) (hXI : ∀ i j, (X - 1) i j ∈ I) (hc : c - 1 ∈ I) (i j : Fin m) :
    (c • (X⁻¹)ᵀ - 1) i j ∈ I := by
  have hinv : ∀ i j, (X⁻¹ - 1) i j ∈ I := by
    have e : X⁻¹ - 1 = X⁻¹ * (1 - X) := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hX]
    intro i j
    rw [e, Matrix.mul_apply]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ ?_
    rw [← neg_sub, Matrix.neg_apply]
    exact I.neg_mem (hXI k j)
  have e2 : (c • (X⁻¹)ᵀ - 1) i j = c * (X⁻¹ - 1) j i + (c - 1) * (1 : Matrix (Fin m) (Fin m) A) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  rw [e2]
  exact I.add_mem (I.mul_mem_left _ (hinv j i)) (I.mul_mem_right _ hc)

theorem mapInv {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : Matrix (Fin m) (Fin m) A)
    (hX : IsUnit X.det) : (X⁻¹).map f = (X.map f)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hX, Matrix.map_one f (map_zero f) (map_one f)]

theorem map_smul_inv_transpose {A : Type} [CommRing A] (f : A →+* Ql l) (X : Matrix (Fin m) (Fin m) A) (hX : IsUnit X.det)
    (c : A) : (c • (X⁻¹)ᵀ).map f = f c • ((X.map f)⁻¹)ᵀ := by
  rw [← mapInv f X hX, ← Matrix.transpose_map]
  ext i j
  simp [Matrix.map_apply]

theorem solveD {A D : Matrix (Fin m) (Fin m) (Ql l)} {s : Ql l} (hA : IsUnit A.det) (h : A * Dᵀ = s • 1) :
    D = s • (A⁻¹)ᵀ := by
  have e : Dᵀ = s • A⁻¹ := by
    calc Dᵀ = A⁻¹ * (A * Dᵀ) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
      _ = s • A⁻¹ := by rw [h, Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.transpose_transpose D, e, Matrix.transpose_smul]

theorem genDet (R : Rep m (Ol l)) (g : G) : IsUnit (gen R g).val.det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)

end

theorem dualBlock_holds : BlockPropertyStatements.DualInterpolatingBlock := by
  intro l _ m pol L L' a r r' R R' S S' c' E B' bt bt' P a₀ X hp fE hL hL' hLL' hm hc' hg hg' hER hER' hB
    hR hR' hS hS' hr'b ha₀ hX
  have hHL : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, g ∈ Gal L := fun g h => IntermediateField.fixingSubgroup_antitone hLL' h.2
  have hHk : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, g ∈ Gal (kp L') := fun g h => gal_le_gal_kp L' h.2
  have hXdet : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, IsUnit (X g).det := fun g h =>
    (Matrix.isUnit_iff_isUnit_det _).1 (hX.2.1 g h)
  have hB2 : ∀ g ∈ Gal L, (r' g).toBlocks₂₂ = (gen S' g).val := fun g h => (hB g h).2
  have hB1 : ∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val := fun g h => (hB g h).1
  have hlc : ‖(l : Ql l)‖ ^ c' < 1 := pow_lt_one₀ (norm_nonneg _) LocalLiftingRing.norm_l hc'.ne'
  have ha1 : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, ‖a g - 1‖ ≤ ‖(l : Ql l)‖ ^ c' := by
    intro g hgH
    have hgL := hHL g hgH
    have e := block_mul_transpose_eq_smul_one hp hg' hER' hB2 g hgL
    have := aBound (A := (gen R' g).val) (D := (gen S' g).val) (pow_nonneg (norm_nonneg _) _) hlc.le
      (fun i j => by rw [← hER' g hgL, toBlocks11_sub_one_apply₂]; exact (hr'b g hgH _ _).1)
      (fun i j => by rw [← hB2 g hgL, toBlocks22_sub_one_apply₂]; exact (hr'b g hgH _ _).1) ⟨0, hm⟩
    rw [e] at this
    simpa using this
  have ha₀' : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, ((a₀ g : OE E) : Ql l) = a g := fun g h => ha₀ g (hHk g h)
  have hdiv : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, ((l : OE E) ^ c') ∣ (a₀ g - 1) := fun g h =>
    LocalLiftingRing.dvd_of_norm (by push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne)
      (by push_cast; rw [ha₀' g h, norm_pow]; exact ha1 g h)
  have hunit : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, IsUnit (a₀ g) := by
    intro g h
    rw [LocalLiftingRing.unit_iff]
    intro hlt
    have h0 := IsUltrametricDist.norm_add_le_max ((a₀ g : OE E) : Ql l) (1 - ((a₀ g : OE E) : Ql l))
    have h2 : ‖1 - ((a₀ g : OE E) : Ql l)‖ < 1 := by
      rw [norm_sub_rev, ha₀' g h]; exact (ha1 g h).trans_lt hlc
    rw [add_sub_cancel, norm_one] at h0
    exact absurd (h0.trans_lt (max_lt hlt h2)) (lt_irrefl 1)
  refine ⟨fun g => algebraMap (OE E) B'.R (a₀ g) • ((X g)⁻¹)ᵀ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g h₁ g' h₂
    have hm' : a₀ (g * g') = a₀ g * a₀ g' := Subtype.ext (by
      push_cast
      rw [ha₀' _ (mul_mem h₁ h₂), ha₀' g h₁, ha₀' g' h₂]
      exact aMul hm hp hg' hER' hB2 hR' hS' (hHL g h₁) (hHL g' h₂))
    simp only
    rw [hX.1 g h₁ g' h₂, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hm', map_mul]
  · intro g h
    dsimp only
    rw [Matrix.smul_eq_diagonal_mul]
    refine (Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => (hunit g h).map (algebraMap (OE E) B'.R))).mul ?_
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det _ (hXdet g h)
  · intro K
    obtain ⟨N₁, f1, h1⟩ := hX.2.2.1 K
    obtain ⟨ϖ, hϖ0, hϖ1, -⟩ := LocalLiftingRing.unif fE
    obtain ⟨N₂, f2, h2⟩ := aCont hm hp hg' hER' hB2 hR' hS' (‖(ϖ : Ql l)‖ ^ K)
      (pow_pos (norm_pos_iff.2 hϖ0) K)
    refine ⟨N₁ ⊔ N₂, IntermediateField.finiteDimensional_sup N₁ N₂, fun g hgH hgN i j => ?_⟩
    refine yIdeal _ (X g) _ (hXdet g hgH)
      (h1 g hgH (IntermediateField.fixingSubgroup_antitone le_sup_left hgN)) ?_ i j
    obtain ⟨u, hu⟩ := LocalLiftingRing.dvd_of_norm (a := ϖ ^ K) (b := a₀ g - 1) (by push_cast; exact pow_ne_zero _ hϖ0)
      (by push_cast; rw [ha₀' g hgH, norm_pow]
          exact (h2 g (hHL g hgH) (IntermediateField.fixingSubgroup_antitone le_sup_right hgN)).le)
    rw [← map_one (algebraMap (OE E) B'.R), ← map_sub, hu, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (B'.lam ϖ hϖ1) K)
  · intro g h
    have hgL := hHL g h
    let f : B'.R →+* Ql l := (algebraMap (OE E) (Ql l)).comp (bt : B'.R →+* OE E)
    let f' : B'.R →+* Ql l := (algebraMap (OE E) (Ql l)).comp (bt' : B'.R →+* OE E)
    have hf : (fun y => ((bt y : OE E) : Ql l)) = ⇑f := rfl
    have hf' : (fun y => ((bt' y : OE E) : Ql l)) = ⇑f' := rfl
    have hfa : f (algebraMap (OE E) B'.R (a₀ g)) = a g := by
      simp only [f, RingHom.comp_apply]; rw [AlgHom.coe_toRingHom, AlgHom.commutes]; exact ha₀' g h
    have hfa' : f' (algebraMap (OE E) B'.R (a₀ g)) = a g := by
      simp only [f', RingHom.comp_apply]; rw [AlgHom.coe_toRingHom, AlgHom.commutes]; exact ha₀' g h
    have i1 := (hX.2.2.2.1 g h).1
    have i2 := (hX.2.2.2.1 g h).2
    rw [hf] at i1 ⊢
    rw [hf'] at i2 ⊢
    dsimp only at i1 i2 ⊢
    constructor
    · rw [map_smul_inv_transpose f _ (hXdet g h), hfa, i1, hB2 g hgL]
      exact (solveD (genDet R' g) (block_mul_transpose_eq_smul_one hp hg' hER' hB2 g hgL)).symm
    · rw [map_smul_inv_transpose f' _ (hXdet g h), hfa', i2, hB1 g hgL]
      exact (solveD (genDet R g) (block_mul_transpose_eq_smul_one hp hg hER hB1 g hgL)).symm
  · intro g h i j
    refine yIdeal _ (X g) _ (hXdet g h) (hX.2.2.2.2 g h) ?_ i j
    obtain ⟨u, hu⟩ := hdiv g h
    rw [← map_one (algebraMap (OE E) B'.R), ← map_sub, hu, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · intro g h
    simp only
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_nonsing_inv _ (hXdet g h)]

end DualBlockOrthogonality
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace GenericAtPFamily

theorem famS_holds : OrbitBlockFamilies :=
  OrbitCosetFiniteness.orbitBlockFamilies_of OrbitFinitenessProof.orbFin_holds CosetFinitenessProof.cosFin_holds GaloisClosureConjugation.existsConjugateField_holds GaloisClosureConjugation.galCl_holds ResidualNearness.congruentOneOnOpenSubgroup_holds
    GaloisClosureConjugation.existsCommonCoeffField_holds ChainStatements.pSer_holds (LocalStepOfBlocks.localFamilyAtConjugatePrime_of BlockPropertyStatements.existsInterpolatingBlock_holds DualBlockOrthogonality.dualBlock_holds)

end GenericAtPFamily
end FramedDeformation

end
section

noncomputable section
namespace FramedDeformation
namespace GenericAtPOfFamily

theorem atPGen_of_loc_fam (hLo : GenericAtPFamily.LocalIdealTangentBound) (hF : GenericAtPFamily.OrbitBlockFamilies) : FramedDeformation.T.AtPGen :=
  GenericAtPFamily.atPGen_of KernelBoundLargeness.kerLe LiftPushforwardPoints.ptEq KernelBoundLargeness.largeAll hLo hF

theorem atPGen_of_fam (hF : GenericAtPFamily.OrbitBlockFamilies) : FramedDeformation.T.AtPGen :=
  atPGen_of_loc_fam GenericAtPFamily.localIdealTangentBound_holds hF

end GenericAtPOfFamily

theorem atPGen_holds : FramedDeformation.T.AtPGen :=
  GenericAtPOfFamily.atPGen_of_fam GenericAtPFamily.famS_holds
end FramedDeformation

end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AcSt

def hty {l : ℕ} [Fact l.Prime] (m : ℕ) (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) : HodgeTateWeightFamily l :=
  Classical.epsilon (PadicHodge.D.dR m l k P σ)
def tt {l : ℕ} [Fact l.Prime] (m : ℕ) (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) : ℕ :=
  PerfectRingCohomology.dm m k P (hty m k P σ) - m ^ 2
def Adm (l : ℕ) (L' : Fld) {ι : Type} (P : ι → Ideal Zb) : Prop :=
  (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ Spl L' (P i)) ∧ (∀ i j, Same (kp L') (P i) (P j) → i = j) ∧
  ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P'

def LRes : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (L L' : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)),
  Fd L → FieldTower₃ L L' → Fd L' → P.IsMaximal → (l : Zb) ∈ P → IsRep (Gal L) σ → AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P σ →
  AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L' P σ ∧ PadicHodge.D.dR m l L' P σ (hty m L' P σ) ∧ ∀ j, Induces j P → (hty m L' P σ j).card = m
def InvBd : Prop := ∀ (m : ℕ) (M : Multiset ℤ), M.card = m →
  PerfectRingCohomology.inv M ≤ m * (m - 1) / 2 ∧ (m * (m - 1) / 2 ≤ PerfectRingCohomology.inv M → M.Nodup)
def TermBd : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) (h : HodgeTateWeightFamily l),
  LocalLiftingRing.At l k P → IsRep (loc k P) σ → PadicHodge.D.dR m l k P σ h → (∀ j, Induces j P → (h j).card = m) →
  PerfectRingCohomology.dm m k P h - m ^ 2 ≤ PerfectRingCohomology.deg l k P * (m * (m - 1) / 2) ∧
  (PerfectRingCohomology.deg l k P * (m * (m - 1) / 2) ≤ PerfectRingCohomology.dm m k P h - m ^ 2 → Regular m P h)
def DegSum : Prop := ∀ (l : ℕ) [Fact l.Prime] (L' : Fld) (ι : Type) [Fintype ι] (P : ι → Ideal Zb),
  Fd L' → Adm l L' P → ∑ i, PerfectRingCohomology.deg l L' (P i) ≤ Module.finrank ℚ (kp L')
def GalStep : Prop := ∀ (L L' : Fld) (s : G), Fd L → Fd L' → L ≤ L' → s ∈ Gal (kp L') → s ∈ Gal L → s ∈ Gal L'
def TrIn : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L' : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) (s : G),
  Fd L' → P.IsMaximal → (l : Zb) ∈ P → s ∈ Gal L' → IsRep (Gal L') σ →
  PadicHodge.D.dR m l L' P σ (hty m L' P σ) → PadicHodge.D.dR m l L' (s • P) σ (hty m L' (s • P) σ) →
  Regular m P (hty m L' P σ) → Regular m (s • P) (hty m L' (s • P) σ)
def TrOut : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L L' : Fld) (a : G → Ql l)
  (r' : G → BlockMatrix₃ m (Ql l)) (R' S' : Rep m (Ol l)) (P : Ideal Zb) (s : G),
  Fd L → Fd L' → L ≤ L' → IsBlockInducedHom pol L (Gal (kp L)) a r' → Ext L r' R' →
  (∀ g ∈ Gal L, (r' g).toBlocks₂₂ = (gen S' g).val) → IsRep (Gal L) R' → IsRep (Gal L) S' →
  P.IsMaximal → (l : Zb) ∈ P → s ∈ Gal (kp L') → s ∉ Gal L' →
  PadicHodge.D.dR m l L' P S' (hty m L' P S') → PadicHodge.D.dR m l L' (s • P) R' (hty m L' (s • P) R') →
  Regular m P (hty m L' P S') → Regular m (s • P) (hty m L' (s • P) R')
def TrPol : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L L' : Fld) (a : G → Ql l)
  (r' : G → BlockMatrix₃ m (Ql l)) (R' S' : Rep m (Ol l)) (P : Ideal Zb) (c : ℕ),
  Fd L → Fd L' → L ≤ L' → IsBlockInducedHom True L (Gal (kp L)) a r' → Ext L r' R' →
  (∀ g ∈ Gal L, (r' g).toBlocks₂₂ = (gen S' g).val) → IsRep (Gal L) R' → IsRep (Gal L) S' →
  (∀ g ∈ Gal L, a g * eps l g ^ c = 1) → P.IsMaximal → (l : Zb) ∈ P →
  PadicHodge.D.dR m l L' P R' (hty m L' P R') →
  PadicHodge.D.dR m l L' P S' (hty m L' P S') ∧ (Regular m P (hty m L' P R') → Regular m P (hty m L' P S'))

end FramedDeformation.AcSt
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation.AcSt

noncomputable section
namespace FramedDeformation.AcAs
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def sm (m : ℕ) (pol : Prop) (L' : Fld) (R' S' : Rep m (Ol l)) {ι : Type} [Fintype ι]
    (P : ι → Ideal Zb) : ℕ := ∑ i, (tt m L' (P i) R' + if pol then 0 else tt m L' (P i) S')
def sums (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L' : Fld) (R' S' : Rep m (Ol l)) : Set ℕ :=
  {n | ∃ (ι : Type) (_i : Fintype ι) (P : ι → Ideal Zb), Adm l L' P ∧ n = sm m pol L' R' S' P}

lemma two_half (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)

lemma loc_facts (hR : LRes) (hT : TermBd) {lo hi : ℤ} {L L' : Fld} {P : Ideal Zb} {σ : Rep m (Ol l)}
    (hL : Fd L) (tw : FieldTower₃ L L') (hL' : Fd L') (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hσ : IsRep (Gal L) σ) (hb : AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P σ) :
    tt m L' P σ ≤ PerfectRingCohomology.deg l L' P * (m * (m - 1) / 2) ∧
    (PerfectRingCohomology.deg l L' P * (m * (m - 1) / 2) ≤ tt m L' P σ → Regular m P (hty m L' P σ)) := by
  obtain ⟨-, hd, hc⟩ := hR l m lo hi L L' P σ hL tw hL' hP hl hσ hb
  exact hT l m L' P σ _ ⟨hL'.1.fd, hP, hl⟩
    (hσ.mono (inf_le_right.trans (CharactersWithLocalConditions.Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ tw)))) hd hc

lemma term (hR : LRes) (hT : TermBd) {pol : Prop} {lo hi : ℤ} {L L' : Fld} {P : Ideal Zb}
    {R' S' : Rep m (Ol l)} (hL : Fd L) (tw : FieldTower₃ L L') (hL' : Fd L') (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hR' : IsRep (Gal L) R') (hS' : IsRep (Gal L) S') (hb : AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P R')
    (hb' : ¬ pol → AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P S') :
    (tt m L' P R' + if pol then 0 else tt m L' P S') ≤
      PerfectRingCohomology.deg l L' P * (if pol then m * (m - 1) / 2 else m * (m - 1)) ∧
    (PerfectRingCohomology.deg l L' P * (if pol then m * (m - 1) / 2 else m * (m - 1)) ≤
      (tt m L' P R' + if pol then 0 else tt m L' P S') →
      Regular m P (hty m L' P R') ∧ (¬ pol → Regular m P (hty m L' P S'))) := by
  obtain ⟨a1, b1⟩ := loc_facts hR hT hL tw hL' hP hl hR' hb
  by_cases hp : pol
  · simp only [if_pos hp, add_zero]
    exact ⟨a1, fun h => ⟨b1 h, fun h' => absurd hp h'⟩⟩
  · obtain ⟨a2, b2⟩ := loc_facts hR hT hL tw hL' hP hl hS' (hb' hp)
    simp only [if_neg hp]
    have e : PerfectRingCohomology.deg l L' P * (m * (m - 1)) =
        PerfectRingCohomology.deg l L' P * (m * (m - 1) / 2) + PerfectRingCohomology.deg l L' P * (m * (m - 1) / 2) := by
      conv_lhs => rw [← two_half m]
      ring
    rw [e]
    exact ⟨by omega, fun h => ⟨b1 (by omega), fun _ => b2 (by omega)⟩⟩

lemma bound (hR : LRes) (hT : TermBd) (hD : DegSum) {pol : Prop} {lo hi : ℤ} {L L' : Fld}
    {R' S' : Rep m (Ol l)} (hL : Fd L) (tw : FieldTower₃ L L') (hL' : Fd L') (hR' : IsRep (Gal L) R')
    (hS' : IsRep (Gal L) S') (hb : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P R' ∧ (¬ pol → AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P S'))
    {ι : Type} [Fintype ι] {P : ι → Ideal Zb} (hA : Adm l L' P) :
    sm m pol L' R' S' P ≤ Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ∧
    (Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ≤ sm m pol L' R' S' P →
      ∀ i, Regular m (P i) (hty m L' (P i) R') ∧ (¬ pol → Regular m (P i) (hty m L' (P i) S'))) := by
  unfold sm
  have ht := fun i => term (pol := pol) hR hT hL tw hL' (hA.1 i).1 (hA.1 i).2.1 hR' hS'
    (hb _ (hA.1 i).1 (hA.1 i).2.1).1 (hb _ (hA.1 i).1 (hA.1 i).2.1).2
  have h1 : (∑ i, (tt m L' (P i) R' + if pol then 0 else tt m L' (P i) S')) ≤
      ∑ i, PerfectRingCohomology.deg l L' (P i) * (if pol then m * (m - 1) / 2 else m * (m - 1)) :=
    Finset.sum_le_sum fun i _ => (ht i).1
  have h2 : (∑ i, PerfectRingCohomology.deg l L' (P i) * (if pol then m * (m - 1) / 2 else m * (m - 1))) ≤
      Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) := by
    rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (hD l L' ι P hL' hA)
  refine ⟨h1.trans h2, fun h i => (ht i).2 (le_of_eq ?_)⟩
  exact ((Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => (ht i).1).1
    (le_antisymm h1 (h2.trans h)) i (Finset.mem_univ i)).symm

lemma nodup_small {M : Multiset ℤ} (h : M.card ≤ 1) : M.Nodup := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · rw [Multiset.card_eq_zero.1 h]; exact Multiset.nodup_zero
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h; exact Multiset.nodup_singleton a

theorem crystallineLinks_of_termBd_of_degSum (h1 : FramedDeformation.T.AtPGen) (h2 : FramedDeformation.T.BoxLaw) (h3 : FramedDeformation.T.CrystallineFamilies) (hR : LRes) (hT : TermBd)
    (hD : DegSum) (hI : TrIn) (hO : TrOut) (hPo : TrPol) : FramedDeformation.T.CrystallineLinks := by
  intro l _ m pol L a r r' R R' S S' lo hi hL hm hspl hg hg' he he' hblk hRr hRr' hSr hSr' hred hlh hpc hbox
  obtain ⟨hInv, hTr, hCut, -, hTan⟩ := h2 l m lo hi hlh
  have hb : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P R' ∧ (¬ pol → AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P S') :=
    fun P hP hl => ⟨(hbox P hP hl).2.1, fun np => ((hbox P hP hl).2.2 np).2⟩
  have bdd : ∀ L', FieldTower₃ L L' → Fd L' → BddAbove (sums l m pol L' R' S') := fun L' tw hL' =>
    ⟨_, fun n ⟨ι, _i, P, hA, e⟩ => e ▸ (bound hR hT hD hL tw hL' hRr' hSr' hb hA).1⟩
  refine ⟨fun L' => sSup (sums l m pol L' R' S'), ?_, fun L' tw hL' => ⟨?_, fun hB => ?_⟩⟩
  · refine h1 l m pol L a r r' R R' S S' (crystallineBoxCondition l m lo hi) (fun L' P => tt m L' P R')
      (fun L' P => tt m L' P S') _ hL hm hg hg' he he' hblk hRr hRr' hSr hSr' hred hInv hTr hCut ?_ ?_ ?_
    · intro W _ P β hw
      refine h3 l m lo hi W L P _ _ hlh fun w => ?_
      obtain ⟨hP, hl, hβ⟩ := hw w
      have hat : LocalLiftingRing.At l L (P w) := ⟨hL.1.fd, hP, hl⟩
      have hloc : loc L (P w) ≤ Gal L := inf_le_right
      by_cases h : β w = true
      · simp only [if_pos h]
        exact ⟨hRr.mono hloc, (hbox _ hP hl).2.1, hat, hRr'.mono hloc, (hbox _ hP hl).1⟩
      · have np : ¬ pol := fun p => h (hβ p)
        simp only [if_neg h]
        exact ⟨hSr.mono hloc, ((hbox _ hP hl).2.2 np).2, hat, hSr'.mono hloc, ((hbox _ hP hl).2.2 np).1⟩
    · refine ⟨L, hL.1.fd, fun L' P tw hL' hP hl _ => ?_⟩
      have key : ∀ σ : Rep m (Ol l), IsRep (Gal L) σ → AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P σ →
          (crystallineBoxCondition l m lo hi).TanAt L' P σ (tt m L' P σ) := fun σ hσ hbσ => by
        obtain ⟨hb', hd, -⟩ := hR l m lo hi L L' P σ hL tw hL' hP hl hσ hbσ
        exact (hTan L' P σ _ hb' hd).2
      exact ⟨key R' hRr' (hbox P hP hl).2.1, fun np => key S' hSr' ((hbox P hP hl).2.2 np).2⟩
    · intro L' tw hL' ι _ P ha hb' hc
      exact le_csSup (bdd L' tw hL') ⟨ι, inferInstance, P, ⟨ha, hb', hc⟩, rfl⟩
  · exact csSup_le' fun n ⟨ι, _i, P, hA, e⟩ => e ▸ (bound hR hT hD hL tw hL' hRr' hSr' hb hA).1
  · beta_reduce at hB
    have le' : L ≤ L' := PolarisedDeformation.hu.le_of_fieldTower₂ tw
    have hRL : IsRep (Gal L') R' := hRr'.mono (CharactersWithLocalConditions.Gal_anti le')
    intro P' hP' hl'
    obtain ⟨-, hd', hc'⟩ := hR l m lo hi L L' P' R' hL tw hL' hP' hl' hRr' (hbox P' hP' hl').2.1
    refine ⟨_, hd', ?_⟩
    by_cases hm1 : m ≤ 1
    · exact fun j hj => ⟨nodup_small ((hc' j hj).trans_le hm1), hc' j hj⟩
    have hne : (sums l m pol L' R' S').Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      rw [hE, csSup_empty] at hB
      have h0 : 0 < Module.finrank ℚ (kp L') := by
        have := PolarisedDeformation.th2.finiteDimensional_kp₂ hL'.1.fd
        exact Module.finrank_pos
      have h2' : 0 < m * (m - 1) / 2 := by
        apply Nat.div_pos _ two_pos
        exact le_trans (by omega) (Nat.mul_le_mul (show 2 ≤ m by omega) (show 1 ≤ m - 1 by omega))
      have : 0 < Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) := by
        split_ifs
        · exact Nat.mul_pos h0 h2'
        · exact Nat.mul_pos h0 (by rw [← two_half m]; omega)
      exact absurd hB (by simp only [bot_eq_zero', nonpos_iff_eq_zero]; omega)
    obtain ⟨ι, _i, P, hA, e⟩ := Nat.sSup_mem hne (bdd L' tw hL')
    have hreg := (bound hR hT hD hL tw hL' hRr' hSr' hb hA).2 (e ▸ hB)
    obtain ⟨i, s, hs, rfl⟩ := hA.2.2 P' hP' hl'
    obtain ⟨hPi, hli, -⟩ := hA.1 i
    obtain ⟨-, hdi, -⟩ := hR l m lo hi L L' (P i) R' hL tw hL' hPi hli hRr' (hbox _ hPi hli).2.1
    by_cases hsL : s ∈ Gal L'
    · exact hI l m L' (P i) R' s hL' hPi hli hsL hRL hdi hd' (hreg i).1
    · have hS : PadicHodge.D.dR m l L' (P i) S' (hty m L' (P i) S') ∧ Regular m (P i) (hty m L' (P i) S') := by
        by_cases p : pol
        · obtain ⟨c, hc⟩ := hpc p
          have hgT : IsBlockInducedHom True L (Gal (kp L)) a r' := by rw [← eq_true p]; exact hg'
          obtain ⟨x, y⟩ := hPo l m L L' a r' R' S' (P i) c hL hL' le' hgT he'
            (fun g hg => (hblk g hg).2) hRr' hSr' hc hPi hli hdi
          exact ⟨x, y (hreg i).1⟩
        · exact ⟨(hR l m lo hi L L' (P i) S' hL tw hL' hPi hli hSr' ((hbox _ hPi hli).2.2 p).2).2.1,
            (hreg i).2 p⟩
      exact hO l m pol L L' a r' R' S' (P i) s hL hL' le' hg' he' (fun g hg => (hblk g hg).2) hRr' hSr'
        hPi hli hs hsL hS.1 hd' hS.2

end FramedDeformation.AcAs
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.AdmissibleRepresentatives

theorem adm_inj {l : ℕ} {L' : Fld} {ι : Type} {P : ι → Ideal Zb} (hA : FramedDeformation.AcSt.Adm l L' P) :
    Function.Injective P := fun i j e =>
  hA.2.1 i j ⟨1, one_mem _, by rw [one_smul, e]⟩

theorem adm_reps {l : ℕ} {L' : Fld} {ι : Type} [Fintype ι] {P : ι → Ideal Zb}
    (hA : FramedDeformation.AcSt.Adm l L' P) : GreenbergWilesCohomology.Reps (kp L') (Finset.univ.image P) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hS => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    exact (hA.1 i).1
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ'
    rw [hA.2.1 i j hS]

end FramedDeformation.AdmissibleRepresentatives

theorem FramedDeformation.AcSt.galStep_holds : FramedDeformation.AcSt.GalStep := fun _ _ _ hL hL' h hs1 hs2 =>
  PolarisedDeformation.hu.cm_key hL hL' h ⟨hs1, hs2⟩

theorem FramedDeformation.AcSt.degSum_holds : FramedDeformation.AcSt.DegSum := by
  intro l _ L' ι _ P hL' hA
  have hs : ∀ Q ∈ Finset.univ.image P, (l : Zb) ∈ Q → Spl L' Q := fun Q hQ _ => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    exact (hA.1 i).2.2
  refine le_trans (le_of_eq ?_) (PolarisedDeformation.th2.degSum (l := l) hL'.1.fd (FramedDeformation.AdmissibleRepresentatives.adm_reps hA) hs)
  rw [Finset.sum_filter, Finset.sum_image fun i _ j _ e => FramedDeformation.AdmissibleRepresentatives.adm_inj hA e]
  exact Finset.sum_congr rfl fun i _ => (if_pos (hA.1 i).2.1).symm

theorem FramedDeformation.AcSt.lRes_holds : FramedDeformation.AcSt.LRes := by
  intro l _ m lo hi L L' P σ hL hT hL' hP hl hσ hB
  have le : L ≤ L' := PolarisedDeformation.hu.le_of_fieldTower₂ hT
  have aL : LocalLiftingRing.At l L P := ⟨hL.1.fd, hP, hl⟩
  have aL' : LocalLiftingRing.At l L' P := ⟨hL'.1.fd, hP, hl⟩
  have hle : AutomorphyLiftingStatement.loc L' P ≤ AutomorphyLiftingStatement.loc L P := inf_le_inf_left _ (CharactersWithLocalConditions.Gal_anti le)
  have r := PadicHodge.laws'.res m l L L' P σ σ aL aL' hle (hσ.mono inf_le_right)
    (hσ.mono (hle.trans inf_le_right)) (Iso.refl _ _)
  obtain ⟨hc, M, hM, hb⟩ := hB
  have hM' := r.2 M hM
  have hd : PadicHodge.D.dR m l L' P σ (FramedDeformation.AcSt.hty m L' P σ) := Classical.epsilon_spec ⟨M, hM'⟩
  refine ⟨⟨r.1 hc, M, hM', hb⟩, hd, fun j hj => ?_⟩
  have hd' : PadicHodge.deRhamWithHodgeTateWeights m l L' P σ (FramedDeformation.AcSt.hty m L' P σ) := hd
  have x := hd'.2 j hj
  exact x.2.card (PadicHodge.W.isHodgeTateLocal_of_deRham x.1)

end
end
section

namespace FramedDeformation.InversionCountBound

theorem inv_cons (a : ℤ) (N : Multiset ℤ) : PerfectRingCohomology.inv (a ::ₘ N) =
    PerfectRingCohomology.inv N + ((N.filter fun b => a < b).card + (N.filter fun b => b < a).card) := by
  unfold PerfectRingCohomology.inv
  rw [Multiset.cons_product, Multiset.product_cons, Multiset.filter_add, Multiset.filter_add,
    Multiset.filter_map, Multiset.filter_map, Multiset.filter_cons]
  simp only [Multiset.card_add, Multiset.card_map]
  simp
  omega

theorem side_le (a : ℤ) (N : Multiset ℤ) :
    (N.filter fun b => a < b).card + (N.filter fun b => b < a).card =
      (N.filter fun b => b ≠ a).card := by
  rw [← Multiset.card_add, Multiset.filter_add_filter]
  have e1 : N.filter (fun b => a < b ∧ b < a) = 0 :=
    Multiset.filter_eq_nil.2 fun b _ h => (lt_asymm h.1 h.2)
  rw [e1, add_zero]
  congr 1
  exact Multiset.filter_congr fun b _ => by
    constructor
    · rintro (h | h) <;> omega
    · intro h; omega

theorem key (M : Multiset ℤ) : 2 * PerfectRingCohomology.inv M ≤ M.card * (M.card - 1) ∧
    (2 * PerfectRingCohomology.inv M = M.card * (M.card - 1) → M.Nodup) := by
  induction M using Multiset.induction_on with
  | empty => simp [PerfectRingCohomology.inv]
  | cons a N ih =>
    rw [inv_cons, side_le, Multiset.card_cons]
    obtain ⟨h1, h2⟩ := ih
    have hc : (N.filter fun b => b ≠ a).card ≤ N.card := Multiset.card_le_card (Multiset.filter_le _ _)
    have e : (N.card + 1) * (N.card + 1 - 1) = N.card * (N.card - 1) + 2 * N.card := by
      cases N.card with
      | zero => rfl
      | succ n => simp only [Nat.add_sub_cancel]; ring_nf
    rw [e]
    refine ⟨by omega, fun h => ?_⟩
    have q1 : 2 * PerfectRingCohomology.inv N = N.card * (N.card - 1) := by omega
    have q2 : (N.filter fun b => b ≠ a).card = N.card := by omega
    refine Multiset.nodup_cons.2 ⟨fun ha => ?_, h2 q1⟩
    rw [← Multiset.countP_eq_card_filter, Multiset.countP_eq_card] at q2
    exact q2 a ha rfl

theorem invBd : FramedDeformation.AcSt.InvBd := by
  intro m M hM
  obtain ⟨h1, h2⟩ := key M
  rw [hM] at h1 h2
  have ev : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  refine ⟨by omega, fun h => h2 (by omega)⟩

end FramedDeformation.InversionCountBound
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace FramedDeformation.TermBoundEmbedding

theorem emb_finite {l : ℕ} [Fact l.Prime] {k : Fld} (fk : FiniteDimensional ℚ k) (P : Ideal Zb) :
    (PerfectRingCohomology.Emb l k P).Finite := by
  have : Finite (k →+* Ql l) := Finite.of_equiv _ (RingHom.equivRatAlgHom (R := k) (S := Ql l)).symm
  exact Set.toFinite _

theorem ext_spec {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} {τ : k →+* Ql l}
    (hτ : τ ∈ PerfectRingCohomology.Emb l k P) : Induces (PerfectRingCohomology.ext k P τ) P ∧ ∀ a : k, PerfectRingCohomology.ext k P τ a = τ a :=
  Classical.epsilon_spec (p := fun j => Induces j P ∧ ∀ a : k, j a = τ a) hτ

theorem dm_sub_sq_eq_finsum {l : ℕ} [Fact l.Prime] (m : ℕ) (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily l) :
    PerfectRingCohomology.dm m k P h - m ^ 2 = ∑ᶠ τ ∈ PerfectRingCohomology.Emb l k P, PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) := by
  unfold PerfectRingCohomology.dm; omega

theorem termBd : FramedDeformation.AcSt.TermBd := by
  intro l _ m k P σ h hAt hR hdR hc
  have dep := PadicHodge.laws'.dep m l k P σ h hAt hR hdR
  have fin := emb_finite (l := l) hAt.1 P
  set b := m * (m - 1) / 2 with hb
  have hle : ∀ τ ∈ fin.toFinset, PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) ≤ b := fun τ hτ =>
    (FramedDeformation.InversionCountBound.invBd m _ (hc _ (ext_spec (fin.mem_toFinset.1 hτ)).1)).1
  have hsum : PerfectRingCohomology.dm m k P h - m ^ 2 = ∑ τ ∈ fin.toFinset, PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) := by
    rw [dm_sub_sq_eq_finsum, finsum_mem_eq_finite_toFinset_sum _ fin]
  have hdeg : PerfectRingCohomology.deg l k P = fin.toFinset.card := Set.ncard_eq_toFinset_card _ fin
  rw [hsum, hdeg]
  have up : ∑ τ ∈ fin.toFinset, PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) ≤ fin.toFinset.card * b := by
    simpa using Finset.sum_le_card_nsmul _ _ _ hle
  refine ⟨up, fun heq j hj => ⟨?_, hc j hj⟩⟩
  let τ : k →+* Ql l := j.comp (algebraMap k Qb)
  have hτ : τ ∈ PerfectRingCohomology.Emb l k P := ⟨j, hj, fun a => rfl⟩
  obtain ⟨e1, e2⟩ := ext_spec hτ
  have hj' : h (PerfectRingCohomology.ext k P τ) = h j := dep _ _ e1 hj fun a ha => e2 ⟨a, ha⟩
  rw [← hj']
  have eqb : PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) = b := by
    by_contra hne
    have lt : PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) < b := lt_of_le_of_ne (hle τ (fin.mem_toFinset.2 hτ)) hne
    have : ∑ τ ∈ fin.toFinset, PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) < ∑ _τ ∈ fin.toFinset, b :=
      Finset.sum_lt_sum hle ⟨τ, fin.mem_toFinset.2 hτ, lt⟩
    simp only [Finset.sum_const, smul_eq_mul] at this
    omega
  exact (FramedDeformation.InversionCountBound.invBd m _ (hc _ e1)).2 eqb.ge

end FramedDeformation.TermBoundEmbedding
end
section

theorem FramedDeformation.AcSt.invBd_holds : FramedDeformation.AcSt.InvBd := FramedDeformation.InversionCountBound.invBd

theorem FramedDeformation.AcSt.termBd_holds : FramedDeformation.AcSt.TermBd := FramedDeformation.TermBoundEmbedding.termBd

end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AcTrA

theorem smul_max {P : Ideal Zb} (s : G) (h : P.IsMaximal) : (s • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem smul_nat {P : Ideal Zb} (s : G) (l : ℕ) (h : (l : Zb) ∈ P) : (l : Zb) ∈ s • P := by
  have e := (Ideal.smul_mem_pointwise_smul_iff (a := s) (S := P) (x := (l : Zb))).2 h
  have q : s • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb s) l
  rwa [q] at e

theorem at_smul {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} (s : G) (h : LocalLiftingRing.At l k P) :
    LocalLiftingRing.At l k (s • P) := ⟨h.1, smul_max s h.2.1, smul_nat s l h.2.2⟩

theorem rep_mono {m l : ℕ} [Fact l.Prime] {H H' : Subgroup G} {σ : Rep m (Ol l)} (hH : H' ≤ H)
    (h : IsRep H σ) : IsRep H' σ :=
  ⟨fun a ha b hb => h.1 a (hH ha) b (hH hb), h.2.mono hH⟩

theorem hom_one {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  simp only [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem hom_inv {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) {s : G}
    (hs : s ∈ H) : r s⁻¹ = (r s)⁻¹ := by
  have := h s⁻¹ (H.inv_mem hs) s hs
  rw [inv_mul_cancel, hom_one h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem loc_le {k : Fld} {P : Ideal Zb} : loc k P ≤ Gal k := inf_le_right

theorem dec_conj {P : Ideal Zb} {s g : G} (hg : g ∈ Dec (s • P)) : s⁻¹ * g * s ∈ Dec P := by
  have e : g • s • P = s • P := hg
  change (s⁻¹ * g * s) • P = P
  rw [mul_smul, mul_smul, e, inv_smul_smul]

end FramedDeformation.AcTrA
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AcTrB

variable {m l : ℕ} [Fact l.Prime]

theorem gen_mul (σ : Rep m (Ol l)) (g : G) (a b : GL (Fin m) (Ol l)) (e : σ g = a * b) :
    gen σ g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) a *
      Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) b := by
  simp only [gen, e, map_mul]

theorem gen_inj {σ τ : Rep m (Ol l)} {g h : G} (e : gen σ g = gen τ h) : σ g = τ h := by
  apply Units.ext
  ext i j
  have q := congrArg (fun x : GL (Fin m) (Ql l) => (x : Matrix (Fin m) (Fin m) (Ql l)) i j) e
  simp only [gen, Matrix.GeneralLinearGroup.map_apply] at q
  exact q

theorem conj_rep {H H' : Subgroup G} {σ σ' : Rep m (Ol l)} (hσ : IsRep H σ) (hH : H' ≤ H)
    (X : GL (Fin m) (Ql l)) (e : ∀ g ∈ H', gen σ' g = X * gen σ g * X⁻¹) :
    IsRep H' σ' ∧ Iso H' (gen σ') (gen σ) := by
  refine ⟨⟨fun a ha b hb => gen_inj (τ := fun _ => σ' a * σ' b) (h := a * b) ?_, ?_⟩, ⟨X⁻¹, fun g hg => by rw [e g hg]; group⟩⟩
  · have h1 : gen σ (a * b) = gen σ a * gen σ b := gen_mul σ _ _ _ (hσ.1 a (hH ha) b (hH hb))
    have h2 : gen (fun g => σ' a * σ' b) (a * b) = gen σ' a * gen σ' b :=
      gen_mul (fun g => σ' a * σ' b) _ _ _ rfl
    rw [h2, e _ (mul_mem ha hb), e a ha, e b hb, h1]
    group
  · have c : Continuous fun M : Matrix (Fin m) (Fin m) (Ql l) =>
        (X : Matrix (Fin m) (Fin m) (Ql l)) * M * ((X⁻¹ : GL (Fin m) (Ql l)) : Matrix (Fin m) (Fin m) (Ql l)) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    refine (c.comp_continuousOn (hσ.2.mono hH)).congr fun g hg => ?_
    simp only [Function.comp_apply, e g hg, Units.val_mul]

end FramedDeformation.AcTrB
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AcTrC

theorem laws : LocalLiftingRing.Laws PadicHodge.D := PadicHodge.laws'

theorem loc_conj {k : Fld} {P : Ideal Zb} {s : G} (hs : s ∈ Gal k) :
    ∀ g ∈ loc k (s • P), s⁻¹ * g * s ∈ loc k P :=
  fun g hg => ⟨AcTrA.dec_conj hg.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hs) hg.2) hs⟩

theorem trIn : FramedDeformation.AcSt.TrIn := by
  intro l _ m L' P σ s hF hPm hlP hs hσ hd1 hd2 hreg
  have A1 : LocalLiftingRing.At l L' P := ⟨hF.1.fd, hPm, hlP⟩
  have A2 := AcTrA.at_smul s A1
  have hl1 : IsRep (loc L' P) σ := AcTrA.rep_mono AcTrA.loc_le hσ
  have hl2 : IsRep (loc L' (s • P)) σ := AcTrA.rep_mono AcTrA.loc_le hσ
  obtain ⟨h', hr', hd'⟩ := (laws.move m l L' L' P s A1 A2 (loc_conj hs)).2 (FramedDeformation.AcSt.hty m L' P σ)
  have e1 := hd' σ hl1 hd1
  have hc : ∀ g ∈ loc L' (s • P), gen (fun g => σ (s⁻¹ * g * s)) g =
      (gen σ s)⁻¹ * gen σ g * ((gen σ s)⁻¹)⁻¹ := by
    intro g hg
    have q : σ (s⁻¹ * g * s) = (σ s)⁻¹ * σ g * σ s := by
      rw [hσ.1 _ ((Gal L').mul_mem ((Gal L').inv_mem hs) (AcTrA.loc_le hg)) _ hs,
        hσ.1 _ ((Gal L').inv_mem hs) _ (AcTrA.loc_le hg), AcTrA.hom_inv hσ.1 hs]
    simp only [gen, q, map_mul, map_inv, inv_inv]
  obtain ⟨hl3, iso⟩ := AcTrB.conj_rep hl2 le_rfl _ hc
  have e2 := (laws.res m l L' L' (s • P) _ σ A2 A2 le_rfl hl3 hl2 iso).2 h' e1
  have u := (laws.uniq m l L' (s • P) σ _ _ A2 hl2 hd2).1 e2
  intro j hj
  rw [u j hj]
  exact hr' hreg j hj

end FramedDeformation.AcTrC
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AcTrD

theorem conj_mem {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) (K : Fld) : c ∈ Gal (kp K) := by
  refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
  have h2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := hx.2
  exact (IntermediateField.mem_fixedField_iff _ _).1 h2 c (Subgroup.subset_closure hc)

theorem out_step {L L' : Fld} {s : G} (hF : Fd L) (hF' : Fd L') (hLL' : L ≤ L')
    (hs : s ∈ Gal (kp L')) (hn : s ∉ Gal L') : s ∉ Gal L := by
  intro hsL
  obtain ⟨c, hc⟩ := PolarisedDeformation.hu.conj_ex
  have h1 : s * c ∈ Gal L' := hF'.1.two s hs c (conj_mem hc L') hn (hF'.1.cx c hc)
  have h2 : s * c ∈ Gal L := CharactersWithLocalConditions.Gal_anti hLL' h1
  have h3 : c ∈ Gal L := by simpa using (Gal L).mul_mem ((Gal L).inv_mem hsL) h2
  exact hF.1.cx c hc h3

theorem offDiagonal_conj_diagonal_blocks {n K : Type} [Fintype n] [DecidableEq n] [Field K] (a12 a21 b12 b21 m11 m22 : Matrix n n K)
    (h1 : Matrix.fromBlocks 0 b12 b21 0 * Matrix.fromBlocks 0 a12 a21 0 = 1) :
    (Matrix.fromBlocks 0 b12 b21 0 * Matrix.fromBlocks m11 0 0 m22 * Matrix.fromBlocks 0 a12 a21 0).toBlocks₂₂
      = b21 * m11 * a12 ∧ b21 * a12 = 1 := by
  rw [← Matrix.fromBlocks_one] at h1
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_inj] at h1 ⊢
  exact ⟨trivial, h1.2.2.2⟩

theorem blk {n K : Type} [Fintype n] [DecidableEq n] [Field K] (A Bi M : Matrix (n ⊕ n) (n ⊕ n) K)
    (hA : A.toBlocks₁₁ = 0 ∧ A.toBlocks₂₂ = 0) (hB : Bi.toBlocks₁₁ = 0 ∧ Bi.toBlocks₂₂ = 0)
    (hM : M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0) (h1 : Bi * A = 1) :
    (Bi * M * A).toBlocks₂₂ = Bi.toBlocks₂₁ * M.toBlocks₁₁ * A.toBlocks₁₂ ∧
      Bi.toBlocks₂₁ * A.toBlocks₁₂ = 1 := by
  have eA : A = Matrix.fromBlocks 0 A.toBlocks₁₂ A.toBlocks₂₁ 0 := by
    simpa [hA.1, hA.2] using (Matrix.fromBlocks_toBlocks A).symm
  have eB : Bi = Matrix.fromBlocks 0 Bi.toBlocks₁₂ Bi.toBlocks₂₁ 0 := by
    simpa [hB.1, hB.2] using (Matrix.fromBlocks_toBlocks Bi).symm
  have eM : M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
    simpa [hM.1, hM.2] using (Matrix.fromBlocks_toBlocks M).symm
  have key := offDiagonal_conj_diagonal_blocks A.toBlocks₁₂ A.toBlocks₂₁ Bi.toBlocks₁₂ Bi.toBlocks₂₁ M.toBlocks₁₁ M.toBlocks₂₂
    (by rw [← eA, ← eB]; exact h1)
  rwa [← eA, ← eB, ← eM] at key

end FramedDeformation.AcTrD
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AcTrE

theorem trOut : FramedDeformation.AcSt.TrOut := by
  intro l _ m pol L L' a r' R' S' P s hF hF' hLL' hG hExt h22 hR hS hPm hlP hs hn hd1 hd2 hreg
  have A1 : LocalLiftingRing.At l L' P := ⟨hF'.1.fd, hPm, hlP⟩
  have A2 := AcTrA.at_smul s A1
  have hsL : s ∉ Gal L := AcTrD.out_step hF hF' hLL' hs hn
  have hsk : s ∈ Gal (kp L) := CharactersWithLocalConditions.Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono hLL') hs
  have hsk' : s⁻¹ ∈ Gal (kp L) := (Gal (kp L)).inv_mem hsk
  have hsL' : s⁻¹ ∉ Gal L := fun h => hsL (by simpa using (Gal L).inv_mem h)
  have hLk : Gal L ≤ Gal (kp L) := CharactersWithLocalConditions.Gal_anti hF.1.le
  have hL'L : Gal L' ≤ Gal L := CharactersWithLocalConditions.Gal_anti hLL'
  have hc : ∀ g ∈ loc L' (s • P), s⁻¹ * g * s ∈ loc L' P := fun g hg =>
    ⟨AcTrA.dec_conj hg.1, by simpa using PolarisedDeformation.hf.conj_mem_gal_of_cm₃ hF'.1 ((Gal (kp L')).inv_mem hs) hg.2⟩
  have hl1 : IsRep (loc L' P) S' := AcTrA.rep_mono (AcTrA.loc_le.trans hL'L) hS
  have hl2 : IsRep (loc L' (s • P)) R' := AcTrA.rep_mono (AcTrA.loc_le.trans hL'L) hR
  obtain ⟨h', hr', hd'⟩ := (AcTrC.laws.move m l L' L' P s A1 A2 hc).2 (FramedDeformation.AcSt.hty m L' P S')
  have e1 := hd' S' hl1 hd1
  have h1 : r' s⁻¹ * r' s = 1 := by rw [← hG.hom _ hsk' _ hsk, inv_mul_cancel, hG.one]
  have hA := hG.od s hsk hsL
  have hB := hG.od s⁻¹ hsk' hsL'
  have hBA := (AcTrD.blk (r' s) (r' s⁻¹) 1 hA hB
    ⟨by rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₂],
      by rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₁]⟩ h1).2
  let X : GL (Fin m) (Ql l) := ⟨(r' s⁻¹).toBlocks₂₁, (r' s).toBlocks₁₂, hBA, mul_eq_one_comm.1 hBA⟩
  have e : ∀ g ∈ loc L' (s • P), gen (fun g => S' (s⁻¹ * g * s)) g = X * gen R' g * X⁻¹ := by
    intro g hg
    have gL : g ∈ Gal L := hL'L hg.2
    have g'L : s⁻¹ * g * s ∈ Gal L := hL'L (hc g hg).2
    have q : r' (s⁻¹ * g * s) = r' s⁻¹ * r' g * r' s := by
      rw [hG.hom _ ((Gal (kp L)).mul_mem hsk' (hLk gL)) _ hsk, hG.hom _ hsk' _ (hLk gL)]
    have k := (AcTrD.blk (r' s) (r' s⁻¹) (r' g) hA hB (hG.ev g (hLk gL) gL) h1).1
    rw [← q, h22 _ g'L, hExt g gL] at k
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    exact k
  obtain ⟨hl3, iso⟩ := AcTrB.conj_rep hR (AcTrA.loc_le.trans hL'L) X e
  have e2 := (AcTrC.laws.res m l L' L' (s • P) _ R' A2 A2 le_rfl hl3 hl2 iso).2 h' e1
  have u := (AcTrC.laws.uniq m l L' (s • P) R' _ _ A2 hl2 hd2).1 e2
  intro j hj
  rw [u j hj]
  exact hr' hreg j hj

end FramedDeformation.AcTrE
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AcTrF

theorem orth_blk {n K : Type} [Fintype n] [DecidableEq n] [CommRing K] (Rg Sg Ri : Matrix n n K) (x : K)
    (hi : Ri * Rg = 1)
    (h : Matrix.fromBlocks Rg 0 0 Sg * Matrix.fromBlocks 0 1 1 0 * (Matrix.fromBlocks Rg 0 0 Sg)ᵀ =
      x • Matrix.fromBlocks (0 : Matrix n n K) 1 1 0) : Sg = x • Riᵀ := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul] at h
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one, Matrix.transpose_zero, smul_zero, Matrix.fromBlocks_inj] at h
  have t : Sgᵀ = x • Ri := by
    calc Sgᵀ = Ri * Rg * Sgᵀ := by rw [hi, Matrix.one_mul]
      _ = Ri * (x • 1) := by rw [Matrix.mul_assoc, h.2.1]
      _ = x • Ri := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.transpose_transpose Sg, t, Matrix.transpose_smul]

variable {m l : ℕ} [Fact l.Prime]

theorem gen_tw (R : Rep m (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (gen (TensorProductLifting.tw (LocalLiftingRing.dual R) θ) g : Matrix (Fin m) (Fin m) (Ql l)) =
      ((θ g : Ol l) : Ql l) • ((gen R g)⁻¹ : GL (Fin m) (Ql l)).val.transpose := by
  have h1 : (gen (TensorProductLifting.tw (LocalLiftingRing.dual R) θ) g : Matrix (Fin m) (Fin m) (Ql l)) =
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (TensorProductLifting.dg (n := m) (fun _ => θ) g)).val *
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (LocalLiftingRing.dual R g)).val := by
    simp only [gen, TensorProductLifting.tw, map_mul, Units.val_mul]
  have h2 : (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (TensorProductLifting.dg (n := m) (fun _ => θ) g)).val =
      Matrix.diagonal fun _ => ((θ g : Ol l) : Ql l) := by
    ext i j
    by_cases e : i = j
    · subst e; simp [TensorProductLifting.dg]
    · simp [TensorProductLifting.dg, Matrix.diagonal_apply_ne _ e]
  have h3 : (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (LocalLiftingRing.dual R g)).val =
      ((gen R g)⁻¹ : GL (Fin m) (Ql l)).val.transpose := by
    simp only [gen]
    rw [← map_inv]
    ext i j
    rfl
  rw [h1, h2, h3, Matrix.smul_eq_diagonal_mul]

end FramedDeformation.AcTrF
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AcTrG

theorem trPol : FramedDeformation.AcSt.TrPol := by
  intro l _ m L L' a r' R' S' P c hF hF' hLL' hG hExt h22 hR hS hae hPm hlP hd1
  have A1 : LocalLiftingRing.At l L' P := ⟨hF'.1.fd, hPm, hlP⟩
  obtain ⟨θ, hθ, -⟩ := LocalLiftingRing.exists_theta (l := l) c
  have hL'L : Gal L' ≤ Gal L := CharactersWithLocalConditions.Gal_anti hLL'
  have hLk : Gal L ≤ Gal (kp L) := CharactersWithLocalConditions.Gal_anti hF.1.le
  have hle : loc L' P ≤ Gal L := AcTrA.loc_le.trans hL'L
  have hl1 : IsRep (loc L' P) R' := AcTrA.rep_mono hle hR
  have hlS : IsRep (loc L' P) S' := AcTrA.rep_mono hle hS
  obtain ⟨h', hr', hd'⟩ := (AcTrC.laws.dual m l L' P c θ A1 hθ).2 (FramedDeformation.AcSt.hty m L' P R')
  have e1 := hd' R' hl1 hd1
  have key : ∀ g ∈ Gal L, gen (TensorProductLifting.tw (LocalLiftingRing.dual R') θ) g = gen S' g := by
    intro g hg
    have ha : a g = ((θ g : Ol l) : Ql l) := by
      calc a g = a g * (eps l g ^ c * ((θ g : Ol l) : Ql l)) := by rw [hθ g, mul_one]
        _ = (a g * eps l g ^ c) * ((θ g : Ol l) : Ql l) := by ring
        _ = ((θ g : Ol l) : Ql l) := by rw [hae g hg, one_mul]
    have eb : r' g = Matrix.fromBlocks (gen R' g).val 0 0 (gen S' g).val := by
      rw [← Matrix.fromBlocks_toBlocks (r' g), (hG.ev g (hLk hg) hg).1, (hG.ev g (hLk hg) hg).2,
        hExt g hg, h22 g hg]
    have o := hG.orth trivial g (hLk hg)
    rw [eb] at o
    have s := AcTrF.orth_blk _ _ _ (a g) (Units.inv_mul (gen R' g)) o
    apply Units.ext
    rw [AcTrF.gen_tw, s, ha]
  obtain ⟨hl3, iso⟩ := AcTrB.conj_rep hS hle 1 fun g hg => by rw [key g (hle hg)]; group
  have e2 := (AcTrC.laws.res m l L' L' P _ S' A1 A1 le_rfl hl3 hlS iso).2 h' e1
  have hd2 : PadicHodge.D.dR m l L' P S' (FramedDeformation.AcSt.hty m L' P S') := Classical.epsilon_spec ⟨h', e2⟩
  refine ⟨hd2, fun hreg j hj => ?_⟩
  have u := (AcTrC.laws.uniq m l L' P S' _ _ A1 hlS hd2).1 e2
  rw [u j hj]
  exact hr' hreg j hj

end FramedDeformation.AcTrG
end
end
section

theorem FramedDeformation.AcSt.trIn_holds : FramedDeformation.AcSt.TrIn := FramedDeformation.AcTrC.trIn

theorem FramedDeformation.AcSt.trOut_holds : FramedDeformation.AcSt.TrOut := FramedDeformation.AcTrE.trOut

theorem FramedDeformation.AcSt.trPol_holds : FramedDeformation.AcSt.TrPol := FramedDeformation.AcTrG.trPol

end
section

theorem FramedDeformation.crystallineLinks_of_crystallineFamilies (h1 : FramedDeformation.T.AtPGen) (h2 : FramedDeformation.T.BoxLaw) (h3 : FramedDeformation.T.CrystallineFamilies) : FramedDeformation.T.CrystallineLinks :=
  FramedDeformation.AcAs.crystallineLinks_of_termBd_of_degSum h1 h2 h3 FramedDeformation.AcSt.lRes_holds FramedDeformation.AcSt.termBd_holds FramedDeformation.AcSt.degSum_holds
    FramedDeformation.AcSt.trIn_holds FramedDeformation.AcSt.trOut_holds FramedDeformation.AcSt.trPol_holds

end
