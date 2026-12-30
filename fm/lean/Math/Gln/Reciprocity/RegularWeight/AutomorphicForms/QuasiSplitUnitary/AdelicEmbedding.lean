import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.HeightFunctions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.GraysonHeights
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConditionalContinuation
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.UnimodularityFromLattice
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.TrivialWeight
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SymmetricSpace
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.ExpansionComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.DefiniteKappaSums
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.TwistedComplex
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.Uniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.EvenRankIsobaricSums
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Supercuspidality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.AddingPlace
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Smoothing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ContinuousRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ConjugateStar
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.TwistedOrbitalIntegrals
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.EigensystemDegree
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.EigensystemUniqueness
section
open NumberField Module Matrix
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC eA tG jG φK)
open IwahoriModel (Rank)
open IwahoriModel.VH (reindexGL₃ ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UnitarySubspaceStabilizer
open TwistedTraceFormula.C LocallySymmetricDeRham.DiagonalDegreeBounds
open LocallySymmetricDeRham.HeightInvariance₂ (dC zero_lt_dC nonempty_complexPlaces₂ phi_zero)
open LocallySymmetricDeRham.TorusDirectionDiagonal (dinv eC_eA_eq_exp₃)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
abbrev NN : ℕ := 2 * Rank.r
abbrev RationalSubspace₂ (E : CharactersWithLocalConditions.Fld) [NumberField E] := Submodule E (Fin NN → E)
abbrev ix : Fin NN ≃ UnitaryLift.EvenUnitaryIndex Rank.r := ix4.symm
theorem blockIndex_inl_val (c : Fin Rank.r) : (ix4 (Sum.inl c)).val = c := by
  simp [ix4]
theorem blockIndex_inr_val (c : Fin Rank.r) : (ix4 (Sum.inr c)).val = Rank.r + (Rank.r - 1 - c) := by
  simp [ix4, Fin.val_rev]
  have := c.2
  omega
def qk (k : ℕ) (i : Fin NN) : ℤ := if (i : ℕ) < k then 1 else if NN - k ≤ (i : ℕ) then -1 else 0
theorem wq {k : ℕ} (hk : k ≤ Rank.r) (i : Fin NN) : (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ k (ix i) = qk k i := by
  rw [UnitaryWhittaker.unitaryDatumH_wQ _ _ hk]
  obtain ⟨c, rfl⟩ := ix4.surjective i
  simp only [ix, Equiv.symm_apply_apply]
  rcases c with c | c
  · have := c.2
    simp only [SymplecticTransfer.maximalParabolicWeight, Sum.elim_inl, qk, blockIndex_inl_val, NN]
    split_ifs <;> omega
  · have := c.2
    simp only [SymplecticTransfer.maximalParabolicWeight, Sum.elim_inr, qk, blockIndex_inr_val, NN]
    split_ifs <;> omega
theorem weight_position_eq (i : Fin NN) : (UnitaryWhittaker.unitaryDatumH E Rank.r).wt (ix i) =
    if (i : ℕ) < Rank.r then (Rank.r : ℤ) - (i : ℕ) else (Rank.r : ℤ) - 1 - (i : ℕ) := by
  obtain ⟨c, rfl⟩ := ix4.surjective i
  simp only [ix, Equiv.symm_apply_apply, UnitaryWhittaker.unitaryDatumH]
  rcases c with c | c
  · have := c.2
    simp only [SymplecticTransfer.wtB, Sum.elim_inl, blockIndex_inl_val]
    split_ifs <;> omega
  · have := c.2
    simp only [SymplecticTransfer.wtB, Sum.elim_inr, blockIndex_inr_val]
    split_ifs <;> omega
theorem index_rev_eq_swap (i : Fin NN) : ix i.rev = (ix i).swap := by
  obtain ⟨c, rfl⟩ := ix4.surjective i
  simp only [ix, Equiv.symm_apply_apply]
  rw [Equiv.symm_apply_eq]
  refine Fin.ext ?_
  rcases c with c | c
  · have := c.2
    simp only [Sum.swap_inl, Fin.val_rev, blockIndex_inl_val, blockIndex_inr_val, NN]
    omega
  · have := c.2
    simp only [Sum.swap_inr, Fin.val_rev, blockIndex_inl_val, blockIndex_inr_val, NN]
    omega
theorem qk_rev_eq_neg {k : ℕ} (hk : k ≤ Rank.r) (i : Fin NN) : qk k i.rev = -qk k i := by
  have := i.2
  have r0 := Rank.pos
  simp only [qk, Fin.val_rev, NN] at *
  split_ifs <;> omega
def UnitaryToGeneralLinear : AdelicUnitaryGroup E →* TwistedTraceFormula.C.AdelicGeneralLinear E NN where
  toFun x := tG (reindexGL₃ x.1)
  map_one' := by
    refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_ <;> simp [tG]
  map_mul' x y := by
    refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_ <;> simp [tG]
theorem X_w (x : AdelicUnitaryGroup E) (w i j) : ((UnitaryToGeneralLinear x).1.2 w).val i j = eC w (x.1.val (ix i) (ix j)) := rfl
theorem X_f (x : AdelicUnitaryGroup E) (i j) : ((UnitaryToGeneralLinear x).2).val i j = (x.1.val (ix i) (ix j)).2 := rfl
theorem Xi_w (x : AdelicUnitaryGroup E) (w i j) : (((UnitaryToGeneralLinear x).1.2 w)⁻¹).val i j = eC w ((x⁻¹).1.val (ix i) (ix j)) := by
  have : ((UnitaryToGeneralLinear x).1.2 w)⁻¹ = (UnitaryToGeneralLinear x⁻¹).1.2 w := by rw [map_inv]; rfl
  rw [this]; rfl
theorem S_conj (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AdeleRingProduct E)) (a b) :
    (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) * M * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E)) a b = M a.swap b.swap := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [mul_apply, UnitaryLift.EvenFormMatrix, Fintype.sum_sum_type, one_apply, fromBlocks]
theorem inv_ent (p : AdelicUnitaryGroup E) (a b) : (p⁻¹).1.val a b = star (p.1.val b.swap a.swap) := by
  have h : p.1.val * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) * p.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) := p.2
  have e : p.1.val * (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) * p.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  have i1 : (p⁻¹).1.val * p.1.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul]; simp
  have e2 : (p⁻¹).1.val = UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) * p.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) := by
    calc (p⁻¹).1.val = (p⁻¹).1.val * (p.1.val * (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) * p.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E))) := by rw [e, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, i1, Matrix.one_mul]
  rw [e2, S_conj]; rfl
theorem st_gen {R : Type} [CommRing R] [StarRing R] (f : AdeleRingProduct E →+* R) (hf : ∀ z, f (star z) = star (f z)) (p : AdelicUnitaryGroup E) :
    UnitaryLift.stU (GeneralLinearGroup.map f (reindexGL₃ p.1)) = GeneralLinearGroup.map f (reindexGL₃ p.1) := by
  refine Units.ext ?_
  ext i j
  rw [UnitaryLift.outerInvolution_apply, ← map_inv, ← map_inv]
  have e1 : ((GeneralLinearGroup.map f (reindexGL₃ (p⁻¹).1)).val j.rev i.rev) = f ((p⁻¹).1.val (ix j.rev) (ix i.rev)) := rfl
  have e2 : (GeneralLinearGroup.map f (reindexGL₃ p.1)).val i j = f (p.1.val (ix i) (ix j)) := rfl
  show star ((GeneralLinearGroup.map f (reindexGL₃ (p⁻¹).1)).val j.rev i.rev) = _
  rw [e1, e2, inv_ent, hf, star_star, index_rev_eq_swap, index_rev_eq_swap]
  simp
theorem involution_unitaryToGeneralLinear (x : AdelicUnitaryGroup E) : thJ (UnitaryToGeneralLinear x) = UnitaryToGeneralLinear x := by
  rw [FundamentalDomainFolding.adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_
  · exact st_gen (eC w) (fun z => rfl) x
  · exact st_gen (RingHom.snd _ _) (fun z => rfl) x
theorem perp_bot : antidiagonalPerp (⊥ : RationalSubspace₂ E) = ⊤ := by
  ext v; simp [antidiagonalPerp]
theorem deg_unitaryToGeneralLinear_top (h2 : DegreeSupermodularNorthcott) (x : AdelicUnitaryGroup E) : deg (UnitaryToGeneralLinear x) (⊤ : RationalSubspace₂ E) = 0 := by
  have := TwistedTraceFormula.C.dual E NN (UnitaryToGeneralLinear x) ⊥
  rw [involution_unitaryToGeneralLinear, perp_bot, (h2 E NN (UnitaryToGeneralLinear x)).1] at this
  linarith
theorem rat_X {γ : AdelicUnitaryGroup E} {g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) E} (h : GeneralLinearGroup.map (φK E) g = γ.1) :
    UnitaryToGeneralLinear γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (reindexGL₃ g) := by
  show tG (reindexGL₃ γ.1) = _
  rw [← h, ← LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (reindexGL₃ g)), LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  congr 1
theorem isD (a : AdelicUnitaryGroup E) (τ : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) (h : a.1.val = diagonal fun i => eA (τ i)) : IsArchimedeanTorusElement (UnitaryToGeneralLinear a) (τ ∘ ix) := by
  refine ⟨Units.ext ?_, fun w => dinv _ _ ?_⟩
  · ext i j
    rw [X_f, h]
    by_cases e : i = j
    · subst e; simp [eA]
    · have : ix i ≠ ix j := fun q => e (ix.injective q)
      simp [e]
  · ext i j
    rw [X_w, h]
    by_cases e : i = j
    · subst e; simp [eC_eA_eq_exp₃]
    · have : ix i ≠ ix j := fun q => e (ix.injective q)
      simp [e]
def eg (g : GL (Fin NN) E) : (Fin NN → E) ≃ₗ[E] (Fin NN → E) :=
  LinearEquiv.ofLinearMap (toLin' g.val) (toLin' (g⁻¹).val) (by rw [← toLin'_mul]; simp) (by rw [← toLin'_mul]; simp)
theorem linearEquivOfGL_toLinearMap (g : GL (Fin NN) E) : (eg g).toLinearMap = toLin' g.val := rfl
theorem linearEquivOfGL_symm_toLinearMap (g : GL (Fin NN) E) : (eg g).symm.toLinearMap = toLin' (g⁻¹).val := rfl
structure IsRationalUnitaryPoint (γ : AdelicUnitaryGroup E) (g : GL (Fin NN) E) : Prop where
  x : UnitaryToGeneralLinear γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g
  st : UnitaryLift.stU g = g
  ent : ∀ i j, γ.1.val (ix i) (ix j) = φK E (g.val i j)
theorem rat_inj {g g' : GL (Fin NN) E} (h : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g') : g = g' := by
  obtain ⟨w⟩ := nonempty_complexPlaces₂ (E := E)
  have := congrFun (congrArg (fun y => y.1.2) h) w
  refine Units.ext (Matrix.ext fun i j => ?_)
  have e := congrArg (fun y : GL (Fin NN) ℂ => y.val i j) this
  exact (AutomorphicRepresentationsGL.coE w).injective e
theorem exists_isRationalUnitaryPoint {γ : AdelicUnitaryGroup E} (h : γ ∈ UnitaryWhittaker.ΓU _) : ∃ g, IsRationalUnitaryPoint γ g := by
  obtain ⟨g0, h0⟩ := Subgroup.mem_subgroupOf.1 h
  have hx := rat_X h0
  refine ⟨reindexGL₃ g0, hx, rat_inj ?_, fun i j => ?_⟩
  · rw [← FundamentalDomainFolding.adelicInvolution_rational, ← hx, involution_unitaryToGeneralLinear]
  · rw [← h0]; rfl
theorem trans (h1 : DegreeInvariance) {γ : AdelicUnitaryGroup E} {g} (hg : IsRationalUnitaryPoint γ g) (x : AdelicUnitaryGroup E) :
    deg (UnitaryToGeneralLinear (γ * x)) = fun U => deg (UnitaryToGeneralLinear x) (U.map (eg g).symm.toLinearMap) := by
  funext U
  have := (h1 E NN (UnitaryToGeneralLinear x)).2.1 g (U.map (eg g).symm.toLinearMap)
  rw [map_mul, hg.x]
  rw [← this]
  congr 1
  rw [← linearEquivOfGL_toLinearMap, ← Submodule.map_comp]
  simp
theorem stab_of {g : GL (Fin NN) E} {k : ℕ} (hk : k ≤ NN) (hz : ∀ i j : Fin NN, k ≤ (i : ℕ) → (j : ℕ) < k → g.val i j = 0) :
    (standardFlagSubspace E NN k).map (eg g).symm.toLinearMap = standardFlagSubspace E NN k := by
  have le : (standardFlagSubspace E NN k).map (eg g).toLinearMap ≤ standardFlagSubspace E NN k := by
    rintro _ ⟨v, hv, rfl⟩
    refine WeightedUnfolding.mem_std'.2 fun a ha => ?_
    show (toLin' g.val v) a = 0
    rw [toLin'_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.lt_or_ge (j : ℕ) k with c | c
    · rw [hz a j ha c, zero_mul]
    · rw [WeightedUnfolding.mem_std'.1 hv j c, mul_zero]
  have e := Submodule.eq_of_le_of_finrank_le le (by rw [LinearEquiv.finrank_map_eq])
  conv_lhs => rw [← e]
  rw [← Submodule.map_comp]
  simp
theorem ent_of {γ : AdelicUnitaryGroup E} {g} (hg : IsRationalUnitaryPoint γ g) {i j} (h : (γ.1.val (ix i) (ix j)).1 = 0) : g.val i j = 0 := by
  rw [hg.ent] at h; exact phi_zero h
theorem inner_rev {g : GL (Fin NN) E} (hg : UnitaryLift.stU g = g) (a b : Fin NN) :
    ∑ i, star (g.val i a) * g.val i.rev b = if b = a.rev then 1 else 0 := by
  have e1 : ∀ i, star (g.val i a) = (g⁻¹).val a.rev i.rev := fun i => by
    have := UnitaryLift.outerInvolution_inv_apply g a.rev i.rev
    rw [hg] at this
    rw [this]; simp
  simp only [e1]
  have := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin NN)) fun i => (g⁻¹).val a.rev i * g.val i b
  simp only [Fin.revPerm_apply] at this
  rw [this, ← mul_apply, ← Units.val_mul]
  simp [one_apply, eq_comm]
theorem pair_pres {g : GL (Fin NN) E} (hg : UnitaryLift.stU g = g) (v w : Fin NN → E) :
    ∑ i, star ((toLin' g.val v) i) * (toLin' g.val w) i.rev = ∑ i, star (v i) * w i.rev := by
  simp only [toLin'_apply, mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have : ∀ b, ∑ i, star (g.val i a) * star (v a) * (g.val i.rev b * w b) =
      star (v a) * w b * ∑ i, star (g.val i a) * g.val i.rev b := fun b => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [this, inner_rev hg]
  simp
theorem iso_map {g : GL (Fin NN) E} (hg : UnitaryLift.stU g = g) {W : RationalSubspace₂ E} (q : W ≤ antidiagonalPerp W) :
    W.map (eg g).symm.toLinearMap ≤ antidiagonalPerp (W.map (eg g).symm.toLinearMap) := by
  have st : UnitaryLift.stU g⁻¹ = g⁻¹ := by rw [UnitaryLift.outerInvolution_inv, hg]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have := pair_pres st a b
  rw [linearEquivOfGL_symm_toLinearMap]
  refine this.trans ?_
  exact q ha b hb
theorem map_stab {g : GL (Fin NN) E} {L : RationalSubspace₂ E} (h : L = L.map (eg g).symm.toLinearMap) :
    L.map (toLin' g.val) = L ∧ L.map (toLin' (g⁻¹).val) = L := by
  refine ⟨?_, h.symm⟩
  rw [← linearEquivOfGL_toLinearMap]
  conv_lhs => rw [h]
  rw [← Submodule.map_comp]
  simp
theorem K_X {k : AdelicUnitaryGroup E} (hk : k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact _) : UnitaryToGeneralLinear k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E NN := by
  have hk' : k.1 ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ E (UnitaryLift.EvenUnitaryIndex Rank.r) := Subgroup.mem_subgroupOf.1 hk
  have hki : (k⁻¹).1 ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ E (UnitaryLift.EvenUnitaryIndex Rank.r) := Subgroup.mem_subgroupOf.1 (inv_mem hk)
  refine Subgroup.subset_closure ⟨fun w => (FundamentalDomainFolding.no_real w).elim, fun w => ?_, fun v => ?_⟩
  · refine Subgroup.subset_closure ?_
    have hM : (GeneralLinearGroup.map (eC w) k.1).val * (GeneralLinearGroup.map (eC w) k.1).valᴴ = 1 :=
      (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk').1.2 w
    have hM' := mul_eq_one_comm.1 hM
    have e : ((UnitaryToGeneralLinear k).1.2 w).val = ((GeneralLinearGroup.map (eC w) k.1).val).submatrix ix ix := by ext i j; rfl
    show ((UnitaryToGeneralLinear k).1.2 w).valᴴ * ((UnitaryToGeneralLinear k).1.2 w).val = 1
    rw [e, conjTranspose_submatrix, submatrix_mul_equiv, hM', submatrix_one_equiv]
  · refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (SymplecticTransfer.mem_integralGLSubgroup.1 ((LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk').2 v)).1 (ix i) (ix j), fun i j => ?_⟩
    have : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToGeneralLinear k).2)⁻¹ = GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToGeneralLinear k⁻¹).2 := by
      rw [← map_inv, map_inv UnitaryToGeneralLinear]; rfl
    rw [this]
    exact (SymplecticTransfer.mem_integralGLSubgroup.1 ((LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hki).2 v)).1 (ix i) (ix j)
end UnitarySubspaceStabilizer
end AutomorphicCohomology
end
end
section
open NumberField Module Matrix
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC eA tG jG φK)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open GraysonSlopeFlag GraysonHeightFlow UnitarySubspaceStabilizer
namespace UnitaryColumnRank
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms LocallySymmetricDeRham.DiagonalDegreeBounds
open LocallySymmetricDeRham.HeightInvariance₂ (dC zero_lt_dC nonempty_complexPlaces₂ phi_zero)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
abbrev StandardFlagSubspace₂ (E : CharactersWithLocalConditions.Fld) [NumberField E] (k : ℕ) : RationalSubspace₂ E := standardFlagSubspace E NN k
theorem rkS {k : ℕ} (h : k ≤ NN) : finrank E (StandardFlagSubspace₂ E k) = k := Ch.rk_std h
theorem rle (j : Fin Rank.r) : j.val + 1 ≤ Rank.r := j.2
theorem le_size_of_le_rank {k : ℕ} (h : k ≤ Rank.r) : k ≤ NN := by simp only [NN]; omega
theorem perp_standardFlagSubspace {k : ℕ} (h : k ≤ NN) : antidiagonalPerp (StandardFlagSubspace₂ E k) = StandardFlagSubspace₂ E (NN - k) := by
  have := WeightedUnfolding.perp_std (E := E) (N := NN) (j := NN - k) (Nat.sub_le _ _)
  rwa [Nat.sub_sub_self h] at this
theorem S_mono {k m : ℕ} (h : k ≤ m) : StandardFlagSubspace₂ E k ≤ StandardFlagSubspace₂ E m := fun v hv =>
  WeightedUnfolding.mem_std'.2 fun a ha => WeightedUnfolding.mem_std'.1 hv a (h.trans ha)
theorem iso_S {k : ℕ} (h : k ≤ Rank.r) : StandardFlagSubspace₂ E k ≤ antidiagonalPerp (StandardFlagSubspace₂ E k) := by
  rw [perp_standardFlagSubspace (le_size_of_le_rank h)]
  exact S_mono (by simp only [NN]; omega)
theorem S_ne_bot {k : ℕ} (h0 : 1 ≤ k) (h : k ≤ NN) : StandardFlagSubspace₂ E k ≠ ⊥ := fun e => by
  have := rkS (E := E) h
  rw [e, finrank_bot] at this
  omega
theorem S_ne_top {k : ℕ} (h : k ≤ Rank.r) : StandardFlagSubspace₂ E k ≠ ⊤ := fun e => by
  have := rkS (E := E) (le_size_of_le_rank h)
  have r0 := Rank.pos
  rw [e, finrank_top, finrank_fin_fun] at this
  simp only [NN] at this
  omega
theorem ne_bot_map {W : RationalSubspace₂ E} (e : (Fin NN → E) ≃ₗ[E] (Fin NN → E)) (h : W ≠ ⊥) : W.map e.toLinearMap ≠ ⊥ := fun q =>
  h (Submodule.map_eq_bot_iff.1 q)
theorem ne_top_map {W : RationalSubspace₂ E} (e : (Fin NN → E) ≃ₗ[E] (Fin NN → E)) (h : W ≠ ⊤) : W.map e.toLinearMap ≠ ⊤ := fun q => by
  apply h
  have := LinearEquiv.finrank_map_eq e W
  rw [q, finrank_top] at this
  exact Submodule.eq_top_of_finrank_eq this.symm
def bH (j : Fin Rank.r) (x : AdelicUnitaryGroup E) : ℝ := 1 / (2 * dC E) * gray (deg (UnitaryToGeneralLinear x)) (StandardFlagSubspace₂ E (j.val + 1))
theorem unitaryHeight_pos {j x} : 0 < bH (E := E) j x ↔ 0 < gray (deg (UnitaryToGeneralLinear x)) (StandardFlagSubspace₂ E (j.val + 1)) := by
  have := zero_lt_dC (E := E)
  unfold bH
  exact mul_pos_iff_of_pos_left (by positivity)
theorem inf_iff {k : ℕ} (hk : k ≤ Rank.r) {p : AdelicUnitaryGroup E} : IsRealComponentInParabolic k p ↔ ∀ i j, qk k i < qk k j → (p.1.val (ix i) (ix j)).1 = 0 := by
  unfold IsRealComponentInParabolic
  refine ⟨fun h i j e => h _ _ (by rw [wq hk, wq hk]; exact e), fun h a b e => ?_⟩
  obtain ⟨i, rfl⟩ := ix.surjective a
  obtain ⟨j, rfl⟩ := ix.surjective b
  rw [wq hk, wq hk] at e
  exact h i j e
theorem q_lt {k : ℕ} (hk : k ≤ Rank.r) {i j : Fin NN} (hi : k ≤ (i : ℕ)) (hj : (j : ℕ) < k) : qk k i < qk k j := by
  simp only [qk, NN] at *
  split_ifs <;> omega
theorem inv (h1 : DegreeInvariance) (j : Fin Rank.r) {γ : AdelicUnitaryGroup E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) (hp : IsRealComponentInParabolic (j.val + 1) γ) (x : AdelicUnitaryGroup E) :
    bH j (γ * x) = bH j x := by
  obtain ⟨g, hg⟩ := exists_isRationalUnitaryPoint hγ
  have s := stab_of (g := g) (k := j.val + 1) (le_size_of_le_rank j.2) fun a b ha hb =>
    ent_of hg ((inf_iff j.2).1 hp a b (q_lt j.2 ha hb))
  simp only [bH]
  rw [trans h1 hg, graysonHeight_map, s]
theorem uniq (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (j : Fin Rank.r) {γ : AdelicUnitaryGroup E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) {x : AdelicUnitaryGroup E}
    (p : 0 < bH j x) (p' : 0 < bH j (γ * x)) : IsRealComponentInParabolic (j.val + 1) γ := by
  obtain ⟨g, hg⟩ := exists_isRationalUnitaryPoint hγ
  rw [unitaryHeight_pos] at p p'
  rw [trans h1 hg, graysonHeight_map] at p'
  have fl := flag (adelicDegreeFunction h2 (UnitaryToGeneralLinear x)) _ _ p p'
  have e : StandardFlagSubspace₂ E (j.val + 1) = (StandardFlagSubspace₂ E (j.val + 1)).map (eg g).symm.toLinearMap := by
    rcases fl with c | c
    · exact Submodule.eq_of_le_of_finrank_le c (by rw [LinearEquiv.finrank_map_eq])
    · exact (Submodule.eq_of_le_of_finrank_le c (by rw [LinearEquiv.finrank_map_eq])).symm
  obtain ⟨s, s'⟩ := map_stab e
  have st : ∀ a b, (g⁻¹).val a b = star (g.val b.rev a.rev) := fun a b => by
    have := UnitaryLift.outerInvolution_inv_apply g a b
    rwa [hg.st] at this
  refine (inf_iff j.2).2 fun a b h => ?_
  have z : g.val a b = 0 := by
    by_cases c : (b : ℕ) < j.val + 1 ∧ j.val + 1 ≤ (a : ℕ)
    · exact WeightedUnfolding.stab_entry s c.1 c.2
    · have c2 : NN - (j.val + 1) ≤ (a : ℕ) ∧ (b : ℕ) < NN - (j.val + 1) := by
        have := j.2
        have := a.2
        have := b.2
        simp only [qk, NN] at h ⊢
        split_ifs at h <;> omega
      have q := st b.rev a.rev
      rw [Fin.rev_rev, Fin.rev_rev] at q
      have := a.2
      have := b.2
      have := j.2
      rw [WeightedUnfolding.stab_entry (δ := g⁻¹) s' (by rw [Fin.val_rev]; simp only [NN] at c2 ⊢; omega)
        (by rw [Fin.val_rev]; simp only [NN] at c2 ⊢; omega)] at q
      exact star_eq_zero.1 q.symm
  rw [hg.ent, z, map_zero]; rfl
theorem right (h1 : DegreeInvariance) (j : Fin Rank.r) {k : AdelicUnitaryGroup E} (hk : k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact _) (x : AdelicUnitaryGroup E) : bH j (x * k) = bH j x := by
  have : deg (UnitaryToGeneralLinear (x * k)) = deg (UnitaryToGeneralLinear x) := by
    funext W; rw [map_mul]; exact (h1 E NN (UnitaryToGeneralLinear x)).2.2.1 _ (K_X hk) W
  simp only [bH, this]
abbrev bU (U : RationalSubspace₂ E) : Fin (finrank E U) → Fin NN → E := fun j => ((finBasis E U j : U) : Fin NN → E)
theorem nzU (U : RationalSubspace₂ E) : HasNonzeroMaximalMinor (columnMatrix₄ (bU U)) :=
  AntidiagonalForm.nz_columnMatrix_of_linearIndependent ((finBasis E U).linearIndependent.map' U.subtype (Submodule.ker_subtype U))
theorem dle {x a : AdelicGeneralLinear E NN} {τ} (h : IsArchimedeanTorusElement a τ) (U : RationalSubspace₂ E) (m : ℝ)
    (hm : ∀ s : Fin (finrank E U) → Fin NN, Function.Injective s → ∑ j, τ (s j) ≤ m) :
    deg (x * a) U ≤ deg x U + 2 * dC E * m :=
  degB_mul_torus_le h (nzU U) m hm
theorem deg_add_le_deg_mul {x a : AdelicGeneralLinear E NN} {τ} (h : IsArchimedeanTorusElement a τ) (U : RationalSubspace₂ E) (m : ℝ)
    (hm : ∀ w (s : Fin (finrank E U) → Fin NN),
      ((((x.1.2 w)⁻¹).val * (columnMatrix₄ (bU U)).map (AutomorphicRepresentationsGL.coE w)).submatrix s id).det ≠ 0 → m ≤ ∑ j, τ (s j)) :
    deg x U + 2 * dC E * m ≤ deg (x * a) U :=
  le_degB_mul_torus h (nzU U) m hm
theorem inj_of {k' : ℕ} {A : Matrix (Fin NN) (Fin k') ℂ} {s : Fin k' → Fin NN} (h : (A.submatrix s id).det ≠ 0) :
    Function.Injective s := fun i j e => by
  by_contra ne
  exact h (det_zero_of_row_eq ne (by ext; simp [e]))
theorem row_lt (U : RationalSubspace₂ E) {m : ℕ} (hU : U ≤ StandardFlagSubspace₂ E m) (P : Matrix (Fin NN) (Fin NN) ℂ) (w : AutomorphicRepresentationsGL.CP E)
    (hP : ∀ i l : Fin NN, m ≤ (i : ℕ) → (l : ℕ) < m → P i l = 0) {s : Fin (finrank E U) → Fin NN}
    (h : ((P * (columnMatrix₄ (bU U)).map (AutomorphicRepresentationsGL.coE w)).submatrix s id).det ≠ 0) (c) : (s c : ℕ) < m := by
  by_contra hc
  apply h
  refine det_eq_zero_of_row_eq_zero c fun d => ?_
  simp only [submatrix_apply, id, mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases Nat.lt_or_ge (l : ℕ) m with e | e
  · rw [hP _ _ (not_lt.1 hc) e, zero_mul]
  · have : (bU U d) l = 0 := WeightedUnfolding.mem_std'.1 (hU (finBasis E U d).2) l e
    simp [columnMatrix₄, this]
theorem mem_cols (U : RationalSubspace₂ E) (φ : E →+* ℂ) {u : Fin NN → E} (hu : u ∈ U) :
    (fun l => φ (u l)) ∈ LinearMap.range ((columnMatrix₄ (bU U)).map φ).mulVecLin := by
  refine ⟨fun j => φ ((finBasis E U).repr ⟨u, hu⟩ j), ?_⟩
  have e := (finBasis E U).sum_repr ⟨u, hu⟩
  have e' : u = ∑ j, (finBasis E U).repr ⟨u, hu⟩ j • bU U j := by
    have h := congrArg U.subtype e
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    exact h.symm
  funext l
  conv_rhs => rw [e']
  simp [mulVecLin_apply, mulVec, dotProduct, columnMatrix₄, mul_comm]
theorem row_has {k' : ℕ} {A : Matrix (Fin NN) (Fin k') ℂ} {s : Fin k' → Fin NN} (h : (A.submatrix s id).det ≠ 0)
    {a : Fin NN} {c : Fin k' → ℂ} (hc : A *ᵥ c = Pi.single a 1) : a ∈ Set.range s := by
  by_contra na
  apply h
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, ?_, ?_⟩
  · rintro rfl
    have := congrFun hc a
    simp at this
  · funext i
    have := congrFun hc (s i)
    have ne : s i ≠ a := fun q => na ⟨i, q⟩
    simpa [mulVec, dotProduct, Pi.single_apply, ne] using this
end UnitaryColumnRank
end AutomorphicCohomology
end
end
section
open NumberField Module Matrix
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC eA tG jG φK)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open GraysonSlopeFlag GraysonHeightFlow UnitarySubspaceStabilizer UnitaryColumnRank
namespace UnitaryParabolicComparison
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms LocallySymmetricDeRham.DiagonalDegreeBounds
open LocallySymmetricDeRham.HeightInvariance₂ (dC zero_lt_dC nonempty_complexPlaces₂ phi_zero)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem inv_entry_eq_zero_of_parabolic {k : ℕ} (hk : k ≤ Rank.r) {p : AdelicUnitaryGroup E} (hp : IsRealComponentInParabolic k p) (w) (i j : Fin NN) (h : qk k i < qk k j) :
    (((UnitaryToGeneralLinear p).1.2 w)⁻¹).val i j = 0 := by
  have z := (inf_iff hk).1 hp j.rev i.rev (by rw [qk_rev_eq_neg hk, qk_rev_eq_neg hk]; omega)
  rw [Xi_w, inv_ent, ← index_rev_eq_swap, ← index_rev_eq_swap]
  exact (show eC w (star (p.1.val (ix j.rev) (ix i.rev))) = star ((p.1.val (ix j.rev) (ix i.rev)).1.2 w) from rfl).trans
    (by rw [z]; simp)
theorem parabolic_entry_eq_zero {k : ℕ} (hk : k ≤ Rank.r) {p : AdelicUnitaryGroup E} (hp : IsRealComponentInParabolic k p) (w) (i j : Fin NN) (h : qk k i < qk k j) :
    ((UnitaryToGeneralLinear p).1.2 w).val i j = 0 := by
  have z := (inf_iff hk).1 hp i j h
  rw [X_w]
  show ((p.1.val (ix i) (ix j)).1.2 w) = 0
  rw [z]; rfl
theorem isD_of_isA {k : ℕ} (hk : k ≤ Rank.r) {a : AdelicUnitaryGroup E} {t : ℝ} (h : IsSplitTorusElement k t a) : IsArchimedeanTorusElement (UnitaryToGeneralLinear a) fun i => t * (qk k i : ℝ) := by
  have := isD a _ h
  convert this using 1
  funext i
  simp only [Function.comp, wq hk]
def InitialIndices (k : ℕ) : Finset (Fin NN) := Finset.univ.filter fun i => (i : ℕ) < k
theorem card_initialIndices {k : ℕ} (h : k ≤ NN) : (InitialIndices k).card = k := by
  have e : InitialIndices k = (Finset.univ : Finset (Fin k)).image (Fin.castLE h) := by
    ext i
    simp only [InitialIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  rw [e, Finset.card_image_of_injective _ (Fin.castLE_injective h)]
  simp
theorem q_le1 (k : ℕ) (i : Fin NN) : (qk k i : ℝ) ≤ if (i : ℕ) < k then 1 else 0 := by
  unfold qk
  split_ifs <;> norm_num
theorem q_sum {k : ℕ} (hk : k ≤ Rank.r) {l : ℕ} {s : Fin l → Fin NN} (hs : Function.Injective s) :
    ∑ j, (qk k (s j) : ℝ) ≤ min (l : ℝ) k := by
  refine le_min ?_ ?_
  · have : ∀ j, (qk k (s j) : ℝ) ≤ 1 := fun j => (q_le1 k _).trans (by split_ifs <;> norm_num)
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => this j
  · have a : ∑ j, (qk k (s j) : ℝ) ≤ ∑ j, (if (s j : ℕ) < k then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun j _ => q_le1 k _
    refine a.trans ?_
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun j => (s j : ℕ) < k).card ≤ (InitialIndices k).card :=
      Finset.card_le_card_of_injOn s (fun j hj => by
        simpa [InitialIndices] using hj) hs.injOn
    rw [card_initialIndices (le_size_of_le_rank hk)] at this
    exact_mod_cast this
theorem dfl {k : ℕ} (hk : k ≤ Rank.r) {x a : AdelicGeneralLinear E NN} {t : ℝ} (t0 : 0 ≤ t) (D : IsArchimedeanTorusElement a fun i => t * (qk k i : ℝ)) (U : RationalSubspace₂ E) :
    deg (x * a) U ≤ deg x U + 2 * dC E * t * min (finrank E U : ℝ) k := by
  have := dle (x := x) D U (t * min (finrank E U : ℝ) k) fun s hs => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (q_sum hk hs) t0
  linarith
theorem gB {k : ℕ} (hk : k ≤ Rank.r) {p : AdelicUnitaryGroup E} {a : AdelicGeneralLinear E NN} {t : ℝ} (hp : IsRealComponentInParabolic k p)
    (D : IsArchimedeanTorusElement a fun i => t * (qk k i : ℝ)) {U : RationalSubspace₂ E} (hU : U ≤ StandardFlagSubspace₂ E k) :
    deg (UnitaryToGeneralLinear p) U + 2 * dC E * t * (finrank E U : ℝ) ≤ deg (UnitaryToGeneralLinear p * a) U := by
  have := deg_add_le_deg_mul (x := UnitaryToGeneralLinear p) D U (t * finrank E U) fun w s h => by
    have r := row_lt U hU _ w (fun i l a b => inv_entry_eq_zero_of_parabolic hk hp w i l (q_lt hk a b)) h
    have e : ∀ j, t * (qk k (s j) : ℝ) = t := fun j => by
      have : qk k (s j) = 1 := by simp [qk, r j]
      rw [this]; simp
    simp only [e]
    simp [mul_comm]
  linarith
theorem q_lt2 {k : ℕ} (hk : k ≤ Rank.r) {i j : Fin NN} (hi : NN - k ≤ (i : ℕ)) (hj : (j : ℕ) < NN - k) : qk k i < qk k j := by
  have := Rank.pos
  simp only [qk, NN] at *
  split_ifs <;> omega
theorem single_ev (φ : E →+* ℂ) (i : Fin NN) : (fun l => φ ((Pi.single i (1 : E) : Fin NN → E) l)) = (Pi.single i (1 : ℂ) : Fin NN → ℂ) := by
  funext l
  by_cases e : l = i
  · subst e; simp
  · simp [e]
theorem col_mem {k : ℕ} (hk : k ≤ Rank.r) {p : AdelicUnitaryGroup E} (hp : IsRealComponentInParabolic k p) {U : RationalSubspace₂ E} (hU : StandardFlagSubspace₂ E k ≤ U) (w : AutomorphicRepresentationsGL.CP E) (a : Fin NN)
    (ha : (a : ℕ) < k) : (fun i => ((UnitaryToGeneralLinear p).1.2 w).val i a) ∈ LinearMap.range ((columnMatrix₄ (bU U)).map (AutomorphicRepresentationsGL.coE w)).mulVecLin := by
  rw [pi_eq_sum_univ' (fun i => ((UnitaryToGeneralLinear p).1.2 w).val i a)]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : (i : ℕ) < k
  · refine Submodule.smul_mem _ _ ?_
    rw [← single_ev (AutomorphicRepresentationsGL.coE w) i]
    refine mem_cols U _ (hU (WeightedUnfolding.mem_std'.2 fun b hb => ?_))
    have : b ≠ i := fun e => by subst e; omega
    simp [this]
  · rw [parabolic_entry_eq_zero hk hp w i a (q_lt hk (not_lt.1 hi) ha), zero_smul]
    exact Submodule.zero_mem _
theorem has_row {k : ℕ} (hk : k ≤ Rank.r) {p : AdelicUnitaryGroup E} (hp : IsRealComponentInParabolic k p) {U : RationalSubspace₂ E} (hU : StandardFlagSubspace₂ E k ≤ U) (w : AutomorphicRepresentationsGL.CP E)
    {s : Fin (finrank E U) → Fin NN} (h : ((((UnitaryToGeneralLinear p).1.2 w)⁻¹.val * (columnMatrix₄ (bU U)).map (AutomorphicRepresentationsGL.coE w)).submatrix s id).det ≠ 0)
    (a : Fin NN) (ha : (a : ℕ) < k) : a ∈ Set.range s := by
  obtain ⟨c, hc⟩ := col_mem hk hp hU w a ha
  rw [mulVecLin_apply] at hc
  refine row_has h (c := c) ?_
  rw [← mulVec_mulVec, hc]
  have e : (fun i => ((UnitaryToGeneralLinear p).1.2 w).val i a) = ((UnitaryToGeneralLinear p).1.2 w).val *ᵥ (Pi.single a 1) := by
    funext i
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [e, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
theorem gA {k : ℕ} (hk : k ≤ Rank.r) {p : AdelicUnitaryGroup E} {a : AdelicGeneralLinear E NN} {t : ℝ} (t0 : 0 ≤ t) (hp : IsRealComponentInParabolic k p)
    (D : IsArchimedeanTorusElement a fun i => t * (qk k i : ℝ)) {U : RationalSubspace₂ E} (h1 : StandardFlagSubspace₂ E k ≤ U) (h2 : U ≤ StandardFlagSubspace₂ E (NN - k)) :
    deg (UnitaryToGeneralLinear p) U + 2 * dC E * t * (k : ℝ) ≤ deg (UnitaryToGeneralLinear p * a) U := by
  have := deg_add_le_deg_mul (x := UnitaryToGeneralLinear p) D U (t * k) fun w s h => by
    have r := row_lt U h2 _ w (fun i l a b => inv_entry_eq_zero_of_parabolic hk hp w i l (q_lt2 hk a b)) h
    have inj := inj_of h
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ t0
    have e1 : ∑ j, (qk k (s j) : ℝ) = ∑ i ∈ Finset.univ.image s, (qk k i : ℝ) :=
      (Finset.sum_image (f := fun i => (qk k i : ℝ)) fun _ _ _ _ e => inj e).symm
    have e2 : (k : ℝ) = ∑ i ∈ InitialIndices k, (qk k i : ℝ) := by
      have : ∀ i ∈ InitialIndices k, (qk k i : ℝ) = 1 := fun i hi => by
        have hi' : (i : ℕ) < k := by simpa [InitialIndices] using hi
        simp [qk, hi']
      rw [Finset.sum_congr rfl this]
      simp [card_initialIndices (le_size_of_le_rank hk)]
    rw [e1, e2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_
    · obtain ⟨c, rfl⟩ := has_row hk hp h1 w h i (by simpa [InitialIndices] using hi)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hi
      have nr : ¬ NN - k ≤ (s c : ℕ) := by have := r c; omega
      simp only [qk, nr, if_false]
      split_ifs <;> norm_num
  linarith
theorem fin_step (F F' s : ℝ) (h : F + 2 * dC E * s ≤ F') : 1 / (2 * dC E) * F + s ≤ 1 / (2 * dC E) * F' := by
  have k := zero_lt_dC (E := E)
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (2 * (dC E : ℝ)))
  have e : 1 / (2 * (dC E : ℝ)) * (F + 2 * dC E * s) = 1 / (2 * dC E) * F + s := by field_simp
  linarith
theorem up (h2 : DegreeSupermodularNorthcott) (j : Fin Rank.r) {p a : AdelicUnitaryGroup E} {t : ℝ} (hp : IsRealComponentInParabolic (j.val + 1) p) (ha : IsSplitTorusElement (j.val + 1) t a) (t0 : 0 ≤ t) :
    bH j p + t ≤ bH j (p * a) := by
  have D := isD_of_isA j.2 ha
  have k := zero_lt_dC (E := E)
  have rk := rkS (E := E) (le_size_of_le_rank j.2)
  have F := flow (adelicDegreeFunction h2 (UnitaryToGeneralLinear p)) (adelicDegreeFunction h2 (UnitaryToGeneralLinear (p * a))) (W := StandardFlagSubspace₂ E (j.val + 1)) (S_ne_bot (by omega) (le_size_of_le_rank j.2)) (S_ne_top j.2)
    (s := 2 * dC E * t) (k := ((j.val + 1 : ℕ) : ℝ)) (by positivity)
    (by
      show deg _ _ + _ ≤ deg _ _
      rw [rk, min_self, map_mul]
      have := gB j.2 hp D (le_refl (StandardFlagSubspace₂ E (j.val + 1)))
      rwa [rk] at this)
    (fun U => by
      show deg _ _ ≤ deg _ _ + _
      rw [map_mul]
      exact dfl j.2 t0 D U)
  exact fin_step _ _ t (F.2.2 (by rw [rk]))
theorem cmp (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (j j' : Fin Rank.r) {γ : AdelicUnitaryGroup E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) {p a : AdelicUnitaryGroup E} {t : ℝ}
    (hp : IsRealComponentInParabolic (j.val + 1) p) (ha : IsSplitTorusElement (j.val + 1) t a) (t0 : 0 ≤ t) (b0 : 0 < bH j p) (b1 : 0 < bH j' (γ * p)) :
    bH j' (γ * p) ≤ bH j' (γ * (p * a)) := by
  obtain ⟨g, hg⟩ := exists_isRationalUnitaryPoint hγ
  rw [unitaryHeight_pos] at b0 b1
  rw [trans h1 hg, graysonHeight_map] at b1
  have D := isD_of_isA j.2 ha
  have kp := zero_lt_dC (E := E)
  obtain ⟨W', hW'⟩ : ∃ W', W' = (StandardFlagSubspace₂ E (j'.val + 1)).map (eg g).symm.toLinearMap := ⟨_, rfl⟩
  rw [← hW'] at b1
  have hiso : W' ≤ antidiagonalPerp W' := hW' ▸ iso_map hg.st (iso_S j'.2)
  have n0 : W' ≠ ⊥ := hW' ▸ ne_bot_map _ (S_ne_bot (by omega) (le_size_of_le_rank j'.2))
  have n1 : W' ≠ ⊤ := hW' ▸ ne_top_map _ (S_ne_top j'.2)
  have hU : ∀ U, (adelicDegreeFunction h2 (UnitaryToGeneralLinear (p * a))).deg U ≤ (adelicDegreeFunction h2 (UnitaryToGeneralLinear p)).deg U +
      2 * dC E * t * min (finrank E U : ℝ) ((j.val + 1 : ℕ) : ℝ) := fun U => by
    show deg _ _ ≤ deg _ _ + _
    rw [map_mul]
    exact dfl j.2 t0 D U
  have s0 : 0 ≤ 2 * (dC E : ℝ) * t := by positivity
  have key : gray (deg (UnitaryToGeneralLinear p)) W' ≤ gray (deg (UnitaryToGeneralLinear (p * a))) W' := by
    rcases flag (adelicDegreeFunction h2 (UnitaryToGeneralLinear p)) _ _ b0 b1 with c | c
    · have pp := AntidiagonalForm.antidiagonalPerp_antitone c
      rw [perp_standardFlagSubspace (le_size_of_le_rank j.2)] at pp
      have rk : ((j.val + 1 : ℕ) : ℝ) ≤ finrank E W' := by
        have := Submodule.finrank_mono c
        rw [rkS (le_size_of_le_rank j.2)] at this
        exact_mod_cast this
      refine (flow (adelicDegreeFunction h2 (UnitaryToGeneralLinear p)) (adelicDegreeFunction h2 (UnitaryToGeneralLinear (p * a))) n0 n1 s0 ?_ hU).2.1 rk
      show deg _ _ + _ ≤ deg _ _
      rw [min_eq_right rk, map_mul]
      exact gA j.2 t0 hp D c (hiso.trans pp)
    · have rk : (finrank E W' : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
        have := Submodule.finrank_mono c
        rw [rkS (le_size_of_le_rank j.2)] at this
        exact_mod_cast this
      refine (flow (adelicDegreeFunction h2 (UnitaryToGeneralLinear p)) (adelicDegreeFunction h2 (UnitaryToGeneralLinear (p * a))) n0 n1 s0 ?_ hU).1 rk
      show deg _ _ + _ ≤ deg _ _
      rw [min_eq_left rk, map_mul]
      exact gB j.2 hp D c
  simp only [bH]
  rw [trans h1 hg, trans h1 hg, graysonHeight_map, graysonHeight_map, ← hW']
  exact mul_le_mul_of_nonneg_left key (by positivity)
end UnitaryParabolicComparison
end AutomorphicCohomology
end
end
section
open NumberField Module Matrix Topology Filter
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC eA tG jG φK)
open IwahoriModel (Rank)
open IwahoriModel.VH (reindexGL₃)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open GraysonSlopeFlag GraysonHeightFlow UnitarySubspaceStabilizer UnitaryColumnRank
namespace UnitaryTorusHeight
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms LocallySymmetricDeRham.DiagonalDegreeBounds
open LocallySymmetricDeRham.HeightInvariance₂ (dC zero_lt_dC nonempty_complexPlaces₂ phi_zero)
open UnitaryWhittaker.AdelicUnitaryHeight (lw PP RR fM Off)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem continuous_reindex_generalLinear : Continuous (reindexGL₃ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AdeleRingProduct E) → GL (Fin NN) (AdeleRingProduct E)) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_submatrix ix ix,
    (Units.continuous_val.comp continuous_inv).matrix_submatrix ix ix⟩
theorem continuous_adelicGL_map : Continuous (tG : GL (Fin NN) (AdeleRingProduct E) → TwistedTraceFormula.C.AdelicGeneralLinear E NN) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk
      (SymplecticTransfer.glMap_cont continuous_snd)
theorem X_cont : Continuous (UnitaryToGeneralLinear (E := E)) := continuous_adelicGL_map.comp (continuous_reindex_generalLinear.comp continuous_subtype_val)
theorem deg_c (h1 : DegreeInvariance) (U : RationalSubspace₂ E) : Continuous fun x : AdelicUnitaryGroup E => deg (UnitaryToGeneralLinear x) U := (FundamentalDomainFolding.deg_cont h1 U).comp X_cont
theorem ent_le (y : AdelicUnitaryGroup E) (w : AutomorphicRepresentationsGL.CP E) (a b) : ‖eC w (y.1.val a b)‖ ≤ RR y.1.val := by
  have e1 : ‖eC w (y.1.val a b)‖ ≤ ‖(y.1.val a b).1‖ :=
    (norm_le_pi_norm _ w).trans (norm_snd_le _)
  have e2 : ‖(y.1.val a b).1‖ ≤ ∑ i, ∑ j, ‖(y.1.val i j).1‖ :=
    (Finset.single_le_sum (f := fun j => ‖(y.1.val a j).1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(y.1.val i j).1‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  unfold RR; linarith
abbrev LogDimension : ℝ := Real.log (NN : ℕ)
theorem one_le_dimension₂ : (1 : ℝ) ≤ (NN : ℕ) := by
  have := Rank.pos
  have : 1 ≤ NN := by simp only [NN]; omega
  exact_mod_cast this
theorem LN_nonneg : 0 ≤ LogDimension := Real.log_nonneg one_le_dimension₂
theorem a1 {m r : ℝ} (R1 : 1 ≤ r) (m0 : 0 ≤ m) (m1 : m ≤ r) :
    2 * max 0 (Real.log (((NN : ℕ) : ℝ) * m)) ≤ 2 * LogDimension + 2 * Real.log r := by
  have l0' := Real.log_nonneg R1
  have n1 := one_le_dimension₂
  have l4 := LN_nonneg
  have : max 0 (Real.log (((NN : ℕ) : ℝ) * m)) ≤ LogDimension + Real.log r := by
    refine max_le (by linarith) ?_
    rcases m0.lt_or_eq with p | p
    · calc _ ≤ Real.log (((NN : ℕ) : ℝ) * r) := Real.log_le_log (by positivity) (by gcongr)
        _ ≤ _ := by rw [Real.log_mul (by positivity) (by positivity)]
    · rw [← p, mul_zero, Real.log_zero]; linarith
  linarith
theorem a2 {m r : ℝ} (R1 : 1 ≤ r) (m0 : 0 ≤ m) (m1 : m ≤ r) : max 0 (Real.log m) ≤ Real.log r := by
  refine max_le (Real.log_nonneg R1) ?_
  rcases m0.lt_or_eq with p | p
  · exact Real.log_le_log p m1
  · rw [← p, Real.log_zero]; exact Real.log_nonneg R1
theorem fin_part {f : AdelicSymplecticBasics.Pl E → ℝ} (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AdeleRingProduct E)) (h : ∀ v, 0 ≤ f v) (h' : ∀ v, f v ≤ Real.log (lw v (fM g.val))) :
    ∑ᶠ v, f v ≤ Real.log (PP (fM g.val)) := by
  obtain ⟨T, hT⟩ := UnitaryWhittaker.AdelicUnitaryHeight.exists_Off (fM g.val)
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v hv => by
    by_contra c
    refine hv (le_antisymm ?_ (h v))
    have := h' v
    rwa [UnitaryWhittaker.AdelicUnitaryHeight.lw_eq_one_of_not_mem hT (by simpa using c), Real.log_one] at this]
  rw [UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_eq_prod_localHeight hT, Real.log_prod fun v _ => by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_localHeight v (fM g.val)]]
  exact Finset.sum_le_sum fun v _ => h' v
theorem lip_fin (z : AdelicUnitaryGroup E) : ∑ᶠ v, max 0 (Real.log (mxE (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToGeneralLinear z).2)⁻¹.val)) ≤
    Real.log (PP (fM (z⁻¹).1.val)) := by
  refine fin_part (z⁻¹).1 (fun v => le_max_left _ _) fun v => ?_
  have one := UnitaryWhittaker.AdelicUnitaryHeight.one_le_localHeight v (fM (z⁻¹).1.val)
  refine a2 one (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.maxEntryNorm_le₃ (by linarith) fun i j => ?_)
  have : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToGeneralLinear z).2)⁻¹ = GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToGeneralLinear z⁻¹).2 := by
    rw [← map_inv, map_inv UnitaryToGeneralLinear]; rfl
  rw [this]
  have e : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToGeneralLinear z⁻¹).2).val i j = AutomorphicRepresentationsGL.ev v (fM (z⁻¹).1.val (ix i) (ix j)) := rfl
  rw [e]
  exact UnitaryWhittaker.AdelicUnitaryHeight.norm_entry_le_localHeight v _ (ix i) (ix j)
theorem lip_eq (z : AdelicUnitaryGroup E) : lip (UnitaryToGeneralLinear z) = (∑ w : AutomorphicRepresentationsGL.CP E, 2 * max 0 (Real.log (((NN : ℕ) : ℝ) * mxE ((UnitaryToGeneralLinear z).1.2 w)⁻¹.val))) +
    ∑ᶠ v, max 0 (Real.log (mxE (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToGeneralLinear z).2)⁻¹.val)) := by
  have hI : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨FundamentalDomainFolding.no_real⟩
  unfold lip
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
abbrev C0 (E : CharactersWithLocalConditions.Fld) [NumberField E] : ℝ := 2 * dC E * (LogDimension + 1) + 1
theorem C0_pos : 0 < C0 E := by
  have := zero_lt_dC (E := E)
  have := LN_nonneg
  positivity
theorem ht_i (z : AdelicUnitaryGroup E) : UnitaryWhittaker.ht (z⁻¹).1 = UnitaryWhittaker.ht z.1 := by
  rw [Subgroup.coe_inv]; exact UnitaryWhittaker.LatticeUnimodularity.ht_inv (UnitaryWhittaker.unitaryDatumH E Rank.r) z
theorem log_ht (y : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AdeleRingProduct E)) : 0 ≤ Real.log (UnitaryWhittaker.ht y) := Real.log_nonneg (UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht y)
theorem lip_ht (z : AdelicUnitaryGroup E) : lip (UnitaryToGeneralLinear z) ≤ C0 E * (1 + Real.log (UnitaryWhittaker.ht z.1)) := by
  have R1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_archimedeanEntrySize (z⁻¹).1.val
  have P1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_finiteHeight (fM (z⁻¹).1.val)
  have lg : Real.log (UnitaryWhittaker.ht z.1) = Real.log (RR (z⁻¹).1.val) + Real.log (PP (fM (z⁻¹).1.val)) := by
    rw [← ht_i, UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, Real.log_mul (by positivity) (by positivity)]
  have a4 := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (AutomorphicRepresentationsGL.CP E))) =>
    a1 (m := mxE ((UnitaryToGeneralLinear z).1.2 w)⁻¹.val) R1 (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.maxEntryNorm_le₃ (by linarith) fun i j => by
      rw [Xi_w]; exact ent_le _ _ _ _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a4
  have a3 := lip_fin z
  have l1 := Real.log_nonneg R1
  have l2 := Real.log_nonneg P1
  have k := zero_lt_dC (E := E)
  have n := LN_nonneg
  rw [lip_eq, lg]
  generalize Real.log (RR (z⁻¹).1.val) = u at *
  generalize Real.log (PP (fM (z⁻¹).1.val)) = v at *
  have m1 := mul_nonneg k.le n
  have m2 := mul_nonneg m1 l1
  have m3 := mul_nonneg m1 l2
  have m4 := mul_nonneg k.le l1
  have m5 := mul_nonneg k.le l2
  nlinarith
def DegreeChangeBound (z : AdelicUnitaryGroup E) : ℝ := lip (UnitaryToGeneralLinear z) + lip (UnitaryToGeneralLinear z⁻¹)
theorem degreeChangeBound_nonneg (h1 : DegreeInvariance) (z : AdelicUnitaryGroup E) : 0 ≤ DegreeChangeBound z :=
  add_nonneg (h1 E NN (UnitaryToGeneralLinear z)).2.2.2.2.1 (h1 E NN (UnitaryToGeneralLinear z⁻¹)).2.2.2.2.1
theorem degreeChangeBound_le_log_height (z : AdelicUnitaryGroup E) : DegreeChangeBound z ≤ 2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht z.1)) := by
  have a := lip_ht z
  have b := lip_ht z⁻¹
  rw [ht_i] at b
  unfold DegreeChangeBound; linarith
theorem deg_st (h1 : DegreeInvariance) (x z : AdelicUnitaryGroup E) (U : RationalSubspace₂ E) :
    deg (UnitaryToGeneralLinear x) U - NN * DegreeChangeBound z ≤ deg (UnitaryToGeneralLinear (x * z)) U ∧ deg (UnitaryToGeneralLinear (x * z)) U ≤ deg (UnitaryToGeneralLinear x) U + NN * DegreeChangeBound z := by
  have p := (h1 E NN (UnitaryToGeneralLinear z)).2.2.2.2.1
  have q := (h1 E NN (UnitaryToGeneralLinear z⁻¹)).2.2.2.2.1
  have a := (h1 E NN (UnitaryToGeneralLinear x)).2.2.2.1 (UnitaryToGeneralLinear z) U
  have b := (h1 E NN (UnitaryToGeneralLinear (x * z))).2.2.2.1 (UnitaryToGeneralLinear z⁻¹) U
  rw [← map_mul, mul_inv_cancel_right] at b
  rw [← map_mul] at a
  have k2 : (finrank E U : ℝ) ≤ (NN : ℕ) := by
    have := Submodule.finrank_le U
    rw [finrank_fin_fun] at this
    exact_mod_cast this
  have k0 : (0 : ℝ) ≤ finrank E U := by positivity
  have e1 : (finrank E U : ℝ) * lip (UnitaryToGeneralLinear z) ≤ (NN : ℕ) * lip (UnitaryToGeneralLinear z) := mul_le_mul_of_nonneg_right k2 p
  have e2 : (finrank E U : ℝ) * lip (UnitaryToGeneralLinear z⁻¹) ≤ (NN : ℕ) * lip (UnitaryToGeneralLinear z⁻¹) := mul_le_mul_of_nonneg_right k2 q
  have n0 : (0 : ℝ) ≤ (NN : ℕ) := by positivity
  have e3 : ((NN : ℕ) : ℝ) * lip (UnitaryToGeneralLinear z) ≤ (NN : ℕ) * DegreeChangeBound z := by
    unfold DegreeChangeBound; nlinarith
  have e4 : ((NN : ℕ) : ℝ) * lip (UnitaryToGeneralLinear z⁻¹) ≤ (NN : ℕ) * DegreeChangeBound z := by
    unfold DegreeChangeBound; nlinarith
  constructor <;> linarith
theorem abs_st (h1 : DegreeInvariance) (x z : AdelicUnitaryGroup E) (U : RationalSubspace₂ E) : |deg (UnitaryToGeneralLinear (x * z)) U - deg (UnitaryToGeneralLinear x) U| ≤ NN * DegreeChangeBound z := by
  have := deg_st h1 x z U
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem one_div_two_mul_le_one : 1 / (2 * (dC E : ℝ)) ≤ 1 := by
  have : (1 : ℝ) ≤ dC E := by
    have := nonempty_complexPlaces₂ (E := E)
    exact_mod_cast Fintype.card_pos
  rw [div_le_one (by positivity)]; linarith
theorem lipschitz_exists_abs_unitaryHeight_mul_sub_le (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) : ∃ C : ℝ, ∀ (j : Fin Rank.r) (x z : AdelicUnitaryGroup E),
    |bH j (x * z) - bH j x| ≤ C * (1 + Real.log (UnitaryWhittaker.ht z.1) + Real.log (UnitaryWhittaker.ht z.1⁻¹)) := by
  refine ⟨8 * (NN : ℕ) * C0 E, fun j x z => ?_⟩
  have a := (graysonHeightProperties_holds E (Fin NN → E) (adelicDegreeFunction h2 (UnitaryToGeneralLinear x)) (adelicDegreeFunction h2 (UnitaryToGeneralLinear (x * z)))).2.2.1 (NN * DegreeChangeBound z)
    (fun U => abs_st h1 x z U) (StandardFlagSubspace₂ E (j.val + 1)) (S_ne_bot (by omega) (le_size_of_le_rank j.2)) (S_ne_top j.2)
  have L0 := degreeChangeBound_nonneg h1 z
  have b := degreeChangeBound_le_log_height z
  have c := C0_pos (E := E)
  have d := one_div_two_mul_le_one (E := E)
  have k := zero_lt_dC (E := E)
  have l1 := log_ht (E := E) z.1
  have l2 := log_ht (E := E) z.1⁻¹
  have n1 := one_le_dimension₂
  unfold bH
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < 1 / (2 * (dC E : ℝ)) by positivity)]
  have e1 : ((NN : ℕ) : ℝ) * DegreeChangeBound z ≤ (NN : ℕ) * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht z.1))) :=
    mul_le_mul_of_nonneg_left b (by positivity)
  have e2 : 0 ≤ 8 * ((NN : ℕ) : ℝ) * C0 E * Real.log (UnitaryWhittaker.ht z.1⁻¹) := by positivity
  calc _ ≤ 1 * |gray (deg (UnitaryToGeneralLinear (x * z))) (StandardFlagSubspace₂ E (j.val + 1)) - gray (deg (UnitaryToGeneralLinear x)) (StandardFlagSubspace₂ E (j.val + 1))| :=
        mul_le_mul_of_nonneg_right d (abs_nonneg _)
    _ ≤ 4 * ((NN : ℕ) * DegreeChangeBound z) := by rw [one_mul]; exact a
    _ ≤ 8 * (NN : ℕ) * C0 E * (1 + Real.log (UnitaryWhittaker.ht z.1)) := by linarith
    _ ≤ _ := by nlinarith
theorem continuous_unitaryHeight (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (j : Fin Rank.r) : Continuous (bH (E := E) j) := by
  have k := zero_lt_dC (E := E)
  rw [continuous_iff_continuousAt]
  intro x₀
  have cO : Continuous fun y : AdelicUnitaryGroup E => UnitaryWhittaker.ht (x₀⁻¹ * y).1 :=
    UnitaryWhittaker.AdelicUnitaryHeight.ht_cont.comp (continuous_subtype_val.comp (continuous_const.mul continuous_id))
  have hN : {y : AdelicUnitaryGroup E | UnitaryWhittaker.ht (x₀⁻¹ * y).1 < UnitaryWhittaker.ht (1 : AdelicUnitaryGroup E).1 + 1} ∈ 𝓝 x₀ :=
    (isOpen_lt cO continuous_const).mem_nhds (by simp)
  have g := continuousAt_grayson_height (fun x : AdelicUnitaryGroup E => adelicDegreeFunction h2 (UnitaryToGeneralLinear x)) (fun U => deg_c h1 U) x₀ hN
    ((NN : ℕ) * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht (1 : AdelicUnitaryGroup E).1 + 1)))) (fun y hy U => by
      obtain ⟨z, rfl⟩ : ∃ z, y = x₀ * z := ⟨x₀⁻¹ * y, by group⟩
      have hz : UnitaryWhittaker.ht z.1 < UnitaryWhittaker.ht (1 : AdelicUnitaryGroup E).1 + 1 := by simpa using hy
      refine (abs_st h1 x₀ z U).trans (mul_le_mul_of_nonneg_left ((degreeChangeBound_le_log_height z).trans ?_) (by positivity))
      have c := C0_pos (E := E)
      have := Real.log_le_log (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht z.1]) hz.le
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (StandardFlagSubspace₂ E (j.val + 1)) (S_ne_bot (by omega) (le_size_of_le_rank j.2)) (S_ne_top j.2)
  exact continuousAt_const.mul g
theorem deg_up (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : AdelicUnitaryGroup E) (U : RationalSubspace₂ E),
    deg (UnitaryToGeneralLinear y) U ≤ M + (NN : ℕ) * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht y.1))) := by
  obtain ⟨M1, hM1⟩ := degBdd (adelicDegreeFunction h2 (UnitaryToGeneralLinear (1 : AdelicUnitaryGroup E)))
  refine ⟨|M1|, abs_nonneg _, fun y U => ?_⟩
  have b : deg (UnitaryToGeneralLinear (1 : AdelicUnitaryGroup E)) U ≤ |M1| := (hM1 U).trans (le_abs_self _)
  have a := (deg_st h1 1 y U).2
  rw [one_mul] at a
  have c : ((NN : ℕ) : ℝ) * DegreeChangeBound y ≤ (NN : ℕ) * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht y.1))) :=
    mul_le_mul_of_nonneg_left (degreeChangeBound_le_log_height y) (by positivity)
  linarith
theorem deg_lo (h1 : DegreeInvariance) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : AdelicUnitaryGroup E) (j : Fin Rank.r),
    -B - (NN : ℕ) * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht y.1))) ≤ deg (UnitaryToGeneralLinear y) (StandardFlagSubspace₂ E (j.val + 1)) := by
  refine ⟨∑ j : Fin Rank.r, |deg (UnitaryToGeneralLinear (1 : AdelicUnitaryGroup E)) (StandardFlagSubspace₂ E (j.val + 1))|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y j => ?_⟩
  have a := (deg_st h1 1 y (StandardFlagSubspace₂ E (j.val + 1))).1
  rw [one_mul] at a
  have c : ((NN : ℕ) : ℝ) * DegreeChangeBound y ≤ (NN : ℕ) * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht y.1))) :=
    mul_le_mul_of_nonneg_left (degreeChangeBound_le_log_height y) (by positivity)
  have d : |deg (UnitaryToGeneralLinear (1 : AdelicUnitaryGroup E)) (StandardFlagSubspace₂ E (j.val + 1))| ≤ ∑ j : Fin Rank.r, |deg (UnitaryToGeneralLinear (1 : AdelicUnitaryGroup E)) (StandardFlagSubspace₂ E (j.val + 1))| :=
    Finset.single_le_sum (f := fun j : Fin Rank.r => |deg (UnitaryToGeneralLinear (1 : AdelicUnitaryGroup E)) (StandardFlagSubspace₂ E (j.val + 1))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have e := neg_abs_le (deg (UnitaryToGeneralLinear (1 : AdelicUnitaryGroup E)) (StandardFlagSubspace₂ E (j.val + 1)))
  linarith
theorem ht_a (a : AdelicUnitaryGroup E) (τ : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) (h : a.1.val = diagonal fun i => eA (τ i)) (B : ℝ) (hB : ∀ i, |τ i| ≤ B) :
    UnitaryWhittaker.ht a.1 ≤ 1 + (NN : ℕ) * Real.exp B := by
  have hf : fM a.1.val = 1 := by
    refine Matrix.ext fun i j => ?_
    by_cases e : i = j
    · subst e; simp [fM, h, eA]
    · simp [fM, h, e]
  have P : PP (fM a.1.val) = 1 := by
    have o : Off ∅ (fM a.1.val) := fun i j w _ => by
      rw [hf]
      by_cases e : i = j
      · subst e; simp
      · simp [e]
    rw [UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_eq_prod_localHeight o]; simp
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, P, mul_one]
  have n : ∀ i, ‖(eA (τ i) : AdeleRingProduct E).1‖ ≤ Real.exp B := fun i => by
    have e : Real.exp (τ i) ≤ Real.exp B := Real.exp_le_exp.2 ((le_abs_self _).trans (hB i))
    refine max_le ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun w => ?_)
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun w => ?_)
    · exact (FundamentalDomainFolding.no_real w).elim
    · have : ((eA (τ i) : AdeleRingProduct E).1.2 w) = ((Real.exp (τ i) : ℝ) : ℂ) := rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact e
  have s : ∀ i, ∑ j, ‖(a.1.val i j).1‖ ≤ Real.exp B := fun i => by
    rw [Finset.sum_eq_single i (fun j _ ne => by rw [h, diagonal_apply_ne _ ne.symm]; simp) (by simp), h, diagonal_apply_eq]
    exact n i
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (UnitaryLift.EvenUnitaryIndex Rank.r))) => s i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  unfold RR
  have c : ((Fintype.card (UnitaryLift.EvenUnitaryIndex Rank.r) : ℕ) : ℝ) = (NN : ℕ) := by
    simp [NN, UnitaryLift.EvenUnitaryIndex, two_mul]
  rw [c] at this
  linarith
end UnitaryTorusHeight
end AutomorphicCohomology
end
end
section
open NumberField Module Matrix Topology Filter
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC eA tG jG φK)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open GraysonSlopeFlag GraysonHeightFlow UnitarySubspaceStabilizer UnitaryColumnRank UnitaryParabolicComparison UnitaryTorusHeight
namespace UnitarySiegelCompactness
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms LocallySymmetricDeRham.DiagonalDegreeBounds
open LocallySymmetricDeRham.HeightInvariance₂ (dC zero_lt_dC nonempty_complexPlaces₂ phi_zero)
open LocallySymmetricDeRham.TorusDirectionDiagonal (eC_eA_eq_exp₃)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem exists_height_bound_of_isCompact {Ω : Set (AdelicUnitaryGroup E)} (h : IsCompact Ω) : ∃ R : ℝ, 1 ≤ R ∧ ∀ ω ∈ Ω, UnitaryWhittaker.ht ω.1 ≤ R := by
  obtain ⟨R, hR⟩ := (h.image (UnitaryWhittaker.AdelicUnitaryHeight.ht_cont.comp continuous_subtype_val)).bddAbove
  exact ⟨max R 1, le_max_right _ _, fun ω hω => (hR ⟨ω, hω, rfl⟩).trans (le_max_left _ _)⟩
theorem exists_height_bound_on_compact_subgroup : ∃ R : ℝ, 1 ≤ R ∧ ∀ k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E)), UnitaryWhittaker.ht k.1 ≤ R := by
  obtain ⟨w⟩ := nonempty_complexPlaces₂ (E := E)
  have c := LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (K := E) (ι := UnitaryLift.EvenUnitaryIndex Rank.r) ((Pi.evalAlgHom ℝ (fun _ : AutomorphicRepresentationsGL.CP E => ℂ) w).comp (AlgHom.snd ℝ _ _))
  obtain ⟨R, hR⟩ := (c.image UnitaryWhittaker.AdelicUnitaryHeight.ht_cont).bddAbove
  exact ⟨max R 1, le_max_right _ _, fun k hk => (hR ⟨k.1, Subgroup.mem_subgroupOf.1 hk, rfl⟩).trans (le_max_left _ _)⟩
theorem isCompact_height_le (R : ℝ) : IsCompact {y : AdelicUnitaryGroup E | UnitaryWhittaker.ht y.1 ≤ R ∧ UnitaryWhittaker.ht y.1⁻¹ ≤ R} := by
  have c := UnitaryWhittaker.AdelicUnitaryHeight.ht_cpt (E := E) (ι := UnitaryLift.EvenUnitaryIndex Rank.r) R
  have cl : IsClosed ((UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E)) : Subgroup _) : Set (GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AdeleRingProduct E))) :=
    isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_val.matrix_conjTranspose)
      continuous_const
  exact cl.isClosedEmbedding_subtypeVal.isCompact_preimage c
theorem a_neg (a : AdelicUnitaryGroup E) (t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) (h : a.1.val = diagonal fun i => eA (t i)) (i) : t i.swap + t i = 0 := by
  obtain ⟨w⟩ := nonempty_complexPlaces₂ (E := E)
  have i1 : (a⁻¹).1.val * a.1.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul]; simp
  have e := congrFun (congrFun i1 i) i
  rw [h, mul_diagonal, one_apply_eq, inv_ent, h, diagonal_apply_eq] at e
  have f := congrArg (eC w) e
  rw [map_mul, map_one, eC_eA_eq_exp₃] at f
  have g : eC w (star (eA (t i.swap) : AdeleRingProduct E)) = ((Real.exp (t i.swap) : ℝ) : ℂ) := by
    show star (eC w (eA (t i.swap))) = _
    rw [eC_eA_eq_exp₃]; exact Complex.conj_ofReal _
  rw [g, ← Complex.ofReal_mul, ← Real.exp_add] at f
  have : Real.exp (t i.swap + t i) = 1 := by exact_mod_cast f
  simpa using this
theorem wt_lt {i l : Fin NN} (h : i < l) : (UnitaryWhittaker.unitaryDatumH E Rank.r).wt (ix l) < (UnitaryWhittaker.unitaryDatumH E Rank.r).wt (ix i) := by
  have h' : (i : ℕ) < l := h
  rw [weight_position_eq, weight_position_eq]
  split_ifs <;> omega
theorem q_anti (k : ℕ) {i j : Fin NN} (h : qk k i < qk k j) : j < i := by
  by_contra c
  have c' : (i : ℕ) ≤ j := by
    have : ¬ (j : ℕ) < i := c
    omega
  simp only [qk] at h
  split_ifs at h <;> omega
theorem up_inf {ω : AdelicUnitaryGroup E} (h : UnitaryWhittaker.Up (UnitaryWhittaker.unitaryDatumH E Rank.r).wt ω) {k : ℕ} (hk : k ≤ Rank.r) : IsRealComponentInParabolic k ω := by
  refine (inf_iff hk).2 fun i j e => ?_
  have : ω.1.val (ix i) (ix j) = 0 := h _ _ (wt_lt (q_anti k e))
  rw [this]; rfl
theorem lt1 {n : ℕ} (h : n < Rank.r) : n < NN := by simp only [NN]; omega
theorem lt2 {n : ℕ} (h : n < Rank.r) : n + 1 < NN := by simp only [NN]; omega
set_option maxHeartbeats 800000 in theorem tb (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {T B c : ℝ} (B0 : 0 ≤ B) (c0 : 0 ≤ c) {ω a : AdelicUnitaryGroup E} {τ : Fin NN → ℝ}
    (D : IsArchimedeanTorusElement (UnitaryToGeneralLinear a) τ) (pk : ∀ k, k ≤ Rank.r → IsRealComponentInParabolic k ω) (cone : ∀ i l : Fin NN, i < l → τ l - τ i ≤ c)
    (bl : ∀ j : Fin Rank.r, -B ≤ deg (UnitaryToGeneralLinear ω) (StandardFlagSubspace₂ E (j.val + 1))) (bu : ∀ U : RationalSubspace₂ E, deg (UnitaryToGeneralLinear ω) U ≤ B)
    (j : Fin Rank.r) (t : bH j (ω * a) ≤ T) :
    τ ⟨j.val, lt1 j.2⟩ - τ ⟨j.val + 1, lt2 j.2⟩ ≤ |T| + 4 * B + 2 * ((NN : ℕ) * c) := by
  have hk : j.val + 1 ≤ Rank.r := j.2
  obtain ⟨k, hkd⟩ : ∃ k, k = j.val + 1 := ⟨_, rfl⟩
  rw [← hkd] at hk
  have kp := zero_lt_dC (E := E)
  have s1 : (1 : ℝ) ≤ 2 * dC E := by
    have : (1 : ℝ) ≤ dC E := by
      have := nonempty_complexPlaces₂ (E := E)
      exact_mod_cast Fintype.card_pos
    linarith
  have rW : (finrank E (StandardFlagSubspace₂ E k) : ℝ) = k := by rw [rkS (le_size_of_le_rank hk)]
  have cI := card_initialIndices (le_size_of_le_rank hk)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ i ∈ InitialIndices k, τ i := ⟨_, rfl⟩
  have low : deg (UnitaryToGeneralLinear ω) (StandardFlagSubspace₂ E k) + 2 * dC E * σ ≤ deg (UnitaryToGeneralLinear ω * UnitaryToGeneralLinear a) (StandardFlagSubspace₂ E k) := deg_add_le_deg_mul D _ σ fun w s h => by
    have r := row_lt (StandardFlagSubspace₂ E k) le_rfl _ w (fun i l a b => inv_entry_eq_zero_of_parabolic hk (pk k hk) w i l (q_lt hk a b)) h
    have inj := inj_of h
    have e1 : ∑ c, τ (s c) = ∑ i ∈ Finset.univ.image s, τ i := (Finset.sum_image (f := τ) fun _ _ _ _ e => inj e).symm
    have e2 : Finset.univ.image s = InitialIndices k := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hi
        simpa [InitialIndices] using r c
      · rw [Finset.card_image_of_injective _ inj, cI]
        simp [rkS (E := E) (le_size_of_le_rank hk)]
    rw [e1, e2, hσ]
  have upp : ∀ θ : ℝ, (∀ i ∈ InitialIndices k, θ - c ≤ τ i) → (∀ i, i ∉ InitialIndices k → τ i ≤ θ + c) → ∀ U : RationalSubspace₂ E,
      deg (UnitaryToGeneralLinear ω * UnitaryToGeneralLinear a) U ≤ B + 2 * dC E * (σ + θ * ((finrank E U : ℝ) - k) + (NN : ℕ) * c) := by
    intro θ hI hO U
    have := dle (x := UnitaryToGeneralLinear ω) D U (σ + θ * ((finrank E U : ℝ) - k) + (NN : ℕ) * c) fun s hs => by
      have e1 : ∑ c, τ (s c) = ∑ i ∈ Finset.univ.image s, τ i := (Finset.sum_image (f := τ) fun _ _ _ _ e => hs e).symm
      have q := comb τ (InitialIndices k) (Finset.univ.image s) θ c c0 hI hO
      rw [Finset.card_image_of_injective _ hs, cI, ← hσ] at q
      simp only [Finset.card_univ, Fintype.card_fin] at q
      rw [e1]
      linarith
    linarith [bu U]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = τ ⟨j.val, lt1 j.2⟩ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = τ ⟨j.val + 1, lt2 j.2⟩ := ⟨_, rfl⟩
  rw [← hμ, ← hν]
  have uμ := upp μ (fun i hi => by
      have hi' : (i : ℕ) < k := by simpa [InitialIndices] using hi
      rcases Nat.lt_or_ge (i : ℕ) j.val with e | e
      · have := cone i ⟨j.val, lt1 j.2⟩ e
        rw [← hμ] at this
        linarith
      · have : i = ⟨j.val, lt1 j.2⟩ := Fin.ext (by show (i : ℕ) = j.val; omega)
        rw [this, ← hμ]
        linarith)
    (fun i hi => by
      have hi' : k ≤ (i : ℕ) := by simpa [InitialIndices] using hi
      have := cone ⟨j.val, lt1 j.2⟩ i (by show j.val < (i : ℕ); omega)
      rw [← hμ] at this
      linarith)
  have uν := upp ν (fun i hi => by
      have hi' : (i : ℕ) < k := by simpa [InitialIndices] using hi
      have := cone i ⟨j.val + 1, lt2 j.2⟩ (by show (i : ℕ) < j.val + 1; omega)
      rw [← hν] at this
      linarith)
    (fun i hi => by
      have hi' : k ≤ (i : ℕ) := by simpa [InitialIndices] using hi
      rcases Nat.lt_or_ge (j.val + 1) (i : ℕ) with e | e
      · have := cone ⟨j.val + 1, lt2 j.2⟩ i e
        rw [← hν] at this
        linarith
      · have : i = ⟨j.val + 1, lt2 j.2⟩ := Fin.ext (by show (i : ℕ) = j.val + 1; omega)
        rw [this, ← hν]
        linarith)
  have bW : -B ≤ deg (UnitaryToGeneralLinear ω) (StandardFlagSubspace₂ E k) := hkd ▸ bl j
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * B + 2 * dC E * ((NN : ℕ) * c) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have g := sub_le_grayson_height (D := deg (UnitaryToGeneralLinear ω * UnitaryToGeneralLinear a)) (W := StandardFlagSubspace₂ E k) (S_ne_bot (by omega) (le_size_of_le_rank hk)) (S_ne_top hk)
    (2 * dC E * μ - Y) (2 * dC E * ν + Y)
    (fun U hU => by
      have hd := den hU
      have := uμ U
      unfold slope
      rw [le_div_iff₀ (by linarith)]
      rw [rW] at hd ⊢
      nlinarith [mul_nonneg Y0 (sub_nonneg.2 hd)])
    (fun U hU => by
      have hd := den hU
      have := uν U
      unfold slope
      rw [div_le_iff₀ (by linarith)]
      rw [rW] at hd ⊢
      nlinarith [mul_nonneg Y0 (sub_nonneg.2 hd)])
  have t' : gray (deg (UnitaryToGeneralLinear ω * UnitaryToGeneralLinear a)) (StandardFlagSubspace₂ E k) ≤ 2 * dC E * T := by
    simp only [bH, map_mul, ← hkd] at t
    rwa [one_div, inv_mul_le_iff₀ (by positivity)] at t
  by_contra hc
  push Not at hc
  have m1 := mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < 2 * dC E)
  have m2 : 2 * (dC E : ℝ) * T ≤ 2 * dC E * |T| := mul_le_mul_of_nonneg_left (le_abs_self T) (by positivity)
  have m3 : B ≤ 2 * dC E * B := by nlinarith
  rw [hY] at g
  nlinarith
theorem abs_le_rank_mul_of_steps (τ : Fin NN → ℝ) {K c : ℝ} (K0 : 0 ≤ K) (c0 : 0 ≤ c) (hrev : ∀ i, τ i.rev = -τ i)
    (cone : ∀ i l : Fin NN, i < l → τ l - τ i ≤ c)
    (step : ∀ (n : ℕ) (h : n < Rank.r), τ ⟨n, lt1 h⟩ - τ ⟨n + 1, lt2 h⟩ ≤ K) (i : Fin NN) :
    |τ i| ≤ Rank.r * (K + c) := by
  have P : ∀ m n (h : n < Rank.r), n + m + 1 = Rank.r → |τ ⟨n, lt1 h⟩| ≤ ((m : ℝ) + 1) * (K + c) := by
    intro m
    induction m with
    | zero =>
      intro n h e
      have r : (⟨n, lt1 h⟩ : Fin NN).rev = ⟨n + 1, lt2 h⟩ := Fin.ext (by
        rw [Fin.val_rev]; simp only [NN]; omega)
      have a := step n h
      have b := cone ⟨n, lt1 h⟩ ⟨n + 1, lt2 h⟩ (by show n < n + 1; omega)
      have q := hrev ⟨n, lt1 h⟩
      rw [r] at q
      rw [q] at a b
      simp only [Nat.cast_zero, zero_add, one_mul]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    | succ m ih =>
      intro n h e
      have h' : n + 1 < Rank.r := by omega
      have i1 := abs_le.1 (ih (n + 1) h' (by omega))
      have a := step n h
      have b := cone ⟨n, lt1 h⟩ ⟨n + 1, lt2 h⟩ (by show n < n + 1; omega)
      have e1 : (⟨n + 1, lt1 h'⟩ : Fin NN) = ⟨n + 1, lt2 h⟩ := rfl
      rw [e1] at i1
      push_cast
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have Q : ∀ n (h : n < Rank.r), |τ ⟨n, lt1 h⟩| ≤ Rank.r * (K + c) := by
    intro n h
    obtain ⟨m, hm⟩ : ∃ m, n + m + 1 = Rank.r := ⟨Rank.r - n - 1, by omega⟩
    refine (P m n h hm).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have : ((m + 1 : ℕ) : ℝ) ≤ Rank.r := by exact_mod_cast (by omega : m + 1 ≤ Rank.r)
    simpa using this
  rcases Nat.lt_or_ge (i : ℕ) Rank.r with e | e
  · exact Q i e
  · have := i.2
    have r : i.rev.val < Rank.r := by
      rw [Fin.val_rev]; simp only [NN] at this ⊢; omega
    have := Q _ r
    rw [show (⟨i.rev.val, lt1 r⟩ : Fin NN) = i.rev from rfl, hrev, abs_neg] at this
    exact this
theorem sieg (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (Ω : Set (AdelicUnitaryGroup E)) (c : ℝ) (hΩ : (UnitaryWhittaker.unitaryDatumH E Rank.r).IsΩ Ω) :
    ∃ C : ℝ, ∀ x t, (UnitaryWhittaker.unitaryDatumH E Rank.r).Sieg Ω c x t → ∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, bH j (γ * x) ≤ C * (1 + ‖t‖) := by
  obtain ⟨R, R1, hR⟩ := exists_height_bound_of_isCompact hΩ.1
  obtain ⟨M, M0, hM⟩ := deg_up (E := E) h1 h2
  have c0 := C0_pos (E := E)
  have lR := Real.log_nonneg R1
  have n1 := one_le_dimension₂
  obtain ⟨A5, hA5⟩ : ∃ A5, A5 = Real.log (1 + (NN : ℕ)) := ⟨_, rfl⟩
  have l5 : 0 ≤ A5 := by rw [hA5]; exact Real.log_nonneg (by linarith)
  obtain ⟨P, hP⟩ : ∃ P, P = ((NN : ℕ) : ℝ) * (2 * C0 E) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨2 * (M + P * (2 + Real.log R + A5)), fun x t hS j γ hγ => ?_⟩
  obtain ⟨ω, hω, a, k, hk, rfl, ha, _⟩ := hS
  obtain ⟨g, hg⟩ := exists_isRationalUnitaryPoint hγ
  have e : γ * (ω * a * k) = (γ * (ω * a)) * k := by group
  rw [e, right h1 j hk]
  have n0 := norm_nonneg t
  have hA := ht_a a t ha ‖t‖ fun i => by
    have := norm_le_pi_norm t i
    rwa [Real.norm_eq_abs] at this
  have ex1 : (1 : ℝ) ≤ Real.exp ‖t‖ := Real.one_le_exp n0
  have hA' : UnitaryWhittaker.ht a.1 ≤ (1 + (NN : ℕ)) * Real.exp ‖t‖ := by nlinarith
  have hy : UnitaryWhittaker.ht (ω * a).1 ≤ R * ((1 + (NN : ℕ)) * Real.exp ‖t‖) :=
    (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul ω.1 a.1).trans (mul_le_mul (hR ω hω) hA' (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht a.1]) (by linarith))
  have ly : Real.log (UnitaryWhittaker.ht (ω * a).1) ≤ Real.log R + (A5 + ‖t‖) := by
    have := Real.log_le_log (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (ω * a).1]) hy
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, ← hA5] at this
  obtain ⟨X, hX⟩ : ∃ X, X = M + P * (1 + (Real.log R + (A5 + ‖t‖))) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have hD : deg (UnitaryToGeneralLinear (γ * (ω * a))) (StandardFlagSubspace₂ E (j.val + 1)) ≤ X := by
    rw [trans h1 hg]
    refine (hM _ _).trans ?_
    rw [hX, ← mul_assoc, ← hP]
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (UnitaryWhittaker.ht (ω * a).1) ≤ 1 + (Real.log R + (A5 + ‖t‖))) P0
    linarith
  have gt := grayson_height_le_two_mul (adelicDegreeFunction h2 (UnitaryToGeneralLinear (γ * (ω * a)))) (S_ne_bot (by omega) (le_size_of_le_rank j.2)) (S_ne_top j.2) (deg_unitaryToGeneralLinear_top h2 _) X0 hD
  have kp := zero_lt_dC (E := E)
  have d := one_div_two_mul_le_one (E := E)
  have b1 : bH j (γ * (ω * a)) ≤ 1 / (2 * (dC E : ℝ)) * (2 * X) := mul_le_mul_of_nonneg_left gt (by positivity)
  have b2 : 1 / (2 * (dC E : ℝ)) * (2 * X) ≤ 1 * (2 * X) := mul_le_mul_of_nonneg_right d (by positivity)
  refine b1.trans (b2.trans ?_)
  rw [one_mul, hX]
  have m1 := mul_nonneg M0 n0
  have m2 := mul_nonneg P0 n0
  have m3 := mul_nonneg m2 lR
  have m4 := mul_nonneg m2 l5
  nlinarith
theorem cpt (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hs : UnitaryWhittaker.UnitarySiegelSetAll) (hU : UnitaryLift.Unr E) (T : ℝ) : ∃ Q, IsCompact Q ∧
    ∀ x : AdelicUnitaryGroup E, (∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, bH j (γ * x) ≤ T) → ∃ γ ∈ UnitaryWhittaker.ΓU _, ∃ y ∈ Q, x = γ * y := by
  obtain ⟨Ω, c, hΩ, hS⟩ := hs E _ _ (UnitaryWhittaker.unitaryDatumH E Rank.r) hU
  obtain ⟨R, R1, hR⟩ := exists_height_bound_of_isCompact hΩ.1
  obtain ⟨Rk, Rk1, hRk⟩ := exists_height_bound_on_compact_subgroup (E := E)
  obtain ⟨M, M0, hM⟩ := deg_up (E := E) h1 h2
  obtain ⟨Bl, Bl0, hBl⟩ := deg_lo (E := E) h1
  have c0 := C0_pos (E := E)
  have lR := Real.log_nonneg R1
  have n1 := one_le_dimension₂
  obtain ⟨P, hP⟩ : ∃ P, P = ((NN : ℕ) : ℝ) * (2 * C0 E) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = M + Bl + P * (1 + Real.log R) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have cn := abs_nonneg c
  have tn := abs_nonneg T
  obtain ⟨K, hK⟩ : ∃ K, K = |T| + 4 * B + 2 * ((NN : ℕ) * |c|) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨K3, hK3⟩ : ∃ K3, K3 = (Rank.r : ℝ) * (K + |c|) := ⟨_, rfl⟩
  have K30 : 0 ≤ K3 := by rw [hK3]; positivity
  obtain ⟨R3, hR3⟩ : ∃ R3, R3 = R * (1 + (NN : ℕ) * Real.exp K3) * Rk := ⟨_, rfl⟩
  refine ⟨_, isCompact_height_le R3, fun x hx => ?_⟩
  obtain ⟨γ, hγ, t, ω, hω, a, k, hk, e, ha, hc⟩ := hS x
  have D := isD a t ha
  have tT : ∀ j, bH j (ω * a) ≤ T := fun j => by
    have := hx j γ hγ
    rwa [e, right h1 j hk] at this
  have pk : ∀ k, k ≤ Rank.r → IsRealComponentInParabolic k ω := fun k hk => up_inf (hΩ.2 ω hω) hk
  have hlog : Real.log (UnitaryWhittaker.ht ω.1) ≤ Real.log R := Real.log_le_log (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht ω.1]) (hR ω hω)
  have c2 : ((NN : ℕ) : ℝ) * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht ω.1))) ≤ P * (1 + Real.log R) := by
    rw [hP, mul_assoc ((NN : ℕ) : ℝ)]
    have q1 : 1 + Real.log (UnitaryWhittaker.ht ω.1) ≤ 1 + Real.log R := by linarith
    have q2 : (0 : ℝ) ≤ 2 * C0 E := by linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q1 q2) (by positivity)
  have l0 := log_ht (E := E) ω.1
  have c3 : 0 ≤ ((NN : ℕ) : ℝ) * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht ω.1))) := by positivity
  have cone : ∀ i l : Fin NN, i < l → (t ∘ ix) l - (t ∘ ix) i ≤ |c| := fun i l h =>
    (hc (ix i) (ix l) (wt_lt h)).trans (le_abs_self c)
  have hrev : ∀ i : Fin NN, (t ∘ ix) i.rev = -(t ∘ ix) i := fun i => by
    have := a_neg a t ha (ix i)
    simp only [Function.comp, index_rev_eq_swap]
    linarith
  have bd := abs_le_rank_mul_of_steps (t ∘ ix) K0 cn hrev cone fun n h => by
    have := tb h1 h2 (T := T) (c := |c|) B0 cn D pk cone (fun j => by
        have := hBl ω j
        rw [hB]
        have : 0 ≤ P * (1 + Real.log R) := by positivity
        linarith) (fun U => by
        have := hM ω U
        rw [hB]
        linarith) ⟨n, h⟩ (tT _)
    rw [hK]
    exact this
  have tK : ∀ i, |t i| ≤ K3 := fun i => by
    obtain ⟨i', rfl⟩ := ix.surjective i
    rw [hK3]
    exact bd i'
  have hA := ht_a a t ha K3 tK
  have hk' := hRk k hk
  have hy : UnitaryWhittaker.ht (γ * x : AdelicUnitaryGroup E).1 ≤ R3 := by
    rw [e, hR3]
    refine (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul (ω * a).1 k.1).trans (mul_le_mul ?_ hk' (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht k.1]) (by positivity))
    exact (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul ω.1 a.1).trans (mul_le_mul (hR ω hω) hA (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht a.1]) (by linarith))
  exact ⟨γ⁻¹, inv_mem hγ, γ * x, ⟨hy, by rw [UnitaryWhittaker.LatticeUnimodularity.ht_inv (UnitaryWhittaker.unitaryDatumH E Rank.r)]; exact hy⟩, by group⟩
end UnitarySiegelCompactness
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open UnitaryColumnRank UnitaryParabolicComparison UnitaryTorusHeight UnitarySiegelCompactness
theorem htU_holds [IwahoriModel.Rank] : HtU := fun h1 h2 hs _ E _ _ hU =>
  ⟨bH, {
    inv := fun j γ hγ hp x => inv h1 j hγ hp x
    uniq := fun j γ hγ x p p' => uniq h1 h2 j hγ p p'
    right := fun j k hk x => right h1 j hk x
    cont := continuous_unitaryHeight h1 h2
    lip := lipschitz_exists_abs_unitaryHeight_mul_sub_le h1 h2
    up := fun j p a t hp ha t0 => up h2 j hp ha t0
    cmp := fun j j' ne γ hγ p a t hp ha t0 b0 b1 => cmp h1 h2 j j' hγ hp ha t0 b0 b1
    cpt := cpt h1 h2 hs hU
    sieg := sieg h1 h2 }⟩
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃ ix4)
open ArithmeticGroupCohomology (IsLev)
open LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryLatticeDatum
variable [Rank]
theorem unipotentRadical_mul_comm {E : Type} [Field E] [NumberField E] {w : Pl E} (c : Fin (2 * Rank.r)) (a b : MaximalUnipotentRadical w c) : a * b = b * a := by
  refine Subtype.ext (Units.ext ?_)
  exact UnitarySmoothExtensions.rad_comm (wt := fun a => if a ≤ c then 1 else 0) (fun x => by by_cases h : x ≤ c <;> simp [h])
    (SymplecticTransfer.mem_unipotentRadicalGL.1 a.2) (SymplecticTransfer.mem_unipotentRadicalGL.1 b.2)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def jH {l : UnitaryWeight E} (u : UnitaryGroupDatum l) {w : Pl E} (j : GLv (Fin (2 * Rank.r)) w →* UUa E) : GLv (Fin (2 * Rank.r)) w →* u.g.H where
  toFun t := u.g.e.symm (1, u.ef.symm (j t))
  map_one' := by apply u.g.e.injective; simp
  map_mul' a b := by apply u.g.e.injective; simp
theorem equiv_localEmbedding_apply {l : UnitaryWeight E} (u : UnitaryGroupDatum l) {w : Pl E} (j : GLv (Fin (2 * Rank.r)) w →* UUa E) (t) : u.g.e (jH u j t) = (1, u.ef.symm (j t)) :=
  u.g.e.apply_symm_apply _
theorem isClosedEmbedding_localEmbedding {l : UnitaryWeight E} (u : UnitaryGroupDatum l) {w : Pl E} (hw : cP w ≠ w) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) :
    Topology.IsClosedEmbedding (jH u j) := by
  refine Function.LeftInverse.isClosedEmbedding (f := fun x => unitaryLocalComponent w (u.ef (u.g.e x).2)) (fun t => ?_)
    ((cmp_cont w).comp (u.ef.continuous.comp (continuous_snd.comp u.g.e.continuous))) ?_
  · simp [equiv_localEmbedding_apply, hj.self]
  · exact u.g.e.symm.continuous.comp (continuous_const.prodMk (u.ef.symm.continuous.comp (j_cont hw hj)))
theorem core {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumH E Rank.r)) {w : Pl E} (hw : cP w ≠ w) {j : GLv (Fin (2 * Rank.r)) w →* UUa E}
    (hj : IsLocalUnitaryEmbedding w j) {φ : u.g.H → ℂ} (hφ : Continuous φ)
    (hin : ∀ c : Fin (2 * Rank.r), c.val + 1 ≤ Rank.r → ∀ ν : Measure (MaximalUnipotentRadical w c), ν.IsHaarMeasure → ∀ X Y, ∫ t, φ (X * jH u j t.1 * Y) ∂ν = 0) :
    CuspFn u.g.𝒩 φ := by
  intro U hU ν hν x y
  have Uc := u.g.closed U hU
  obtain ⟨U', ⟨j', h1, h2, rfl⟩, rfl⟩ := (u.rad U).1 hU
  have h2' : j' ≤ Rank.r := h2
  let c₀ : Fin (2 * Rank.r) := ⟨j' - 1, by omega⟩
  have hc : c₀.val + 1 ≤ Rank.r := by show j' - 1 + 1 ≤ Rank.r; omega
  have hcj : c₀.val + 1 = j' := by show j' - 1 + 1 = j'; omega
  have lU : LG ((UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j')).comap u.eH.toMulEquiv.toMonoidHom) := UnitarySmoothExtensions.locallyCompactGroup_of_isClosed _ Uc
  have lT : LG (MaximalUnipotentRadical w c₀) := by
    have : LG (GLv (Fin (2 * Rank.r)) w) := SimpleTraceFormula.Soft.locallyCompactGroup_localGL w
    exact UnitarySmoothExtensions.locallyCompactGroup_of_isClosed _ (SymplecticTransfer.isClosed_unipotentRadicalGL _)
  have hR : ν.IsMulRightInvariant := isMulRightInvariant_of_map (radicalEquiv u _) ν
    ((hM.2.2.2.2 ((UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j') (parabolicWeight_swap j' h2' h1) (parabolicWeight_mono j' h2' h1)).2 _ ((radicalEquiv u _).isHaarMeasure_map ν))
  have : IsTwoSidedHaarMeasure ν := LatticeDatumSpectrum.unimodularHaar_of_isMulRightInvariant ν
  let ν' : Measure (MaximalUnipotentRadical w c₀) := Measure.haar
  have : ν'.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (MaximalUnipotentRadical w c₀)).IsHaarMeasure
  have : IsTwoSidedHaarMeasure ν' := UnitarySmoothExtensions.unimodularHaar_of_comm (unipotentRadical_mul_comm c₀) ν'
  let i : MaximalUnipotentRadical w c₀ →* ((UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j')).comap u.eH.toMulEquiv.toMonoidHom) :=
    ((jH u j).comp (MaximalUnipotentRadical w c₀).subtype).codRestrict _ fun t => by
      have m := mem_rad u (jH u j t.1) (by rw [equiv_localEmbedding_apply]) (w := w) (c := c₀) hc (by simpa [equiv_localEmbedding_apply, hj.self] using t.2)
        (fun v a b => by simpa [equiv_localEmbedding_apply] using hj.other t.1 v a b)
      rwa [hcj] at m
  have hi : Topology.IsClosedEmbedding i := by
    have e : Topology.IsClosedEmbedding (Subtype.val ∘ i) :=
      (isClosedEmbedding_localEmbedding u hw hj).comp (SymplecticTransfer.isClosed_unipotentRadicalGL _).isClosedEmbedding_subtypeVal
    exact (Topology.IsClosedEmbedding.of_comp_iff Uc.isClosedEmbedding_subtypeVal).1 e
  obtain ⟨-, -, -, -, h5, -⟩ := SimpleTraceFormula.qm' _ _ ν' ν i hi
  let f : _ → ℂ := fun v : ((UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j')).comap u.eH.toMulEquiv.toMonoidHom) => φ (x * v.1 * y)
  have mf : Measurable f := (hφ.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).measurable
  by_cases hI : Integrable f ν
  · show ∫ v, f v ∂ν = 0
    rw [← (h5 f mf hI).2]
    have z : ∀ v, ∫ t, f (i t * v) ∂ν' = 0 := fun v => by
      have := hin c₀ hc ν' inferInstance x (v.1 * y)
      have e : ∀ t, f (i t * v) = φ (x * jH u j t.1 * (v.1 * y)) := fun t => by
        show φ (x * (jH u j t.1 * v.1) * y) = _
        simp only [mul_assoc]
      simp only [e]
      exact this
    refine (integral_congr_ae (Filter.Eventually.of_forall z)).trans ?_
    exact integral_zero _ _
  · exact integral_undef hI
theorem testFunction_factor_at_place (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) (W : UnitaryTraceComparison.Half E) (τ : UnitaryTraceFormula.ProductTestFunction₅ E (2 * Rank.r)) {w : Pl E} (hw : w ∈ W.W) (A1 A2 B : SimpleTraceFormula.GF E (2 * Rank.r))
    (hB : ∀ v, v ≠ w → v ≠ cP w → SimpleTraceFormula.cp v B = 1) :
    UnitaryTraceFormula.fG W τ (A1 * B * A2) = (if ∀ v, cP v = v → SimpleTraceFormula.cp v (A1 * A2) ∈ UnitaryTraceFormula.Kw v (2 * Rank.r) then
      ∏ᶠ v ∈ W.W \ {w}, τ.f v (SimpleTraceFormula.cp v (A1 * A2)) else 0) * τ.f w (SimpleTraceFormula.cp w A1 * SimpleTraceFormula.cp w B * SimpleTraceFormula.cp w A2) := by
  have hwc : cP w ≠ w := OrbitalEulerProduct.W_ne W hw
  have e : ∀ v, v ≠ w → v ≠ cP w → SimpleTraceFormula.cp v (A1 * B * A2) = SimpleTraceFormula.cp v (A1 * A2) := fun v a b => by
    simp only [map_mul, hB v a b, mul_one]
  have n : ∀ v, cP v = v → v ≠ w ∧ v ≠ cP w := fun v h => ⟨fun a => hwc (a ▸ h), fun a => hwc (by
    rw [a] at h
    exact ((AutomorphyLiftingStatement.cPl_cPl w).symm.trans h).symm)⟩
  unfold UnitaryTraceFormula.fG
  have c : (∀ v, cP v = v → SimpleTraceFormula.cp v (A1 * B * A2) ∈ UnitaryTraceFormula.Kw v (2 * Rank.r)) ↔ ∀ v, cP v = v → SimpleTraceFormula.cp v (A1 * A2) ∈ UnitaryTraceFormula.Kw v (2 * Rank.r) :=
    forall_congr' fun v => forall_congr' fun h => by rw [e v (n v h).1 (n v h).2]
  simp only [c]
  split_ifs with hc
  · have fs : (W.W \ {w} ∩ Function.mulSupport fun v => τ.f v (SimpleTraceFormula.cp v (A1 * B * A2))).Finite :=
      (Filter.eventually_cofinite.1 (OrbitalEulerProduct.f_ae hS τ (A1 * B * A2))).subset Set.inter_subset_right
    have ins : W.W = insert w (W.W \ {w}) := by
      ext v; by_cases h : v = w <;> simp [h, hw]
    conv_lhs => rw [ins]
    rw [finprod_mem_insert' _ (by simp) fs, mul_comm]
    congr 1
    · exact finprod_mem_congr rfl fun v hv => by
        rw [e v hv.2 fun a => W.disj w hw (by show cP w ∈ W.W; rw [← a]; exact hv.1)]
    · rw [map_mul, map_mul]
  · simp
theorem e3 {H G Gf : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group Gf] [TopologicalSpace Gf]
    (e : H ≃ₜ* G × Gf) {T : H} {J : Gf} (eT : e T = (1, J)) (X Y : H) :
    (e (X * T * Y)).1 = (e X).1 * (e Y).1 ∧ (e (X * T * Y)).2 = (e X).2 * J * (e Y).2 := by
  rw [map_mul, map_mul, eT]
  simp
set_option maxHeartbeats 1000000 in
theorem cusp_fn (h0 : UnitaryTraceFormula.LocalInputs₃) (hTM : UnitaryWhittaker.UnitaryMeasureAll) (hLoc : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) (hU : UnitaryLift.Unr E) {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (a : u.A.ArchimedeanUnitaryProduct → ℂ) (W : UnitaryTraceComparison.Half E)
    (τ : UnitaryTraceFormula.ProductTestFunction₅ E (2 * Rank.r)) (ac : Continuous a) (hc : ∃ w ∈ W.W, CuspLoc (τ.f w)) :
    CuspFn u.g.𝒩 (u.g.tensorTestFunction₂ a fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) := by
  obtain ⟨w, hw, cu⟩ := hc
  have hwc : cP w ≠ w := OrbitalEulerProduct.W_ne W hw
  obtain ⟨j, hj, -⟩ := hLoc E w hwc
  have hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumH E Rank.r) := hTM E _ _ (UnitaryWhittaker.unitaryDatumH E Rank.r) hU
  have SA : SoftAt u.A := h0.2.2.2.2.1 E u.𝔅 (2 * Rank.r) u.A (by have := Rank.pos; omega)
  have hS : SimpleTraceFormula.Soft E (2 * Rank.r) := h0.2.2.2.1 E (2 * Rank.r)
  have lcf := (LocallySymmetricDeRham.ReindexWeightContinuity.unitaryGroup_locallyCompact u.q hS SA W τ).1
  have hφ : Continuous (u.g.tensorTestFunction₂ a fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) :=
    (ac.comp (continuous_fst.comp u.g.e.continuous)).mul (lcf.continuous.comp (continuous_snd.comp u.g.e.continuous))
  refine core u hM hwc hj hφ fun c hc ν hν X Y => ?_
  have eB : ∀ (v : Pl E) (t : GLv (Fin (2 * Rank.r)) w), SimpleTraceFormula.cp v (u.q.e (u.ef.symm (j t)).1) =
      SimpleTraceFormula.cp v u.q.x₀ * unitaryLocalComponent v (j t) * (SimpleTraceFormula.cp v u.q.x₀)⁻¹ := fun v t => by
    rw [u.qe, ContinuousMulEquiv.apply_symm_apply]
  have e1 : ∀ t : MaximalUnipotentRadical w c, u.g.tensorTestFunction₂ a (fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) (X * jH u j t.1 * Y) =
      a ((u.g.e X).1 * (u.g.e Y).1) * ((if ∀ v, cP v = v → SimpleTraceFormula.cp v (u.q.e (u.g.e X).2.1 * u.q.e (u.g.e Y).2.1) ∈ UnitaryTraceFormula.Kw v (2 * Rank.r) then
        ∏ᶠ v ∈ W.W \ {w}, τ.f v (SimpleTraceFormula.cp v (u.q.e (u.g.e X).2.1 * u.q.e (u.g.e Y).2.1)) else 0) *
      τ.f w ((SimpleTraceFormula.cp w (u.q.e (u.g.e X).2.1) * SimpleTraceFormula.cp w u.q.x₀) * t.1 * ((SimpleTraceFormula.cp w u.q.x₀)⁻¹ * SimpleTraceFormula.cp w (u.q.e (u.g.e Y).2.1)))) := fun t => by
    have s := testFunction_factor_at_place hS W τ hw (u.q.e (u.g.e X).2.1) (u.q.e (u.g.e Y).2.1) (u.q.e (u.ef.symm (j t.1)).1) (fun v a b => by
      rw [eB, hj.other t.1 v a b]; simp)
    rw [eB, hj.self] at s
    obtain ⟨p1, p2⟩ := e3 u.g.e (equiv_localEmbedding_apply u j t.1) X Y
    show a (u.g.e (X * jH u j t.1 * Y)).1 * UnitaryTraceFormula.fG W τ (u.q.e (u.g.e (X * jH u j t.1 * Y)).2.1) = _
    have p3 : u.q.e ((u.g.e X).2 * u.ef.symm (j t.1) * (u.g.e Y).2).1 =
        u.q.e (u.g.e X).2.1 * u.q.e (u.ef.symm (j t.1)).1 * u.q.e (u.g.e Y).2.1 := by
      simp only [Subgroup.coe_mul, map_mul]
    rw [p1, p2, p3, s]
    simp only [mul_assoc]
  simp only [e1, integral_const_mul]
  rw [cu c ⟨⟨2 * Rank.r - 1, by omega⟩, by show c.val < 2 * Rank.r - 1; omega⟩ ν hν _ _]
  simp
end AutomorphicCohomology.UnitaryLatticeDatum
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃ ix4)
open ArithmeticGroupCohomology (IsLev)
open LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryLatticeDatum
variable [Rank]
theorem okU : UnitaryCohomologyComparison := by
  intro hC h0 hTM hLoc E _ _ hU l u
  refine ⟨fun a W τ ac as hc => cusp_fn h0 hTM hLoc hU u a W τ ac hc, lattice_discrete u.g, fun L S hL => ?_⟩
  obtain ⟨J, hJ, hK, hJS⟩ := hL.prod
  obtain ⟨J', hJ', hJS', hk⟩ := hL.ker
  have hKc : IsCompact (L.K : Set (UUa E)) := hK ▸ prod_cpt hJ
  have hO : OpenLev (u.lev L) := openLev_of u.ef L hKc (unitaryProductLevel₂ J ⊓ unitaryProductLevel₂ J') ((prod_open hJ).inter (prod_open hJ'))
    ((prod_cpt hJ).inter_right (prod_closed hJ')) (hK ▸ inf_le_left) (fun x hx => hk x hx.2)
  refine ⟨hO, u.ef.toHomeomorph.isCompact_preimage.2 hKc, fun x hx => ?_,
    fun T _ _ a => ⟨pullAct u.ef a, fun t => rfl, fun k => coh_u hC u a k⟩,
    fun w hwS hT => ⟨cusp_lev u L hT, fun j hj ρ hg ⟨y, y0, hy⟩ => ?_⟩⟩
  · have m : u.ef x ∈ unitaryProductLevel₂ J := hK ▸ hx
    exact mem_prod.2 fun w => (hJ.1 w).2 (mem_prod.1 m w)
  · obtain ⟨j', hj', hx⟩ := hT
    obtain rfl : j = j' := (hLoc E w (hL.split w hwS).1).unique hj hj'
    exact sc_of hx ρ hg y y0 hy
end AutomorphicCohomology.UnitaryLatticeDatum
end
end
section
set_option linter.unusedVariables false
namespace AutomorphicCohomology
variable [IwahoriModel.Rank]
theorem cuspU_holds : UnitaryGroupCusps := fun hI hS hH hD E _ _ hU l u b hb =>
  ⟨UnitaryWeightGrading.cusps u (hI E _ _ (UnitaryWhittaker.unitaryDatumH E IwahoriModel.Rank.r) hU) (hH E _) hb,
    UnitaryWeightGrading.decA u (hS E _ _ (UnitaryWhittaker.unitaryDatumH E IwahoriModel.Rank.r) hU) (hD E _ _ (UnitaryWhittaker.unitaryDatumH E IwahoriModel.Rank.r) hU) hb _ fun _ _ => rfl⟩
theorem unitaryCohomologyComparison_holds : UnitaryCohomologyComparison := UnitaryLatticeDatum.okU
end AutomorphicCohomology
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc trR finiteRankTrace₃ opR IsTwoSidedHaarMeasure)
open UnitaryBaseChange (IsIrreducibleSubrepresentation IsSmoothAdmissibleUnitarisable Arc)
open UnitaryTraceFormula UnitaryTraceFormula.CharacterIndependence
open scoped Classical SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DegreeParitySpherical
open LocallySymmetricDeRham.TraceExpansionComparison
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (n + 1)} [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
theorem half (h1 : SpectralInputs) (up : Up) (ke : Key) (hB : IsLargeCMField E (n + 1)) (l : AlgebraicWeight₂ (A0 E n)) (D : DefiniteUnitaryForms₂ l) (q : HermitianMatrixFrame A)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {K : ℕ} (V : Fin K → Submodule ℂ M.Y) (hV : ∀ j, ∀ g, ∀ y ∈ V j, M.π g y ∈ V j)
    (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) [IsTwoSidedHaarMeasure μ] (hv : μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} ≠ 0) (C : ℂ)
    (hSt : ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)), (∃ w ∈ W.W, SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
      ∑ j : Fin K, (-1 : ℂ) ^ j.val * trR μ (subrepOfInvariant₂ M (V j) (hV j)) (fun x => fG W τ (q.e x.1)) =
        μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} * (2 * C) * St W (wt l) τ)
    {N : Submodule ℂ M.Y} (j₀ : Fin K) (irr : IsIrreducibleSubrepresentation M N) (hN : N ≤ V j₀) (sphN : IsSphericalAtInertPlaces q M N) {S : Finset (Pl E)}
    {ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)} {w₀ : Pl E}
    (hρ : ∀ w, cP w ≠ w → IsSplitLocalComponent q M N w (ρ w) ∧ (w ∉ S → (ρ w).Sph)) (w₀S : w₀ ∈ S) (sc : AutomorphicRepresentationsGL.SC (ρ w₀))
    {v : Pl E} (hOd : ∀ (N' : Submodule ℂ M.Y) (j : Fin K), IsIrreducibleSubrepresentation M N' → N' ≤ V j → Odd (j₀.val + j.val) → IsSphericalAtInertPlaces q M N' →
      (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → IsSplitLocalComponent q M N' w (ρ w)) → ∀ ρ', IsSplitLocalComponent q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (PrincipalCongruenceSubgroup₆ v (n + 1) 1))
    {W : UnitaryTraceComparison.Half E} (w₀W : w₀ ∈ W.W) (vW : v ∈ W.W) (vS : v ∉ S) :
    ∃ Pi : Cusp E (Fin (n + 1)), Coh l.a Pi ∧ SphIn Pi ∧ ∀ w ∈ W.W, w ≠ v → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (Pi.loc w) := by
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h1
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have pos := Nat.succ_pos n
  have cc : ∀ x : Pl E, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have spW : ∀ w ∈ W.W, cP w ≠ w := fun w hw => (W.spec w).2 (.inl hw)
  obtain ⟨ιD, cD, YD, σD, gD⟩ := gpk h0 hH lo E (n + 1) _ _ D.q pos D.M D.tr.1 W
  obtain ⟨ιM, cM, YM, σM, gM⟩ := gpk h0 hH lo E (n + 1) _ _ q pos M hM W
  have hg := fun j => gpk h0 hH lo E (n + 1) _ _ q pos (subrepOfInvariant₂ M (V j) (hV j)) (hm_subrepOfInvariant _ hM) W
  choose ι c Y σ gx using hg
  obtain ⟨μ', hμ⟩ := mu E hB.1.1
  have cof := (hT hO E w₀ 1 1 μ').2.2.2.2.2
  let R : Finset (Pl E) := (Filter.eventually_cofinite.1 cof).toFinset
  have un' : UnrOff μ' R := fun w hw x hx => by
    by_contra q'
    exact hw ((Set.Finite.mem_toFinset _).2 fun z => q' (z x hx))
  obtain ⟨X, xo, xr, xk⟩ := ke E W μ' R hμ un' n hB l D ιD cD YD σD gD
  let S₁ : Finset (Pl E) := S ∪ R ∪ {v}
  let T : Finset (Pl E) := S₁.filter (· ∈ W.W)
  have hT' : ∀ w, w ∈ T ↔ w ∈ S₁ ∧ w ∈ W.W := fun w => Finset.mem_filter
  have hR : R ⊆ S₁ := fun w hw => by simp [S₁, hw]
  have vS₁ : v ∈ S₁ := by simp [S₁]
  have wS₁ : w₀ ∈ S₁ := by simp [S₁, w₀S]
  have ne0 : w₀ ≠ v := fun e => vS (e ▸ w₀S)
  have vT : v ∈ T := (hT' v).2 ⟨vS₁, vW⟩
  have w₀T : w₀ ∈ T.erase v := Finset.mem_erase.2 ⟨ne0, (hT' w₀).2 ⟨wS₁, w₀W⟩⟩
  have offS : ∀ w, w ∉ S₁ → w ∉ S := fun w hw e => hw (by simp [S₁, e])
  have em : (N.comap (V j₀).subtype).map (V j₀).subtype = N := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 hN
  obtain ⟨i₀, hi⟩ := (gx j₀).all _ (irr_comap (hV j₀) irr hN) (sph_comap q (hV j₀) hN sphN)
  have lN : ∀ w ∈ W.W, IsSplitLocalComponent q M N w (σ j₀ i₀ w) := fun w hw => by
    have := loc_map q (hV j₀) (hi w hw)
    rwa [em] at this
  have gσ : ∀ j i, ∀ w ∈ W.W, (σ j i w).Good := fun j i w hw => (((gx j).irr i).2.2 w hw).1.1
  have gσD : ∀ i, ∀ w ∈ W.W, (σD i w).Good := fun i w hw => ((gD.irr i).2.2 w hw).1.1
  have iρ : ∀ w ∈ W.W, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (σ j₀ i₀ w) := fun w hw =>
    (gM.uniq N irr w (spW w hw)).2 _ _ (hρ w (spW w hw)).1 (lN w hw)
  let lam : Pl E → Multiset ℂ := fun w => AutomorphicTensorProduct.sat (σ j₀ i₀ w)
  have sσ : ∀ w ∈ W.W, w ∉ S → (σ j₀ i₀ w).Sph := fun w hw hs => by
    have gr := (hρ w (spW w hw)).1.1
    obtain ⟨-, -, h3, -⟩ := lo hO hH E (n + 1) w pos (ρ w) gr
    exact (h3 _ (iρ w hw)).2.1.2 ((hρ w (spW w hw)).2 hs)
  have allW : ∀ f : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w), (∀ w ∈ W.W, (f w).Good) →
      (∀ w ∈ W.W, w ∉ S₁ → (f w).Sph ∧ AutomorphicTensorProduct.sat (f w) = lam w) → (∀ w ∈ T.erase v, AutomorphicRepresentationsGL.IsIsomorphicRep (f w) (σ j₀ i₀ w)) →
      ∀ w ∈ W.W, w ≠ v → AutomorphicRepresentationsGL.IsIsomorphicRep (f w) (ρ w) := fun f gf a b w hw e => by
    refine iso_tr ?_ (iso_symm (iρ w hw))
    by_cases wT : w ∈ T
    · exact b w (Finset.mem_erase.2 ⟨e, wT⟩)
    · have hs : w ∉ S₁ := fun q' => wT ((hT' w).2 ⟨q', hw⟩)
      obtain ⟨-, -, -, -, -, -, -, h8⟩ := lo hO hH E (n + 1) w pos (σ j₀ i₀ w) (gσ _ _ w hw)
      obtain ⟨p1, p2⟩ := a w hw hs
      exact iso_symm ((h8 (sσ w hw (offS w hs))).2.2.2.2.2 _ (gf w hw) p1 p2)
  have spl0 := spW w₀ w₀W
  obtain ⟨m₀, hm⟩ := ex_m0 hO hH lo (fun w hw => gσ j₀ i₀ w hw)
  obtain ⟨-, ⟨l', y, hl', ly⟩, -, -, e, e0, he⟩ := (sco E w₀ (n + 1) (SymplecticTransfer.normalizedHaar _ (Kw w₀ (n + 1) : Set (GLv (Fin (n + 1)) w₀))) pos).2 (ρ w₀) sc
  obtain ⟨L, Cu, -, tr1, -⟩ := he l' y hl'
  obtain ⟨m₁, b₁⟩ := (hO E w₀ (n + 1)).2.2.2.2.2.2.1 _ L
  have t₁ : trK (σ j₀ i₀ w₀) (SimpleTraceFormula.fW (ρ w₀) l' y) ≠ 0 := by
    have : trK (ρ w₀) (SimpleTraceFormula.fW (ρ w₀) l' y) = trK (σ j₀ i₀ w₀) (SimpleTraceFormula.fW (ρ w₀) l' y) := SimpleTraceFormula.SmoothConvolutionOperator.tr_iso sc.2.1.1 (iρ w₀ w₀W) L
    rw [← this]
    show SimpleTraceFormula.trR _ (ρ w₀) (SimpleTraceFormula.fW (ρ w₀) l' y) ≠ 0
    rw [tr1, ly]; simpa using e0
  let m : Pl E → ℕ := Function.update m₀ w₀ m₁
  let f₀ : ∀ w : Pl E, GLv (Fin (n + 1)) w → ℂ := Function.update (fun w => congruenceSubgroupIndicator w (n + 1) (m₀ w)) w₀ (SimpleTraceFormula.fW (ρ w₀) l' y)
  have mw : m w₀ = m₁ := Function.update_self ..
  have fw : f₀ w₀ = SimpleTraceFormula.fW (ρ w₀) l' y := Function.update_self ..
  have mo : ∀ w, w ≠ w₀ → m w = m₀ w := fun w e => Function.update_of_ne e ..
  have fo : ∀ w, w ≠ w₀ → f₀ w = congruenceSubgroupIndicator w (n + 1) (m₀ w) := fun w e => Function.update_of_ne e ..
  obtain ⟨fk, hk, hZ, -⟩ := (hIn hO lo E (n + 1) pos).2 v
  let ιs := oI ιD ι
  let cs := optionIndexCount cD c
  let σs : ∀ o, ιs o → ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w) := oS σD σ
  let z : Option (Fin K) → ℂ := fun o => o.elim (-((-1 : ℂ) ^ j₀.val * C)) fun j => (-1 : ℂ) ^ (j.val + j₀.val)
  let Q : Option (Fin K) → Prop := fun o => ∃ j : Fin K, o = some j ∧ Even (j.val + j₀.val)
  have ok : ∀ o, (auxiliaryDatum (ιs o) (fun i => (cs o i : ℂ)) (σs o)).Ok W ∅ := fun o => by
    cases o
    · exact gD.ok
    · exact (gx _).ok
  have cp' : ∀ o i, 0 < cs o i := fun o i => by
    cases o
    · exact gD.pos i
    · exact (gx _).pos i
  have ga : ∀ o i, ∀ w ∈ W.W, (σs o i w).Good := fun o i w hw => by
    cases o
    · exact gσD i w hw
    · exact gσ _ i w hw
  have hvol : ((μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv
  have hval : ∀ τ : ProductTestFunction₅ E (n + 1), (∃ w ∈ W.W, SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
      ∑ j : Fin K, (-1 : ℂ) ^ j.val * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).val W τ = (2 * C) * X.val W τ := fun τ rg cl => by
    have t := hSt W τ rg cl
    have u1 : ∀ j, trR μ (subrepOfInvariant₂ M (V j) (hV j)) (fun x => fG W τ (q.e x.1)) =
        μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).val W τ := fun j =>
      ((gx j).tr μ inferInstance inferInstance τ).2
    simp only [u1] at t
    have st : St W (wt l) τ = X.val W τ := xr τ rg
    rw [st] at t
    refine mul_left_cancel₀ hvol ?_
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (t.trans (by ring))
    ring
  have hid : ∀ (k : ℕ) (τ : ProductTestFunction₅ E (n + 1)), IsRegularUnitOutside W S₁ v τ → τ.f v = fk k → (∀ w ∈ T.erase v, (w = w₀ → CuspLoc (τ.f w))) →
      ∑ o, z o * (auxiliaryDatum (ιs o) (fun i => (cs o i : ℂ)) (σs o)).part W S₁ lam τ = 0 := fun k τ gt _ pq => by
    have c0 : CuspLoc (τ.f w₀) := pq w₀ w₀T rfl
    have id1 := ident hO hH hS (fun j => auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)) X (fun j => (-1 : ℂ) ^ j.val) (2 * C)
      (fun j => EvenRankSpectralSide.expansion_admissible_mono (gx j).ok (Finset.empty_subset _)) xo hR vS₁ vW wS₁ w₀W hval lam τ gt c0
    have id2 := (xk S₁ v lam τ hR vS₁ vW gt).2 (.inr ⟨w₀, wS₁, w₀W, c0⟩)
    rw [Fintype.sum_option]
    show -((-1 : ℂ) ^ j₀.val * C) * (auxiliaryDatum ιD (fun i => (cD i : ℂ)) σD).part W S₁ lam τ +
      ∑ j : Fin K, (-1 : ℂ) ^ (j.val + j₀.val) * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).part W S₁ lam τ = 0
    have e1 : ∑ j : Fin K, (-1 : ℂ) ^ (j.val + j₀.val) * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).part W S₁ lam τ =
        (-1 : ℂ) ^ j₀.val * ∑ j : Fin K, (-1 : ℂ) ^ j.val * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).part W S₁ lam τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
    rw [e1, id1, id2]
    ring
  have hb1 : ∀ (j : Fin K) (i : ι j), Odd (j₀.val + j.val) → (∀ w ∈ W.W, w ∉ S₁ → (σ j i w).Sph ∧ AutomorphicTensorProduct.sat (σ j i w) = lam w) →
      (∀ w ∈ T.erase v, AutomorphicRepresentationsGL.IsIsomorphicRep (σ j i w) (σ j₀ i₀ w)) → ∀ k, trK (σ j i v) (fk k) = 0 := fun j i od a b k => by
    have irrN : IsIrreducibleSubrepresentation M ((Y j i).map (V j).subtype) := irr_map (hV j) ((gx j).irr i).1
    have leN : (Y j i).map (V j).subtype ≤ V j := Submodule.map_subtype_le _ _
    have sphN' : IsSphericalAtInertPlaces q M ((Y j i).map (V j).subtype) := sph_map q (hV j) ((gx j).irr i).2.1
    have Lm : ∀ w ∈ W.W, IsSplitLocalComponent q M ((Y j i).map (V j).subtype) w (σ j i w) := fun w hw =>
      loc_map q (hV j) (((gx j).irr i).2.2 w hw).1
    have aw := allW (σ j i) (gσ j i) a b
    have lc : ∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → IsSplitLocalComponent q M ((Y j i).map (V j).subtype) w (ρ w) := fun w sw e1 e2 => by
      by_cases wW : w ∈ W.W
      · exact locW_of_iso (Lm w wW) (hρ w sw).1.1 (aw w wW e1)
      · have wc : cP w ∈ W.W := ((W.spec w).1 sw).resolve_left wW
        have ne : cP w ≠ v := fun e => e2 (by rw [← e, cc])
        have a1 : IsSplitLocalComponent q M ((Y j i).map (V j).subtype) (cP w) (ρ (cP w)) :=
          locW_of_iso (Lm _ wc) (hρ _ (spW _ wc)).1.1 (aw _ wc ne)
        have a2 := loc_rc q rfl (cc w) a1
        have a3 := loc_rc q rfl (cc w) (hρ _ (spW _ wc)).1
        exact locW_of_iso a2 (hρ w sw).1.1 ((gM.uniq N irr w sw).2 _ _ a3 (hρ w sw).1)
    have fx := hOd _ j irrN leN od sphN' lc (σ j i v) (Lm v vW)
    by_contra t
    obtain ⟨-, -, -, h4, -⟩ := lo hO hH E (n + 1) v pos (σ j i v) (gσ j i v vW)
    exact fx (h4 1 _ (hk k).1.1 (hk k).2.2 t)
  have hbad : ∀ o, ¬ Q o → ¬ (o = none) → ∀ i : ιs o, (∀ w ∈ W.W, w ∉ S₁ → (σs o i w).Sph ∧ AutomorphicTensorProduct.sat (σs o i w) = lam w) →
      (∀ w ∈ T.erase v, AutomorphicRepresentationsGL.IsIsomorphicRep (σs o i w) (σs (some j₀) i₀ w)) → ∀ k, trK (σs o i v) (fk k) = 0 := fun o hq hn i a b k => by
    cases o with
    | none => exact (hn rfl).elim
    | some j =>
      exact hb1 j i (by rw [add_comm]; exact Nat.not_even_iff_odd.1 fun e => hq ⟨j, rfl, e⟩) a b k
  obtain ⟨o, hq, ko, i, a, b⟩ := fam (T := T) (S := S₁) (lam := lam) pos hO hH lo (hPo hO hT lo).2 (hS hO hH E (n + 1) W ∅).2
    ιs cs σs ok cp' ga z Q (fun o => o = none) (by rintro _ ⟨j, rfl, e⟩; exact e.neg_one_pow) hT' vT
    (fun w f => w = w₀ → CuspLoc f)
    (fun w hw => tcQ (fun f hf => by
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := lo hO hH E (n + 1) w pos (σ j₀ i₀ w) (gσ _ _ w ((hT' w).1 (Finset.mem_of_mem_erase hw)).2)
      obtain ⟨f', c', -, d, -, e⟩ := h7 f hf
      exact ⟨f', c', d, e⟩) _)
    (o₀ := some j₀) ⟨j₀, rfl, ⟨j₀.val, rfl⟩⟩ (i₀ := i₀) (fun w hw hs => ⟨sσ w hw (offS w hs), rfl⟩) (sσ v vW vS) m f₀
    (fun w hw => by
      by_cases e : w = w₀
      · subst e; rw [fw]; exact L
      · rw [fo w e]; exact congruenceSubgroupIndicator_locallyConstant hO _ _)
    (fun w hw => by
      by_cases e : w = w₀
      · subst e; rw [fw, mw]; exact b₁
      · rw [fo w e, mo w e]; exact ind_bi _ _)
    (fun w hw e => by subst e; rw [fw]; exact Cu)
    (fun w hw => by
      by_cases e : w = w₀
      · subst e; rw [fw]; exact t₁
      · rw [fo w e]; exact hm w ((hT' w).1 (Finset.mem_of_mem_erase hw)).2)
    fk hk hZ hid hbad
  subst ko
  have i' : ιD := i
  have a' : ∀ w ∈ W.W, w ∉ S₁ → (σD i w).Sph ∧ AutomorphicTensorProduct.sat (σD i w) = lam w := a
  have b' : ∀ w ∈ T.erase v, AutomorphicRepresentationsGL.IsIsomorphicRep (σD i w) (σ j₀ i₀ w) := b
  have aw := allW (σD i) (gσD i) a' b'
  obtain ⟨ir, sp, lw⟩ := gD.irr i
  obtain ⟨Pi, hc, hs, hL⟩ := (up E n hB l D (YD i) ir sp).2
    ⟨w₀, ρ w₀, spl0, locW_of_iso (lw w₀ w₀W).1 sc.2.1 (aw w₀ w₀W ne0), sc⟩
  exact ⟨Pi, hc, hs, fun w hw e => iso_tr (iso_symm (aw w hw e)) ((gD.uniq _ ir w (spW w hw)).2 _ _ (lw w hw).1 (hL w (spW w hw)))⟩
end DegreeParitySpherical
end AutomorphicCohomology
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc trR finiteRankTrace₃ opR IsTwoSidedHaarMeasure)
open UnitaryBaseChange (IsIrreducibleSubrepresentation IsSmoothAdmissibleUnitarisable Arc)
open UnitaryTraceFormula UnitaryTraceFormula.CharacterIndependence LocallySymmetricDeRham.TraceExpansionComparison
open scoped Classical SimpleTraceFormula UnitaryBaseChange Matrix Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HalfSystemOfPlaces
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem a_eq {N : ℕ} {a a' : (E →+* ℂ) → Fin N → ℤ} (hc : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev)
    (hc' : ∀ τ i, a' (ComplexEmbedding.conjugate τ) i = -a' τ i.rev) (h : ∀ i : AutomorphicRepresentationsGL.CP E, a (AutomorphicRepresentationsGL.coE i) = a' (AutomorphicRepresentationsGL.coE i)) : a = a' := by
  funext τ
  have c : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have e : a (AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP E)) = a' (AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP E)) := h ⟨_, c⟩
  rcases InfinitePlace.embedding_mk_eq τ with q | q
  · have e' : AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP E) = τ := q
    rw [e'] at e
    exact e
  · have e' : AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP E) = ComplexEmbedding.conjugate τ := q
    rw [e'] at e
    funext j
    have x := hc (ComplexEmbedding.conjugate τ) j
    have y := hc' (ComplexEmbedding.conjugate τ) j
    rw [show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ from star_star τ] at x y
    rw [x, y, e]
theorem exists_half_mem_three_places {S : Finset (Pl E)} {w₀ v v' : Pl E} (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (w₀S : w₀ ∈ S) (vS : v ∉ S) (vS' : v' ∉ S)
    (sv : cP v ≠ v) (sv' : cP v' ≠ v') (n1 : v' ≠ cP v) :
    ∃ W : UnitaryTraceComparison.Half E, w₀ ∈ W.W ∧ v ∈ W.W ∧ v' ∈ W.W := by
  have cc : ∀ x : Pl E, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have a1 : cP w₀ ≠ w₀ := (hS w₀ w₀S).1
  have a2 : cP w₀ ∈ S := (hS w₀ w₀S).2
  have b1 : cP w₀ ≠ v := fun e => vS (e ▸ a2)
  have b2 : cP w₀ ≠ v' := fun e => vS' (e ▸ a2)
  have b3 : cP v ≠ w₀ := fun e => vS (by rw [← cc v, e]; exact a2)
  have b4 : cP v' ≠ w₀ := fun e => vS' (by rw [← cc v', e]; exact a2)
  have b5 : cP v' ≠ v := fun e => n1 (by rw [← e, cc])
  obtain ⟨W, hW⟩ := UnitaryBaseChange.LocT.half_sup {w₀, v, v'} (fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a1, by simp [a1, b1, b2]⟩
    · exact ⟨sv, by simp [sv, b3, n1.symm]⟩
    · exact ⟨sv', by simp [sv', b4, b5]⟩)
  exact ⟨W, hW (by simp), hW (by simp), hW (by simp)⟩
theorem up_core {N n : ℕ} (hn : N = n + 1) {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
    (h1 : SpectralInputs) (up : Up) (hB : IsLargeCMField E N) (a : (E →+* ℂ) → Fin N → ℤ) (anti : ∀ τ, Antitone (a τ))
    (acj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) (q : HermitianMatrixFrame A)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {K : ℕ} (V : Fin K → Submodule ℂ M.Y) (hV : ∀ j, ∀ g, ∀ y ∈ V j, M.π g y ∈ V j)
    (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) [IsTwoSidedHaarMeasure μ] (hv : μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E N} ≠ 0) (C : ℂ)
    (hSt : ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N), (∃ w ∈ W.W, SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
      ∑ j : Fin K, (-1 : ℂ) ^ j.val * trR μ (subrepOfInvariant₂ M (V j) (hV j)) (fun x => fG W τ (q.e x.1)) =
        μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E N} * (2 * C) * St W (fun i => a (AutomorphicRepresentationsGL.coE i)) τ)
    {Y : Submodule ℂ M.Y} (j₀ : Fin K) (irr : IsIrreducibleSubrepresentation M Y) (hY : Y ≤ V j₀) (sph : IsSphericalAtInertPlaces q M Y) {S : Finset (Pl E)}
    {ρ : ∀ w : Pl E, Rp (GLv (Fin N) w)} {w₀ v v' : Pl E}
    (hρ : ∀ w, cP w ≠ w → IsSplitLocalComponent q M Y w (ρ w) ∧ (w ∉ S → (ρ w).Sph)) (hSp : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (w₀S : w₀ ∈ S)
    (sc : AutomorphicRepresentationsGL.SC (ρ w₀)) (vS : v ∉ S) (vS' : v' ∉ S) (sv : cP v ≠ v) (sv' : cP v' ≠ v') (vv : v' ≠ v) (n1 : v' ≠ cP v)
    (hOd : ∀ (N' : Submodule ℂ M.Y) (j : Fin K), IsIrreducibleSubrepresentation M N' → N' ≤ V j → Odd (j₀.val + j.val) → IsSphericalAtInertPlaces q M N' →
      (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → IsSplitLocalComponent q M N' w (ρ w)) → ∀ ρ', IsSplitLocalComponent q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (PrincipalCongruenceSubgroup₆ v N 1))
    (hOd' : ∀ (N' : Submodule ℂ M.Y) (j : Fin K), IsIrreducibleSubrepresentation M N' → N' ≤ V j → Odd (j₀.val + j.val) → IsSphericalAtInertPlaces q M N' →
      (∀ w, cP w ≠ w → w ≠ v' → w ≠ cP v' → IsSplitLocalComponent q M N' w (ρ w)) → ∀ ρ', IsSplitLocalComponent q M N' v' ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (PrincipalCongruenceSubgroup₆ v' N 1)) :
    ∃ Pi : Cusp E (Fin N), Coh a Pi ∧ SphIn Pi ∧ ∀ w, cP w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (Pi.loc w) := by
  subst hn
  have h1' := h1
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h1
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have ke : Key := kEY h1'
  obtain ⟨l, hl⟩ := hFr.2 E (StandardMatrixAlgebra E (n + 1)) (n + 1) (A0 E n) (Nat.succ_pos n) (fun i => a (AutomorphicRepresentationsGL.coE i)) (fun i => anti _)
  obtain ⟨D⟩ := EvenRankSpectralSide.ex_df h0 gd hFr l
  have la : l.a = a := a_eq l.cj acj fun i => congrFun hl i
  have pos : 0 < n + 1 := Nat.succ_pos n
  have cc : ∀ x : Pl E, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have hSt' : ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)), (∃ w ∈ W.W, SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
      ∑ j : Fin K, (-1 : ℂ) ^ j.val * trR μ (subrepOfInvariant₂ M (V j) (hV j)) (fun x => fG W τ (q.e x.1)) =
        μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} * (2 * C) * St W (wt l) τ := fun W τ rg cl => by
    rw [hl]; exact hSt W τ rg cl
  obtain ⟨W, w₀W, vW, vW'⟩ := exists_half_mem_three_places hSp w₀S vS vS' sv sv' n1
  obtain ⟨P1, c1, s1, r1⟩ := DegreeParitySpherical.half (n := n) h1' up ke hB l D q hM V hV μ hv C hSt' j₀ irr hY sph hρ
    w₀S sc hOd w₀W vW vS
  obtain ⟨P2, c2, s2, r2⟩ := DegreeParitySpherical.half (n := n) h1' up ke hB l D q hM V hV μ hv C hSt' j₀ irr hY sph hρ
    w₀S sc hOd' w₀W vW' vS'
  have spW : ∀ w ∈ W.W, cP w ≠ w := fun w hw => (W.spec w).2 (.inl hw)
  have ae : ∀ (P : Cusp E (Fin (n + 1))) (x : Pl E), (∀ w ∈ W.W, w ≠ x → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (P.loc w)) →
      ∀ᶠ w in cofinite, w ∈ W.W → (P.loc w).Sph ∧ AutomorphicTensorProduct.sat (P.loc w) = AutomorphicTensorProduct.sat (ρ w) := fun P x r =>
    ae_off (insert x S) fun w hs hw => by
      have wx : w ≠ x := fun e => hs (by simp [e])
      have wS : w ∉ S := fun e => hs (by simp [e])
      obtain ⟨-, -, h3, -⟩ := lo hO hH E (n + 1) w pos (ρ w) (hρ w (spW w hw)).1.1
      obtain ⟨-, p, q⟩ := h3 _ (r w hw wx)
      have sw := (hρ w (spW w hw)).2 wS
      exact ⟨p.2 sw, q sw⟩
  obtain rfl := eqPi sm tw c1 c2 (ae P1 v r1) (ae P2 v' r2)
  have rW : ∀ w ∈ W.W, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (P1.loc w) := fun w hw => by
    by_cases e : w = v
    · subst e; exact r2 w hw vv.symm
    · exact r1 w hw e
  rw [la] at c1
  refine ⟨P1, c1, s1, fun w sw => ?_⟩
  by_cases wW : w ∈ W.W
  · exact rW w wW
  · have wc : cP w ∈ W.W := ((W.spec w).1 sw).resolve_left wW
    obtain ⟨ιM, cM, YM, σM, gM⟩ := gpk h0 hH lo E (n + 1) _ _ q pos M hM W
    have a3 := loc_rc (n := n) q rfl (cc w) (hρ _ (spW _ wc)).1
    exact iso_tr ((gM.uniq Y irr w sw).2 _ _ (hρ w sw).1 a3)
      (ConjugatePlaceRepresentation.rc_cusp gl pos c1.2.1 rfl (cc w) (hρ _ (spW _ wc)).1.1 (rW _ wc))
end HalfSystemOfPlaces
end AutomorphicCohomology
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc trR finiteRankTrace₃ opR IsTwoSidedHaarMeasure)
open UnitaryBaseChange (IsIrreducibleSubrepresentation IsSmoothAdmissibleUnitarisable)
open LocallySymmetricDeRham.TraceExpansionComparison (subrepOfInvariant₂ tr_dec)
open scoped Classical SimpleTraceFormula UnitaryBaseChange Matrix Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open DegreeProjectionDecomposition
theorem upU_holds [IwahoriModel.Rank] : UpU := fun h1 up tU geo ep ok coh tm lu E _ _ hB l u M i I h H N k S ρ w₀ v v' irr dg sph hρ hSp w₀S sc aux no no' => by
  have h1' := h1
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h1
  obtain ⟨hI, C, hT2⟩ := tU h1' geo ep ok coh tm lu E hB l u M i I h H
  have hM : IsSmoothAdmissibleUnitarisable M := H.harm.hm
  have hr : 0 < IwahoriModel.Rank.r := IwahoriModel.Rank.pos
  have pos : 0 < 2 * IwahoriModel.Rank.r := by omega
  have : IsTwoSidedHaarMeasure u.g.μf := u.g.hf
  have inj := H.rep.inj
  have eqv := H.rep.eqv
  have cm : ∀ y k, ∃ y', h y' = fun x P => if P.1.card = k then h y x P else 0 := H.cmpt
  let V : Fin (Fintype.card u.ι + 1) → Submodule ℂ M.Y := fun j => FormDegreeVectors h j.val
  have hV : ∀ j, ∀ g, ∀ y ∈ V j, M.π g y ∈ V j := fun j g y hy => degreePart_invariant eqv j.val g y hy
  have hv : u.g.μf.real {x | u.q.e x.1 ∈ UnitaryTraceFormula.EverywhereIntegralSet E (2 * IwahoriModel.Rank.r)} ≠ 0 := by
    have Sf := h0.2.2.2.2.1 E u.𝔅 (2 * IwahoriModel.Rank.r) u.A pos
    have e : {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 | u.q.e g.1 ∈ UnitaryTraceFormula.EverywhereIntegralSet E (2 * IwahoriModel.Rank.r)} = (UnitaryTraceFormula.UnitaryOrbitalIntegral.U1 u.q : Set _) :=
      Set.ext fun _ => (UnitaryTraceFormula.UnitaryOrbitalIntegral.mem_U1 u.q).symm
    rw [e]
    have o := UnitaryTraceFormula.UnitaryOrbitalIntegral.U1_open u.q Sf
    have k' := UnitaryTraceFormula.UnitaryOrbitalIntegral.U1_cpt u.q Sf
    have p : 0 < u.g.μf (UnitaryTraceFormula.UnitaryOrbitalIntegral.U1 u.q : Set _) := o.measure_pos u.g.μf ⟨1, one_mem _⟩
    exact (ENNReal.toReal_pos p.ne' k'.measure_lt_top.ne).ne'
  have hSt : ∀ (W : UnitaryTraceComparison.Half E) (τ : UnitaryTraceFormula.ProductTestFunction₅ E (2 * IwahoriModel.Rank.r)), (∃ w ∈ W.W, UnitaryTraceFormula.SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
      ∑ j : Fin (Fintype.card u.ι + 1), (-1 : ℂ) ^ j.val * trR u.g.μf (subrepOfInvariant₂ M (V j) (hV j)) (fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) =
        u.g.μf.real {x | u.q.e x.1 ∈ UnitaryTraceFormula.EverywhereIntegralSet E (2 * IwahoriModel.Rank.r)} * (2 * C) * UnitaryTraceFormula.St W (fun i => l.a (AutomorphicRepresentationsGL.coE i)) τ := fun W τ rg cl => by
    obtain ⟨ιM, cM, YM, σM, gM⟩ := gpk h0 hH lo E (2 * IwahoriModel.Rank.r) _ _ u.q pos M hM W
    have lc := (gM.tr u.g.μf inferInstance inferInstance τ).1
    rw [← hT2 W τ rg cl]
    exact (tr_dec u.finiteAdelicUnitaryGroupData hM u.g.μf V hV (fun j => pk inj cm j.val) (fun j y => degreeProjection_mem inj cm j.val y)
      (fun j y hy => degreeProjection_eq_self_of_mem inj cm j.val y hy) (fun j g y => degreeProjection_equivariant inj eqv cm j.val g y) (sum_degreeProjection inj cm)
      (fun j => (-1 : ℂ) ^ j.val) I (fun j y hy => hI y j.val hy) lc).symm
  have kK : k < Fintype.card u.ι + 1 := by
    obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot irr.1
    have : h y ≠ 0 := fun e => y0 (inj (by rw [e, map_zero]))
    obtain ⟨x, hx⟩ := Function.ne_iff.1 this
    obtain ⟨P, hP⟩ := Function.ne_iff.1 hx
    have e : P.1.card = k := by
      by_contra q
      exact hP (dg y hy x P q)
    exact Nat.lt_succ_of_le (e ▸ Finset.card_le_univ P.1)
  let j₀ : Fin (Fintype.card u.ι + 1) := ⟨k, kK⟩
  have hN : N ≤ V j₀ := fun y hy => dg y hy
  obtain ⟨vS, vS', sv, sv', vv, n1⟩ := aux
  exact HalfSystemOfPlaces.up_core (n := 2 * IwahoriModel.Rank.r - 1) (by omega) h1' up hB l.a l.anti l.cj u.q hM V hV u.g.μf hv C hSt j₀ irr hN sph hρ hSp w₀S sc
    vS vS' sv sv' vv n1
    (fun N' j ir le od sp lc ρ' lw => no N' j.val ir (fun y hy => le hy) od sp lc ρ' lw)
    (fun N' j ir le od sp lc ρ' lw => no' N' j.val ir (fun y hy => le hy) od sp lc ρ' lw)
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DegreeSpanProjection
open UnitaryHarmonicStatements DegreeUniquenessProof
open LocallySymmetricDeRham.InertSplitComponents (comp alg_eq)
open SplitPairComponents (isoK ideal_kill locEig mem_inert mem_loc grp_eig lift_sub)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
theorem phiModuleDegree_span (u : UnitaryGroupDatum l) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i I} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ} (hm : u.IsHarmonicModule M i I h) {k : ℕ}
    {y : M.Y} (hy : HasFormDegree k (h y)) : ∀ z ∈ Submodule.span ℂ (Set.range fun g => M.π g y), HasFormDegree k (h z) := fun z hz => by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    intro x P hP
    rw [hm.rep.eqv g y x]
    exact hy _ P hP
  | zero => intro x P hP; simp
  | add a b _ _ ha hb => intro x P hP; simp [ha x P hP, hb x P hP]
  | smul c a _ h' => intro x P hP; simp [h' x P hP]
theorem piP_of (H : DegreeUniqueness) : PiP := by
  intro hy' E _ _ hB l u M i I h hm hHM hMdl L S T _ _ a hL hT θ y v v' hy hA nl nl'
  have hyp := hy'
  obtain ⟨-, -, -, -, cI, -, -, -, -, okU, trU, upU, in1, upA, geo, epl, -, -, -, tm, -, -, -, luu⟩ := hy'
  have in1' := in1
  obtain ⟨i0, hl0, -, -, -, -, -, locr, -, -, -, gpk, -⟩ := in1'
  have os0 : UnitaryTraceFormula.LocalOrbitalIntegralBasics := i0.2.2.1
  have hSS : UnitaryBaseChange.UnitaryDescentAscent.IsSemisimpleRepresentation₂ M := UnitaryBaseChange.UnitaryDescentAscent.ss u.finiteAdelicUnitaryGroupData hHM
  obtain ⟨N, f, hN, hf, f0, fN, hNV⟩ := comp hSS hy.2.1
  have deg : ∀ z ∈ N, HasFormDegree (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) (h z) := fun z hz => phiModuleDegree_span u hm hy.1.2 z (hNV hz)
  have iso : IsIsotypicVector (u.lev L) M (f y) := fun g => by rw [← hf g, hy.1.1 g, map_smul]
  have eig : ∀ t, M.π.asAlgebraHom (lift u (a.op t)) (f y) = θ t • f y := fun t => by
    rw [← alg_eq (ρ := M) (ρ' := M) f hf, hy.2.2 t, map_smul]
  have n2 : 0 < 2 * Rank.r := Nat.mul_pos Nat.zero_lt_two Rank.pos
  obtain ⟨W⟩ := UnitaryTraceFormula.EvenRankSpectralSide.ex_half (E := E)
  obtain ⟨ι, c, Y, σ, gx⟩ := gpk i0 hl0 locr E (2 * Rank.r) u.𝔅 u.A u.q n2 M hHM W
  have ex : ∀ w, ∃ ρ : Rp (GLv (Fin (2 * Rank.r)) w), cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w ρ := fun w => by
    by_cases e : cP w = w
    · exact ⟨⟨ℂ, 1⟩, fun n => (n e).elim⟩
    · obtain ⟨ρ, hρ⟩ := (gx.uniq N hN w e).1
      exact ⟨ρ, fun _ => hρ⟩
  choose ρ hρ using ex
  have sch : ∀ w, cP w ≠ w → UnitaryBaseChange.UnitaryDescentAscent.IsSchurIrreducible (ρ w) := fun w hw =>
    UnitaryBaseChange.UnitaryDescentAscent.isSchurIrreducible_of_irred_of_admissible (hρ w hw).1.2 (locr os0 hl0 E (2 * Rank.r) w n2 (ρ w) (hρ w hw).1).1
  obtain ⟨J, hJ, eK, hJS⟩ := hL.prod
  obtain ⟨J', hJ', hJS', hker⟩ := hL.ker
  have sph : UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N := ⟨f y, fN, f0, fun g hg => by
    have m : u.ef g ∈ L.K := eK ▸ mem_inert u hJS hL.split g hg
    have m' := mem_inert u hJS' hL.split g hg
    have := isoK iso (u.ef g) m
    rw [ContinuousMulEquiv.symm_apply_apply, hker ⟨_, m⟩ m'] at this
    simpa using this⟩
  have spw : ∀ w, cP w ≠ w → w ∉ S → (ρ w).Sph := fun w hw hS => by
    obtain ⟨j, hj, -⟩ := luu E w hw
    obtain ⟨v, v0, hv⟩ := locEig hj (hρ w hw) (sch w hw) hN fN f0
    have hc : cP w ∉ S := fun m => hS (by
      have := (hL.split _ m).2
      rwa [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at this)
    refine ⟨v, v0, fun k hk => ?_⟩
    have m : j k ∈ L.K := eK ▸ mem_loc hJS hj hS hc hk
    have m' := mem_loc hJS' hj hS hc hk
    have := isoK iso (j k) m
    rw [hker ⟨_, m⟩ m'] at this
    have := grp_eig hv (c := 1) (z := k) (by simpa using this)
    simpa using this
  obtain ⟨w₀, hw0, hty⟩ := hT
  have hs0 := (hL.split w₀ hw0).1
  have sc : AutomorphicRepresentationsGL.SC (ρ w₀) := by
    obtain ⟨j, hj, -⟩ := luu E w₀ hs0
    obtain ⟨v, v0, hv⟩ := locEig hj (hρ w₀ hs0) (sch w₀ hs0) hN fN f0
    exact ((okU cI i0 tm luu E hB.1.1 l u).2.2 L S hL).2.2.2.2 w₀ hw0 hty |>.2 j hj (ρ w₀) (hρ w₀ hs0).1
      ⟨v, v0, fun x hx => grp_eig hv (isoK iso _ hx)⟩
  have noOdd : ∀ v, v ∉ S → cP v ≠ v → NoL l a S θ v → NoOdd u M h (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) ρ v :=
    fun v hv hv' nv N' k' hN' hd' odd hsph hloc ρ' hρ' => H hyp E hB l u M i I h hm hHM hMdl L S T a hL ⟨w₀, hw0, hty⟩ _ θ y v hy hv hv' nv
      N f ρ hN deg hf f0 fN (fun w hw => hρ w hw) N' k' hN' hd'
      (fun e => by rw [e] at odd; exact (Nat.not_odd_iff_even.2 ⟨_, rfl⟩) odd) hsph hloc ρ' hρ'
  obtain ⟨Pi, c1, c2, c3⟩ := upU in1 upA trU geo epl okU cI tm luu E hB l u M i I h hm N _ S ρ w₀ v v' hN deg sph
    (fun w hw => ⟨hρ w hw, spw w hw⟩) hL.split hw0 sc hA (noOdd v hA.1 hA.2.2.1 nl) (noOdd v' hA.2.1 hA.2.2.2.1 nl')
  refine ⟨Pi, c1, c2, fun w j hw hj => ?_⟩
  obtain ⟨e, he⟩ := c3 w hw
  obtain ⟨v, v0, hv⟩ := locEig hj (hρ w hw) (sch w hw) hN fN f0
  refine ⟨e v, fun z => v0 (e.map_eq_zero_iff.1 z), fun z hz => ?_, fun t z hz => ?_⟩
  · rw [← he, grp_eig hv (isoK iso _ hz), map_smul]
  · have k := ideal_kill iso hz
    rw [lift_sub, map_sub, LinearMap.sub_apply, eig, sub_eq_zero] at k
    have := hv z _ k.symm
    have h2 := alg_eq (ρ := ρ w) (ρ' := Pi.loc w) e.toLinearMap (fun g x => he g x) z v
    exact h2.symm.trans ((congrArg e.toLinearMap this).trans (map_smul e.toLinearMap _ _))
end DegreeSpanProjection
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem chrOf_holds [IwahoriModel.Rank] : ChrOf :=
  CharacterOfEigensystem.chrOf_of HeckeDegreeModel.modelP_holds SphericalSemisimplicity.semis LevelExtensionByPlace.eigensystemMiddleDegree_holds (DegreeSpanProjection.piP_of DegreeUniquenessProof.degreeUniqueness_holds)
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
theorem chr_of [IwahoriModel.Rank] (h : UnitaryTraceFormula.SpectralInputs) (up : UnitaryTraceFormula.Up) : Chr :=
  chrOf_holds deRhamInputs_holds deRhamIsomorphism_holds harmonicCuspFormsInject_holds cuspidalLevelClassesHarmonic_holds cohIso_holds UnitaryBaseChange.aut unitaryDatumExists_holds htU_holds cuspU_holds unitaryCohomologyComparison_holds unitarySupertraceFormula_holds
    upU_holds h up UnitaryTraceFormula.geo UnitaryBaseChange.eulerPoincare_lefschetz_one UnitaryWhittaker.iwasawaDecompositionAll_holds UnitaryWhittaker.tSieg UnitaryWhittaker.tHt UnitaryWhittaker.tMeas' UnitaryWhittaker.tDec' TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 IwahoriModel.VC.localUnitaryEmbedding_exists
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
theorem chr_holds [IwahoriModel.Rank] : Chr := chr_of UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.Top.up
end AutomorphicCohomology
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IsotypicFiniteSpan
open UnitaryHarmonicStatements
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
def Good (u : UnitaryGroupDatum l) (L : Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ)
    (y : M.Y) : Prop := InV u L h k y ∧ y ≠ 0 ∧ ∃ N, UnitaryBaseChange.IsIrreducibleSubrepresentation M N ∧ y ∈ N ∧ ∀ z ∈ N, HasFormDegree k (h z)
variable {u : UnitaryGroupDatum l} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ} {L : Level ℂ (UUa E)} {k : ℕ}
def isotypicSubmodule₂ (u : UnitaryGroupDatum l) (L : Level ℂ (UUa E)) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) : Submodule ℂ M.Y where
  carrier := {y | LocallySymmetricDeRham.IsIsotypicVector (u.lev L) M y}
  zero_mem' := fun g => by simp
  add_mem' := fun {a b} ha hb g => by simp [ha g, hb g, smul_add]
  smul_mem' := fun c y hy g => by simp [hy g, smul_comm c]
theorem good_span (hSS : UnitaryBaseChange.UnitaryDescentAscent.IsSemisimpleRepresentation₂ M) {i I} (hm : u.IsHarmonicModule M i I h) {y : M.Y} (hy : InV u L h k y) :
    y ∈ Submodule.span ℂ {y' | Good u L h k y'} := by
  let Z := Submodule.span ℂ (Set.range fun g => M.π g y)
  have hZ : UnitaryBaseChange.UnitaryDescentAscent.IsInvariantSubmodule M Z := fun g z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g', rfl⟩ := hx
      exact Submodule.subset_span ⟨g * g', by show M.π (g * g') y = M.π g (M.π g' y); rw [map_mul, Module.End.mul_apply]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have yZ : y ∈ Z := Submodule.subset_span ⟨1, by simp⟩
  have hD : UnitaryBaseChange.UnitaryDescentAscent.Fn M (isotypicSubmodule₂ u L M) := fun f ef y hy => LocallySymmetricDeRham.HarmonicModuleDecomposition.iso_eqv ef hy
  have := UnitaryBaseChange.UnitaryDescentAscent.IsSemisimpleRepresentation₂.span_fn hSS hZ hD ⟨yZ, hy.1⟩
  have le : (⨆ N : {N // UnitaryBaseChange.IsIrreducibleSubrepresentation M N ∧ N ≤ Z}, N.1 ⊓ isotypicSubmodule₂ u L M) ≤ Submodule.span ℂ {y' | Good u L h k y'} := by
    refine iSup_le fun N => ?_
    rintro y' ⟨h1, h2⟩
    by_cases e : y' = 0
    · rw [e]; exact zero_mem _
    exact Submodule.subset_span ⟨⟨h2, DegreeSpanProjection.phiModuleDegree_span u hm hy.2 y' (N.2.2 h1)⟩, e, N.1, N.2.1, h1,
      fun z hz => DegreeSpanProjection.phiModuleDegree_span u hm hy.2 z (N.2.2 hz)⟩
  exact le this
theorem fin_span (hSS : UnitaryBaseChange.UnitaryDescentAscent.IsSemisimpleRepresentation₂ M) {i I} (hm : u.IsHarmonicModule M i I h) (s0 : Finset M.Y) (hs0 : ∀ y ∈ s0, InV u L h k y)
    (hs3 : ∀ y, InV u L h k y → ∃ z : M.Y → ℂ, y = ∑ y' ∈ s0, z y' • y') :
    ∃ s : Finset M.Y, (∀ y ∈ s, Good u L h k y) ∧ ∀ y, InV u L h k y → y ∈ Submodule.span ℂ (s : Set M.Y) := by
  have : ∀ y0 ∈ s0, ∃ t : Finset M.Y, (∀ a ∈ t, Good u L h k a) ∧ y0 ∈ Submodule.span ℂ (t : Set M.Y) := fun y0 h0 => by
    obtain ⟨f, t, ht, -, hf⟩ := (Submodule.mem_span_iff_exists_finset_subset).1 (good_span hSS hm (hs0 y0 h0))
    exact ⟨t, fun a ha => ht ha, hf ▸ Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ha)⟩
  choose! t ht ht' using this
  refine ⟨s0.biUnion t, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨y0, h0, hy⟩ := Finset.mem_biUnion.1 hy
    exact ht y0 h0 y hy
  · obtain ⟨z, rfl⟩ := hs3 y hy
    exact Submodule.sum_mem _ fun y0 h0 => Submodule.smul_mem _ _
      (Submodule.span_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t h0)) (ht' y0 h0))
end IsotypicFiniteSpan
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalEigensystemScalarAction
open UnitaryHarmonicStatements CohomologyTransport
open SplitPairComponents (isoK locEig mem_inert mem_loc grp_eig)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
theorem part (H : Hyps) (hB : UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r)) {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (UUq E) V}
    (u : UnitaryGroupDatum l) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i I} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ} (hm : u.IsHarmonicModule M i I h) (hHM : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M)
    (md : IsDeRhamModel u h) {L : Level ℂ (UUa E)} {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} (hL : UnitaryProductLevel L S)
    (hT : ∃ w ∈ S, TypeAt L w) {k : ℕ} {ψ : M.Y → coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k} (hψ : Iso u a h k ψ) {y : M.Y} (hyV : InV u L h k y)
    (y0 : y ≠ 0) {N : Submodule ℂ M.Y} (hN : UnitaryBaseChange.IsIrreducibleSubrepresentation M N) (yN : y ∈ N) (dN : ∀ z ∈ N, HasFormDegree k (h z))
    (ntr : ∀ (θ : T → ℂ) v, NoLowF a ρ S θ v → EigensystemDegree.NoLowDegreeAtWeight l a S θ v) :
    ψ y ≠ 0 ∧ ∃ σ : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w),
      (∀ w j, cP w ≠ w → IsLocalUnitaryEmbedding w j → (σ w).Good ∧ (w ∉ S → (σ w).Sph) ∧ (∃ y, y ≠ 0 ∧ IsoAt L j (σ w) y) ∧
        ∀ t z (c : ℂ), a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal →
          (∀ y, IsoAt L j (σ w) y → (σ w).π.asAlgebraHom z y = c • y) → t • ψ y = algebraMap ℂ T c • ψ y) ∧
      ∀ (θ : T → ℂ) (v v' : Pl E), (∀ t w n, w ∉ S → SphOp a w n t → t • ψ y = algebraMap ℂ T (θ t) • ψ y) → Aux S v v' →
        NoLowF a ρ S θ v → NoLowF a ρ S θ v' → k = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) ∧
        ∃ Pi : Cusp E (Fin (2 * Rank.r)), UnitaryTraceFormula.Coh l.a Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ ∀ w, cP w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (σ w) (Pi.loc w) := by
  have hyp := H
  obtain ⟨-, -, -, -, cI, -, -, -, -, okU, trU, upU, in1, upA, geo, epl, -, -, -, tm, -, -, -, luu⟩ := H
  have in1' := in1
  obtain ⟨i0, hl0, -, -, -, -, -, locr, -, -, -, gpk, -⟩ := in1'
  have os0 : UnitaryTraceFormula.LocalOrbitalIntegralBasics := i0.2.2.1
  have iso : IsIsotypicVector (u.lev L) M y := hyV.1
  have n2 : 0 < 2 * Rank.r := Nat.mul_pos Nat.zero_lt_two Rank.pos
  obtain ⟨W⟩ := UnitaryTraceFormula.EvenRankSpectralSide.ex_half (E := E)
  obtain ⟨ι, c, Y, σ0, gx⟩ := gpk i0 hl0 locr E (2 * Rank.r) u.𝔅 u.A u.q n2 M hHM W
  have ex : ∀ w, ∃ σ : Rp (GLv (Fin (2 * Rank.r)) w), cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w σ := fun w => by
    by_cases e : cP w = w
    · exact ⟨⟨ℂ, 1⟩, fun n => (n e).elim⟩
    · obtain ⟨σ, hσ⟩ := (gx.uniq N hN w e).1
      exact ⟨σ, fun _ => hσ⟩
  choose σ hσ using ex
  have sch : ∀ w, cP w ≠ w → UnitaryBaseChange.UnitaryDescentAscent.IsSchurIrreducible (σ w) := fun w hw =>
    UnitaryBaseChange.UnitaryDescentAscent.isSchurIrreducible_of_irred_of_admissible (hσ w hw).1.2 (locr os0 hl0 E (2 * Rank.r) w n2 (σ w) (hσ w hw).1).1
  obtain ⟨J, hJ, eK, hJS⟩ := hL.prod
  obtain ⟨J', hJ', hJS', hker⟩ := hL.ker
  have sph : UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N := ⟨y, yN, y0, fun g hg => by
    have m : u.ef g ∈ L.K := eK ▸ mem_inert u hJS hL.split g hg
    have m' := mem_inert u hJS' hL.split g hg
    have := isoK iso (u.ef g) m
    rw [ContinuousMulEquiv.symm_apply_apply, hker ⟨_, m⟩ m'] at this
    simpa using this⟩
  have spw : ∀ w, cP w ≠ w → w ∉ S → (σ w).Sph := fun w hw hS => by
    obtain ⟨j, hj, -⟩ := luu E w hw
    obtain ⟨v, v0, hv⟩ := locEig hj (hσ w hw) (sch w hw) hN yN y0
    have hc : cP w ∉ S := fun m => hS (by
      have := (hL.split _ m).2
      rwa [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at this)
    refine ⟨v, v0, fun k hk => ?_⟩
    have m : j k ∈ L.K := eK ▸ mem_loc hJS hj hS hc hk
    have m' := mem_loc hJS' hj hS hc hk
    have := isoK iso (j k) m
    rw [hker ⟨_, m⟩ m'] at this
    have := grp_eig hv (c := 1) (z := k) (by simpa using this)
    simpa using this
  refine ⟨fun h0 => y0 (hψ.inj y hyV h0), σ, fun w j hw hj => ?_, fun θ v v' hθ hA hN1 hN2 => ?_⟩
  · obtain ⟨l1, l2⟩ := SphericalEigensystemIsotypic.loc_all hj (hσ w hw) (sch w hw) hN yN y0 iso a
    refine ⟨(hσ w hw).1, spw w hw, l1, fun t z c hz hc => ?_⟩
    rw [← hψ.hk t y hyV, l2 t z c hz hc, hψ.smul c y hyV]
  have e : EigensystemDegree.HasSphericalEigenvectorOfDegree u a h k S θ y := ⟨hyV, y0, fun t w n hw hsp => iso_inj hψ (hψ.pres t y hyV)
    (inV_smul u L h k (θ t) hyV) (by rw [hψ.hk t y hyV, hψ.smul _ _ hyV, hθ t w n hw hsp])⟩
  have n1 := ntr θ v hN1
  have n1' := ntr θ v' hN2
  have hk := EigensystemDegree.degQ hyp hB hm hHM md hL hT e hA.1 hA.2.2.1 n1
  subst hk
  obtain ⟨w₀, hw0, hty⟩ := hT
  have hs0 := (hL.split w₀ hw0).1
  have sc : AutomorphicRepresentationsGL.SC (σ w₀) := by
    obtain ⟨j, hj, -⟩ := luu E w₀ hs0
    obtain ⟨v, v0, hv⟩ := locEig hj (hσ w₀ hs0) (sch w₀ hs0) hN yN y0
    exact ((okU cI i0 tm luu E hB.1.1 l u).2.2 L S hL).2.2.2.2 w₀ hw0 hty |>.2 j hj (σ w₀) (hσ w₀ hs0).1
      ⟨v, v0, fun x hx => grp_eig hv (isoK iso _ hx)⟩
  have noOdd : ∀ v, v ∉ S → cP v ≠ v → EigensystemDegree.NoLowDegreeAtWeight l a S θ v →
      NoOdd u M h (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) σ v :=
    fun v hv hv' nv N' k' hN' hd' odd hsph hloc ρ' hρ' => SphericalEigensystemNoFixed.not_fixes_principalCongruence_of_local_component hyp hB u hm hHM md hL ⟨w₀, hw0, hty⟩ e hv hv' nv
      (f := 1) hN dN UnitaryBaseChange.UnitaryDescentAscent.Eqv.one y0 yN (fun w hw => hσ w hw) N' k' hN' hd'
      (fun e => by subst e; exact (Nat.not_odd_iff_even.2 ⟨_, rfl⟩) odd) hsph hloc ρ' hρ'
  obtain ⟨Pi, c1, c2, c3⟩ := upU in1 upA trU geo epl okU cI tm luu E hB l u M i I h hm N _ S σ w₀ v v' hN dN sph
    (fun w hw => ⟨hσ w hw, spw w hw⟩) hL.split hw0 sc hA (noOdd v hA.1 hA.2.2.1 n1) (noOdd v' hA.2.1 hA.2.2.2.1 n1')
  exact ⟨rfl, Pi, c1, c2, c3⟩
end SphericalEigensystemScalarAction
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalEigensystemTheorem
open UnitaryHarmonicStatements CohomologyTransport
variable [Rank]
theorem main : ChrSOf := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  have H : Hyps := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  intro E _ _ hB wt V _ _ ρ L S T _ _ a hW hL hT k
  obtain ⟨l, eV, rfl, hV⟩ := hW
  obtain ⟨u, M, i, I, h, hm, hHM, md⟩ := HeckeDegreeModel.modelP_holds H E hB l
  obtain ⟨ψ₀, hψ₀⟩ := md L S T a hL hT k
  obtain ⟨f⟩ := EigensystemDegree.coh_trW h5 ρ eV hV a k
  obtain ⟨s0, hs1, -, hs3⟩ := SphericalSemisimplicity.semis H E hB l u M i I h hm hHM md L S T a hL hT k
  have hψ := iso_map f.symm hψ₀
  set ψ : M.Y → coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k := fun y => f.symm (ψ₀ y) with hψd
  have hSS : UnitaryBaseChange.UnitaryDescentAscent.IsSemisimpleRepresentation₂ M := UnitaryBaseChange.UnitaryDescentAscent.ss u.finiteAdelicUnitaryGroupData hHM
  obtain ⟨s, sG, sS⟩ := IsotypicFiniteSpan.fin_span hSS hm s0 hs1 hs3
  have hsV : ∀ y ∈ s, InV u L h k y := fun y m => (sG y m).1
  refine ⟨s.image ψ, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hψ.surj x
    obtain ⟨z, -, hz⟩ := Submodule.mem_span_finset.1 (sS y hy)
    refine ⟨fun x' => z (if hx : ∃ y' ∈ s, ψ y' = x' then hx.choose else 0), ?_⟩
    rw [Finset.sum_image (fun y₁ h₁ y₂ h₂ e => iso_inj hψ (hsV y₁ h₁) (hsV y₂ h₂) e)]
    conv_lhs => rw [← hz, (iso_sum hψ z s hsV).2]
    refine Finset.sum_congr rfl fun y' hy' => ?_
    have hx : ∃ y'' ∈ s, ψ y'' = ψ y' := ⟨y', hy', rfl⟩
    dsimp only
    rw [dif_pos hx, iso_inj hψ (hsV _ hx.choose_spec.1) (hsV y' hy') hx.choose_spec.2]
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hyV, y0, N, hN, yN, dN⟩ := sG y hy
  exact SphericalEigensystemScalarAction.part H hB u hm hHM md hL hT hψ hyV y0 hN yN dN fun θ v nl => EigensystemDegree.noLowF_tr ρ h5 eV hV nl
end SphericalEigensystemTheorem
theorem chrSOf_holds [IwahoriModel.Rank] : ChrSOf := SphericalEigensystemTheorem.main
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem chrS_holds [IwahoriModel.Rank] : UnitaryCohomologyFiniteSpanning :=
  chrSOf_holds deRhamInputs_holds deRhamIsomorphism_holds harmonicCuspFormsInject_holds cuspidalLevelClassesHarmonic_holds cohIso_holds UnitaryBaseChange.aut unitaryDatumExists_holds htU_holds cuspU_holds unitaryCohomologyComparison_holds unitarySupertraceFormula_holds
    upU_holds UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.Top.up UnitaryTraceFormula.geo UnitaryBaseChange.eulerPoincare_lefschetz_one UnitaryWhittaker.iwasawaDecompositionAll_holds UnitaryWhittaker.tSieg UnitaryWhittaker.tHt UnitaryWhittaker.tMeas' UnitaryWhittaker.tDec' TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 IwahoriModel.VC.localUnitaryEmbedding_exists
end AutomorphicCohomology
end
