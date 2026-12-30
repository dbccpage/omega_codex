import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.TupleStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.ExteriorPowerPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.WeilDeligneFrobenius
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.UnitsFromCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.ColumnOrder
import Gln.Reciprocity.RegularWeight.Families.WeightChange.PowerSeriesZeros
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.SemistablePoints
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.SenPolynomialLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.InvariantIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.ContinuousFamilies
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.CompoundMatrices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.KroneckerProducts
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.BlockDiagonal
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.CoefficientDescent
section

open PadicHodge

namespace SemistableCompatibility
namespace NormalFixingSubgroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem open_fix {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) :
    ∃ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup ≤ H := by
  have hn : (H : Set (Γ p)) ∈ nhds (1 : Γ p) := ho.mem_nhds H.one_mem
  obtain ⟨K, hK, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) _).1 hn
  exact ⟨K, hK, fun g hg => hs hg⟩

theorem emb_mem {L : PadicCoeffField p} (hL : Normal ℚ_[p] L) (σ : Sg L) (a : L) : σ a ∈ L :=
  (IntermediateField.normal_iff_forall_fieldRange_le (K := L)).1 hL σ ⟨a, rfl⟩

end
end NormalFixingSubgroup

open NormalFixingSubgroup in
theorem tbNorm (p : ℕ) [Fact p.Prime] : PeriodModule.TupleBaseConditions.GaloisFixingSubgroupExists p := by
  intro H' E E₀ _ _ ho
  obtain ⟨K, hK, hKH⟩ := open_fix ho
  let M : PadicCoeffField p := E ⊔ E₀ ⊔ K
  have : FiniteDimensional ℚ_[p] M := inferInstance
  let L : PadicCoeffField p := IntermediateField.normalClosure ℚ_[p] M (Qp p)
  have hML : M ≤ L := IntermediateField.le_normalClosure M
  have hLn : Normal ℚ_[p] L := inferInstance
  obtain ⟨f, hf⟩ := ResidueDegreeFrobenius.exists_residueDegree (L.fixingSubgroup_isOpen)
  refine ⟨L, L.fixingSubgroup, f, inferInstance, le_trans (le_trans le_sup_left le_sup_left) hML,
    le_trans (le_trans le_sup_right le_sup_left) hML,
    le_trans (IntermediateField.fixingSubgroup_antitone (le_trans le_sup_right hML)) hKH,
    L.fixingSubgroup_isOpen, ?_, ?_, hf⟩
  · intro a ha γ
    have haL : a ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L]
      exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => ha g hg
    exact emb_mem hLn (γ.toAlgHom.comp L.val) ⟨a, haL⟩
  · intro g hg σ a
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (emb_mem hLn σ a)

end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace TupleRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

def blockIndexSwap (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) : Fin (n₀ * m) ≃ Fin m × Fin n₀ := o.trans (Equiv.prodComm _ _)

def bdiag {R : Type} [Zero R] (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (B : Fin n₀ → Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) R := (Matrix.blockDiagonal B).submatrix (blockIndexSwap o) (blockIndexSwap o)

theorem bdiag_apply {R : Type} [Zero R] (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (B : Fin n₀ → Matrix (Fin m) (Fin m) R)
    (l l' : Fin (n₀ * m)) : bdiag o B l l' = if (o l).1 = (o l').1 then B (o l).1 (o l).2 (o l').2 else 0 := by
  simp [bdiag, blockIndexSwap, Matrix.blockDiagonal_apply]

theorem bdiag_mul {R : Type} [CommRing R] (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (B B' : Fin n₀ → Matrix (Fin m) (Fin m) R) :
    bdiag o B * bdiag o B' = bdiag o (B * B') := by
  simp only [bdiag]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  rfl

theorem bdiag_one {R : Type} [CommRing R] (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) :
    bdiag o (1 : Fin n₀ → Matrix (Fin m) (Fin m) R) = 1 := by
  simp only [bdiag]
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

theorem bdiag_map {R S : Type} [Zero R] [Zero S] (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)
    (B : Fin n₀ → Matrix (Fin m) (Fin m) R) (f : R → S) (hf : f 0 = 0) :
    (bdiag o B).map f = bdiag o (fun a => (B a).map f) := by
  ext l l'
  rw [Matrix.map_apply, bdiag_apply, bdiag_apply]
  split_ifs <;> simp [hf]

theorem diag_bdiag {R : Type} [Zero R] (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (d : Fin n₀ → Fin m → R) :
    Matrix.diagonal (fun l => d (o l).1 (o l).2) = bdiag o (fun a => Matrix.diagonal (d a)) := by
  ext l l'
  rw [bdiag_apply, Matrix.diagonal_apply]
  by_cases h : l = l'
  · subst h; simp
  · have h' : o l ≠ o l' := fun e => h (o.injective e)
    rw [if_neg h]
    split_ifs with h1
    · have h2 : (o l).2 ≠ (o l').2 := fun e2 => h' (Prod.ext h1 e2)
      rw [h1, Matrix.diagonal_apply_ne _ h2]
    · rfl

theorem sumCharTensorOrdered_bdiag (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) (g : Γ p) :
    (SemistableCompatibility.sumCharTensorOrdered o χ (fun _ => C) g).val = bdiag o (fun a => ((χ a g : (Qp p)ˣ) : Qp p) • (C g).val) := by
  ext l l'
  rw [SemistableCompatibility.TuplePeriodBlocks.sumCharTensorOrdered_apply, bdiag_apply]
  split_ifs <;> simp [Matrix.smul_apply]

def bunit {R : Type} [CommRing R] (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (u : Fin n₀ → Rˣ) (M : GL (Fin m) R) :
    GL (Fin (n₀ * m)) R :=
  ⟨bdiag o fun a => (u a : R) • M.val, bdiag o fun a => (((u a)⁻¹ : Rˣ) : R) • M⁻¹.val,
    by
      rw [bdiag_mul, ← bdiag_one o]; congr 1; funext a
      simp [Matrix.smul_mul, smul_smul, Pi.mul_apply],
    by
      rw [bdiag_mul, ← bdiag_one o]; congr 1; funext a
      simp [Matrix.mul_smul, smul_smul, Pi.mul_apply]⟩

theorem bunit_val {R : Type} [CommRing R] (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (u : Fin n₀ → Rˣ) (M : GL (Fin m) R) :
    (bunit o u M).val = bdiag o fun a => (u a : R) • M.val := rfl

theorem rep_sumCharTensorOrdered {H : Subgroup (Γ p)} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ : Fin n₀ → Γ p → (Qp p)ˣ)
    (C : LRep p m) (hχ : ∀ a, IsRepL H (SemistableCompatibility.ch1 (χ a))) (hC : IsRepL H C) : IsRepL H (SemistableCompatibility.sumCharTensorOrdered o χ fun _ => C) := by
  refine ⟨hC.1, fun x hx y hy => ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, sumCharTensorOrdered_bdiag, sumCharTensorOrdered_bdiag, sumCharTensorOrdered_bdiag, bdiag_mul]
    congr 1; funext a
    simp only [Pi.mul_apply]
    rw [hC.2.1 x hx y hy, Units.val_mul, SemistableCompatibility.LocalCharacterContinuity.chr_mul (hχ a) x hx y hy, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
  · refine continuousOn_pi.2 fun l => continuousOn_pi.2 fun l' => ?_
    simp only [sumCharTensorOrdered_bdiag, bdiag_apply]
    split_ifs
    · simp only [Matrix.smul_apply, smul_eq_mul]
      exact (SemistableCompatibility.LocalCharacterContinuity.chr_cont (hχ _)).mul (continuousOn_pi.1 (continuousOn_pi.1 hC.2.2 _) _)
    · exact continuousOn_const

theorem dbs_sumCharTensorOrdered (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) (δ : Γ p)
    (e : Fin n₀ → ℤ) (w : Fin m → ℤ) (hχ : ∀ a, PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (χ a)) δ ![e a]) (hC : PhiModuleTheory.T.DBs C δ w) :
    PhiModuleTheory.T.DBs (SemistableCompatibility.sumCharTensorOrdered o χ fun _ => C) δ (fun l => e (o l).1 + w (o l).2) := by
  obtain ⟨U, M, hU, hM⟩ := hC
  choose V u hV hu using fun a => (PeriodDataCongruence.dbs_rank_one_iff_exists_period _ δ (e a)).1 (hχ a)
  refine ⟨U ⊓ ⨅ a, V a, bunit o u M, ?_, fun g hg => ?_⟩
  · rw [Subgroup.coe_inf]; exact hU.inter (PeriodModule.CharacterTupleUnits.isOpen_iInf V hV)
  have hg1 : g ∈ U := hg.1
  have hg2 : ∀ a, g ∈ V a := fun a => Subgroup.mem_iInf.1 hg.2 a
  have hd : (Matrix.diagonal fun l : Fin (n₀ * m) => G.fD p ((epsL g ^ (e (o l).1 + w (o l).2) : (Qp p)ˣ) : Qp p)) =
      bdiag o (fun a => G.fD p ((epsL g ^ e a : (Qp p)ˣ) : Qp p) •
        Matrix.diagonal fun j => G.fD p ((epsL g ^ w j : (Qp p)ˣ) : Qp p)) := by
    rw [diag_bdiag o (fun a j => G.fD p ((epsL g ^ (e a + w j) : (Qp p)ˣ) : Qp p))]
    congr 1; funext a
    rw [Matrix.smul_eq_diagonal_mul, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; rw [zpow_add, Units.val_mul, map_mul]
  rw [hd, sumCharTensorOrdered_bdiag, bunit_val, bdiag_map _ _ _ (by simp), bdiag_map _ _ _ (by simp), bdiag_mul, bdiag_mul]
  congr 1; funext a
  simp only [Pi.mul_apply]
  have m1 : (((χ a g : (Qp p)ˣ) : Qp p) • (C g).val).map (fun x => G.fD p (δ⁻¹ x)) =
      G.fD p (δ⁻¹ ((χ a g : (Qp p)ˣ) : Qp p)) • (C g).val.map (fun x => G.fD p (δ⁻¹ x)) := by
    ext i j; simp
  have m2 : (((u a : (BdRPlus p)ˣ) : BdRPlus p) • M.val).map (σDp g) = σDp g (u a : BdRPlus p) • M.val.map (σDp g) := by
    ext i j; simp
  rw [m1, m2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hM g hg1]
  congr 1
  have h2 := hu a g (hg2 a)
  rw [PeriodDataCongruence.ch1_val] at h2
  rw [show ∀ x y z : BdRPlus p, z * (y * x) = x * y * z from fun x y z => by ring]
  exact h2

end
end TupleRepresentation
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace TupleNonPeriodConditions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dbs_arithmetic_progression_weights {m : ℕ} {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ}
    (h : SemistableCompatibility.IsRealisedByMonodromyDatum H C J G) (δ : Γ p) : PhiModuleTheory.T.DBs C δ (fun j => ((j.val * G : ℕ) : ℤ)) := by
  obtain ⟨_, _, _, E, _, lam, δ', N, F, _, ε, α, ν, cs, blk, lev, β, _, _, _, _, hlam, _, ⟨ρ₀, hN, hC⟩, _⟩ := h
  have hR := SemistableCompatibility.A.realN1 p m E E (le_refl E) lam δ' N H ρ₀ inferInstance hN
  exact PeriodDataCongruence.deRhamBasis_of_eqOn_open H hN.op _ _ δ _ (fun g hg => hC g hg)
    (LinearWeightUniqueness.deRhamBasis_linear_weights (PhiModuleTheory.T.deRhamBasis_laws p) H ρ₀ lam hR.2.1 hR.2.2 hlam δ)

theorem dOf_eq {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hB : Big H E) {δ : Γ p} {σ : Sg E}
    (hc : Cmp δ σ) : ∃ s ∈ H, SemistableCompatibility.dOf σ = δ * s := by
  have h2 : Cmp (SemistableCompatibility.dOf σ) σ := Classical.epsilon_spec (p := fun d => Cmp d σ) ⟨δ, hc⟩
  exact ⟨δ⁻¹ * SemistableCompatibility.dOf σ, CompatibleEmbeddingCoset.cmp_coset hH hB hc h2, by rw [mul_inv_cancel_left]⟩

theorem charRep_eq_of_val_eq {E : PadicCoeffField p} {H : Subgroup (Γ p)} (η : Γ p → (Qp p)ˣ) (η' : Γ p → (OE E)ˣ)
    (hη : ∀ h ∈ H, ((η' h : OE E) : Qp p) = η h) (g : Γ p) (hg : g ∈ H) : chL η' g = SemistableCompatibility.ch1 η g := by
  apply Units.ext; apply PeriodDataCongruence.one_ext
  rw [PeriodDataCongruence.ch1_val]
  simp only [chL, dgL, Matrix.diagonal_apply_eq, Units.coe_map]
  change ((η' g : OE E) : Qp p) = _
  exact hη g hg

theorem charRep_one {E : PadicCoeffField p} (g : Γ p) : chL (1 : Γ p → (OE E)ˣ) g = SemistableCompatibility.ch1 (1 : Γ p → (Qp p)ˣ) g := by
  apply Units.ext; apply PeriodDataCongruence.one_ext
  rw [PeriodDataCongruence.ch1_val]
  simp only [chL, dgL, Matrix.diagonal_apply_eq, Units.coe_map]
  simp

end
end TupleNonPeriodConditions
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
noncomputable section

theorem tuple_nonperiod_conditions_hold (p : ℕ) [Fact p.Prime] : TupleBaseConditions.TupleNonPeriodHypotheses p := by
  intro n₀ m H C J G γ χ b a o IsB η ew g kB lo hi hC _hD hχ _hO hS hI hη hew hinv hkB hkB0 hbox H' hH' hO' E _
    ρ η' hBig hρ hη' hη'1 IsBσ kBσ wt
  have hCr : IsRepL H C := hC.1.1
  have hχr : ∀ a', IsRepL H (SemistableCompatibility.ch1 (χ a')) := fun a' => (hχ a').1.1
  have hT : ∀ δ, PhiModuleTheory.T.DBs (SemistableCompatibility.sumCharTensorOrdered o χ fun _ => C) δ (wt δ) := fun δ => by
    have h1 := TupleRepresentation.dbs_sumCharTensorOrdered o χ C δ (fun a' => a a' δ) _ (fun a' => (hχ a').2.2.2.1 δ) (TupleNonPeriodConditions.dbs_arithmetic_progression_weights hC δ)
    have e : (fun l : Fin (n₀ * m) => a (o l).1 δ + (((o l).2.val * G : ℕ) : ℤ)) = wt δ := by
      funext l; simp only [wt]; push_cast; rfl
    rw [e] at h1; exact h1
  have hR' : IsRepL H' (toL ρ) := SemistableCompatibility.IntegralUnitsOfCharacters.isRepL_congr (fun g hg => (hρ g hg).symm)
    (SemistableCompatibility.LocalRepresentationPoints.isRepL_mono (TupleRepresentation.rep_sumCharTensorOrdered o χ C hχr hCr) hH' hO')
  have hDB : ∀ δ, PhiModuleTheory.T.DBs (toL ρ) δ (wt δ) := fun δ =>
    PeriodDataCongruence.deRhamBasis_of_eqOn_open H' hO' _ _ δ _ (fun g hg => hρ g hg) (hT δ)
  have hcs : ∀ {δ : Γ p} {σ : Sg E}, Cmp δ σ → (IsB (SemistableCompatibility.dOf σ) ↔ IsB δ) ∧ ∀ i, kB i (SemistableCompatibility.dOf σ) = kB i δ := by
    intro δ σ hc
    obtain ⟨s, hs, e⟩ := TupleNonPeriodConditions.dOf_eq hO' hBig hc
    have hv := hinv δ s (hH' hs)
    rw [e]
    exact ⟨hv.1, fun i => (hv.2.2 i).2⟩
  refine ⟨((PhiModuleTheory.T.deRhamBasis_laws p).dR _ H' _).2 ⟨hR', fun δ => ⟨_, hDB δ⟩⟩, hDB, fun i δ => ?_, fun δ σ hc => ?_,
    fun δ σ hc => not_congr (hcs hc).1.symm, fun δ hδ => ⟨hR', wt δ, fun l => hbox δ hδ l, hDB δ⟩,
    fun i σ hσ => hkB0 i (SemistableCompatibility.dOf σ) hσ, fun i δ σ h1 h2 hc hσ => ?_⟩
  · by_cases hi : i ≤ n₀ * m
    · exact PeriodDataCongruence.deRhamBasis_of_eqOn_open H' hO' _ _ δ _ (TupleNonPeriodConditions.charRep_eq_of_val_eq (η i) (η' i) (hη' i hi))
        ((hη i hi).2.2.2.1 δ)
    · have hi' : n₀ * m < i := Nat.lt_of_not_le hi
      rw [hew i δ hi', hη'1 i hi']
      exact PeriodDataCongruence.deRhamBasis_of_eqOn_open ⊤ isOpen_univ _ _ δ _ (fun g _ => TupleNonPeriodConditions.charRep_one g) (CharacterProductWeights.deRham_weight_trivial_char δ)
  · exact ⟨fun h => hS δ ((hcs hc).1.1 h), fun h => hI δ (fun h' => h ((hcs hc).1.2 h'))⟩
  · show ((kB i (SemistableCompatibility.dOf σ) : ℕ) : ℤ) = _
    rw [(hcs hc).2 i]
    exact hkB i δ h1 h2 ((hcs hc).1.1 hσ)

end
end PeriodModule
end
section

open scoped Matrix Classical

namespace PeriodModule
namespace BlockPositionDeterminant
noncomputable section
variable {n₀ m : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

def pos (t : Fin n₀ → Finset (Fin m)) : Finset (Fin (n₀ * m)) :=
  Finset.univ.filter fun l => (o l).2 ∈ t (o l).1

theorem mem_pos (t : Fin n₀ → Finset (Fin m)) (l : Fin (n₀ * m)) : l ∈ pos o t ↔ (o l).2 ∈ t (o l).1 := by
  simp [pos]

theorem sum_pos {M : Type} [AddCommMonoid M] (t : Fin n₀ → Finset (Fin m)) (F : Fin n₀ × Fin m → M) :
    ∑ l ∈ pos o t, F (o l) = ∑ a, ∑ j ∈ t a, F (a, j) := by
  rw [pos, Finset.sum_filter, ← Equiv.sum_comp o.symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp

theorem card_pos (t : Fin n₀ → Finset (Fin m)) : (pos o t).card = ∑ a, (t a).card := by
  have := sum_pos o t (fun _ => (1 : ℕ))
  simpa using this

def ph (t : Fin n₀ → Finset (Fin m)) (c : Fin n₀ → ℕ) (h : ∀ a, (t a).card = c a) :
    (Σ a, Fin (c a)) → Fin (n₀ * m) :=
  fun x => o.symm (x.1, (t x.1).orderEmbOfFin (h x.1) x.2)

variable (t : Fin n₀ → Finset (Fin m)) (c : Fin n₀ → ℕ) (h : ∀ a, (t a).card = c a)

theorem semistableBaseMap_injective : Function.Injective (ph o t c h) := by
  rintro ⟨a, k⟩ ⟨b, k'⟩ e
  have e' := congrArg o e
  simp only [ph, Equiv.apply_symm_apply, Prod.mk.injEq] at e'
  obtain ⟨rfl, e2⟩ := e'
  have := ((t a).orderEmbOfFin (h a)).injective e2
  subst this; rfl

theorem mem_pos_iff_exists_ph_eq (l : Fin (n₀ * m)) : l ∈ pos o t ↔ ∃ x, ph o t c h x = l := by
  constructor
  · intro hl
    rw [mem_pos] at hl
    have : (o l).2 ∈ Set.range ((t (o l).1).orderEmbOfFin (h _)) := by
      rw [Finset.range_orderEmbOfFin]; exact hl
    obtain ⟨k, hk⟩ := this
    exact ⟨⟨(o l).1, k⟩, by simp [ph, hk]⟩
  · rintro ⟨⟨a, k⟩, rfl⟩
    rw [mem_pos]
    simp [ph, Finset.orderEmbOfFin_mem]

theorem ex_e {i : ℕ} (hU : (pos o t).card = i) :
    ∃ e : Fin i ≃ (Σ a, Fin (c a)), ∀ k, ph o t c h (e k) = (pos o t).orderEmbOfFin hU k := by
  refine ⟨((pos o t).orderIsoOfFin hU).toEquiv.trans ((Equiv.subtypeEquivRight fun l =>
    (mem_pos_iff_exists_ph_eq o t c h l).trans Set.mem_range.symm).trans (Equiv.ofInjective _ (semistableBaseMap_injective o t c h)).symm), fun k => ?_⟩
  simp only [Equiv.trans_apply]
  rw [Equiv.apply_ofInjective_symm (semistableBaseMap_injective o t c h)]
  simp

theorem det_blk {R : Type} [CommRing R] (A : Matrix (Fin m) (Fin m) R) (rs cs : Fin n₀ → Finset (Fin m))
    (hr : ∀ a, (rs a).card = c a) (hc : ∀ a, (cs a).card = c a) {i : ℕ}
    (hU : (pos o rs).card = i) (hV : (pos o cs).card = i) :
    ∃ e : R, IsUnit e ∧ ((BlockCopiesTriangular.bT o A).submatrix ((pos o rs).orderEmbOfFin hU)
      ((pos o cs).orderEmbOfFin hV)).det =
      e * ∏ a, (A.submatrix ((rs a).orderEmbOfFin (hr a)) ((cs a).orderEmbOfFin (hc a))).det := by
  obtain ⟨eR, hR⟩ := ex_e o rs c hr hU
  obtain ⟨eC, hC⟩ := ex_e o cs c hc hV
  set Y := (BlockCopiesTriangular.bT o A).submatrix (ph o rs c hr) (ph o cs c hc) with hYd
  have hX : (BlockCopiesTriangular.bT o A).submatrix ((pos o rs).orderEmbOfFin hU) ((pos o cs).orderEmbOfFin hV) =
      (Y.submatrix eR eR).submatrix id (eC.trans eR.symm) := by
    ext k k'
    simp [Y, hR, hC]
  have hbt : Y.BlockTriangular Sigma.fst := by
    rintro ⟨a, k⟩ ⟨b, k'⟩ hab
    simp only [Y, Matrix.submatrix_apply, ph, BlockCopiesTriangular.bT_apply_eq_ite, Equiv.apply_symm_apply]
    rw [if_neg (ne_of_lt hab).symm]
  have hY : Y.det = ∏ a, (A.submatrix ((rs a).orderEmbOfFin (hr a)) ((cs a).orderEmbOfFin (hc a))).det := by
    rw [hbt.det_fintype]
    refine Finset.prod_congr rfl fun a _ => ?_
    let e : Fin (c a) ≃ {x : (Σ b, Fin (c b)) // x.1 = a} :=
      Equiv.ofBijective (fun k => ⟨⟨a, k⟩, rfl⟩) ⟨fun k k' hk => by simpa using hk, by
        rintro ⟨⟨b, k⟩, rfl⟩; exact ⟨k, rfl⟩⟩
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext k k'
    show Y ⟨a, k⟩ ⟨a, k'⟩ = _
    simp [Y, ph, BlockCopiesTriangular.bT_apply_eq_ite]
  rw [hX, Matrix.det_permute', Matrix.det_submatrix_equiv_self, hY]
  refine ⟨_, ?_, rfl⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign (eC.trans eR.symm)) with e | e <;> rw [e] <;> simp

end
end BlockPositionDeterminant
end PeriodModule
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge BreuilKisin

namespace PeriodModule
namespace TupleColumnOrder
noncomputable section

section comb
variable {n₀ m : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

theorem cnt_le (i : ℕ) (a : Fin n₀) : BlockPositionCount.cnt o i a ≤ m := by
  unfold BlockPositionCount.cnt
  calc _ ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card_of_injOn (fun l => (o l).2) (fun _ _ => Finset.mem_univ _) (by
          intro x hx y hy hxy
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
          exact o.injective (Prod.ext (hx.2.trans hy.2.symm) hxy))
    _ = m := by simp

def initialBlockPositions (i : ℕ) (a : Fin n₀) : Finset (Fin m) := (SemistableCompatibility.initialSegmentSubset m (BlockPositionCount.cnt o i a) (cnt_le o i a)).1

theorem pos_initialBlockPositions_eq (hO : SemistableCompatibility.OrdMono o) (i : ℕ) (hi : i ≤ n₀ * m) :
    BlockPositionDeterminant.pos o (initialBlockPositions o i) = (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi).1 := by
  ext l
  simp only [BlockPositionDeterminant.mem_pos, initialBlockPositions, UnipotentCompoundMatrix.mem_initialSegmentSubset]
  constructor
  · intro h
    have := BlockPositionCount.lt_of_j_lt hO h
    simpa using this
  · exact BlockPositionCount.j_lt_cnt hO

theorem sum_cnt (hO : SemistableCompatibility.OrdMono o) (i : ℕ) (hi : i ≤ n₀ * m) : ∑ a, BlockPositionCount.cnt o i a = i := by
  have h1 := BlockPositionDeterminant.card_pos o (initialBlockPositions o i)
  rw [pos_initialBlockPositions_eq o hO i hi, (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi).2] at h1
  exact Eq.trans (Finset.sum_congr rfl fun a _ => (SemistableCompatibility.initialSegmentSubset m _ (cnt_le o i a)).2.symm) h1.symm

def rows (cs : ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i) (i : ℕ) : Finset (Fin (n₀ * m)) :=
  BlockPositionDeterminant.pos o fun a => (cs (BlockPositionCount.cnt o i a) (cnt_le o i a)).1

theorem card_rows (hO : SemistableCompatibility.OrdMono o) (cs : ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i) (i : ℕ) (hi : i ≤ n₀ * m) :
    (rows o cs i).card = i := by
  rw [rows, BlockPositionDeterminant.card_pos]
  exact Eq.trans (Finset.sum_congr rfl fun a _ => (cs _ (cnt_le o i a)).2) (sum_cnt o hO i hi)

theorem sum_blk (Gw : ℕ) (w : Fin m → ℕ) (hw : Finset.univ.val.map w = Finset.univ.val.map fun j : Fin m => j.val * Gw)
    (cs : ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i) (hcs : ∀ i hi, ∀ l ∈ (cs i hi).1, ∀ l' ∉ (cs i hi).1, w l < w l')
    (c : ℕ) (hc : c ≤ m) : ∑ j ∈ (cs c hc).1, w j = Gw * (c * (c - 1) / 2) := by
  rcases Nat.eq_zero_or_pos Gw with h0 | hpos
  · subst h0
    rw [zero_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨k, hk⟩ := SubsetImageWeightSum.mem_img w hw j
    simpa using hk
  · exact SubsetImageWeightSum.sum_small hpos w hw hc _ (cs c hc).2 (hcs c hc)

theorem sum_rows (Gw : ℕ) (w : Fin m → ℕ)
    (hw : Finset.univ.val.map w = Finset.univ.val.map fun j : Fin m => j.val * Gw)
    (cs : ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i) (hcs : ∀ i hi, ∀ l ∈ (cs i hi).1, ∀ l' ∉ (cs i hi).1, w l < w l')
    (i : ℕ) : ∑ l ∈ rows o cs i, w (o l).2 = ∑ a, Gw * (BlockPositionCount.cnt o i a * (BlockPositionCount.cnt o i a - 1) / 2) := by
  rw [rows, BlockPositionDeterminant.sum_pos o _ (fun x => w x.2)]
  exact Finset.sum_congr rfl fun a _ => sum_blk Gw w hw cs hcs _ _

end comb

section dat
variable {p : ℕ} [Fact p.Prime]
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i} {n₀ : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

theorem block_minor_unit_at_embedding (hO : SemistableCompatibility.OrdMono o) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (σ : Sg E) (i : ℕ) (hi : i ≤ n₀ * m) :
    ¬ G.xiBdRPlus p ∣ cmp i (BlockCopiesTriangular.bT o (δ.γ⁻¹.val.map (G.piD σ))) ⟨rows o (cs σ) i, card_rows o hO (cs σ) i hi⟩
      (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi) := by
  have hV : (BlockPositionDeterminant.pos o (initialBlockPositions o i)).card = i := by rw [pos_initialBlockPositions_eq o hO i hi]; exact (SemistableCompatibility.initialSegmentSubset _ _ _).2
  have e1 : SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi = ⟨BlockPositionDeterminant.pos o (initialBlockPositions o i), hV⟩ := Subtype.ext (pos_initialBlockPositions_eq o hO i hi).symm
  rw [e1]
  obtain ⟨u, hu, hdet⟩ := BlockPositionDeterminant.det_blk o (fun a => BlockPositionCount.cnt o i a) (δ.γ⁻¹.val.map (G.piD σ))
    (fun a => (cs σ _ (cnt_le o i a)).1) (initialBlockPositions o i) (fun a => (cs σ _ (cnt_le o i a)).2)
    (fun a => (SemistableCompatibility.initialSegmentSubset m _ (cnt_le o i a)).2) (card_rows o hO (cs σ) i hi) hV
  intro hdvd
  have h2 : G.xiBdRPlus p ∣ u * ∏ a, (((δ.γ⁻¹.val).map (G.piD σ)).submatrix
      ((cs σ _ (cnt_le o i a)).1.orderEmbOfFin (cs σ _ (cnt_le o i a)).2)
      ((initialBlockPositions o i a).orderEmbOfFin (SemistableCompatibility.initialSegmentSubset m _ (cnt_le o i a)).2)).det := by
    rw [← hdet]; exact hdvd
  have hpr : Prime (G.xiBdRPlus p) := G.prime_xB
  obtain ⟨a, -, ha⟩ := (hpr.dvd_finsetProd_iff _).1 ((hu.dvd_mul_left).1 h2)
  have ha' : G.xiBdRPlus p ∣ cmp (BlockPositionCount.cnt o i a) (δ.γ⁻¹.val.map (G.piD σ)) (cs σ _ (cnt_le o i a))
      (SemistableCompatibility.initialSegmentSubset m _ (cnt_le o i a)) := ha
  rw [compound_laws.map] at ha'
  obtain ⟨d, hd⟩ := (PeriodDivisibilityCriterion.xiD_pow_dvd_eS_mul_iff σ 1 (cmp _ δ.γ⁻¹.val (cs σ _ (cnt_le o i a))
    (SemistableCompatibility.initialSegmentSubset m _ (cnt_le o i a)))).2 (by rw [pow_one]; exact ha')
  apply hG.g3 σ _ (cnt_le o i a) d
  have hid : eS E σ * eS E σ = eS E σ := (G.isIdem_embeddingIdempotent.1.idem σ).eq
  calc eS E σ * _ = eS E σ * (eS E σ * cmp _ δ.γ⁻¹.val (cs σ _ (cnt_le o i a)) (SemistableCompatibility.initialSegmentSubset m _ (cnt_le o i a))) := by
        rw [← mul_assoc, hid]; rfl
    _ = eS E σ * (xiD p _ * d) := by rw [hd, pow_one]

theorem col_ord (hO : SemistableCompatibility.OrdMono o) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (Gw : ℕ)
    (hw : ∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun j : Fin m => j.val * Gw)
    (hcs : ∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l')
    (σ : Sg E) (i : ℕ) (hi : i ≤ n₀ * m) :
    ¬ ∀ s, W.tD p ^ (∑ a, Gw * (BlockPositionCount.cnt o i a * (BlockPositionCount.cnt o i a - 1) / 2) + 1) ∣
      BreuilKisin.GaloisInvariantsOfPeriods.pI σ (cmp i (BlockCopiesTriangular.bT o δ.P) s (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi)) := by
  intro h
  have lat' : δ.P.map (BreuilKisin.GaloisInvariantsOfPeriods.pI σ) * δ.γ.val.map (G.piD σ) =
      δ.M.val.map (G.piD σ) * Matrix.diagonal fun l => G.xiBdRPlus p ^ lam σ l := by
    have := congrArg (fun M => M.map (G.piD σ)) δ.lat
    simp only [Matrix.map_mul] at this
    rw [WedgeColumnOrder.p_map, WedgeColumnOrder.del_map] at this
    exact this
  set π := G.piD (p := p) σ
  set S := ∑ a, Gw * (BlockPositionCount.cnt o i a * (BlockPositionCount.cnt o i a - 1) / 2)
  set ini := SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi
  set us : Sub (n₀ * m) i := ⟨rows o (cs σ) i, card_rows o hO (cs σ) i hi⟩
  set Dσ : Matrix (Fin m) (Fin m) (BdRPlus p) := Matrix.diagonal fun l => G.xiBdRPlus p ^ lam σ l
  have hγ : δ.γ.val.map π * δ.γ⁻¹.val.map π = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hM : δ.M⁻¹.val.map π * δ.M.val.map π = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hP : δ.P.map (BreuilKisin.GaloisInvariantsOfPeriods.pI σ) = δ.M.val.map π * Dσ * δ.γ⁻¹.val.map π := by
    rw [← lat', Matrix.mul_assoc, hγ, Matrix.mul_one]
  have hbP : (BlockCopiesTriangular.bT o δ.P).map (BreuilKisin.GaloisInvariantsOfPeriods.pI σ) = BlockCopiesTriangular.bT o (δ.M.val.map π) * BlockCopiesTriangular.bT o Dσ *
      BlockCopiesTriangular.bT o (δ.γ⁻¹.val.map π) := by
    rw [BlockCopiesTriangular.bT_map_eq_bT_map _ _ (map_zero _), hP, BlockCopiesTriangular.bT_mul_bT, BlockCopiesTriangular.bT_mul_bT]
  have hc := congrArg (cmp i) hbP
  rw [compound_laws.map _ _ (BreuilKisin.GaloisInvariantsOfPeriods.pI σ), compound_laws.mul, compound_laws.mul, BlockCopiesTriangular.bT_diagonal, compound_laws.diag] at hc
  have hv : ∀ u, W.tD p ^ (S + 1) ∣
      (cmp i (BlockCopiesTriangular.bT o (δ.M⁻¹.val.map π)) * ((cmp i (BlockCopiesTriangular.bT o δ.P)).map (BreuilKisin.GaloisInvariantsOfPeriods.pI σ))) u ini := by
    intro u
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun s _ => Dvd.dvd.mul_left (by simpa [Matrix.map_apply] using h s) _
  have e1 : cmp i (BlockCopiesTriangular.bT o (δ.M⁻¹.val.map π)) * ((cmp i (BlockCopiesTriangular.bT o δ.P)).map (BreuilKisin.GaloisInvariantsOfPeriods.pI σ)) =
      Matrix.diagonal (fun s : Sub (n₀ * m) i => ∏ l ∈ s.1, G.xiBdRPlus p ^ lam σ (o l).2) *
        cmp i (BlockCopiesTriangular.bT o (δ.γ⁻¹.val.map π)) := by
    rw [hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← compound_laws.mul, BlockCopiesTriangular.bT_mul_bT, hM, BlockCopiesTriangular.bT_one_eq_one, compound_laws.one,
      Matrix.one_mul]
  have h2 := hv us
  rw [e1, Matrix.diagonal_mul, Finset.prod_pow_eq_pow_sum] at h2
  have hsum : ∑ l ∈ us.1, lam σ (o l).2 = S := sum_rows o Gw (lam σ) (hw σ) (cs σ) (hcs σ) i
  rw [hsum] at h2
  have h3 : G.xiBdRPlus p ^ (S + 1) ∣ G.xiBdRPlus p ^ S * cmp i (BlockCopiesTriangular.bT o (δ.γ⁻¹.val.map π)) us ini :=
    (W.tBdRPlus_associated_xi.pow_pow (n := S + 1)).symm.dvd.trans h2
  rw [pow_succ] at h3
  exact block_minor_unit_at_embedding o hO hG σ i hi ((mul_dvd_mul_iff_left (pow_ne_zero S G.xB_ne_zero)).1 h3)

end dat

end
end TupleColumnOrder
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge BreuilKisin

namespace PeriodModule

theorem tuple_exact_order_holds (p : ℕ) [Fact p.Prime] : TupleBaseConditions.TupleExactOrder p := by
  intro E _ n₀ m Gw o lam δ N f _ ε α ν cs i hi σ w K hO hG hw hcs hK
  rw [ExactPeriodOrder.dvd_iff] at hK
  obtain ⟨s, hs⟩ := not_forall.1 (TupleColumnOrder.col_ord o hO hG Gw hw hcs σ i hi)
  refine ⟨s, ?_⟩
  rw [ExactPeriodOrder.dvd_iff, map_mul, Nat.add_comm K]
  have htp : Prime (W.tD p) := W.tBdRPlus_associated_xi.symm.prime G.prime_xB
  exact PeriodDivisibilityCriterion.prime_pow_not_dvd htp hs hK

end PeriodModule
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge

namespace PeriodModule
namespace AdjointPeriodVector
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def xVec (W : GL (Fin m) (EichlerShimuraIwahori.BQ p)) (M : Matrix (Fin m) (Fin m) (Qp p)) (c : EichlerShimuraIwahori.BQ p) : Fin m × Fin m → EichlerShimuraIwahori.BQ p :=
  fun ab => (W.val * M.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * W⁻¹.val) ab.1 ab.2 * c

theorem matrix_map_algHom_mul (F : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) (A B : Matrix (Fin m) (Fin m) (EichlerShimuraIwahori.BQ p)) :
    (A * B).map F = A.map F * B.map F := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem map_cst (F : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) (B : Matrix (Fin m) (Fin m) (Qp p)) :
    (B.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).map F = B.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
  ext a b
  simp only [Matrix.map_apply, AlgHom.commutes]

theorem matrix_map_algHom_one (F : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) : (1 : Matrix (Fin m) (Fin m) (EichlerShimuraIwahori.BQ p)).map F = 1 :=
  Matrix.map_one _ (map_zero F) (map_one F)

theorem inv_map (F : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) (W : GL (Fin m) (EichlerShimuraIwahori.BQ p)) (P Q : Matrix (Fin m) (Fin m) (EichlerShimuraIwahori.BQ p))
    (hW : W.val.map F = P * W.val) (hPQ : Q * P = 1) : W⁻¹.val.map F = W⁻¹.val * Q := by
  have h1 : W.val.map F * W⁻¹.val.map F = 1 := by rw [← matrix_map_algHom_mul, Units.mul_inv, matrix_map_algHom_one]
  calc W⁻¹.val.map F = (W⁻¹.val * Q * W.val.map F) * W⁻¹.val.map F := by
        rw [hW, Matrix.mul_assoc W⁻¹.val Q, ← Matrix.mul_assoc Q, hPQ, Matrix.one_mul, Units.inv_mul, Matrix.one_mul]
    _ = W⁻¹.val * Q := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

theorem kron_mulVec {B : Type} [CommRing B] (R S Z : Matrix (Fin m) (Fin m) B) :
    (R ⊗ₖ Sᵀ) *ᵥ (fun ab : Fin m × Fin m => Z ab.1 ab.2) = fun ab => (R * Z * S) ab.1 ab.2 := by
  funext ab
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

theorem inv_map' (F : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) (W : GL (Fin m) (EichlerShimuraIwahori.BQ p)) (P Q : Matrix (Fin m) (Fin m) (EichlerShimuraIwahori.BQ p))
    (hW : W.val.map F = W.val * P) (hQP : Q * P = 1) : W⁻¹.val.map F = Q * W⁻¹.val := by
  have h1 : W.val.map F * W⁻¹.val.map F = 1 := by rw [← matrix_map_algHom_mul, Units.mul_inv, matrix_map_algHom_one]
  calc W⁻¹.val.map F = (Q * W⁻¹.val * W.val.map F) * W⁻¹.val.map F := by
        rw [hW, Matrix.mul_assoc Q, ← Matrix.mul_assoc W⁻¹.val, Units.inv_mul, Matrix.one_mul, hQP, Matrix.one_mul]
    _ = Q * W⁻¹.val := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

theorem inv_x (ρ : LRep p m) (g : Γ p) (W : GL (Fin m) (EichlerShimuraIwahori.BQ p)) (hW : act σB ρ g W.val = W.val)
    (M : Matrix (Fin m) (Fin m) (Qp p)) (c : EichlerShimuraIwahori.BQ p)
    (hc : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (epsL g : Qp p) * algClosureTensorMap (σB g) c = c) :
    (((epsL g : Qp p) • ((ρ g).val ⊗ₖ ((ρ g)⁻¹.val)ᵀ)).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))) *ᵥ
      (fun l => algClosureTensorMap (σB g) (xVec W M c l)) = xVec W M c := by
  unfold xVec
  set F := algClosureTensorMap (R := ℤ_[p]) (p := p) (σB g)
  set a := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
  set R := (ρ g).val.map a with hR
  set R' := (ρ g)⁻¹.val.map a with hR'
  have hRR : R * R' = 1 := by
    rw [hR, hR', ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero a) (map_one a)]
  have hR'R : R' * R = 1 := by
    rw [hR, hR', ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero a) (map_one a)]
  have hW' : R * W.val.map F = W.val := hW
  have hWs : W.val.map F = R' * W.val := by
    calc W.val.map F = R' * (R * W.val.map F) := by rw [← Matrix.mul_assoc, hR'R, Matrix.one_mul]
      _ = R' * W.val := by rw [hW']
  have hWi : W⁻¹.val.map F = W⁻¹.val * R := inv_map F W R' R hWs hRR
  set Z := W.val * M.map a * W⁻¹.val with hZd
  have hZ : Z.map F = R' * Z * R := by
    rw [hZd, matrix_map_algHom_mul, matrix_map_algHom_mul, hWs, map_cst, hWi]
    simp only [Matrix.mul_assoc]
    rfl
  have hv : (fun l : Fin m × Fin m => F (Z l.1 l.2 * c)) = F c • fun ab : Fin m × Fin m => (R' * Z * R) ab.1 ab.2 := by
    funext ab
    rw [← hZ]
    simp only [map_mul, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hK : (((epsL g : Qp p) • ((ρ g).val ⊗ₖ ((ρ g)⁻¹.val)ᵀ)).map a) = a (epsL g : Qp p) • (R ⊗ₖ R'ᵀ) := by
    ext ab cd
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      R, R', map_mul]
  rw [hK, hv, Matrix.smul_mulVec, Matrix.mulVec_smul, kron_mulVec]
  have e : R * (R' * Z * R) * R' = Z := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.one_mul, Matrix.mul_assoc, hRR, Matrix.mul_one]
  rw [e]
  funext ab
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (Z ab.1 ab.2) * hc

theorem conj_vecMulVec_eq_smul {K : Type} [Field K] {A M : Matrix (Fin m) (Fin m) K} {l μ q : K} (hM1 : A * M = l • M)
    (hM2 : M * A = μ • M) (hA : IsUnit A.det) (hμ : μ ≠ 0) (hl : l = q * μ) : A * M * A⁻¹ = q • M := by
  have h1 : μ • (M * A⁻¹) = M := by
    rw [← Matrix.smul_mul, ← hM2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
  have h2 : M * A⁻¹ = μ⁻¹ • M := by
    calc M * A⁻¹ = μ⁻¹ • (μ • (M * A⁻¹)) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • M := by rw [h1]
  rw [hM1, Matrix.smul_mul, h2, smul_smul, hl, mul_assoc, mul_inv_cancel₀ hμ, mul_one]

theorem phi_x (W : GL (Fin m) (EichlerShimuraIwahori.BQ p)) (f : ℕ) (A M : Matrix (Fin m) (Fin m) (Qp p)) (c : EichlerShimuraIwahori.BQ p)
    (hφ : W.val.map (coeffTensorMap (Qp p) (φB (p := p)))^[f] = W.val * A.map (algebraMap _ (EichlerShimuraIwahori.BQ p)))
    (hA : IsUnit A.det) (hAM : A * M * A⁻¹ = ((p : Qp p) ^ f) • M)
    (hc : ((coeffTensorMap (Qp p) (φB (p := p))) ^ f) c = c * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((p : Qp p) ^ f)⁻¹)
    (ab : Fin m × Fin m) : (coeffTensorMap (Qp p) (φB (p := p)))^[f] (xVec W M c ab) = xVec W M c ab := by
  rw [← AlgHom.coe_pow] at hφ ⊢
  unfold xVec
  set Φ := (coeffTensorMap (Qp p) (φB (p := p))) ^ f
  set a := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
  have hQP : (A⁻¹).map a * A.map a = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hA, Matrix.map_one _ (map_zero a) (map_one a)]
  have hWi : W⁻¹.val.map Φ = (A⁻¹).map a * W⁻¹.val := inv_map' Φ W _ _ hφ hQP
  have hZ : (W.val * M.map a * W⁻¹.val).map Φ = a ((p : Qp p) ^ f) • (W.val * M.map a * W⁻¹.val) := by
    rw [matrix_map_algHom_mul, matrix_map_algHom_mul, hφ, map_cst, hWi]
    have e : A.map a * M.map a * (A⁻¹).map a = a ((p : Qp p) ^ f) • M.map a := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hAM]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    calc W.val * A.map a * M.map a * ((A⁻¹).map a * W⁻¹.val)
        = W.val * (A.map a * M.map a * (A⁻¹).map a) * W⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e, Matrix.mul_smul, Matrix.smul_mul]
  have hq : a ((p : Qp p) ^ f) * a ((p : Qp p) ^ f)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), map_one]
  have e2 := congrFun (congrFun hZ ab.1) ab.2
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e2
  rw [map_mul, e2, hc]
  linear_combination ((W.val * M.map a * W⁻¹.val) ab.1 ab.2 * c) * hq

theorem xVec_ne_zero (W : GL (Fin m) (EichlerShimuraIwahori.BQ p)) {M : Matrix (Fin m) (Fin m) (Qp p)} (hM : M ≠ 0) {c : EichlerShimuraIwahori.BQ p}
    (hc : IsUnit c) : xVec W M c ≠ 0 := by
  intro h
  have := EichlerShimuraIwahori.PeriodMatrixDeterminant.nt (p := p)
  set a := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
  have hZ : W.val * M.map a * W⁻¹.val = 0 := by
    ext i j
    have e := congrFun h (i, j)
    simp only [xVec, Pi.zero_apply] at e
    exact hc.mul_left_eq_zero.1 e
  have hM' : M.map a = 0 := by
    calc M.map a = W⁻¹.val * (W.val * M.map a * W⁻¹.val) * W.val := by
          simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
          rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
  apply hM
  ext i j
  have e := congrFun (congrFun hM' i) j
  simp only [Matrix.map_apply, Matrix.zero_apply] at e
  rw [Matrix.zero_apply]
  exact a.injective (by rw [e, map_zero])

end
end AdjointPeriodVector
end PeriodModule
end
section

open scoped Matrix Kronecker
open PadicHodge Matrix

namespace PeriodModule
namespace AdjointWeightCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {E : PadicCoeffField p}

theorem twistedAdjoint_mul_inverse (ρ : Γ p → GL (Fin m) (OE E)) (g : Γ p) :
    cyclotomicTwist₂ 1 (adR ρ) g * ((algebraMap ℤ_[p] (OE E) (((chU g ^ (1 : ℤ))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) •
      ((ρ g)⁻¹.val ⊗ₖ (ρ g).valᵀ)) = 1 := by
  rw [cyclotomicTwist₂, adR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    map_one, one_smul, ← Matrix.mul_kronecker_mul, Units.mul_inv, ← Matrix.transpose_mul, Units.mul_inv,
    Matrix.transpose_one, Matrix.one_kronecker_one]

theorem inverse_mul_twistedAdjoint (ρ : Γ p → GL (Fin m) (OE E)) (g : Γ p) :
    ((algebraMap ℤ_[p] (OE E) (((chU g ^ (1 : ℤ))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) •
      ((ρ g)⁻¹.val ⊗ₖ (ρ g).valᵀ)) * cyclotomicTwist₂ 1 (adR ρ) g = 1 := by
  rw [cyclotomicTwist₂, adR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    map_one, one_smul, ← Matrix.mul_kronecker_mul, Units.inv_mul, ← Matrix.transpose_mul, Units.inv_mul,
    Matrix.transpose_one, Matrix.one_kronecker_one]

def twistedAdjointUnit (ρ : Γ p → GL (Fin m) (OE E)) (g : Γ p) : GL (Fin m × Fin m) (OE E) :=
  ⟨cyclotomicTwist₂ 1 (adR ρ) g, (algebraMap ℤ_[p] (OE E) (((chU g ^ (1 : ℤ))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) •
    ((ρ g)⁻¹.val ⊗ₖ (ρ g).valᵀ), twistedAdjoint_mul_inverse ρ g, inverse_mul_twistedAdjoint ρ g⟩

def adFin (ρ : Γ p → GL (Fin m) (OE E)) (g : Γ p) : GL (Fin (m * m)) (OE E) :=
  Units.map (Matrix.reindexAlgEquiv (OE E) (OE E) finProdFinEquiv).toRingEquiv.toMonoidHom (twistedAdjointUnit ρ g)

theorem adFin_val (ρ : Γ p → GL (Fin m) (OE E)) (g : Γ p) :
    (adFin ρ g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv (cyclotomicTwist₂ 1 (adR ρ) g) := rfl

theorem extendScalars_adjoint_val (ρ : Γ p → GL (Fin m) (OE E)) (g : Γ p) :
    (toL (adFin ρ) g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((cyclotomicTwist₂ 1 (adR ρ) g).map (OE E).val.toRingHom) := by
  change ((adFin ρ g).val).map (OE E).val.toRingHom = _
  rw [adFin_val, Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map]

theorem twistedAdjoint_eq_smul_kronecker (ρ₀ : Γ p → GL (Fin m) (OE E)) (ρ : LRep p m) (g : Γ p) (h : ρ g = toL ρ₀ g) :
    (cyclotomicTwist₂ 1 (adR ρ₀) g).map (OE E).val.toRingHom = (epsL g : Qp p) • ((ρ g).val ⊗ₖ ((ρ g)⁻¹.val)ᵀ) := by
  rw [h]
  ext ab cd
  have e1 : ((toL ρ₀ g)⁻¹).val = ((ρ₀ g)⁻¹).val.map (OE E).val.toRingHom := by
    show ((Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ₀ g))⁻¹).val = _
    rw [← map_inv]; rfl
  have e2 : (toL ρ₀ g).val = (ρ₀ g).val.map (OE E).val.toRingHom := rfl
  rw [e1, e2]
  simp only [Matrix.map_apply, cyclotomicTwist₂, adR, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, map_mul, zpow_one, cyclotomicCharacter_val_eq_algebraMap]
  rfl

theorem deRhamBasis_congr {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ρ ρ' : LRep p m} (h : ∀ g ∈ H, ρ g = ρ' g)
    {δ : Γ p} {w : Fin m → ℤ} (hd : PhiModuleTheory.T.DBs ρ δ w) : PhiModuleTheory.T.DBs ρ' δ w := by
  obtain ⟨U, M, hU, hM⟩ := hd
  refine ⟨U ⊓ H, M, by simp only [Subgroup.coe_inf]; exact hU.inter hH, fun g hg => ?_⟩
  rw [← h g hg.2]
  exact hM g hg.1

theorem exists_bounded_deRham_weights {H : Subgroup (Γ p)} {ρ : LRep p m} (hC : Crys H ρ) :
    ∃ (w : Γ p → Fin m → ℤ) (B : ℕ), (∀ δ, PhiModuleTheory.T.DBs ρ δ (w δ)) ∧ ∀ δ l, -(B : ℤ) ≤ w δ l ∧ w δ l ≤ B := by
  have hD := PadicHodge.W.deRham_of_crystalline hC
  have hall := (((PhiModuleTheory.T.deRhamBasis_laws p).dR m H ρ).1 hD).2
  have : Finite (Γ p ⧸ H) := Subgroup.quotient_finite_of_isOpen _ hC.1.1
  have := Fintype.ofFinite (Γ p ⧸ H)
  choose wq hwq using fun q : Γ p ⧸ H => hall q.out
  refine ⟨fun δ => wq (QuotientGroup.mk δ),
    Finset.univ.sup fun ql : (Γ p ⧸ H) × Fin m => (wq ql.1 ql.2).toNat + (-(wq ql.1 ql.2)).toNat, fun δ => ?_,
    fun δ l => ?_⟩
  · obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul H δ
    have := hwq (QuotientGroup.mk δ)
    rw [hs] at this
    exact ((PhiModuleTheory.T.deRhamBasis_laws p).dep m H ρ δ _ hC.1 s s.2).1 this
  · have h3 := Finset.le_sup (f := fun ql : (Γ p ⧸ H) × Fin m => (wq ql.1 ql.2).toNat + (-(wq ql.1 ql.2)).toNat)
      (Finset.mem_univ (QuotientGroup.mk δ, l))
    have h1 := Int.self_le_toNat (wq (QuotientGroup.mk δ) l)
    have h2 := Int.self_le_toNat (-(wq (QuotientGroup.mk δ) l))
    dsimp only at h3 ⊢
    constructor <;> omega

end
end AdjointWeightCongruence
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule

theorem crysGen (p : ℕ) [Fact p.Prime] : CrysGen p := by
  intro E _ H f m ρ₀ ρ α hB hRD hRp hρ hC hA hNP
  have hFl : SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f ρ (fun i : Fin (m + 1) => ∏ l : Fin m, if l.val < i.val then α l else 1) := hA
  obtain ⟨r, J, hWD⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).ex m H H ρ hC.1 le_rfl hFl.1
  obtain ⟨-, Y, hY, -⟩ := hFl.2 r _ hWD
  obtain ⟨g, hg, hdeg⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hRp.op hRD
  obtain ⟨hT, hdiag⟩ := hY g hg hdeg
  have hF : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (r g) := (EichlerShimuraIwahori.laws_holds p).wd m H ρ f r _ g hRD.1 hC hWD hg hdeg
  have hAu : IsUnit (r g).det := (Matrix.isUnit_iff_isUnit_det _).1 ((EichlerShimuraIwahori.laws_holds p).unit m H ρ f _ hF)
  have hTd : (Y⁻¹.val * r g * Y.val).det ≠ 0 := by rw [Matrix.det_units_conj']; exact hAu.ne_zero
  have hα := DiagonalVecMulVec.diag α hT hTd hdiag
  refine ⟨fun j => (hα j).1 ▸ (hα j).2, fun a b hab => ?_⟩
  obtain ⟨u, hu0, hu⟩ := DiagonalVecMulVec.eig_right (r g) Y hT a
  obtain ⟨v, hv0, hv⟩ := DiagonalVecMulVec.eig_left (r g) Y hT b
  have hAM := AdjointPeriodVector.conj_vecMulVec_eq_smul (DiagonalVecMulVec.mul_vecMulVec_of_mulVec_eq_smul (v := v) hu) (DiagonalVecMulVec.vecMulVec_mul_of_vecMul_eq_smul (u := u) hv) hAu (hα b).2
    (by rw [← (hα a).1, ← (hα b).1]; exact hab)
  obtain ⟨W, hWH, hWφ⟩ := hF
  obtain ⟨u0, hu0'⟩ := CrisCyclotomicPeriodFrobenius.lt_unit (p := p)
  have hX0 := AdjointPeriodVector.xVec_ne_zero W (DiagonalVecMulVec.vecMulVec_ne_zero_of_ne_zero hu0 hv0) (Units.isUnit u0⁻¹)
  have hXH := fun h (hh : h ∈ H) => AdjointPeriodVector.inv_x ρ h W (hWH h hh) (Matrix.vecMulVec u v) _
    (CrisCyclotomicPeriodFrobenius.inv_sig h u0 hu0')
  have hXφ := AdjointPeriodVector.phi_x W f (r g) _ _ hWφ hAu hAM (CrisCyclotomicPeriodFrobenius.inv_phi f u0 hu0')
  set X := AdjointPeriodVector.xVec W (Matrix.vecMulVec u v) (u0⁻¹ : (CrisCyclotomicPeriodFrobenius.BQ' p)ˣ).val
  set e := (finProdFinEquiv : Fin m × Fin m ≃ Fin (m * m))
  obtain ⟨N, y, hy0, hyI, hyφ⟩ := PeriodCoefficientTransfer.perTr' E H (m * m) f (AdjointWeightCongruence.adFin ρ₀) (X ∘ e.symm)
    (fun h0 => hX0 (funext fun s => by simpa using congrFun h0 (e s)))
    (fun h hh => by
      rw [AdjointWeightCongruence.extendScalars_adjoint_val, AdjointWeightCongruence.twistedAdjoint_eq_smul_kronecker ρ₀ ρ h (hρ h hh), Matrix.reindex_apply, ← Matrix.submatrix_map,
        Matrix.submatrix_mulVec_equiv]
      funext l
      simp only [e, Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply]
      exact congrFun (hXH h hh) _)
    (by funext l; exact hXφ _)
  have hyI' := WedgeTwistInvariantVector.isTwistedInvariant_of_reindex (V := cyclotomicTwist₂ 1 (adR ρ₀)) e hyI
  have hy0' : y ∘ e ≠ 0 := fun h => hy0 (funext fun l => by simpa using congrFun h (e.symm l))
  have hRpV : Rp H (cyclotomicTwist₂ 1 (adR ρ₀)) := SenLimitAppendedWeights.rp_twc_of_rp 1 (AdjointTwistEigenbasis.isContinuousRep_adjoint ρ₀ hRp)
  obtain ⟨x, hx0, hxI, hxφ⟩ := phiF p E (Fin m × Fin m) H _ f N (y ∘ e) hB hRpV hRD hy0' hyI' (fun s => hyφ (e s))
  obtain ⟨w, B, hw, hwB⟩ := AdjointWeightCongruence.exists_bounded_deRham_weights hC
  obtain ⟨hx0', hxI', hxφ'⟩ := WedgeTwistInvariantVector.raiseN (2 * B + 1) hx0 hxI hxφ
  refine hNP (2 * B + 1) (ordP p E (Fin m × Fin m) H _ (2 * B + 1) (N + (2 * B + 1)) 0
    (fun δ ab => w δ ab.1 - w δ ab.2 - 1) _ hB hRpV
    (fun δ => AdjointTwistEigenbasis.hasIntegralEigenbasis_cyclotomicTwist_adjoint ρ₀ δ (w δ) (AdjointWeightCongruence.deRhamBasis_congr hRp.op hρ (hw δ))) (fun δ s => ?_)
    (fun δ σ s _ => ?_) (by omega) hx0' hxI' hxφ')
  · have h1 := hwB δ s.1
    have h2 := hwB δ s.2
    push_cast
    omega
  · have h1 := hwB δ s.1
    have h2 := hwB δ s.2
    simp only [Pi.zero_apply, Nat.cast_zero]
    push_cast
    omega

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular
namespace TupleCoefficientExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem extendScalars_map_inclusion {E L : PadicCoeffField p} (hEL : E ≤ L) {n : ℕ} (ρ : Γ p → GL (Fin n) (OE E)) (h : Γ p) :
    toL (fun h => Matrix.GeneralLinearGroup.map (inc hEL).toRingHom (ρ h)) h = toL ρ h := by
  apply Units.ext; ext a b; rfl

theorem charRep_map_inclusion {E L : PadicCoeffField p} (hEL : E ≤ L) (η : Γ p → (OE E)ˣ) :
    chL (fun h => Units.map (inc hEL).toMonoidHom (η h)) = chL η := by
  funext h; apply Units.ext; apply PeriodDataCongruence.one_ext; simp [chL, dgL]; rfl

theorem embedding_predicate_iff_restrict {E L : PadicCoeffField p} (hEL : E ≤ L) {H H' : Subgroup (Γ p)} (hH'H : H' ≤ H) (hH'o : IsOpen (H' : Set (Γ p)))
    (hBig : Big H' E) (Q : Γ p → Prop) (hQ : ∀ δ, ∀ s ∈ H, Q (δ * s) ↔ Q δ) (σ' : Sg L) :
    Q (SemistableCompatibility.dOf σ') ↔ Q (SemistableCompatibility.dOf (σ'.comp (IntermediateField.inclusion hEL))) := by
  have h1 : Cmp (SemistableCompatibility.dOf σ') (σ'.comp (IntermediateField.inclusion hEL)) :=
    fun x => TupleExistenceClause.cmp_dOf σ' (IntermediateField.inclusion hEL x)
  have h2 : Cmp (SemistableCompatibility.dOf (σ'.comp (IntermediateField.inclusion hEL))) (σ'.comp (IntermediateField.inclusion hEL)) :=
    TupleExistenceClause.cmp_dOf _
  have hmem := CompatibleEmbeddingCoset.cmp_coset hH'o hBig h1 h2
  have := hQ (SemistableCompatibility.dOf σ') _ (hH'H hmem)
  rw [mul_inv_cancel_left] at this
  exact this.symm

end
end TupleCoefficientExtension
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleCoefficientExtension
namespace TupleBasePoint
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tupleTensorBasePointSingle_of (hP : PerChrE p) (hPF : PerChrF p) (hF : EichlerShimuraIwahori.Laws p) (hOD : DeRhamOrderAdditivity p) (hIE : InvEps p)
    (hDesc : BaseDesc p) (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hW : WSt p) (hEx : TupleBaseConditions.TupleExactOrder p)
    (hG2 : TupleBaseConditions.TupleAdjointNoPeriod p) (hS : TupleBaseConditions.TupleNonPeriodHypotheses p) (hNm : TupleBaseConditions.GaloisFixingSubgroupExists p) {n₀ m : ℕ} :
    SemistableCompatibility.T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m) := by
  intro H C J G γ χ b a o IsB η ew g kB lo hi hGC hGD hχ hO hsort hinj hadm hgen hη hew0 hinv hkB hpole hkB0 hbox
  obtain ⟨β, blk, lev, hGB, hγ, hmono, hlev⟩ := hgen
  have hGD0 := hGD
  obtain ⟨E₀, hE₀, hD⟩ := hGD
  refine ⟨E₀, hE₀, fun H' hH'H hH'o E _ ρ η' hEE₀ hBig hρ hη' hη1 hρ1 hchi => ?_⟩
  obtain ⟨L, H'', f, hLfd, hEL, hE₀L, hH''H', hH''o, hBL, hfix, hRD⟩ := hNm H' E E₀ hH'o
  haveI := hLfd
  obtain ⟨lam, δ, N, hNZ, ε, α, ν, cs, ρ₀, hG, -, hN, hCρ₀, hε, hlam, hcs, hα⟩ :=
    hD H'' (hH''H'.trans hH'H) hH''o f hRD L hE₀L hBL hfix
  haveI := hNZ
  set ρL : Γ p → GL (Fin (n₀ * m)) (OE L) := fun h => Matrix.GeneralLinearGroup.map (inc hEL).toRingHom (ρ h) with hρLdef
  set ηL : ℕ → Γ p → (OE L)ˣ := fun i h => Units.map (inc hEL).toMonoidHom (η' i h) with hηLdef
  have hDepthConstantLarge : Big H' L := fun x hx γ' => hEL (hBig x hx γ')
  have hρL : ∀ h ∈ H', toL ρL h = SemistableCompatibility.sumCharTensorOrdered o χ (fun _ => C) h := fun h hh => (extendScalars_map_inclusion hEL ρ h).trans (hρ h hh)
  have hηLv : ∀ i ≤ n₀ * m, ∀ h ∈ H', ((ηL i h : OE L) : Qp p) = η i h := fun i hi h hh => hη' i hi h hh
  have hηL1 : ∀ i, n₀ * m < i → ηL i = 1 := by
    intro i hi; funext h; simp [ηL, hη1 i hi]
  have hρL1 : ∀ h ∈ H', ∀ x y, (p : OE L) ∣ ((ρL h).val - 1) x y := by
    intro h hh x y
    have e : ((ρL h).val - 1) x y = inc hEL (((ρ h).val - 1) x y) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub]
      congr 1
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [Matrix.one_apply_ne hxy]
    rw [e]
    obtain ⟨c, hc⟩ := hρ1 h hh x y
    rw [hc, map_mul, map_natCast]
    exact dvd_mul_right _ _
  obtain ⟨hDeR, hdbs, hdbsη, hmon, hIsA, hbx, hkB0', hkBf⟩ :=
    hS n₀ m H C J G γ χ b a o IsB η ew g kB lo hi hGC hGD0 hχ hO hsort hinj hη hew0 hinv hkB hkB0 hbox H' hH'H hH'o
      L ρL ηL hDepthConstantLarge hρL hηLv hηL1
  obtain ⟨f', hRD'⟩ := ResidueDegreeRestriction.exists_least_residueDegree hH'o
  have hbase : BasePointHypotheses H' (n₀ * m) g (fun σ => IsB (SemistableCompatibility.dOf σ)) (fun i σ => kB i (SemistableCompatibility.dOf σ)) (fun δ => ¬ IsB δ) lo hi
      ρL ηL (fun δ l => a (o l).1 δ + (o l).2.val * G) ew := by
    have hex : ∀ i, 1 ≤ i → i ≤ n₀ * m → HasPer H' (twistedExteriorPower₂ i (fun h => (ρL h).val) (ηL i)) (AlgHom.id ℤ_[p] (OE L)) g
        (fun σ => kB i (SemistableCompatibility.dOf σ)) := fun i hi1 hi2 =>
      TupleExistenceClause.exist_clause hW hH'H hH'o hDepthConstantLarge f' hRD' o C χ b a γ G ρL hρL hDeR.1 (hadm H' hH'H hH'o f' hRD') hdbs η ew
        hη ηL hηLv IsB kB g hsort hinv hkB hpole hkB0 i hi1 hi2
    by_cases hm0 : m = 0
    · have hE0 : IsEmpty (Fin (n₀ * m)) := by rw [hm0, mul_zero]; infer_instance
      have hz : n₀ * m = 0 := by rw [hm0, mul_zero]
      refine ⟨hDeR, hρL1, hchi, hdbs, hdbsη, hmon, hIsA, hbx, hkB0', hkBf, hex, fun i σ h1 h2 => by omega,
        fun i h1 h2 => by omega, fun i h1 h2 => by omega, fun g' ⟨x, _, hx0⟩ => hx0 ?_⟩
      funext ⟨l, _⟩; exact isEmptyElim l
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      have hβ : ∀ j, β (blk j) ≠ 0 := by
        intro j h0
        have h1 := hα j
        have h2 : ((∏ k, α k j : OE L) : Qp p) ≠ 0 := by
          intro h3; apply Finset.prod_ne_zero_iff.2 (fun k _ => FrobeniusEigenvalueNonzero.alpha_ne hG k j); exact Subtype.ext h3
        rw [h1, hγ j, h0, zero_mul, zero_pow (NeZero.ne f)] at h2
        exact h2 rfl
      obtain ⟨nX, nJ, nU, nG⟩ := TupleNonexistenceClauses.neg_clauses hP hPF hF hOD hEx hG2 hE hI hIE hH'H hH''H' hBL hH''o hRD hm C
        hCρ₀ hG hN hε G hlam hcs hα hO χ b a hχ ρL hρL hρL1 β blk lev hβ hGB hγ hmono hlev η ew hη ηL hηLv g
        (fun i σ => kB i (SemistableCompatibility.dOf σ))
      refine ⟨hDeR, hρL1, hchi, hdbs, hdbsη, hmon, hIsA, hbx, hkB0', hkBf, hex, fun i σ h1 h2 hB => ?_, nJ, nU, nG⟩
      exact nX i σ h1 h2 (SemistableCompatibility.dOf σ) (TupleExistenceClause.cmp_dOf σ) (hkBf i (SemistableCompatibility.dOf σ) σ h1 h2 (TupleExistenceClause.cmp_dOf σ) hB)
  have hP1 : (fun σ' : Sg L => IsB (SemistableCompatibility.dOf σ')) =
      fun σ' => IsB (SemistableCompatibility.dOf (σ'.comp (IntermediateField.inclusion hEL))) :=
    funext fun σ' => propext (embedding_predicate_iff_restrict hEL hH'H hH'o hBig IsB (fun δ s hs => (hinv δ s hs).1) σ')
  have hK1 : (fun (i : ℕ) (σ' : Sg L) => kB i (SemistableCompatibility.dOf σ')) =
      fun i σ' => kB i (SemistableCompatibility.dOf (σ'.comp (IntermediateField.inclusion hEL))) := by
    funext i σ'
    have := embedding_predicate_iff_restrict hEL hH'H hH'o hBig (fun δ => kB i δ = kB i (SemistableCompatibility.dOf σ'))
      (fun δ s hs => by simp only [((hinv δ s hs).2.2 i).2]) σ'
    exact (this.1 rfl).symm
  rw [hP1, hK1] at hbase
  have hrepE : IsRepL H' (toL ρ) := by
    have := hDeR.1; rwa [show toL ρL = toL ρ from funext (extendScalars_map_inclusion hEL ρ)] at this
  refine hDesc E L hEL H' (n₀ * m) g (fun σ => IsB (SemistableCompatibility.dOf σ)) (fun i σ => kB i (SemistableCompatibility.dOf σ)) (fun δ => ¬ IsB δ) lo hi ρ ρL
    η' ηL _ ew hBig (TupleIntegralRepresentation.isContinuousRep_of_isQpBarRep ρ hrepE) (fun i hi1 hi2 => ?_) (fun h _ => rfl) (fun i h _ => rfl) hbase
  have hC1 := TupleExistenceClause.qpBarCharacter_eq_of_coe_eq (η' i) (η i) H' (hη' i hi2)
  exact TupleIntegralRepresentation.isContinuousRep_character_of_isQpBarRep (η' i) (PeriodDataCongruence.crys_congr H' hH'o _ _ hC1 (CharacterProductWeights.crys_res hH'o hH'H _ (hη i hi2).1)).1

end
end TupleBasePoint
end PeriodModule
end
section

namespace PeriodModule

theorem tupBase (p : ℕ) [Fact p.Prime] (hP : PerChrE p) (hF : EichlerShimuraIwahori.Laws p) (hDesc : BaseDesc p)
    (hG2 : TupleBaseConditions.TupleAdjointNoPeriod p) {n₀ m : ℕ} : SemistableCompatibility.T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m) :=
  TupleBasePoint.tupleTensorBasePointSingle_of p hP (perChrF p) hF (deRhamOrderAdditivity_holds p) (invEps p) hDesc (SemistableCompatibility.A.exponentialLaws_holds p) (SemistableCompatibility.A.ivP p) (wSt p)
    (tuple_exact_order_holds p) hG2 (tuple_nonperiod_conditions_hold p) (SemistableCompatibility.tbNorm p)

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace BlockFrobeniusDistinct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem block_frobenius_values_ne {n₀ : ℕ} (bb : Fin n₀ → Qp p) (β : ℕ → Qp p) (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β) {a b : Fin n₀} (hab : a ≠ b)
    (hb : bb b ≠ 0) {x y : ℕ} (hx : β x ≠ 0) (hy : β y ≠ 0) {f : ℕ} (hf : 0 < f) (u v : ℕ)
    (h : bb a ^ f * β x ^ f * (p : Qp p) ^ u = bb b ^ f * β y ^ f * (p : Qp p) ^ v) : False := by
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set e : Fin n₀ → ℤ := fun c => (if c = a then 1 else 0) - (if c = b then 1 else 0) with he
  set e' : ℕ →₀ ℤ := Finsupp.single x 1 + Finsupp.single y (-1) with he'
  have h1 : ∏ c, bb c ^ (e c * (f : ℤ)) = bb a ^ f * (bb b ^ f)⁻¹ := by
    rw [Finset.prod_eq_mul a b hab]
    · simp only [he, if_neg hab, if_neg (Ne.symm hab)]
      simp [zpow_neg, zpow_natCast]
    · intro c _ hc
      simp [he, if_neg hc.1, if_neg hc.2]
    · intro hn; exact absurd (Finset.mem_univ a) hn
    · intro hn; exact absurd (Finset.mem_univ b) hn
  have h2 : (∏ z ∈ e'.support, β z ^ (e' z * (f : ℤ))) = β x ^ f * (β y ^ f)⁻¹ := by
    change e'.prod (fun z n => β z ^ (n * (f : ℤ))) = _
    by_cases hxy : x = y
    · subst hxy
      have : e' = 0 := by rw [he', ← Finsupp.single_add]; simp
      rw [this, Finsupp.prod_zero_index, mul_inv_cancel₀ (pow_ne_zero _ hx)]
    · have hd : Disjoint (Finsupp.single x (1 : ℤ)).support (Finsupp.single y (-1 : ℤ)).support :=
        Finset.disjoint_of_subset_left Finsupp.support_single_subset
          (Finset.disjoint_of_subset_right Finsupp.support_single_subset (Finset.disjoint_singleton.2 hxy))
      rw [he', Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_single_index (by simp),
        Finsupp.prod_single_index (by simp)]
      simp [zpow_neg, zpow_natCast]
  have h3 : (∏ c, bb c ^ (e c * (f : ℤ))) * (∏ z ∈ e'.support, β z ^ (e' z * (f : ℤ))) =
      (p : Qp p) ^ ((v : ℤ) - u) := by
    rw [h1, h2, zpow_sub₀ hp, zpow_natCast, zpow_natCast]
    have hbf : bb b ^ f ≠ 0 := pow_ne_zero _ hb
    have hyf : β y ^ f ≠ 0 := pow_ne_zero _ hy
    have hpu : (p : Qp p) ^ u ≠ 0 := pow_ne_zero _ hp
    field_simp
    linear_combination h
  have := (hGB e e' f (v - u) hf h3).1
  have hea := congrFun this a
  simp [he, hab] at hea

theorem idempotent_sum_mul_idempotent_sum {E : PadicCoeffField p} {F : ℕ} [NeZero F] (ε : ZMod F → AinfWithCoefficients p (OE E))
    (ho : ∀ j j', j ≠ j' → rB p _ (ε j) * rB p _ (ε j') = 0) (hi : ∀ j, rB p _ (ε j) * rB p _ (ε j) = rB p _ (ε j))
    (hs : ∑ j, rB p _ (ε j) = 1) (u v : ZMod F → OE E) :
    (∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) (OE E) (u j)) * (∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) (OE E) (v j)) =
      ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) (OE E) (u j * v j) := by
  have := UnipotentCompoundMatrix.prod_idem (fun j => rB p _ (ε j)) (fun j (l : Fin 2) => BreuilKisin.aB (p := p) (OE E) (![u j, v j] l))
    ho hi hs Finset.univ
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  simp only [map_mul]
  exact this

end
end BlockFrobeniusDistinct
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace CrossBlockVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ}
  {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ}
  [NeZero f] {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

omit [NeZero f] in
theorem eig_ne (bb : Fin n₀ → Qp p) (β : ℕ → Qp p) (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β) {a b : Fin n₀} (hab : a ≠ b)
    (hb : bb b ≠ 0) (blk lev : Fin m → ℕ) (hβ : ∀ j, β (blk j) ≠ 0) (γ : Fin m → Qp p)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hf : 0 < f) (j k : Fin m) (K : ℕ) (Qv Ck Cj EE : Qp p)
    (hq : Ck * Qv = (p : Qp p) ^ K) (hE : EE * Ck = Ck ^ f) (hcj : Cj = γ j ^ f) (hck : Ck = γ k ^ f)
    (h1 : (bb a ^ f * (bb b ^ f)⁻¹ * (((p : Qp p) ^ f)⁻¹) ^ (K + 1)) * (Qv ^ f * EE * Cj) = 1) : False := by
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hbf : bb b ^ f ≠ 0 := pow_ne_zero _ hb
  have hpf : (p : Qp p) ^ f ≠ 0 := pow_ne_zero _ hp
  have h1' : bb a ^ f * (Qv ^ f * EE * Cj) = bb b ^ f * ((p : Qp p) ^ f) ^ (K + 1) := by
    have hpK : ((p : Qp p) ^ f) ^ (K + 1) ≠ 0 := pow_ne_zero _ hpf
    calc bb a ^ f * (Qv ^ f * EE * Cj)
        = (bb a ^ f * (bb b ^ f)⁻¹ * (((p : Qp p) ^ f)⁻¹) ^ (K + 1)) * (Qv ^ f * EE * Cj) *
          (bb b ^ f * ((p : Qp p) ^ f) ^ (K + 1)) := by
          rw [inv_pow]; field_simp
      _ = bb b ^ f * ((p : Qp p) ^ f) ^ (K + 1) := by rw [h1, one_mul]
  have e1 : (Ck * Qv) ^ f = ((p : Qp p) ^ K) ^ f := by rw [hq]
  have key : (p : Qp p) ^ (f * K) * (bb a ^ f * Cj) = (p : Qp p) ^ (f * K) * (bb b ^ f * (p : Qp p) ^ f * Ck) := by
    linear_combination (-(bb a ^ f * Cj)) * e1 + (-(Qv ^ f * bb a ^ f * Cj)) * hE + Ck * h1'
  have key2 := mul_left_cancel₀ (pow_ne_zero _ hp) key
  rw [hcj, hck, hγ, hγ] at key2
  refine BlockFrobeniusDistinct.block_frobenius_values_ne bb β hGB hab hb (hβ j) (hβ k) hf (lev j * f) (lev k * f + f) ?_
  linear_combination key2

theorem cross_van (hP : PerChrE p) (hF : EichlerShimuraIwahori.Laws p) {H H₀ : Subgroup (Γ p)} (hle : H ≤ H₀) (hB : Big H E)
    (hH : IsOpen (H : Set (Γ p))) (hRD : RDx H f) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs)
    (hε : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)
    (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p) (aw : Fin n₀ → Γ p → ℤ) (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H₀ (χ a) (bb a) (aw a))
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (hχ' : ∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h)
    (γ : Fin m → Qp p) (hα : ∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f)
    (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (hβ : ∀ j, β (blk j) ≠ 0) (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) {a b : Fin n₀} (hab : a ≠ b) (j k : Fin m) (G : ℕ)
    (z : BmaxPlusWithCoefficients p (OE E))
    (hinv : ∀ h ∈ H, BreuilKisin.aB (p := p) (OE E) (χ' a h : OE E) * BreuilKisin.gB (p := p) (OE E) h z =
      PadicHodge.W.zB p (OE E) (chi h) ^ G * (BreuilKisin.aB (p := p) (OE E) (χ' b h : OE E) * z))
    (hphi : UnipotentCompoundMatrix.dA ε α j * BreuilKisin.fB (p := p) (OE E) z = (p : BmaxPlusWithCoefficients p (OE E)) ^ (G + 1) * (z * UnipotentCompoundMatrix.dA ε α k)) :
    z = 0 := by
  obtain ⟨ho, hi, hs⟩ := UnipotentCompoundMatrix.eps_o hG
  set ck : OE E := ∏ i, α i k with hckd
  have hck0 : ck ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => FrobeniusEigenvalueNonzero.alpha_ne hG i k
  obtain ⟨K, q, hq⟩ := CompoundMatrixDerivative.exists_mul_eq_p_pow _ hck0
  set Ei : ZMod f → OE E := fun i => ∏ i' ∈ Finset.univ.erase i, α i' k with hEi
  set bv : ZMod f → OE E := fun i => q * Ei i * α i j with hbv
  have hEk : ∀ i, Ei i * α i k = ck := fun i => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hp0 : (p : OE E) ≠ 0 := by
    intro h0
    have := congrArg (fun x : OE E => (x : Qp p)) h0
    simp only [ZeroMemClass.coe_zero] at this
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact pow_ne_zero _ hp0 hq.symm
  have hEi0 : ∀ i, Ei i ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun i' _ => FrobeniusEigenvalueNonzero.alpha_ne hG i' k
  have hb0 : ∀ i, bv i ≠ 0 := fun i => mul_ne_zero (mul_ne_zero hq0 (hEi0 i)) (FrobeniusEigenvalueNonzero.alpha_ne hG i j)
  set D' : BmaxPlusWithCoefficients p (OE E) := ∑ i, rB p _ (ε i) * BreuilKisin.aB (p := p) (OE E) (q * Ei i) with hD'
  have hBv : ∑ i, rB p _ (ε i) * BreuilKisin.aB (p := p) (OE E) (bv i) = D' * UnipotentCompoundMatrix.dA ε α j := by
    rw [hD', UnipotentCompoundMatrix.dA, BlockFrobeniusDistinct.idempotent_sum_mul_idempotent_sum ε ho hi hs]
  have hDk : D' * UnipotentCompoundMatrix.dA ε α k = (p : BmaxPlusWithCoefficients p (OE E)) ^ K := by
    rw [hD', UnipotentCompoundMatrix.dA, BlockFrobeniusDistinct.idempotent_sum_mul_idempotent_sum ε ho hi hs]
    have e : ∀ i, q * Ei i * α i k = ck * q := fun i => by rw [mul_assoc, hEk, mul_comm]
    simp only [e, hq, ← Finset.sum_mul, hs, one_mul, map_pow, map_natCast]
  have hphi' : (∑ i, rB p _ (ε i) * BreuilKisin.aB (p := p) (OE E) (bv i)) * BreuilKisin.fB (p := p) (OE E) z =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (G + 1 + K) * z := by
    rw [hBv, mul_assoc, hphi]
    calc D' * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (G + 1) * (z * UnipotentCompoundMatrix.dA ε α k))
        = (p : BmaxPlusWithCoefficients p (OE E)) ^ (G + 1) * (D' * UnipotentCompoundMatrix.dA ε α k) * z := by ring
      _ = _ := by rw [hDk, pow_add]; ring
  set l : Fin (n₀ * m) := o.symm (a, j) with hl
  have hol : (o l).1 = a := by rw [hl, Equiv.apply_symm_apply]
  obtain ⟨hc0, hfm0, hd0⟩ := SubsetCharacterVanishing.frobeniusMatrix_and_deRhamBasis_prod_mul_inv hF hle hH f hRD χ bb aw hχ χ' hχ' (χ b) (bb b) (aw b) (hχ b) (χ' b)
    (hχ' b) {l}
  have hψ0 : CharacterGroupOperations.IsCrystallineCharacter₂ H f (SubsetDiagonalCharacter.psS o χ' (χ' b) {l})
      ((∏ l' ∈ ({l} : Finset (Fin (n₀ * m))), bb (o l').1) ^ f * ((bb b) ^ f)⁻¹)
      (fun δ' => ∑ l' ∈ ({l} : Finset (Fin (n₀ * m))), aw (o l').1 δ' - aw b δ') := ⟨hc0, hfm0, hd0⟩
  have hcyc := CyclotomicCharacterFrobenius.cyc_chr (PhiModuleTheory.T.deRhamBasis_laws p) E H f hH (PeriodModule.cyclotomicCrystallineFrobenius_holds p H f hH hRD).2
  have hpow := CharacterGroupOperations.isCrystallineCharacter_prod H f hH (fun _ : ℕ => DiagonalSubsetCharacters.integralCyclotomicCharacter E) (fun _ => ((p : Qp p) ^ f)⁻¹)
    (fun _ => fun _ => (-1 : ℤ)) (fun _ => hcyc) (Finset.range (K + 1))
  have hψ := CharacterGroupOperations.isCrystallineCharacter_mul hψ0 hpow
  refine (hP E H f (G + 1 + K) ε bv _ _ _ hB hH hRD hG.eps hε hb0 hψ.1 hψ.2.1 hψ.2.2).1 ?_ z ?_ hphi'
  · intro h1
    rw [Finset.prod_singleton, hol, Finset.prod_const, Finset.card_range] at h1
    have hprod : ∏ i, bv i = q ^ f * (∏ i, Ei i) * ∏ i, α i j := by
      simp only [hbv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
    have hEE : (∏ i, Ei i) * ck = ck ^ f := by
      calc (∏ i, Ei i) * ck = ∏ i, (Ei i * α i k) := by rw [hckd, Finset.prod_mul_distrib]
        _ = ∏ _i : ZMod f, ck := Finset.prod_congr rfl fun i _ => hEk i
        _ = ck ^ f := by rw [Finset.prod_const, Finset.card_univ, ZMod.card]
    have e2 : ∏ i, ((bv i : OE E) : Qp p) =
        ((q : OE E) : Qp p) ^ f * ((∏ i, Ei i : OE E) : Qp p) * ((∏ i, α i j : OE E) : Qp p) := by
      rw [show ∏ i, ((bv i : OE E) : Qp p) = (OE E).val (∏ i, bv i) from (map_prod (OE E).val bv Finset.univ).symm, hprod,
        map_mul, map_mul, map_pow]
      rfl
    have e3 : ((ck : OE E) : Qp p) * ((q : OE E) : Qp p) = (p : Qp p) ^ K := by
      have := congrArg (OE E).val hq
      rw [map_mul, map_pow, map_natCast] at this
      exact this
    have e4 : ((∏ i, Ei i : OE E) : Qp p) * ((ck : OE E) : Qp p) = ((ck : OE E) : Qp p) ^ f := by
      have := congrArg (OE E).val hEE
      rw [map_mul, map_pow] at this
      exact this
    rw [e2] at h1
    exact eig_ne bb β hGB hab (hχ b).2.2.1 blk lev hβ γ hγ (Nat.pos_of_ne_zero (NeZero.ne f)) j k K _ _ _ _ e3 e4
      (hα j) (hα k) h1
  · intro h hh
    simp only [Pi.mul_apply, Finset.prod_const, Finset.card_range, Pi.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow, CharacterUntwisting.cyc_aB]
    rw [← SubsetDiagonalCharacter.DgS_eq]
    simp only [SubsetDiagonalCharacter.DgS, Finset.prod_singleton, hol]
    have huv : BreuilKisin.aB (p := p) (OE E) (((χ' b h)⁻¹ : (OE E)ˣ) : OE E) * BreuilKisin.aB (p := p) (OE E) (χ' b h : OE E) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    linear_combination (PadicHodge.W.zB p (OE E) (chi h) ^ (K + 1) * BreuilKisin.aB (p := p) (OE E) (((χ' b h)⁻¹ : (OE E)ˣ) : OE E)) *
      hinv h hh + (PadicHodge.W.zB p (OE E) (chi h) ^ (G + 1 + K) * z) * huv

end
end CrossBlockVanishing
end PeriodModule
end
section

open scoped Matrix Classical Kronecker
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular
namespace BlockPeriodMatrixForm
noncomputable section
variable {n₀ m : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

variable {o}

theorem sum_eq_sum_blocks {R : Type} [AddCommMonoid R] (F : Fin (n₀ * m) → R) :
    ∑ l, F l = ∑ c : Fin n₀, ∑ k : Fin m, F (o.symm (c, k)) := by
  rw [← Fintype.sum_prod_type', ← o.symm.sum_comp]

def blkPos (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (a : Fin n₀) (j : Fin m) : Fin (n₀ * m) := o.symm (a, j)

theorem submatrix_blockCopies_mul {R : Type} [CommRing R] (a : Fin n₀) (M : Matrix (Fin m) (Fin m) R)
    (X : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) R) (g : Fin m → Fin (n₀ * m)) :
    (bT o M * X).submatrix (blkPos o a) g = M * X.submatrix (blkPos o a) g := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, blkPos, bT_apply_eq_ite]
  rw [sum_eq_sum_blocks (o := o)]
  simp only [Equiv.apply_symm_apply]
  simp [ite_mul, Finset.sum_ite_eq]

theorem submatrix_mul_blockCopies {R : Type} [CommRing R] (a : Fin n₀) (M : Matrix (Fin m) (Fin m) R)
    (X : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) R) (g : Fin m → Fin (n₀ * m)) :
    (X * bT o M).submatrix g (blkPos o a) = X.submatrix g (blkPos o a) * M := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, blkPos, bT_apply_eq_ite]
  rw [sum_eq_sum_blocks (o := o)]
  simp only [Equiv.apply_symm_apply]
  simp [mul_ite, Finset.sum_ite_eq']

theorem sub_diag_left {R : Type} [CommRing R] (a : Fin n₀) (d : Fin n₀ → R)
    (X : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) R) (g : Fin m → Fin (n₀ * m)) :
    (Matrix.diagonal (fun l => d (o l).1) * X).submatrix (blkPos o a) g = d a • X.submatrix (blkPos o a) g := by
  ext j k
  simp [Matrix.diagonal_mul, blkPos]

theorem sub_diag_right {R : Type} [CommRing R] (a : Fin n₀) (d : Fin n₀ → R)
    (X : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) R) (g : Fin m → Fin (n₀ * m)) :
    (X * Matrix.diagonal (fun l => d (o l).1)).submatrix g (blkPos o a) = d a • X.submatrix g (blkPos o a) := by
  ext j k
  simp [Matrix.mul_diagonal, blkPos, mul_comm]

section per
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem inv_rho (ρ₀ : Γ p → GL (Fin m) (OE E)) (χ' : Fin n₀ → Γ p → (OE E)ˣ) (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (h : Γ p) (hρ : (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val) :
    (ρ h)⁻¹.val = bT o (ρ₀ h)⁻¹.val * Matrix.diagonal (fun l => (((χ' (o l).1 h)⁻¹ : (OE E)ˣ) : OE E)) := by
  set C := bT o (ρ₀ h)⁻¹.val * Matrix.diagonal (fun l => (((χ' (o l).1 h)⁻¹ : (OE E)ˣ) : OE E)) with hC
  have h1 : (ρ h).val * C = 1 := by
    rw [hρ, hC, Matrix.mul_assoc, ← Matrix.mul_assoc (bT o _), bT_mul_bT, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      bT_one_eq_one, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc (ρ h)⁻¹.val = (ρ h)⁻¹.val * ((ρ h).val * C) := by rw [h1, Matrix.mul_one]
    _ = C := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem mat_form {n : ℕ} (ρ : Γ p → GL (Fin n) (OE E)) (g' : ℕ) (y : Fin n × Fin n → BmaxPlusWithCoefficients p (OE E)) (h : Γ p)
    (hy : (cyclotomicTwist₂ 1 (adR ρ) h).map (BreuilKisin.aB (p := p) (OE E)) *ᵥ (fun s => BreuilKisin.gB (p := p) (OE E) h (y s)) =
      PadicHodge.W.zB p (OE E) (chi h) ^ g' • y) (j k : Fin n) :
    PadicHodge.W.zB p (OE E) (chi h) * ((ρ h).val.map (BreuilKisin.aB (p := p) (OE E)) *
      AdjointKroneckerProduct.mat (fun s => BreuilKisin.gB (p := p) (OE E) h (y s)) * (ρ h)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E))) j k =
      PadicHodge.W.zB p (OE E) (chi h) ^ g' * y (j, k) := by
  have e := congrFun hy (j, k)
  rw [AdjointTwistedInvariance.cyclotomicTwist_adjoint_map, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, AdjointKroneckerProduct.kron_mulVec] at e
  exact e

variable [FiniteDimensional ℚ_[p] E]

theorem blk_per {H : Subgroup (Γ p)} (ρ₀ : Γ p → GL (Fin m) (OE E)) (χ' : Fin n₀ → Γ p → (OE E)ˣ)
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val) (g' : ℕ)
    (x : Fin (n₀ * m) × Fin (n₀ * m) → BmaxPlusWithCoefficients p (OE E))
    (hx : Per H (cyclotomicTwist₂ 1 (adR ρ)) (AlgHom.id ℤ_[p] (OE E)) g' 0 x) (a : Fin n₀) :
    Per H (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id ℤ_[p] (OE E)) g' 0 (fun s : Fin m × Fin m => x (blkPos o a s.1, blkPos o a s.2)) := by
  refine ⟨fun s => hx.1 _, fun h hh => ?_, fun σ s => by simp⟩
  funext s
  obtain ⟨j, k⟩ := s
  have e := mat_form ρ g' x h (hx.2.1 h hh) (blkPos o a j) (blkPos o a k)
  rw [AdjointTwistedInvariance.cyclotomicTwist_adjoint_map, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, AdjointKroneckerProduct.kron_mulVec, smul_eq_mul,
    smul_eq_mul, ← e]
  congr 1
  set R := (ρ₀ h).val.map (BreuilKisin.aB (p := p) (OE E))
  set R' := (ρ₀ h)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E))
  set d : Fin n₀ → BmaxPlusWithCoefficients p (OE E) := fun c => BreuilKisin.aB (p := p) (OE E) (χ' c h : OE E) with hd
  set d' : Fin n₀ → BmaxPlusWithCoefficients p (OE E) := fun c => BreuilKisin.aB (p := p) (OE E) (((χ' c h)⁻¹ : (OE E)ˣ) : OE E) with hd'
  have hR : (ρ h).val.map (BreuilKisin.aB (p := p) (OE E)) = Matrix.diagonal (fun l => d (o l).1) * bT o R := by
    rw [hρ h hh, Matrix.map_mul, Matrix.diagonal_map (map_zero _), bT_map_eq_bT_map _ _ (map_zero _)]
  have hR' : (ρ h)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E)) = bT o R' * Matrix.diagonal (fun l => d' (o l).1) := by
    rw [inv_rho ρ₀ χ' ρ h (hρ h hh), Matrix.map_mul, Matrix.diagonal_map (map_zero _), bT_map_eq_bT_map _ _ (map_zero _)]
  set Xh := AdjointKroneckerProduct.mat (fun s => BreuilKisin.gB (p := p) (OE E) h (x s))
  have key : (Matrix.diagonal (fun l => d (o l).1) * bT o R * Xh * (bT o R' * Matrix.diagonal (fun l => d' (o l).1))).submatrix
      (blkPos o a) (blkPos o a) = R * Xh.submatrix (blkPos o a) (blkPos o a) * R' := by
    rw [show Matrix.diagonal (fun l => d (o l).1) * bT o R * Xh * (bT o R' * Matrix.diagonal (fun l => d' (o l).1)) =
      ((Matrix.diagonal (fun l => d (o l).1) * (bT o R * Xh)) * bT o R') * Matrix.diagonal (fun l => d' (o l).1) by
        simp only [Matrix.mul_assoc]]
    rw [sub_diag_right, submatrix_mul_blockCopies, sub_diag_left, submatrix_blockCopies_mul, Matrix.smul_mul, smul_smul, hd, hd', ← map_mul,
      Units.inv_mul, map_one, one_smul]
  rw [hR, hR']
  exact (congrFun (congrFun key j) k).symm

end per

end
end BlockPeriodMatrixForm
end PeriodModule
end
section

open scoped Matrix Classical Kronecker
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleWedgeEquivariance
namespace TupleGaloisFrobeniusAction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem cancel_left {ι B : Type} [Fintype ι] [DecidableEq ι] [CommRing B] (Pw Qw : Matrix ι ι B) (u : B)
    (hu : u ∈ nonZeroDivisors B) (hQP : Qw * Pw = u • (1 : Matrix ι ι B)) (A A' : Matrix ι ι B)
    (h : Pw * A = Pw * A') : A = A' := by
  have e : u • A = u • A' := by
    rw [← Matrix.one_mul A, ← Matrix.one_mul A', ← Matrix.smul_mul, ← Matrix.smul_mul, ← hQP, Matrix.mul_assoc,
      Matrix.mul_assoc, h]
  ext a b
  have := congrFun (congrFun e a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  rw [mul_comm u, mul_comm u] at this
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hu).2 _ (by rw [sub_mul, this, sub_self]))

theorem gal_X {n : ℕ} (ρ : Γ p → GL (Fin n) (OE E)) (g' : ℕ) (x : Fin n × Fin n → BmaxPlusWithCoefficients p (OE E)) (h : Γ p)
    (hy : (cyclotomicTwist₂ 1 (adR ρ) h).map (BreuilKisin.aB (p := p) (OE E)) *ᵥ (fun s => BreuilKisin.gB (p := p) (OE E) h (x s)) =
      PadicHodge.W.zB p (OE E) (chi h) ^ g' • x) :
    (ρ h).val.map (BreuilKisin.aB (p := p) (OE E)) *
      (AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s)).map (BreuilKisin.gB (p := p) (OE E) h) =
      PadicHodge.W.zB p (OE E) (chi h) ^ g' • (AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * (ρ h).val.map (BreuilKisin.aB (p := p) (OE E))) := by
  have e := AdjointTwistedInvariance.eigenvector_adj g' x h hy
  set X := AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s)
  set ρB := (ρ h).val.map (BreuilKisin.aB (p := p) (OE E))
  set ρI := (ρ h)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E))
  have e2 : ρB * X.map (BreuilKisin.gB (p := p) (OE E) h) * ρI = PadicHodge.W.zB p (OE E) (chi h) ^ g' • X := by
    ext j k
    have := congrFun e (j, k)
    rw [AdjointKroneckerProduct.kron_mulVec] at this
    exact this
  have e3 : ρI * ρB = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  calc ρB * X.map (BreuilKisin.gB (p := p) (OE E) h) = ρB * X.map (BreuilKisin.gB (p := p) (OE E) h) * (ρI * ρB) := by
        rw [e3, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, e2, Matrix.smul_mul]

section dat
variable [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ} [NeZero f]
  {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

def mGal (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (χ' : Fin n₀ → Γ p → (OE E)ˣ)
    (h : Γ p) : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (BmaxPlusWithCoefficients p (OE E)) :=
  Matrix.diagonal (fun l => BreuilKisin.aB (p := p) (OE E) (χ' (o l).1 h)) * bT o (SemistableCompatibility.rexp N h)

theorem tuple_matrix_galois_equivariant {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)} (hN : SemistableCompatibility.GalN δ N H ρ₀)
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (h : Γ p) (hh : h ∈ H) :
    mGal o N χ' h * (bT o δ.Q).map (BreuilKisin.gB (p := p) (OE E) h) =
      PadicHodge.W.zB p (OE E) (chi h) ^ δ.c • (bT o δ.Q * (ρ h).val.map (BreuilKisin.aB (p := p) (OE E))) := by
  have hg := galois_blockTuple_period hN χ' ρ hρ h hh
  have hu : BreuilKisin.gB (p := p) (OE E) h (tB p (OE E) ^ δ.c) = PadicHodge.W.zB p (OE E) (chi h) ^ δ.c * tB p (OE E) ^ δ.c := by
    simpa using TuplePeriodStructure.galois_t_pow_pow (δ := δ) 1 h
  refine cancel_left (bT o δ.P) (bT o δ.Q) _ (pow_mem t_mem_nonZeroDivisors₂ _) qpT _ _ ?_
  rw [← Matrix.mul_assoc, mGal, ← hg, Matrix.mul_assoc, ← Matrix.map_mul, pqT, map_smul', hu,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, pqT,
    Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem gal_Y {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)} (hN : SemistableCompatibility.GalN δ N H ρ₀)
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (h : Γ p) (hh : h ∈ H) (g' : ℕ) (X : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (BmaxPlusWithCoefficients p (OE E)))
    (hX : (ρ h).val.map (BreuilKisin.aB (p := p) (OE E)) * X.map (BreuilKisin.gB (p := p) (OE E) h) =
      PadicHodge.W.zB p (OE E) (chi h) ^ g' • (X * (ρ h).val.map (BreuilKisin.aB (p := p) (OE E)))) :
    mGal o N χ' h * (bT o δ.Q * X * bT o δ.P).map (BreuilKisin.gB (p := p) (OE E) h) =
      PadicHodge.W.zB p (OE E) (chi h) ^ (δ.c + g') • ((bT o δ.Q * X * bT o δ.P) * mGal o N χ' h) := by
  have hg := galois_blockTuple_period hN χ' ρ hρ h hh
  rw [Matrix.map_mul, Matrix.map_mul]
  calc mGal o N χ' h * ((bT o δ.Q).map (BreuilKisin.gB (p := p) (OE E) h) * X.map (BreuilKisin.gB (p := p) (OE E) h) *
        (bT o δ.P).map (BreuilKisin.gB (p := p) (OE E) h))
      = (mGal o N χ' h * (bT o δ.Q).map (BreuilKisin.gB (p := p) (OE E) h)) * X.map (BreuilKisin.gB (p := p) (OE E) h) *
        (bT o δ.P).map (BreuilKisin.gB (p := p) (OE E) h) := by simp only [Matrix.mul_assoc]
    _ = PadicHodge.W.zB p (OE E) (chi h) ^ δ.c • (bT o δ.Q * ((ρ h).val.map (BreuilKisin.aB (p := p) (OE E)) *
        X.map (BreuilKisin.gB (p := p) (OE E) h)) * (bT o δ.P).map (BreuilKisin.gB (p := p) (OE E) h)) := by
        rw [tuple_matrix_galois_equivariant hN χ' ρ hρ h hh]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = PadicHodge.W.zB p (OE E) (chi h) ^ (δ.c + g') • (bT o δ.Q * X * ((ρ h).val.map (BreuilKisin.aB (p := p) (OE E)) *
        (bT o δ.P).map (BreuilKisin.gB (p := p) (OE E) h))) := by
        rw [hX]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, pow_add]
    _ = _ := by rw [hg, mGal]; simp only [Matrix.mul_assoc]

theorem tuple_matrix_frobenius_equivariant (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) :
    Matrix.diagonal (fun l => UnipotentCompoundMatrix.dA ε α (o l).2) * (bT o δ.Q).map (BreuilKisin.fB (p := p) (OE E)) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ δ.c • bT o δ.Q := by
  have hu : BreuilKisin.fB (p := p) (OE E) (tB p (OE E) ^ δ.c) = (p : BmaxPlusWithCoefficients p (OE E)) ^ δ.c * tB p (OE E) ^ δ.c := by
    simpa using TuplePeriodStructure.frobenius_t_pow_pow (δ := δ) 1
  refine cancel_left (bT o δ.P) (bT o δ.Q) _ (pow_mem t_mem_nonZeroDivisors₂ _) qpT _ _ ?_
  rw [← Matrix.mul_assoc, ← frobenius_blockTuple_period hG, ← Matrix.map_mul, pqT, map_smul', hu,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_smul, pqT, smul_smul]

theorem phi_Y (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) (g' : ℕ) (x : Fin (n₀ * m) × Fin (n₀ * m) → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ s, BreuilKisin.fB (p := p) (OE E) (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g' * x s) :
    Matrix.diagonal (fun l => UnipotentCompoundMatrix.dA ε α (o l).2) *
      (bT o δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * bT o δ.P).map (BreuilKisin.fB (p := p) (OE E)) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (δ.c + g' + 1) •
        ((bT o δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * bT o δ.P) *
          Matrix.diagonal (fun l => UnipotentCompoundMatrix.dA ε α (o l).2)) := by
  set X := AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s)
  have hX : X.map (BreuilKisin.fB (p := p) (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) ^ (g' + 1) • X := by
    ext j k
    simp only [X, Matrix.map_apply, AdjointKroneckerProduct.mat, Matrix.smul_apply, smul_eq_mul, map_mul, hx,
      (PadicHodge.max _ (PadicHodge.integers_isCoefficientRing E)).t_phi]
    ring
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tuple_matrix_frobenius_equivariant hG, hX, frobenius_blockTuple_period hG]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← pow_add]
  congr 2
  ring

end dat

end
end TupleGaloisFrobeniusAction
end PeriodModule
end
section

open scoped Matrix Classical Kronecker
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleWedgeEquivariance TupleGaloisFrobeniusAction
namespace SameBlockVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem down_ind {ι : Type} [Fintype ι] (w : ι → ℕ) (P : ι → Prop) (step : ∀ s, (∀ v, w s < w v → P v) → P s) :
    ∀ s, P s := by
  set K := (Finset.univ.sup w) + 1 with hK
  have hwK : ∀ s, w s < K := fun s => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ s))
  have key : ∀ d, ∀ s, K ≤ w s + d → P s := by
    intro d
    induction d with
    | zero => intro s hs; have := hwK s; omega
    | succ d ih => exact fun s _ => step s fun v hv => ih v (by omega)
  exact fun s => key K s (by omega)

section dat
variable [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ} [NeZero f]
  {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

omit [FiniteDimensional ℚ_[p] E] [NeZero f] in
theorem mGal_apply (χ' : Fin n₀ → Γ p → (OE E)ˣ) (h : Γ p) (a b : Fin (n₀ * m)) :
    mGal o N χ' h a b = BreuilKisin.aB (p := p) (OE E) (χ' (o a).1 h : OE E) * bT o (SemistableCompatibility.rexp N h) a b := by
  simp [mGal, Matrix.diagonal_mul]

theorem row_gal (hO : SemistableCompatibility.OrdMono o) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) {H : Subgroup (Γ p)}
    {ρ₀ : Γ p → GL (Fin m) (OE E)} (hN : SemistableCompatibility.GalN δ N H ρ₀) (χ' : Fin n₀ → Γ p → (OE E)ˣ) (h : Γ p) (G : ℕ)
    (Y : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (BmaxPlusWithCoefficients p (OE E)))
    (hY : mGal o N χ' h * Y.map (BreuilKisin.gB (p := p) (OE E) h) = PadicHodge.W.zB p (OE E) (chi h) ^ G • (Y * mGal o N χ' h))
    (l l' : Fin (n₀ * m)) (h1 : ∀ v, l < v → Y v l' = 0) (h2 : ∀ v, v < l' → Y l v = 0) :
    BreuilKisin.aB (p := p) (OE E) (χ' (o l).1 h : OE E) * BreuilKisin.gB (p := p) (OE E) h (Y l l') =
      PadicHodge.W.zB p (OE E) (chi h) ^ G * (BreuilKisin.aB (p := p) (OE E) (χ' (o l').1 h : OE E) * Y l l') := by
  have e := congrFun (congrFun hY l) l'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply] at e
  simp only [mGal_apply, Matrix.map_apply, smul_eq_mul] at e
  have hup : ∀ a b, b < a → bT o (SemistableCompatibility.rexp N h) a b = 0 := fun a b hab => bT_apply_eq_zero_of_upperTriangular hO _ (TupleExponentialTriangular.rexp_up hG h) a b hab
  have hd : ∀ a, bT o (SemistableCompatibility.rexp N h) a a = 1 := fun a => by rw [bT_apply_self, TupleExponentialTriangular.rexp_diag hG hN]
  rw [Finset.sum_eq_single l, Finset.sum_eq_single l', hd, hd] at e
  · rw [mul_one] at e; rw [e]; ring
  · intro v _ hv
    rcases lt_or_gt_of_ne hv with hv | hv
    · rw [h2 v hv, zero_mul]
    · rw [hup v l' hv, mul_zero, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro v _ hv
    rcases lt_or_gt_of_ne hv with hv | hv
    · rw [hup l v hv, mul_zero, zero_mul]
    · rw [h1 v hv, map_zero, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

omit [FiniteDimensional ℚ_[p] E] in
theorem row_phi (Y : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (BmaxPlusWithCoefficients p (OE E))) (G : ℕ)
    (hY : Matrix.diagonal (fun l => UnipotentCompoundMatrix.dA ε α (o l).2) * Y.map (BreuilKisin.fB (p := p) (OE E)) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ G • (Y * Matrix.diagonal (fun l => UnipotentCompoundMatrix.dA ε α (o l).2))) (l l' : Fin (n₀ * m)) :
    UnipotentCompoundMatrix.dA ε α (o l).2 * BreuilKisin.fB (p := p) (OE E) (Y l l') =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ G * (Y l l' * UnipotentCompoundMatrix.dA ε α (o l').2) := by
  have e := congrFun (congrFun hY l) l'
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] using e

theorem same_blk (x : Fin (n₀ * m) × Fin (n₀ * m) → BmaxPlusWithCoefficients p (OE E))
    (hsame : ∀ v v', (o v).1 = (o v').1 → x (v, v') = 0) (l l' : Fin (n₀ * m)) (hl : (o l).1 = (o l').1) :
    (bT o δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * bT o δ.P) l l' = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [bT_apply_eq_ite, bT_apply_eq_ite]
  split_ifs with h1 h2
  · simp only [AdjointKroneckerProduct.mat]
    rw [hsame w v (h1.symm.trans (hl.trans h2.symm)), mul_zero, mul_zero, zero_mul]
  · rw [mul_zero]
  · rw [zero_mul, zero_mul]
  · rw [zero_mul, zero_mul]

theorem x_zero (x : Fin (n₀ * m) × Fin (n₀ * m) → BmaxPlusWithCoefficients p (OE E))
    (hY : ∀ l l', (bT o δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * bT o δ.P) l l' = 0) : x = 0 := by
  set X := AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) with hXd
  set u := tB p (OE E) ^ δ.c
  have e1 : bT o δ.P * (bT o δ.Q * X * bT o δ.P) * bT o δ.Q = (u * u) • X := by
    rw [show bT o δ.P * (bT o δ.Q * X * bT o δ.P) * bT o δ.Q = (bT o δ.P * bT o δ.Q) * X * (bT o δ.P * bT o δ.Q) by
      simp only [Matrix.mul_assoc], pqT, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hY0 : bT o δ.Q * X * bT o δ.P = 0 := Matrix.ext fun l l' => hY l l'
  rw [hY0, Matrix.mul_zero, Matrix.zero_mul] at e1
  funext s
  obtain ⟨a, b⟩ := s
  have e3 := congrFun (congrFun e1 a) b
  simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, hXd, AdjointKroneckerProduct.mat] at e3
  have hnz : u * u * tB p (OE E) ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) :=
    mul_mem (mul_mem (pow_mem t_mem_nonZeroDivisors₂ _) (pow_mem t_mem_nonZeroDivisors₂ _)) t_mem_nonZeroDivisors₂
  exact (mem_nonZeroDivisors_iff.1 hnz).2 _ (by linear_combination -e3)

end dat

end
end SameBlockVanishing
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule

theorem tuple_adjoint_no_period_holds (p : ℕ) [Fact p.Prime] : TupleBaseConditions.TupleAdjointNoPeriod p := by
  intro E _ n₀ m o γ lam δ N f _ ε α ν cs H H₀ ρ₀ χ bb aw χ' ρ β blk lev hP hF hle hB hH hRD hG hN hε hα hO hχ hχ'
    hρ hβ hGB hγ hper0 g' ⟨x, hx, hx0⟩
  apply hx0
  have hsame : ∀ v v', (o v).1 = (o v').1 → x (v, v') = 0 := by
    intro v v' hvv
    by_contra hne
    refine hper0 g' ⟨_, BlockPeriodMatrixForm.blk_per ρ₀ χ' ρ hρ g' x hx (o v).1, fun h0 => hne ?_⟩
    have e := congrFun h0 ((o v).2, (o v').2)
    have e1 : BlockPeriodMatrixForm.blkPos o (o v).1 (o v).2 = v := by simp [BlockPeriodMatrixForm.blkPos]
    have e2 : BlockPeriodMatrixForm.blkPos o (o v).1 (o v').2 = v' := by rw [hvv]; simp [BlockPeriodMatrixForm.blkPos]
    simpa only [e1, e2, Pi.zero_apply] using e
  set Y := BlockCopiesTriangular.bT o δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * BlockCopiesTriangular.bT o δ.P with hYd
  have hgal : ∀ h ∈ H, TupleGaloisFrobeniusAction.mGal o N χ' h * Y.map (BreuilKisin.gB (p := p) (OE E) h) =
      PadicHodge.W.zB p (OE E) (chi h) ^ (δ.c + g') • (Y * TupleGaloisFrobeniusAction.mGal o N χ' h) := fun h hh =>
    TupleGaloisFrobeniusAction.gal_Y hN χ' ρ hρ h hh g' _ (TupleGaloisFrobeniusAction.gal_X ρ g' x h (hx.2.1 h hh))
  have hphi := TupleGaloisFrobeniusAction.phi_Y (o := o) hG g' x hx.1
  refine SameBlockVanishing.x_zero (o := o) (δ := δ) x (fun l l' => ?_)
  refine SameBlockVanishing.down_ind (fun s : Fin (n₀ * m) × Fin (n₀ * m) => s.1.val + (Fin.rev s.2).val)
    (fun s => Y s.1 s.2 = 0) (fun s ih => ?_) (l, l')
  obtain ⟨l, l'⟩ := s
  by_cases hb : (o l).1 = (o l').1
  · exact SameBlockVanishing.same_blk x hsame l l' hb
  · have h1 : ∀ v, l < v → Y v l' = 0 := fun v hv => ih (v, l') (by
      dsimp only
      have := Fin.lt_def.1 hv
      omega)
    have h2 : ∀ v, v < l' → Y l v = 0 := fun v hv => ih (l, v) (by
      dsimp only
      have := Fin.lt_def.1 (Fin.rev_lt_rev.2 hv)
      omega)
    exact CrossBlockVanishing.cross_van hP hF hle hB hH hRD hG hε o χ bb aw hχ χ' hχ' γ hα β blk lev hβ hGB hγ hb (o l).2 (o l').2
      (δ.c + g') (Y l l') (fun h hh => SameBlockVanishing.row_gal hO hG hN χ' h _ Y (hgal h hh) l l' h1 h2)
      (SameBlockVanishing.row_phi Y _ hphi l l')

end PeriodModule
end
section

namespace PeriodModule
variable (p : ℕ) [Fact p.Prime]

theorem perChrE_holds : PerChrE p := perChrE_of p (EichlerShimuraIwahori.fixPhi p) (PhiModuleTheory.T.deRhamBasis_laws p)
theorem perChrF_holds : PerChrF p := perChrF p
theorem invEpsM : InvEps p := invEps p
theorem ordD_holds : DeRhamOrderAdditivity p := deRhamOrderAdditivity_holds p
theorem genericSemistable_holds : SemistablePointGenericity p := genS_holds p
theorem wStM : WSt p := wSt p
theorem crysGenM : CrysGen p := crysGen p
theorem tuple_base_point_holds {n₀ m : ℕ} : SemistableCompatibility.T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m) :=
  tupBase p (perChrE_holds p) (EichlerShimuraIwahori.laws_holds p) (baseDesc_of p (clPerM p)) (tuple_adjoint_no_period_holds p)

end PeriodModule
end
