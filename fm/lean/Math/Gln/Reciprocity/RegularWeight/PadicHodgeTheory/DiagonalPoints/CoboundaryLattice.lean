import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ConvergentSequences
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Periods.Closedness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.DeRhamComponent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.AdjointBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SplittingModule
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.PadicLogarithm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.AdicExponential
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.InvariantTransfer
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.AbstractEigenvectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.DualNumberPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.FirstOrderDeformations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
section

open PadicHodge PadicHodge.G
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace CoboundaryDeRhamLattice
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ}

theorem tz_eq_pow_toNat (n : ℤ) (h : 0 ≤ n) : CyclotomicPeriodPowers.tz p n = W.dD p (W.tD p) ^ n.toNat := by
  rw [← CyclotomicPeriodPowers.tz_natCast, Int.toNat_of_nonneg h]

theorem exists_tz_mul_eq_dD_of_coboundary (σ : Sg E) (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E))
    {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {a b : Fin m} (hba : w b ≤ w a) (Y : BdR p)
    (hY : ∀ h ∈ U, DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (DualNumberMatrixCocycle.R1 σ ρ) h a b =
      PeriodRingGaloisLift.σR h Y - Y) :
    ∃ z, CyclotomicPeriodPowers.tz p (w a - w b) * Y = W.dD p z := by
  have hn : 0 ≤ w a - w b := by omega
  obtain ⟨z, hz⟩ := PeriodRingGaloisLift.lift hU (w a - w b).toNat Y fun h hh => by
    refine ⟨fD p ((epsL h ^ w b : (Qp p)ˣ) : Qp p) *
      ((M⁻¹).val * ((ρ h).map epsP).map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp h)) a b, ?_⟩
    rw [← hY h hh, ← tz_eq_pow_toNat _ hn]
    have := InvariantBasisEntryBound.cc_entry M w (((ρ h).map epsP).map (DualNumberInvariantKernel.φσ σ)) h a b
    simp only [DeRhamOfCoboundary.cc] at this ⊢
    rw [DualNumberMatrixCocycle.R1_eq, this, ← mul_assoc, ← mul_assoc, ← CyclotomicPeriodPowers.t_zpow_add,
      show w a - w b + (w b - w a) = 0 by ring]
    simp [CyclotomicPeriodPowers.tz, CyclotomicPeriodPowers.auxChoiceValue, map_mul]
  exact ⟨z, by rw [tz_eq_pow_toNat _ hn, hz]⟩

theorem exists_tz_mul_dD_eq_of_dvd {a b : Fin m} (w : Fin m → ℤ) (hab : w a < w b) (y : BdRPlus p)
    (hy : aD p (xi p) ^ (w b - w a).toNat ∣ y) : ∃ z, CyclotomicPeriodPowers.tz p (w a - w b) * W.dD p y = W.dD p z := by
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
  refine ⟨(u : BdRPlus p) ^ (w b - w a).toNat * c, ?_⟩
  have hn : 0 ≤ w b - w a := by omega
  rw [show w a - w b = -(w b - w a) by ring, show aD p (xi p) = W.tD p * u from hu.symm, mul_pow, map_mul, map_mul, map_pow, ← tz_eq_pow_toNat _ hn,
    ← mul_assoc, ← mul_assoc, ← CyclotomicPeriodPowers.t_zpow_add, neg_add_cancel]
  simp [CyclotomicPeriodPowers.tz]

theorem dYd (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) (Y : Matrix (Fin m) (Fin m) (BdR p))
    (z : Matrix (Fin m) (Fin m) (BdRPlus p)) (hz : ∀ a b, CyclotomicPeriodPowers.tz p (w a - w b) * Y a b = W.dD p (z a b)) :
    CyclotomicPeriodPowers.invariantBasisMatrix M.val w * Y * (CyclotomicPeriodPowers.invariantBasisMatrix M.val w)⁻¹ = (M.val * z * (M⁻¹).val).map (W.dD p) := by
  have hT : Matrix.diagonal (fun l => CyclotomicPeriodPowers.tz p (w l)) * Y * Matrix.diagonal (fun l => CyclotomicPeriodPowers.tz p (-w l)) =
      z.map (W.dD p) := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, ← hz, sub_eq_add_neg, CyclotomicPeriodPowers.t_zpow_add]
    ring
  rw [InvariantBasisEntryBound.dmat_inv_eq_diagonal_mul, CyclotomicPeriodPowers.invariantBasisMatrix, Matrix.map_mul, Matrix.map_mul, ← hT]
  simp only [Matrix.mul_assoc]

end
end CoboundaryDeRhamLattice
end PeriodModule
end
section

open PadicHodge PadicHodge.G
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DeRhamUnitInverse
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ}

theorem φσ_eq (σ : Sg E) {δ : Γ p} (hC : Cmp δ σ) (a : OE E) : DualNumberInvariantKernel.φσ σ a = fD p (δ⁻¹ (a : Qp p)) := by
  show PeriodEmbeddingComponent.Φ σ (BreuilKisin.aB _ a) = _
  rw [PeriodEmbeddingComponent.Φ_aB, hC]

theorem M_conv (σ : Sg E) {δ : Γ p} (hC : Cmp δ σ) (ρ₀ : Γ p → GL (Fin m) (OE E)) (M : GL (Fin m) (BdRPlus p))
    (w : Fin m → ℤ) (g : Γ p)
    (h : (toL ρ₀ g).val.map (fun x => G.fD p (δ⁻¹ x)) * M.val.map (σDp g) *
      Matrix.diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val) :
    (ρ₀ g).val.map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp g) *
      Matrix.diagonal (fun l => fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val := by
  convert h using 3
  ext i j
  rw [Matrix.map_apply, φσ_eq σ hC]
  rfl

theorem q_conv (σ : Sg E) {δ : Γ p} (hC : Cmp δ σ) (η₀ : Γ p → (OE E)ˣ) (P : GL (Fin 1) (BdRPlus p)) (e : ℤ) (g : Γ p)
    (h : (chL η₀ g).val.map (fun x => G.fD p (δ⁻¹ x)) * P.val.map (σDp g) *
      Matrix.diagonal (fun l => G.fD p ((epsL g ^ (![e] : Fin 1 → ℤ) l : (Qp p)ˣ) : Qp p)) = P.val) :
    DualNumberInvariantKernel.φσ σ (η₀ g) * σDp g (P.val 0 0) * fD p ((epsL g ^ e : (Qp p)ˣ) : Qp p) = P.val 0 0 := by
  have := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.diagonal_apply_eq] at this
  rw [φσ_eq σ hC]
  exact this

theorem P_unit (P : GL (Fin 1) (BdRPlus p)) : IsUnit (P.val 0 0) := by
  have h := (Matrix.isUnit_iff_isUnit_det P.val).1 (Units.isUnit P)
  rwa [Matrix.det_unique] at h

theorem sum_top {i : ℕ} (hi : i ≤ m) (w : Fin m → ℤ) :
    ∑ l ∈ (CoboundaryLowerPart.top i hi).1, w l = ∑ l : Fin m, if l.val < i then w l else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp [CoboundaryLowerPart.mem_top]

theorem cob_congr {U : Set (Γ p)} {f f' : Γ p → BdR p} (h : ∀ g ∈ U, f g = f' g)
    (hf : f ∈ CoboundaryLowerPart.Cob (fun g => PeriodRingGaloisLift.σR g) U) : f' ∈ CoboundaryLowerPart.Cob (fun g => PeriodRingGaloisLift.σR g) U := by
  obtain ⟨y, hy⟩ := hf
  exact ⟨y, fun g hg => by rw [← h g hg, hy g hg]⟩

theorem inv_mul_u {x y : BdR p} (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse (x * y) = Ring.inverse x * Ring.inverse y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul, mul_comm]

theorem u_eq (σ : Sg E) (χ : BdR p) (hχ : IsUnit χ) (g : ℕ) (a : (OE E)ˣ) (b : OE E) :
    χ ^ g * DualNumberInvariantKernel.ψ σ b * Ring.inverse (χ ^ g * DualNumberInvariantKernel.ψ σ a) = DualNumberInvariantKernel.ψ σ (b * ((a⁻¹ : (OE E)ˣ) : OE E)) := by
  have ha : IsUnit (DualNumberInvariantKernel.ψ σ a) := (Units.isUnit a).map _
  rw [inv_mul_u (hχ.pow g) ha, map_mul]
  have e1 : Ring.inverse (DualNumberInvariantKernel.ψ σ a) = DualNumberInvariantKernel.ψ σ ((a⁻¹ : (OE E)ˣ) : OE E) := by
    obtain ⟨u, hu⟩ := ha
    rw [← hu, Ring.inverse_unit]
    have : DualNumberInvariantKernel.ψ σ ((a⁻¹ : (OE E)ˣ) : OE E) * u = 1 := by rw [hu, ← map_mul, Units.inv_mul, map_one]
    calc ((u⁻¹ : (BdR p)ˣ) : BdR p) = DualNumberInvariantKernel.ψ σ ((a⁻¹ : (OE E)ˣ) : OE E) * u * ((u⁻¹ : (BdR p)ˣ) : BdR p) := by
          rw [this, one_mul]
      _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [e1]
  have h2 : χ ^ g * Ring.inverse (χ ^ g) = 1 := Ring.mul_inverse_cancel _ (hχ.pow g)
  linear_combination (DualNumberInvariantKernel.ψ σ b * DualNumberInvariantKernel.ψ σ ((a⁻¹ : (OE E)ˣ) : OE E)) * h2

end
end DeRhamUnitInverse
end PeriodModule
end
section

open PadicHodge PadicHodge.G PeriodModule.DualNumberPeriodSplitting
open scoped Matrix Classical

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
noncomputable section
namespace OpenSubgroupIntersection
variable {p : ℕ} [Fact p.Prime]

theorem U_open {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {H U₀ : Subgroup (Γ p)} (Ui : ℕ → Subgroup (Γ p))
    (hH : IsOpen (H : Set (Γ p))) (h0 : IsOpen (U₀ : Set (Γ p))) (hi : ∀ i, IsOpen (Ui i : Set (Γ p))) :
    IsOpen ((H ⊓ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E ⊓ U₀ ⊓ ⨅ j : Fin (m + 1), Ui j : Subgroup (Γ p)) : Set (Γ p)) := by
  simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
  exact ((hH.inter PeriodCoefficientDivisibility.isOpen_coefficientFixingSubgroup).inter h0).inter (isOpen_iInter_of_finite fun j => hi j)

variable (p) in
theorem _root_.PeriodModule.tanV (h1t : H1t p) : TangentVaryingEmbedding p := by
  intro E _ H m g ρ₀ ρ η₀ η k δ σ w e hBig hρ₀ hDf hηs hC hDB hw hDBη hk hper hnp
  obtain ⟨U₀, M, hU₀, hM⟩ := hDB
  choose Ui Pm hUi hPi using hDBη
  choose! x hx hx0 using hper
  set U : Subgroup (Γ p) := H ⊓ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E ⊓ U₀ ⊓ ⨅ j : Fin (m + 1), Ui j with hUdef
  have hUo : IsOpen (U : Set (Γ p)) := U_open Ui hρ₀.op hU₀ hUi
  have hUH : U ≤ H := fun h hh => hh.1.1.1
  have hUE : U ≤ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E := fun h hh => hh.1.1.2
  have hU0 : U ≤ U₀ := fun h hh => hh.1.2
  have hUi' : ∀ i, i ≤ m → U ≤ Ui i := fun i hi h hh => by
    have := (Subgroup.mem_iInf.1 hh.2) ⟨i, Nat.lt_succ_of_le hi⟩
    exact this
  have hUM : ∀ h ∈ U, (ρ₀ h).val.map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp h) *
      Matrix.diagonal (fun l => fD p ((epsL h ^ w l : (Qp p)ˣ) : Qp p)) = M.val :=
    fun h hh => DeRhamUnitInverse.M_conv σ hC ρ₀ M w h (hM h (hU0 hh))
  let q : ℕ → (BdRPlus p)ˣ := fun i => (DeRhamUnitInverse.P_unit (Pm i)).unit
  have hq : ∀ i, i ≤ m → ∀ h ∈ U, DualNumberInvariantKernel.φσ σ (η₀ i h) * σDp h (q i : BdRPlus p) *
      fD p ((epsL h ^ e i : (Qp p)ˣ) : Qp p) = q i :=
    fun i hi h hh => DeRhamUnitInverse.q_conv σ hC (η₀ i) (Pm i) (e i) h (hPi i h (hUi' i hi hh))
  set d := CyclotomicPeriodPowers.invariantBasisMatrix M.val w
  let r : ℕ → BdR p := fun i => CyclotomicPeriodPowers.tz p (g - e i) * W.dD p (((q i)⁻¹ : (BdRPlus p)ˣ) : BdRPlus p)
  have hr0 : ∀ i, IsUnit (r i) := fun i => (CyclotomicPeriodPowers.isUnit_tz _).mul ((Units.isUnit _).map _)
  let X0 : (i : ℕ) → Sub m i → BdR p := fun i => DualNumberInvariantKernel.DeRhamImage σ fun J => pE E (x i J)
  let X1 : (i : ℕ) → Sub m i → BdR p := fun i => DualNumberInvariantKernel.DeRhamImage σ fun J => DualNumberInvariantKernel.vP (x i J)
  let χ : Γ p → BdR p := fun h => W.dD p (fD p (epsL h))
  let s0 : ℕ → Γ p → BdR p := fun i h => χ h ^ g * DualNumberInvariantKernel.ψ σ (η₀ i h)
  let s1 : ℕ → Γ p → BdR p := fun i h => χ h ^ g * DualNumberInvariantKernel.ψ σ (η i h : IntegralDualNumber E).snd
  have PE : ∀ i, 1 ≤ i → i ≤ m → _ := fun i h1 h2 =>
    DeRhamOfCoboundary.period_eq (fun g => PeriodRingGaloisLift.σR g) (U : Set (Γ p)) d (CyclotomicPeriodPowers.isUnit_det_dmat M w)
      (DualNumberMatrixCocycle.R0 σ ρ₀) (DualNumberMatrixCocycle.R1 σ ρ) (fun h hh => DualNumberMatrixCocycle.hR0 σ M w ρ₀ ρ hDf hUH hUE hUM hh)
      (X0 i) (X1 i) (s0 i) (s1 i) (r i) (hr0 i)
      (fun h hh => by
        have := CyclotomicPeriodPowers.r_eq σ (q i : BdRPlus p) (Units.isUnit _) (η₀ i h) h g (e i) (hq i h2 h hh)
        simpa [r, s0, χ] using this)
      (fun h hh => (DualNumberInvariantKernel.K_eq σ ρ ρ₀ (η i) (η₀ i) (x i) (hx i h1 h2) h (hUH hh) (hUE hh)
        (hDf.2 h (hUH hh)) ((hηs i).1 h (hUH hh))).1)
      (fun h hh => (DualNumberInvariantKernel.K_eq σ ρ ρ₀ (η i) (η₀ i) (x i) (hx i h1 h2) h (hUH hh) (hUE hh)
        (hDf.2 h (hUH hh)) ((hηs i).1 h (hUH hh))).2)

  have hαinv : ∀ i (h1 : 1 ≤ i) (h2 : i ≤ m) (J : Sub m i), ∀ h ∈ U,
      PeriodRingGaloisLift.σR h (DeRhamOfCoboundary.al i (r i) d (X0 i) J) = DeRhamOfCoboundary.al i (r i) d (X0 i) J :=
    fun i h1 h2 J => (PE i h1 h2).1 J
  let c : Γ p → Matrix (Fin m) (Fin m) (BdR p) := fun h =>
    DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) d (DualNumberMatrixCocycle.R1 σ ρ) h
  let α : (i : ℕ) → Sub m i → BdR p := fun i => if 1 ≤ i ∧ i ≤ m then DeRhamOfCoboundary.al i (r i) d (X0 i) else 0
  let uu : ℕ → Γ p → BdR p := fun i h => if 1 ≤ i ∧ i ≤ m then s1 i h * Ring.inverse (s0 i h) else 0
  have hα : ∀ i s, ∀ h ∈ (U : Set (Γ p)), PeriodRingGaloisLift.σR h (α i s) = α i s := by
    intro i s h hh
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · simp only [α, if_pos hi]; exact hαinv i hi.1 hi.2 s h hh
    · simp only [α, if_neg hi, Pi.zero_apply, map_zero]
  have hα0 : ∀ i (hi : i ≤ m), 1 ≤ i → IsUnit (α i (CoboundaryLowerPart.top i hi)) := by
    intro i hi h1
    simp only [α, if_pos (And.intro h1 hi)]
    have hK : (k i σ : ℤ) = (g : ℤ) - e i + ∑ l ∈ (CoboundaryLowerPart.top i hi).1, w l := by
      rw [DeRhamUnitInverse.sum_top, hk i h1 hi]; ring
    exact PeriodExactOrderDivisibility.alpha_unit σ hUo hi ρ₀ (η₀ i) ρ (η i) hDf (hηs i) (k i) (x i) (hx i h1 hi) (hx0 i h1 hi)
      (hnp i h1 hi) M w hw (q i) (e i) hK (fun I h hh => hαinv i h1 hi I h hh)
  have hχ : ∀ h, IsUnit (χ h) := fun h => ((Units.isUnit (epsL h)).map (fD p)).map (W.dD p)
  have hu : ∀ i, uu i ∈ CoboundaryLowerPart.Cob (fun g => PeriodRingGaloisLift.σR g) (U : Set (Γ p)) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · refine DeRhamUnitInverse.cob_congr (fun h hh => ?_) (UnramifiedDeformationCoboundary.u_cob σ (η₀ i) (η i) (hηs i) hUo hUE hUH)
      simp only [uu, if_pos hi, s0, s1]
      rw [DeRhamUnitInverse.u_eq σ (χ h) (hχ h) g (η₀ i h) _]
      rfl
    · have : uu i = 0 := by funext h; simp [uu, hi]
      rw [this]; exact (CoboundaryLowerPart.Cob _ _).zero_mem
  have hup : ∀ a b : Fin m, a < b → (fun h => c h a b) ∈ CoboundaryLowerPart.Cob (fun g => PeriodRingGaloisLift.σR g) (U : Set (Γ p)) := by
    intro a b hab
    obtain ⟨y, -, hy⟩ := DualNumberMatrixCocycle.upper σ M w ρ₀ ρ hDf hUH hUE hUM h1t hUo (hw hab)
    exact ⟨W.dD p y, fun h hh => hy h hh⟩
  have hP : ∀ i, 1 ≤ i → i ≤ m → ∀ J : Sub m i,
      (fun h => (DualNumberCompoundEpsilonPart.CompoundDerivative i (c h) *ᵥ α i) J - uu i h * α i J) ∈ CoboundaryLowerPart.Cob (fun g => PeriodRingGaloisLift.σR g) (U : Set (Γ p)) := by
    intro i h1 h2 J
    simp only [α, uu, if_pos (And.intro h1 h2)]
    exact (PE i h1 h2).2 J
  have hcore := fun a b => CoboundaryLowerPart.core (act := fun g => PeriodRingGaloisLift.σR g) (U := (U : Set (Γ p))) c α uu hα hα0 hu hup hP a b
  have hlat : ∀ a b : Fin m, ∃ (Y : BdR p) (z : BdRPlus p), (∀ h ∈ U, c h a b = PeriodRingGaloisLift.σR h Y - Y) ∧
      CyclotomicPeriodPowers.tz p (w a - w b) * Y = W.dD p z := by
    intro a b
    by_cases hab : w a < w b
    · obtain ⟨y, hy, hyc⟩ := DualNumberMatrixCocycle.upper σ M w ρ₀ ρ hDf hUH hUE hUM h1t hUo hab
      obtain ⟨z, hz⟩ := CoboundaryDeRhamLattice.exists_tz_mul_dD_eq_of_dvd w hab y hy
      exact ⟨W.dD p y, z, hyc, hz⟩
    · obtain ⟨Y, hY⟩ := hcore a b
      obtain ⟨z, hz⟩ := CoboundaryDeRhamLattice.exists_tz_mul_eq_dD_of_coboundary σ M w ρ hUo (not_lt.1 hab) Y hY
      exact ⟨Y, z, hY, hz⟩
  choose Y z hY hz using hlat
  let Ym : Matrix (Fin m) (Fin m) (BdR p) := Matrix.of Y
  let Zp : Matrix (Fin m) (Fin m) (BdRPlus p) := M.val * Matrix.of z * (M⁻¹).val
  have hdY : d * Ym * d⁻¹ = Zp.map (W.dD p) := CoboundaryDeRhamLattice.dYd M w Ym (Matrix.of z) hz
  refine ⟨U, -Zp, hUo, fun h hH hU => ?_⟩
  have hcob : c h = Ym.map (PeriodRingGaloisLift.σR h) - Ym := by
    ext a b; exact hY a b h hU
  have key := DeRhamOfCoboundary.eq_coboundary_conj_of_coboundary (fun g => PeriodRingGaloisLift.σR g) d (CyclotomicPeriodPowers.isUnit_det_dmat M w) (DualNumberMatrixCocycle.R0 σ ρ₀) (DualNumberMatrixCocycle.R1 σ ρ)
    Ym h (DualNumberMatrixCocycle.hR0 σ M w ρ₀ ρ hDf hUH hUE hUM hU) hcob
  rw [hdY, DualNumberMatrixCocycle.R1_eq] at key
  have e0 : DualNumberMatrixCocycle.R0 σ ρ₀ h = ((ρ₀ h).val.map (DualNumberInvariantKernel.φσ σ)).map (W.dD p) := by
    rw [Matrix.map_map]; rfl
  have eσ : (-Zp.map (W.dD p)).map (PeriodRingGaloisLift.σR h) = ((-Zp).map (σDp h)).map (W.dD p) := by
    ext a b
    simp only [Matrix.map_apply, Matrix.neg_apply, map_neg, neg_inj]
    exact W.sD_d h _
  rw [e0, eσ, ← Matrix.map_neg _ (map_neg _), ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _)] at key
  have key' := Matrix.map_injective W.dD_injective key
  have ef : ∀ A : Matrix (Fin m) (Fin m) (OE E), A.map (fun a => G.fD p (δ⁻¹ (a : Qp p))) = A.map (DualNumberInvariantKernel.φσ σ) := by
    intro A; ext a b; exact (DeRhamUnitInverse.φσ_eq σ hC _).symm
  rw [ef, ef, key']

end OpenSubgroupIntersection
end
end PeriodModule
end
section

namespace PeriodModule
variable (p : ℕ) [Fact p.Prime]

theorem clPerM : ClPer p := PhiModuleTheory.Y.clPerMain p
theorem perClM : PerCl p := perCl p (clPerM p)
theorem perOpM : PerOp p := perOp p (clPerM p)
theorem cntP_holds : AdicFamilyPadicContinuity p := cntP p (PhiModuleTheory.X.tateS p) (PhiModuleTheory.X.untAll p)
theorem periodIdealVanishing_holds : PeriodIdealVanishing p := xK1 p
theorem periodOrderBoundNearDiagonal_holds : PeriodOrderBoundNearDiagonal p := xK3 p (perOpM p) (cntP_holds p)
theorem periodLimit_holds : PerLimE p := perLimE p (perClM p)
theorem w2m_holds : W2m p := w2m p
theorem wCrisM : RefinedCrystallinePoint p := wCris_of p (perTr p) (phiF p) (ordP p) compound_laws
theorem wCrisK_holds : WCrisK p := wCrisK_of p (wCrisM p)
theorem wCrisK1_holds : WCrisK1 p := wCrisK1_of p (perTr p) (phiF p) (ordP p)
theorem completeLocalExpLog_holds : CompleteLocalExpLog p := adic_exponential p
theorem etaFamM : EtaFam p := etaFam p (completeLocalExpLog_holds p)
theorem etaCM : CrystallineCharOneEmbedding p := crystallineCharOneEmbedding_of_deRhamLaws p (PhiModuleTheory.T.deRhamBasis_laws p)
theorem cycF_holds₂ : CyclotomicCrystallineFrobenius₂ p := cyclotomicCrystallineFrobenius_holds p
theorem h1g_holds : H1g p := PhiModuleTheory.X.deRham_classes_adjoint_bound p
theorem h1t_holds : H1t p := PhiModuleTheory.Y.h1t p
theorem clAeM : ClAe p := PhiModuleTheory.T.clAeMain p
theorem perChrM : PerChr p := perChr_of p (EichlerShimuraIwahori.fixPhi p) (PhiModuleTheory.T.deRhamBasis_laws p) (perTr p) (phiF p) (ordP p)
theorem genD_holds₂ : DiagonalPointGenericity p := diagonalPointGenericity_of_laws p (perChrM p) (EichlerShimuraIwahori.laws_holds p) (PhiModuleTheory.T.deRhamBasis_laws p) (cycFAll p)
theorem genB_holds₂ : DiagonalPointIsBasePoint p := genB p (genD_holds₂ p) (PhiModuleTheory.T.deRhamBasis_laws p)
theorem tangentF_holds : TangentFixedEmbeddingDeRham p := tanF p (PhiModuleTheory.T.deRhamBasis_laws p)
theorem tangentU_holds : TangentKernelRigidity p := tanU p
theorem tangentV_holds : TangentVaryingEmbedding p := tanV p (h1t_holds p)
theorem tangentK_holds : LocalTangentBound p := tanK p (tangentV_holds p) (tangentU_holds p) (tangentF_holds p) (h1g_holds p)
theorem diagonalTangentBound_holds : DiagonalTangentBound p := xK2 p (perClM p) (tangentK_holds p) (cntP_holds p) (clAeM p)
theorem stepLocM : StepLoc p := stepLoc p (diagonalTangentBound_holds p) (periodIdealVanishing_holds p)
theorem perLimM : PerLim p := perLim p (perClM p)

end PeriodModule
end
section

open PadicHodge BreuilKisin

namespace PeriodModule
namespace CrystallineCharacterUniqueness
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem uniq_main {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → (OE E)ˣ}
    (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f) (hc : Classicality.IsCrystallineCharacter H f ψ 1 0) :
    ∀ h ∈ H, ψ h = 1 := by
  obtain ⟨-, hcr, hfm, hdb⟩ := hc
  have P := perChrM (p := p) E H f 0 ψ 1 0 hB hH hf hcr hfm hdb
  obtain ⟨z, hz0, hinv, hfz⟩ := P.2.2.2.2 rfl (fun δ => by simp)
  have hA : Coef p (OE E) := integers_isCoefficientRing E
  obtain ⟨a, c, hac⟩ := (PadicHodge.fs (OE E) hA).fs2 0 z hfz (by rw [pow_zero]; exact one_dvd _)
  rw [pow_zero, one_mul] at hac
  have hac' : (p : BmaxPlusWithCoefficients p (OE E)) ^ c * z = BreuilKisin.aB (OE E) a := hac
  clear hac
  intro h hh
  have e1 := hinv h hh
  rw [pow_zero, one_mul] at e1
  have e2 : BreuilKisin.aB (p := p) (OE E) (((ψ h : (OE E)ˣ) : OE E) * a) = BreuilKisin.aB (p := p) (OE E) (1 * a) := by
    rw [map_mul, map_mul, map_one, one_mul]
    calc BreuilKisin.aB (p := p) (OE E) ((ψ h : (OE E)ˣ) : OE E) * BreuilKisin.aB (OE E) a
        = BreuilKisin.aB (p := p) (OE E) ((ψ h : (OE E)ˣ) : OE E) * BreuilKisin.gB (OE E) h (BreuilKisin.aB (OE E) a) := by
          rw [FrobeniusFixedPeriods.galoisAction_coeff_eq]
      _ = BreuilKisin.aB (p := p) (OE E) ((ψ h : (OE E)ˣ) : OE E) * BreuilKisin.gB (OE E) h ((p : BmaxPlusWithCoefficients p (OE E)) ^ c * z) := by
          rw [← hac']
      _ = (p : BmaxPlusWithCoefficients p (OE E)) ^ c * (BreuilKisin.aB (p := p) (OE E) ((ψ h : (OE E)ˣ) : OE E) * BreuilKisin.gB (OE E) h z) := by
          rw [map_mul, map_pow, map_natCast]; ring
      _ = BreuilKisin.aB (OE E) a := by rw [e1, hac']
  have e3 := BreuilKisin.CoefficientPeriodRings.aB_inj hA e2
  have ha : a ≠ 0 := by
    rintro rfl
    apply hz0
    have : (p : BmaxPlusWithCoefficients p (OE E)) ^ c * z = 0 := by rw [hac', map_zero]
    exact (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (this.trans (mul_zero _).symm)
  exact Units.ext (mul_right_cancel₀ ha e3)

end
end CrystallineCharacterUniqueness

theorem crysUniq (p : ℕ) [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {f : ℕ}
    {ψ : Γ p → (OE E)ˣ} (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f) (hc : Classicality.IsCrystallineCharacter H f ψ 1 0) :
    ∀ h ∈ H, ψ h = 1 :=
  CrystallineCharacterUniqueness.uniq_main hB hH hf hc

end PeriodModule
end
