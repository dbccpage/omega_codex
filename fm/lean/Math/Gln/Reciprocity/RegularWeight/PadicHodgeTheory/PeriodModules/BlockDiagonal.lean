import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.CoefficientExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Conjugation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.FirstOrderDeformations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.WeilDeligneFrobenius
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.IntegralCrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.FrobeniusInvariants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
section

open scoped Matrix
open Matrix

namespace PeriodModule
namespace OrderedBlockDiagonalMatrix
noncomputable section
variable {R : Type} [CommRing R] {n₀ m : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

def orderedBlockDiagonal₂ (M : Fin n₀ → Matrix (Fin m) (Fin m) R) : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) R := fun l l' =>
  if (o l).1 = (o l').1 then M (o l).1 (o l).2 (o l').2 else 0

theorem orderedBlockDiagonal_apply (M : Fin n₀ → Matrix (Fin m) (Fin m) R) (l l' : Fin (n₀ * m)) :
    orderedBlockDiagonal₂ o M l l' = if (o l).1 = (o l').1 then M (o l).1 (o l).2 (o l').2 else 0 := rfl

theorem orderedBlockDiagonal_apply_ne (M : Fin n₀ → Matrix (Fin m) (Fin m) R) (l l' : Fin (n₀ * m)) (h : (o l).1 ≠ (o l').1) :
    orderedBlockDiagonal₂ o M l l' = 0 := if_neg h

theorem orderedBlockDiagonal_mul (M M' : Fin n₀ → Matrix (Fin m) (Fin m) R) :
    orderedBlockDiagonal₂ o M * orderedBlockDiagonal₂ o M' = orderedBlockDiagonal₂ o fun a => M a * M' a := by
  ext l l'
  rw [mul_apply, orderedBlockDiagonal_apply]
  rw [← Equiv.sum_comp o.symm, Fintype.sum_prod_type]
  simp only [orderedBlockDiagonal_apply, Equiv.apply_symm_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (o l).1]
    · rw [mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_pos rfl, if_pos h]
    · intro a _ ha
      exact Finset.sum_eq_zero fun k _ => by rw [if_neg (Ne.symm ha), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases ha : (o l).1 = a
    · subst ha; rw [if_neg h, mul_zero]
    · rw [if_neg ha, zero_mul]

theorem orderedBlockDiagonal_one : orderedBlockDiagonal₂ o (fun _ => (1 : Matrix (Fin m) (Fin m) R)) = 1 := by
  ext l l'
  by_cases h : l = l'
  · subst h; simp [orderedBlockDiagonal_apply]
  · have : o l ≠ o l' := fun e => h (o.injective e)
    rw [one_apply_ne h, orderedBlockDiagonal_apply]
    split_ifs with h1
    · exact one_apply_ne fun h2 => this (Prod.ext h1 h2)
    · rfl

theorem orderedBlockDiagonal_diagonal (d : Fin n₀ → Fin m → R) :
    orderedBlockDiagonal₂ o (fun a => diagonal (d a)) = diagonal fun l => d (o l).1 (o l).2 := by
  ext l l'
  by_cases h : l = l'
  · subst h; simp [orderedBlockDiagonal_apply]
  · have : o l ≠ o l' := fun e => h (o.injective e)
    rw [diagonal_apply_ne _ h, orderedBlockDiagonal_apply]
    split_ifs with h1
    · exact diagonal_apply_ne _ fun h2 => this (Prod.ext h1 h2)
    · rfl

theorem orderedBlockDiagonal_map {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (M : Fin n₀ → Matrix (Fin m) (Fin m) R) :
    (orderedBlockDiagonal₂ o M).map f = orderedBlockDiagonal₂ o fun a => (M a).map f := by
  ext l l'
  simp only [map_apply, orderedBlockDiagonal_apply]
  split_ifs <;> simp [hf]

theorem orderedBlockDiagonal_smul (c : Fin n₀ → R) (M : Fin n₀ → Matrix (Fin m) (Fin m) R) :
    orderedBlockDiagonal₂ o (fun a => c a • M a) = orderedBlockDiagonal₂ o (fun a => diagonal fun _ => c a) * orderedBlockDiagonal₂ o M := by
  rw [orderedBlockDiagonal_mul]
  congr 1
  funext a
  rw [← smul_eq_diagonal_mul]

theorem sumCharTensorOrdered_blk {p : ℕ} [Fact p.Prime] (χ : Fin n₀ → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (C : Fin n₀ → PadicHodge.LRep p m)
    (g : PadicHodge.Γ p) : (SemistableCompatibility.sumCharTensorOrdered o χ C g).val = orderedBlockDiagonal₂ o fun a => ((χ a g : PadicHodge.Qp p)) • (C a g).val := by
  ext l l'
  rw [SemistableCompatibility.TuplePeriodBlocks.sumCharTensorOrdered_apply, orderedBlockDiagonal_apply]
  split_ifs <;> simp

end
end OrderedBlockDiagonalMatrix
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge Matrix PeriodModule.SemistableToCrystallineMap PeriodModule.WedgeCrystallineVector PeriodModule.OrderedBlockDiagonalMatrix

namespace PeriodModule
namespace BlockCharacterPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chrP {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {f : ℕ} {b : Qp p}
    (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ) f (Matrix.scalar (Fin 1) (b ^ f))) :
    ∃ w : BstTensorQpBar p, IsUnit w ∧ (∀ g ∈ H, algebraMap (Qp p) (BstTensorQpBar p) (ψ g : Qp p) * algClosureTensorMap (σS g) w = w) ∧
      ∀ M, (algClosureTensorMap φS ^ (f * M)) w = algebraMap (Qp p) (BstTensorQpBar p) (b ^ (f * M)) * w := by
  obtain ⟨W, hWσ, hWφ⟩ := hFm
  set w0 := W.val 0 0 with hw0
  have hw : IsUnit w0 := by
    have h : w0 * W⁻¹.val 0 0 = 1 := by
      have := congrFun (congrFun W.mul_inv 0) 0
      simpa [Matrix.mul_apply] using this
    exact ⟨⟨w0, W⁻¹.val 0 0, h, by rw [mul_comm]; exact h⟩, rfl⟩
  have e1 : ∀ g ∈ H, algebraMap (Qp p) _ (ψ g : Qp p) * algClosureTensorMap (σB g) w0 = w0 := fun g hg => by
    have := congrFun (congrFun (hWσ g hg) 0) 0
    simpa [act, Matrix.mul_apply, SemistableCompatibility.ch1, dgL, hw0] using this
  have e2 : (coeffTensorMap (Qp p) (φB (p := p)))^[f] w0 = algebraMap (Qp p) _ (b ^ f) * w0 := by
    have := congrFun (congrFun hWφ 0) 0
    simp [Matrix.mul_apply] at this
    rw [this, mul_comm]; rfl
  have e3 : ∀ M, (coeffTensorMap (Qp p) (φB (p := p)) ^ (f * M)) w0 = algebraMap (Qp p) _ (b ^ (f * M)) * w0 := by
    intro M
    induction M with
    | zero => simp only [Nat.mul_zero, pow_zero, map_one, one_mul]; rfl
    | succ M ih =>
      have e4 : (coeffTensorMap (Qp p) (φB (p := p)) ^ f) w0 = algebraMap (Qp p) _ (b ^ f) * w0 := by
        rw [AlgHom.coe_pow]; exact e2
      rw [Nat.mul_succ, pow_add, AlgHom.mul_apply, e4, map_mul, AlgHom.commutes, ih, ← mul_assoc, ← map_mul,
        ← pow_add, add_comm]
  refine ⟨inCris w0, hw.map inCris, fun g hg => ?_, fun M => ?_⟩
  · rw [← inCris_galois, ← AlgHom.commutes inCris, ← map_mul, e1 g hg]
  · rw [← inCris_frobenius_iterate, e3 M, map_mul, AlgHom.commutes]

variable {n₀ m : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

theorem blockPeriodMatrix_invariant (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) (g : Γ p) (w : Fin n₀ → BstTensorQpBar p)
    (W : Fin n₀ → Matrix (Fin m) (Fin m) (BstTensorQpBar p))
    (hw : ∀ a, algebraMap (Qp p) (BstTensorQpBar p) (χ a g : Qp p) * algClosureTensorMap (σS g) (w a) = w a)
    (hW : ∀ a, act σS (C a) g (W a) = W a) :
    (SemistableCompatibility.sumCharTensorOrdered o χ C g).val.map (algebraMap (Qp p) (BstTensorQpBar p)) *
      (orderedBlockDiagonal₂ o fun a => w a • W a).map (algClosureTensorMap (σS g)) = orderedBlockDiagonal₂ o fun a => w a • W a := by
  rw [sumCharTensorOrdered_blk, orderedBlockDiagonal_map o _ (map_zero _), orderedBlockDiagonal_map o _ (map_zero _), orderedBlockDiagonal_mul]
  congr 1
  funext a
  have h1 : ((χ a g : Qp p) • (C a g).val).map (algebraMap (Qp p) (BstTensorQpBar p)) * (w a • W a).map (algClosureTensorMap (σS g)) =
      (algebraMap (Qp p) (BstTensorQpBar p) (χ a g : Qp p) * algClosureTensorMap (σS g) (w a)) •
        ((C a g).val.map (algebraMap (Qp p) (BstTensorQpBar p)) * (W a).map (algClosureTensorMap (σS g))) := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, hw a]
  congr 1
  exact hW a

theorem blockPeriodMatrix_frobenius (Φ : BstTensorQpBar p →ₐ[Qp p] BstTensorQpBar p) (w : Fin n₀ → BstTensorQpBar p) (W : Fin n₀ → Matrix (Fin m) (Fin m) (BstTensorQpBar p))
    (b : Fin n₀ → Qp p) (γ : Fin n₀ → Fin m → Qp p)
    (hw : ∀ a, Φ (w a) = algebraMap (Qp p) (BstTensorQpBar p) (b a) * w a)
    (hW : ∀ a, (W a).map Φ = W a * (diagonal (γ a)).map (algebraMap (Qp p) (BstTensorQpBar p))) :
    (orderedBlockDiagonal₂ o fun a => w a • W a).map Φ =
      (orderedBlockDiagonal₂ o fun a => w a • W a) * diagonal fun l => algebraMap (Qp p) (BstTensorQpBar p) (b (o l).1 * γ (o l).1 (o l).2) := by
  rw [orderedBlockDiagonal_map o _ (map_zero _), ← orderedBlockDiagonal_diagonal o (fun a j => algebraMap (Qp p) (BstTensorQpBar p) (b a * γ a j)), orderedBlockDiagonal_mul]
  congr 1
  funext a
  ext j k
  have := congrFun (congrFun (hW a) j) k
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hw, Matrix.mul_apply,
    diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this ⊢
  rw [this, Finset.sum_eq_single k (fun x _ hx => by rw [if_neg hx, map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
  ring

theorem blk_inv (M M' : Fin n₀ → Matrix (Fin m) (Fin m) (BstTensorQpBar p)) (h : ∀ a, M a * M' a = 1) :
    orderedBlockDiagonal₂ o M * orderedBlockDiagonal₂ o M' = 1 := by
  rw [orderedBlockDiagonal_mul, ← orderedBlockDiagonal_one o]
  exact congrArg _ (funext h)

end
end BlockCharacterPeriods
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge Matrix PeriodModule.SemistableToCrystallineMap SemistableCompatibility.TuplePeriodBlocks

namespace PeriodModule
namespace EigenperiodFinalStep
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem finStep (hX : EichlerShimuraIwahori.FixPhi p) {N i g F : ℕ} {κ' : Type} (bl : Fin N → κ') {H₂ : Subgroup (Γ p)}
    (hH₂o : IsOpen (H₂ : Set (Γ p))) (hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H₂ F)
    (P Q : Matrix (Fin N) (Fin N) (BstTensorQpBar p)) (hQP : Q * P = 1) (hQb : ∀ l l', bl l ≠ bl l' → Q l l' = 0)
    (T : Γ p → Matrix (Fin N) (Fin N) (Qp p))
    (hPσ : ∀ h ∈ H₂, (T h).map (algebraMap (Qp p) (BstTensorQpBar p)) * P.map (algClosureTensorMap (σS h)) = P)
    (d : Fin N → Qp p) (hPφ : P.map (algClosureTensorMap φS ^ F) = P * diagonal fun l => algebraMap (Qp p) (BstTensorQpBar p) (d l))
    (v : Sub N i → BstTensorQpBar p) (τ : BstTensorQpBar p) (κ : Γ p → BstTensorQpBar p) (ψ : Γ p → Qp p) (hv0 : v ≠ 0) (hτu : IsUnit τ)
    (hτσ : ∀ h, algClosureTensorMap (σS h) τ = κ h * τ) (hτφ : (algClosureTensorMap φS ^ F) τ = (p : BstTensorQpBar p) ^ F * τ)
    (hvφ : ∀ s, (algClosureTensorMap φS ^ F) (v s) = (p : BstTensorQpBar p) ^ (F * g) * v s)
    (hvσ : ∀ h ∈ H₂, ∀ s, ((cmp i (T h)).map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ fun t => algClosureTensorMap (σS h) (v t)) s =
        algebraMap (Qp p) (BstTensorQpBar p) (ψ h) * κ h ^ g * v s)
    (wψ : BstTensorQpBar p) (hψu : IsUnit wψ) (hψσ : ∀ h ∈ H₂, algebraMap (Qp p) (BstTensorQpBar p) (ψ h) * algClosureTensorMap (σS h) wψ = wψ)
    (β : Qp p) (hψφ : (algClosureTensorMap φS ^ F) wψ = algebraMap (Qp p) (BstTensorQpBar p) β * wψ) :
    ∃ s t : Sub N i, v t ≠ 0 ∧ blockMultidegree bl s.1 = blockMultidegree bl t.1 ∧ ∏ l ∈ s.1, d l = β := by
  obtain ⟨Pm, hPm⟩ : ∃ Pm, Pm = cmp i P := ⟨_, rfl⟩
  obtain ⟨Qm, hQm⟩ : ∃ Qm, Qm = cmp i Q := ⟨_, rfl⟩
  have hQPm : Qm * Pm = 1 := by rw [hQm, hPm, ← CauchyBinetCompoundMatrix.cmp_mul, hQP, CompoundMinorVanishing.cmp_one]
  have mul_eq_pow_smul_one : Pm * Qm = 1 := mul_eq_one_comm.1 hQPm
  have hPmφ : Pm.map (algClosureTensorMap φS ^ F) = Pm * diagonal fun s : Sub N i =>
      algebraMap (Qp p) (BstTensorQpBar p) (∏ l ∈ s.1, d l) := by
    rw [hPm, ← SemistablePeriodColumn.compound_map_algHom, hPφ, CauchyBinetCompoundMatrix.cmp_mul, CompoundMinorVanishing.cmp_diag]
    congr 2
    funext s
    rw [map_prod]
  have hPmσ : ∀ h ∈ H₂, (cmp i (T h)).map (algebraMap (Qp p) (BstTensorQpBar p)) * Pm.map (algClosureTensorMap (σS h)) = Pm := by
    intro h hh
    rw [hPm, ← SemistablePeriodColumn.cmp_mapQ, ← SemistablePeriodColumn.compound_map_algHom, ← CauchyBinetCompoundMatrix.cmp_mul, hPσ h hh]
  obtain ⟨y, hy⟩ : ∃ y : Sub N i → BstTensorQpBar p, y = fun s => v s * wψ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Sub N i → BstTensorQpBar p, u = Qm *ᵥ y := ⟨_, rfl⟩
  have hPu : Pm *ᵥ u = y := by rw [hu, Matrix.mulVec_mulVec, mul_eq_pow_smul_one, Matrix.one_mulVec]
  have huσ : ∀ h ∈ H₂, ∀ s, algClosureTensorMap (σS h) (u s) = κ h ^ g * u s := by
    intro h hh s
    have hQσ := EigenvalueExtraction.sig_inv (algClosureTensorMap (σS h)) Pm Qm _ hQPm (hPmσ h hh)
    have e1 : algClosureTensorMap (σS h) (u s) =
        ((Qm.map (algClosureTensorMap (σS h))) *ᵥ fun t => algClosureTensorMap (σS h) (y t)) s :=
      by rw [hu]; exact EigenvalueExtraction.mulVec_map (algClosureTensorMap (σS h)) Qm y s
    have e2 : ((cmp i (T h)).map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ fun t => algClosureTensorMap (σS h) (y t)) =
        fun t => κ h ^ g * y t := by
      funext t
      have e3 := hvσ h hh t
      simp only [Matrix.mulVec, dotProduct] at e3 ⊢
      simp only [hy, map_mul]
      have e4 : ∑ s, (cmp i (T h)).map (algebraMap (Qp p) (BstTensorQpBar p)) t s *
          (algClosureTensorMap (σS h) (v s) * algClosureTensorMap (σS h) wψ) =
          (∑ s, (cmp i (T h)).map (algebraMap (Qp p) (BstTensorQpBar p)) t s * algClosureTensorMap (σS h) (v s)) * algClosureTensorMap (σS h) wψ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e4, e3]
      linear_combination (κ h ^ g * v t) * hψσ h hh
    rw [e1, hQσ, ← Matrix.mulVec_mulVec, e2]
    simp only [hu, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hpF : (p : BstTensorQpBar p) ^ (F * g) = algebraMap (Qp p) (BstTensorQpBar p) ((p : Qp p) ^ (F * g)) := by
    rw [map_pow, map_natCast]
  have huφ : ∀ s, (algClosureTensorMap φS ^ F) (u s) = algebraMap (Qp p) (BstTensorQpBar p) ((p : Qp p) ^ (F * g)) * u s := fun s => by
    rw [TwistedInvariantFixed.tw_fix hX hH₂o hRD hτu κ (fun h _ => hτσ h) hτφ g (fun h hh => huσ h hh s), hpF]
  have hyφ : ∀ s, (algClosureTensorMap φS ^ F) ((Pm *ᵥ u) s) =
      algebraMap (Qp p) (BstTensorQpBar p) ((p : Qp p) ^ (F * g) * β) * (Pm *ᵥ u) s := fun s => by
    rw [hPu]
    simp only [hy, map_mul, hvφ, hψφ, hpF]
    ring
  have hu0 : ∃ s, u s ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hv0
    funext t
    have e5 := congrFun hPu t
    rw [show u = 0 from funext hne, Matrix.mulVec_zero] at e5
    have e7 : v t * wψ = 0 := by
      have e8 := e5.symm
      rw [hy] at e8
      simpa using e8
    exact hψu.mul_left_eq_zero.1 e7
  obtain ⟨s, hs⟩ := hu0
  have key := EigenvalueExtraction.ext_eig (algClosureTensorMap φS ^ F) Pm Qm hQPm _ hPmφ u _ _ hyφ huφ s hs
  have hdβ : ∏ l ∈ s.1, d l = β :=
    mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) key
  have hex : ∃ t, Qm s t * y t ≠ 0 := by
    have e6 : u s = ∑ t, Qm s t * y t := by rw [hu]; rfl
    rw [e6] at hs
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hex
  refine ⟨s, t, fun h0 => ht (by simp [hy, h0]), ?_, hdβ⟩
  by_contra hne
  exact ht (by rw [hQm, SemistableCompatibility.TuplePeriodBlocks.cmp_blk bl Q hQb s t hne, zero_mul])

end
end EigenperiodFinalStep
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge Matrix PeriodModule.SemistableToCrystallineMap PeriodModule.OrderedBlockDiagonalMatrix SemistableCompatibility.TuplePeriodBlocks

namespace PeriodModule
noncomputable section

theorem perEig (p : ℕ) [Fact p.Prime] {n₀ m : ℕ} : SemistableCompatibility.PeriodEigenvalues.PerEig p (n₀ := n₀) (m := m) := by
  intro H C χ b a o γ blk lev ψ B w g hχ hrep hch hψ H' hH' hop E _ ρ η₀ i c kσ x norms_le_uniformBound hρ hη hper hx0 hsupp
  obtain ⟨f', hf'⟩ := SemistableCompatibility.AdmissibleOrderTwist.exists_residueDegree_of_isOpen₂ hop
  choose Wm Wi U hUo hUle hWWi hWact hWfr using fun a' =>
    WeilDeligneBlockData.blkData (SemistableCompatibility.A.weilDeligneLaws_holds p) (hch a' H' hH' hop f' hf')
  choose wχ hwu hwσ hwφ using fun a' => BlockCharacterPeriods.chrP ((hχ a').2.2.2.2 H' hH' hop f' hf')
  obtain ⟨wψ, hψu, hψσ, hψφ⟩ := BlockCharacterPeriods.chrP (hψ.2.2.2.2 H' hH' hop f' hf')
  set H₂ : Subgroup (Γ p) := H' ⊓ ⨅ a', U a' with hH₂
  have hH₂o : IsOpen (H₂ : Set (Γ p)) := by
    rw [hH₂, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hop.inter (isOpen_iInter_of_finite fun a' => hUo a')
  have hH₂1 : ∀ h ∈ H₂, h ∈ H' := fun h hh => hh.1
  have hH₂2 : ∀ h ∈ H₂, ∀ a', h ∈ U a' := fun h hh a' => Subgroup.mem_iInf.1 hh.2 a'
  obtain ⟨g₀, hg₀, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hop hf'
  obtain ⟨M, hM0, hMm⟩ := SemistableCompatibility.UnipotentInertiaTrivial.fin_pow hH₂o g₀
  set F := f' * M with hF
  have hF0 : 0 < F := Nat.mul_pos hf'.1.1 hM0
  have hdF : Deg (g₀ ^ M) 0 F := by simpa [hF, mul_comm] using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd M
  have hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H₂ F := SemistableCompatibility.DegreeUniquenessResidue.residueDegree_of_mem_of_deg hMm hF0 hdF
  set P := orderedBlockDiagonal₂ o fun a' => wχ a' • Wm a' with hP
  set Q := orderedBlockDiagonal₂ o fun a' => (((hwu a').unit⁻¹ : (BstTensorQpBar p)ˣ) : BstTensorQpBar p) • Wi a' with hQ
  have hQP : Q * P = 1 := BlockCharacterPeriods.blk_inv o _ _ fun a' => by
    have e : ((((hwu a').unit⁻¹ : (BstTensorQpBar p)ˣ) : BstTensorQpBar p) • Wi a') * (wχ a' • Wm a') =
        ((((hwu a').unit⁻¹ : (BstTensorQpBar p)ˣ) : BstTensorQpBar p) * wχ a') • (Wi a' * Wm a') := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, hWWi a', (hwu a').val_inv_mul, one_smul]
  have hPσ : ∀ h ∈ H₂, (SemistableCompatibility.sumCharTensorOrdered o χ C h).val.map (algebraMap (Qp p) (BstTensorQpBar p)) * P.map (algClosureTensorMap (σS h)) = P :=
    fun h hh => BlockCharacterPeriods.blockPeriodMatrix_invariant o χ C h wχ Wm (fun a' => hwσ a' h (hH₂1 h hh)) (fun a' => hWact a' h (hH₂2 h hh a'))
  have hPφ : P.map (algClosureTensorMap φS ^ F) = P * diagonal fun l =>
      algebraMap (Qp p) (BstTensorQpBar p) (b (o l).1 ^ F * γ (o l).1 (o l).2 ^ F) :=
    BlockCharacterPeriods.blockPeriodMatrix_frobenius o (algClosureTensorMap φS ^ F) wχ Wm (fun a' => b a' ^ F) (fun a' j => γ a' j ^ F) (fun a' => hwφ a' M)
      (fun a' => hWfr a' g₀ hg₀ hd M hM0 (hH₂2 _ hMm a'))
  obtain ⟨v, τ, κ, hv0, hvx, hτu, hτσ, hτφ, hvφ, hvσ⟩ := EigenperiodVector.period_vector_eigen E ρ η₀ x hper hx0
  have hQb : ∀ l l', (o l).1 ≠ (o l').1 → Q l l' = 0 := fun l l' h => orderedBlockDiagonal_apply_ne o _ l l' h
  obtain ⟨s, t, hvt, hst, hprod⟩ := EigenperiodFinalStep.finStep (EichlerShimuraIwahori.fixPhi p) (fun l => (o l).1) hH₂o hRD P Q hQP hQb
    (fun h => (SemistableCompatibility.sumCharTensorOrdered o χ C h).val) hPσ (fun l => b (o l).1 ^ F * γ (o l).1 (o l).2 ^ F) hPφ v τ κ
    (fun h => (ψ h : Qp p)) hv0 hτu hτσ (hτφ F) (hvφ F)
    (fun h hh s => by
      have e := hvσ h (hH₂1 h hh) s
      rwa [hρ h (hH₂1 h hh), hη h (hH₂1 h hh)] at e)
    wψ hψu (fun h hh => hψσ h (hH₂1 h hh)) (B ^ F) (hψφ M)
  refine ⟨s, ?_, F, hF0, ?_⟩
  · rw [hst]; exact hsupp t (hvx t hvt)
  · rw [← hprod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun l _ => mul_pow _ _ _

end
end PeriodModule
end
