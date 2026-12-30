import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.DecompositionGroupTwist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.RootsOfUnityResidues
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChartLifts
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.BlockCombinatorics
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.LatticeDatum
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.Restriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.IntegralCrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.WeightBounds
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.WeightZeroTwists
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TraceForm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineRankTwo
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.PeriodChangeOfBasis
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.Swaps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.PlacesOverPrime
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.EmbeddingClasses
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ConjugatePartition
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.TuplePointGenericity
noncomputable section

section core
variable {K : Type} [Field K] {n₀ m : ℕ}

theorem chain_zero (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (blk lev : Fin m → ℕ)
    (hinj : ∀ j j', blk j = blk j' → lev j = lev j' → j = j') (Nc : Matrix (Fin m) (Fin m) K)
    (hN : ∀ j j', Nc j' j ≠ 0 ↔ blk j = blk j' ∧ lev j = lev j' + 1) (M Y : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) K)
    (hM : ∀ l' l, M l' l = if (o l').1 = (o l).1 then Nc (o l').2 (o l).2 else 0)
    (hY : ∀ l' l, Y l' l ≠ 0 → (o l').1 = (o l).1 ∧ blk (o l').2 = blk (o l).2 ∧ lev (o l').2 = lev (o l).2 + 1)
    (hc : Y * M = M * Y) : Y = 0 := by
  have key : ∀ t, ∀ l' l, lev (o l).2 = t → Y l' l = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro l' l ht
      by_contra hne
      obtain ⟨h1, h2, h3⟩ := hY l' l hne
      have e := congrFun (congrFun hc l) l
      simp only [Matrix.mul_apply] at e
      have s1 : ∑ k, Y l k * M k l = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : Y l k = 0
        · rw [hk, zero_mul]
        · obtain ⟨-, -, h3'⟩ := hY l k hk
          rw [ih (lev (o k).2) (by omega) l k rfl, zero_mul]
      have s2 : ∑ k, M l k * Y k l = M l l' * Y l' l := by
        refine Finset.sum_eq_single l' (fun k _ hk => ?_) (by simp)
        by_cases hk' : Y k l = 0
        · rw [hk', mul_zero]
        · exfalso
          obtain ⟨g1, g2, g3⟩ := hY k l hk'
          have jj : (o k).2 = (o l').2 := hinj _ _ (by rw [g2, h2]) (by rw [g3, h3])
          exact hk (o.injective (Prod.ext (by rw [g1, h1]) jj))
      rw [s1, s2, hM, if_pos h1.symm] at e
      have hn : Nc (o l).2 (o l').2 ≠ 0 := (hN _ _).2 ⟨h2, h3⟩
      exact hne ((mul_eq_zero.1 e.symm).resolve_left hn)
  ext l' l
  exact key _ l' l rfl

end core

section gen
variable {p : ℕ} [Fact p.Prime] {n₀ : ℕ}

theorem prod_single (b : Fin n₀ → Qp p) (a : Fin n₀) (f : ℕ) (c : ℤ) :
    ∏ d, b d ^ ((Pi.single a c : Fin n₀ → ℤ) d * (f : ℤ)) = b a ^ (c * f) := by
  rw [Finset.prod_eq_single a (fun d _ hd => by rw [Pi.single_eq_of_ne hd, zero_mul, zpow_zero]) (by simp)]
  rw [Pi.single_eq_same]

theorem prod_b (b : Fin n₀ → Qp p) (hb : ∀ d, b d ≠ 0) (a a' : Fin n₀) (f : ℕ) :
    ∏ d, b d ^ ((Pi.single a' 1 + Pi.single a (-1) : Fin n₀ → ℤ) d * (f : ℤ)) = b a' ^ f * (b a ^ f)⁻¹ := by
  simp only [Pi.add_apply, add_mul]
  simp only [fun d => zpow_add₀ (hb d)]
  rw [Finset.prod_mul_distrib, prod_single, prod_single]
  simp

theorem prod_β (β : ℕ → Qp p) (x x' : ℕ) (hx : β x ≠ 0) (hx' : β x' ≠ 0) (f : ℕ) :
    (∏ y ∈ (Finsupp.single x' 1 + Finsupp.single x (-1) : ℕ →₀ ℤ).support,
      β y ^ ((Finsupp.single x' 1 + Finsupp.single x (-1) : ℕ →₀ ℤ) y * (f : ℤ))) = β x' ^ f * (β x ^ f)⁻¹ := by
  change Finsupp.prod _ (fun y k => β y ^ (k * (f : ℤ))) = _
  rw [Finsupp.prod_add_index (fun _ _ => by simp) ?_]
  · rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  · intro y hy b₁ b₂
    have hy' : β y ≠ 0 := by
      rcases Finset.mem_union.1 hy with h | h
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact hx'
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact hx
    rw [add_mul, zpow_add₀ hy']

theorem gen_eq {b : Fin n₀ → Qp p} {β : ℕ → Qp p} (hG : IsGenericFrobeniusValues b β) (hb : ∀ d, b d ≠ 0) {f : ℕ} (hf : 0 < f)
    {a a' : Fin n₀} {x x' t t' : ℕ} (hx : β x ≠ 0) (hx' : β x' ≠ 0)
    (e : (b a' * (β x' * (p : Qp p) ^ t')) ^ f = (p : Qp p) ^ f * (b a * (β x * (p : Qp p) ^ t)) ^ f) :
    a' = a ∧ x' = x ∧ t' = t + 1 := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key := hG (Pi.single a' 1 + Pi.single a (-1)) (Finsupp.single x' 1 + Finsupp.single x (-1)) f
    ((f : ℤ) + t * f - t' * f) hf
  rw [prod_b b hb, prod_β β x x' hx hx'] at key
  obtain ⟨k1, k2⟩ := key (by
    rw [zpow_sub₀ hp, zpow_add₀ hp, zpow_natCast]
    have c1 : (p : Qp p) ^ ((t : ℤ) * f) = (p : Qp p) ^ (t * f) := by rw [← zpow_natCast]; norm_cast
    have c2 : (p : Qp p) ^ ((t' : ℤ) * f) = (p : Qp p) ^ (t' * f) := by rw [← zpow_natCast]; norm_cast
    rw [c1, c2]
    have h1 := hb a; have h2 := hb a'
    field_simp
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at e
    linear_combination e)
  have ha : a' = a := by
    by_contra h
    have := congrFun k1 a'
    simp [h] at this
  subst ha
  have hxx : x' = x := by
    by_contra h
    have := congrArg (fun g => g x') k2
    simp [h] at this
  subst hxx
  refine ⟨rfl, rfl, ?_⟩
  have hc : (b a' * β x') ^ f ≠ 0 := pow_ne_zero _ (mul_ne_zero (hb a') hx)
  have e2 : (b a' * β x') ^ f * (p : Qp p) ^ (t' * f) = (b a' * β x') ^ f * (p : Qp p) ^ (f + t * f) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at e
    rw [pow_add, mul_pow]; linear_combination e
  have e3 := mul_left_cancel₀ hc e2
  rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_inj] at e3
  have e4 := Nat.pow_right_injective (Fact.out : p.Prime).two_le e3
  have e5 : t' * f = (t + 1) * f := by rw [e4]; ring
  exact Nat.eq_of_mul_eq_mul_right hf e5

end gen

section main
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem sumCharTensorOrdered_std (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) :
    sumCharTensorOrdered finProdFinEquiv.symm χ C = sumCharTensor χ C := by
  funext g; apply Units.ext; ext i j; simp [sumCharTensorOrdered]

theorem conj_l {n : ℕ} (W : GL (Fin n) (Qp p)) {A A' : Matrix (Fin n) (Fin n) (Qp p)} (h : A * W.val = W.val * A')
    (Y : Matrix (Fin n) (Fin n) (Qp p)) : W⁻¹.val * (A * Y) * W.val = A' * (W⁻¹.val * Y * W.val) := by
  have h' : W⁻¹.val * A = A' * W⁻¹.val := by
    calc W⁻¹.val * A = W⁻¹.val * (A * W.val) * W⁻¹.val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = A' * W⁻¹.val := by
          rw [h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [← Matrix.mul_assoc, h', Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem conj_r {n : ℕ} (W : GL (Fin n) (Qp p)) {A A' : Matrix (Fin n) (Fin n) (Qp p)} (h : A * W.val = W.val * A')
    (Y : Matrix (Fin n) (Fin n) (Qp p)) : W⁻¹.val * (Y * A) * W.val = (W⁻¹.val * Y * W.val) * A' := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc]

theorem gen_at {H H' : Subgroup (Γ p)} {C : LRep p m} (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ)
    {χ : Fin n₀ → Γ p → (Qp p)ˣ} {b : Fin n₀ → Qp p} {e : Fin n₀ → Γ p → ℤ}
    (hle : H' ≤ H) (hH' : IsOpen (H' : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H' f) (hC : ChainC H' f C γ blk lev)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j')
    (hχ : ∀ x, IsIntegralCrystallineCharacter H (χ x) (b x) (e x)) (hG : IsGenericFrobeniusValues b β) : IsWeilDeligneGeneric H' (sumCharTensor χ fun _ => C) := by
  obtain ⟨rC, NC, YC, hWC, hYC, hNC⟩ := hC
  obtain ⟨r₀, N₀, Z, hW₀, hZ, hNZ⟩ := TupleWeilDeligne.sumCharTensorOrdered_wd (C := fun _ => C) (γ := fun _ => γ) (χ := χ) (b := b) (e := e)
    finProdFinEquiv.symm (r := fun _ => rC) (N := fun _ => NC) (Y := fun _ => YC) hle hH' hf hχ (fun _ => hWC)
    (fun _ => hYC)
  rw [sumCharTensorOrdered_std] at hW₀
  intro r N hW Y hrel hcomm
  obtain ⟨Y₀, hN0, hr0⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).uq _ H' _ r₀ N₀ r N hW₀ hW
  obtain ⟨F, hF, hFd⟩ := FrobeniusElementResidueDegree.frob_ex hH' hf
  have hFw : InWeilGroup F := ⟨0, f, hFd⟩
  have hu := ((SemistableCompatibility.A.weilDeligneLaws_holds p).str _ H' _ r₀ N₀ hW₀).2.1 F hF hFw
  have hf0 : 0 < f := hf.1.1
  set o : Fin (n₀ * m) ≃ Fin n₀ × Fin m := finProdFinEquiv.symm
  set lam : Fin (n₀ * m) → Qp p := fun l => b (o l).1 * γ (o l).2
  set D : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (Qp p) := Matrix.diagonal fun l => lam l ^ f
  set Mx := Z⁻¹.val * N₀ * Z.val
  have hD : Z⁻¹.val * r₀ F * Z.val = D := hZ F hF hFd
  let W : GL (Fin (n₀ * m)) (Qp p) := Y₀ * Z
  have hRW : r F * W.val = W.val * D := by
    rw [← hD]
    change r F * (Y₀.val * Z.val) = Y₀.val * Z.val * (Z⁻¹.val * r₀ F * Z.val)
    rw [← Matrix.mul_assoc, hr0 F hF hFw, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hNW : N * W.val = W.val * Mx := by
    change N * (Y₀.val * Z.val) = Y₀.val * Z.val * (Z⁻¹.val * N₀ * Z.val)
    rw [← Matrix.mul_assoc, hN0, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  set Y' := W⁻¹.val * Y * W.val with hY'
  have hfr : D * Y' = (p : Qp p) ^ f • (Y' * D) := by
    have := congrArg (fun X => W⁻¹.val * X * W.val) (hrel F hF 0 f hFd)
    simp only [pow_zero, one_smul, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [conj_l W hRW, conj_r W hRW] at this
    exact this
  have hcm : Y' * Mx = Mx * Y' := by
    have := congrArg (fun X => W⁻¹.val * X * W.val) hcomm
    rwa [conj_l W hNW, conj_r W hNW] at this
  have hlam : ∀ l, lam l ≠ 0 := by
    have hDu : IsUnit D := hD ▸ ((Z⁻¹.isUnit.mul hu).mul Z.isUnit)
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hDu
    intro l; exact (pow_ne_zero_iff hf0.ne').1 (hDu l (Finset.mem_univ _))
  have hb : ∀ d, b d ≠ 0 := fun d => (hχ d).2.2.1
  have hβ : ∀ l, β (blk (o l).2) ≠ 0 := by
    intro l
    have h1 := right_ne_zero_of_mul (hlam l)
    rw [hγ] at h1
    exact left_ne_zero_of_mul h1
  have hY : ∀ l' l, Y' l' l ≠ 0 →
      (o l').1 = (o l).1 ∧ blk (o l').2 = blk (o l).2 ∧ lev (o l').2 = lev (o l).2 + 1 := by
    intro l' l hne
    have h1 := congrFun (congrFun hfr l') l
    simp only [D, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul] at h1
    have e : lam l' ^ f = (p : Qp p) ^ f * lam l ^ f :=
      mul_right_cancel₀ hne (by linear_combination h1)
    simp only [lam, hγ] at e
    exact gen_eq hG hb hf0 (hβ l) (hβ l') e
  have hinj : ∀ j j', blk j = blk j' → lev j = lev j' → j = j' := by
    intro j j' h1 h2
    rcases lt_trichotomy j j' with h | h | h
    · exact absurd h2 (hlev j j' h1 h).ne
    · exact h
    · exact absurd h2 (hlev j' j h1.symm h).ne'
  have hz := chain_zero o blk lev hinj (YC⁻¹.val * NC * YC.val) hNC Mx Y' hNZ hY hcm
  have back : W.val * Y' * W⁻¹.val = Y := by
    rw [hY', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [← back, hz, Matrix.mul_zero, Matrix.zero_mul]

end main
end
end SemistableCompatibility.TuplePointGenericity

namespace SemistableCompatibility

theorem genTup (p : ℕ) [Fact p.Prime] : T.TupleGenericOfChainMonodromy p := by
  intro n₀ m H C J G γ β blk lev χ b a _ _ _ hC hγ _ hlev hχ hG H' hle hH'
  obtain ⟨f, hf⟩ := ResidueDegreeFrobenius.exists_residueDegree hH'
  exact TuplePointGenericity.gen_at γ β blk lev hle hH' hf (hC H' hle hH' f hf) hγ hlev hχ hG

end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility
namespace FrobeniusScalarUniqueness
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem frobeniusMatrix_congr₂ {H : Subgroup (Γ p)} {n : ℕ} {ρ ρ' : LRep p n} {f : ℕ} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (e : ∀ g ∈ H, ρ' g = ρ g) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ' f A := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨W, fun g hg => by simpa [act, e g hg] using h1 g hg, h2⟩

theorem scal_uniq {H : Subgroup (Γ p)} {ρ : LRep p 1} {f : ℕ} {c c' : Qp p} (hH : IsOpen (H : Set (Γ p)))
    (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) c)) (h' : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) c')) :
    c = c' := by
  obtain ⟨X, hX⟩ := (EichlerShimuraIwahori.laws_holds p).uniq 1 H ρ f _ _ hH hf h h'
  have e := congrFun (congrFun hX 0) 0
  have x0 : X.val 0 0 ≠ 0 := by
    intro h0
    have := X.isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, h0] at this
    simp at this
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at e
  rw [mul_comm] at e
  exact (mul_left_cancel₀ x0 e).symm

theorem smul_scal (q c : Qp p) : q • Matrix.scalar (Fin 1) c = Matrix.scalar (Fin 1) (q * c) := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.scalar_apply]

theorem frobeniusMatrix_cyclotomic_pow_mul {H' : Subgroup (Γ p)} {f : ℕ} {φ : Γ p → (Qp p)ˣ} {q c : Qp p}
    (he : EichlerShimuraIwahori.HasFrobeniusMatrix H' (ch1 epsL) f (Matrix.scalar (Fin 1) q)) (hφ : EichlerShimuraIwahori.HasFrobeniusMatrix H' (ch1 φ) f (Matrix.scalar (Fin 1) c)) :
    ∀ (k : ℕ) (ψ : Γ p → (Qp p)ˣ), (∀ g ∈ H', ψ g = epsL g ^ k * φ g) →
      EichlerShimuraIwahori.HasFrobeniusMatrix H' (ch1 ψ) f (Matrix.scalar (Fin 1) (q ^ k * c)) := by
  intro k
  induction k with
  | zero =>
    intro ψ h
    rw [pow_zero, one_mul]
    exact frobeniusMatrix_congr₂ hφ fun g hg => Units.ext (by simp [ch1, dgL, h g hg])
  | succ k ih =>
    intro ψ h
    have h1 := ih (fun g => epsL g ^ k * φ g) fun _ _ => rfl
    have h2 := (EichlerShimuraIwahori.laws_holds p).tw 1 H' (ch1 fun g => epsL g ^ k * φ g) (ch1 ψ) (ch1 epsL) f _ q (fun g hg => by
      ext i j
      fin_cases i; fin_cases j
      simp [ch1, dgL, h g hg, pow_succ]
      ring) h1 he
    rwa [smul_scal, ← mul_assoc, ← pow_succ'] at h2

theorem core {n₀ : ℕ} {H' : Subgroup (Γ p)} {χ : Fin n₀ → Γ p → (Qp p)ˣ} {b : Fin n₀ → Qp p} {β : ℕ → Qp p}
    {f : ℕ} (hH' : IsOpen (H' : Set (Γ p))) (hf : PeriodModule.RDx H' f) (hL : T.CrystallineCharacterLaws₂ p)
    (hB : ∀ x, ∀ H'' ≤ H', IsOpen (H'' : Set (Γ p)) → ∀ f, PeriodModule.RDx H'' f →
      EichlerShimuraIwahori.HasFrobeniusMatrix H'' (ch1 (χ x)) f (Matrix.scalar (Fin 1) (b x ^ f)))
    (hb : ∀ x, b x ≠ 0) (hG : IsGenericFrobeniusValues b β) (x y : Fin n₀) (k : ℕ) (hxy : x ≠ y ∨ k ≠ 0)
    (h : ∀ g ∈ H', χ x g = epsL g ^ k * χ y g) : False := by
  have Fy := hB y H' le_rfl hH' f hf
  have Fx := hB x H' le_rfl hH' f hf
  have Fe := (hL.eps H' hH').2.2.2.2 H' le_rfl hH' f hf
  have eq := scal_uniq hH' hf.1 Fx (frobeniusMatrix_cyclotomic_pow_mul Fe Fy k (χ x) h)
  have f0 : 0 < f := hf.1.1
  have byf : b y ^ f ≠ 0 := pow_ne_zero _ (hb y)
  have q1 : b x ^ f * (b y ^ f)⁻¹ = (p : Qp p) ^ (-((f * k : ℕ) : ℤ)) := by
    rw [eq, mul_assoc, mul_inv_cancel₀ byf, mul_one, zpow_neg, zpow_natCast, pow_mul, inv_pow, inv_pow]
  by_cases hx : x = y
  · subst hx
    have k0 : k ≠ 0 := hxy.resolve_left (fun h => h rfl)
    rw [mul_inv_cancel₀ byf, zpow_neg, zpow_natCast] at q1
    have q2 : ((p ^ (f * k) : ℕ) : Qp p) = 1 := by
      rw [Nat.cast_pow]; exact (inv_eq_one.1 q1.symm)
    have q3 : p ^ (f * k) = 1 := by exact_mod_cast q2
    rcases Nat.pow_eq_one.1 q3 with h1 | h1
    · exact (Fact.out : p.Prime).one_lt.ne' h1
    · exact Nat.mul_ne_zero f0.ne' k0 h1
  · have hg := hG (Pi.single x 1 - Pi.single y 1) 0 f (-((f * k : ℕ) : ℤ)) f0 (by
      rw [Finsupp.support_zero, Finset.prod_empty, mul_one, Finset.prod_eq_mul x y hx]
      · rw [← q1]
        simp [hx, Ne.symm hx, zpow_neg]
      · intro c _ ⟨c1, c2⟩
        simp [c1, c2]
      · intro h; exact absurd (Finset.mem_univ x) h
      · intro h; exact absurd (Finset.mem_univ y) h)
    have := congrFun hg.1 x
    simp [hx] at this

end
end FrobeniusScalarUniqueness

theorem genEps {p : ℕ} [Fact p.Prime] : T.GenEps p := by
  intro n₀ H χ b a β hL hH hB hG x y e hne U' hU'
  by_contra hc
  push Not at hc
  have hH' : IsOpen ((H ⊓ U' : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hU'
  obtain ⟨f, hf⟩ := ResidueDegreeFrobenius.exists_residueDegree hH'
  have hB' : ∀ z, ∀ H'' ≤ H ⊓ U', IsOpen (H'' : Set (Γ p)) → ∀ f, PeriodModule.RDx H'' f →
      EichlerShimuraIwahori.HasFrobeniusMatrix H'' (ch1 (χ z)) f (Matrix.scalar (Fin 1) (b z ^ f)) :=
    fun z H'' hl ho f hf => (hB z).2.2.2.2 H'' (hl.trans inf_le_left) ho f hf
  have hb : ∀ z, b z ≠ 0 := fun z => (hB z).2.2.1
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · refine FrobeniusScalarUniqueness.core hH' hf hL hB' hb hG x y k (hne.imp id (fun h => by exact_mod_cast h)) fun g hg => ?_
    obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
    rw [hc g g2 g1, zpow_natCast]
  · refine FrobeniusScalarUniqueness.core hH' hf hL hB' hb hG y x k (hne.imp Ne.symm (fun h => by simpa using h)) fun g hg => ?_
    obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
    rw [hc g g2 g1, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel, one_mul]

end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
namespace WeightDifferenceBound

theorem wt_core {x y e k N M G : ℤ} (hk : k ≠ 0) (hkM : |k| + 1 ≤ M) (hN : 1 ≤ N) (he : |e| ≤ 2 * N + 2)
    (hG : 4 * N < G) (hxy : |x - y| + 4 * N < G ∨ x + M * G < y ∨ y + M * G < x) : x - y + e ≠ k * G := by
  intro h
  have hG0 : 0 ≤ G := by linarith
  have hk1 := Int.one_le_abs hk
  have hkl := neg_abs_le k
  have hku := le_abs_self k
  rcases hxy with hxy | hxy | hxy
  · have h1 : G ≤ |k * G| := by
      rw [abs_mul, abs_of_nonneg hG0]; nlinarith
    have h2 : |x - y + e| ≤ |x - y| + |e| := abs_add_le _ _
    rw [h] at h2
    linarith
  · have h1 : 0 ≤ (k + M - 1) * G := mul_nonneg (by linarith) hG0
    have h2 := neg_abs_le e
    have h3 := le_abs_self e
    nlinarith
  · have h1 : 0 ≤ (M - 1 - k) * G := mul_nonneg (by linarith) hG0
    have h2 := neg_abs_le e
    have h3 := le_abs_self e
    nlinarith

theorem wt_diff {m G : ℕ} (hG : 0 < G) {w : Fin m → ℤ}
    (hw : Finset.univ.val.map w = Finset.univ.val.map fun j : Fin m => ((j.val * G : ℕ) : ℤ)) {l l' : Fin m}
    (hl : l ≠ l') : ∃ k : ℤ, k ≠ 0 ∧ |k| + 1 ≤ m ∧ w l' - w l = k * G := by
  have hmem : ∀ i, ∃ j : Fin m, w i = ((j.val * G : ℕ) : ℤ) := by
    intro i
    have : w i ∈ Finset.univ.val.map w := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [hw] at this
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact ⟨j, hj.symm⟩
  have hnd : (Finset.univ.val.map w).Nodup := by
    rw [hw]
    refine Multiset.Nodup.map (fun j j' h => ?_) Finset.univ.nodup
    have : j.val * G = j'.val * G := by exact_mod_cast h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hG this)
  have hinj := (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnd
  obtain ⟨j, hj⟩ := hmem l
  obtain ⟨j', hj'⟩ := hmem l'
  have hjj : j ≠ j' := by
    rintro rfl
    exact hl (hinj l (by simp) l' (by simp) (hj.trans hj'.symm))
  have hv : j.val ≠ j'.val := fun h => hjj (Fin.ext h)
  have hjm := j.isLt
  have hjm' := j'.isLt
  refine ⟨(j'.val : ℤ) - j.val, by omega, ?_, ?_⟩
  · rcases le_total (j.val : ℤ) j'.val with h | h
    · rw [abs_of_nonneg (by linarith)]; omega
    · rw [abs_of_nonpos (by linarith)]; omega
  · rw [hj, hj']; push_cast; ring

end WeightDifferenceBound

theorem genDat {p : ℕ} [Fact p.Prime] : T.GenDat p := by
  intro n₀ m H C J G χ b a β hL hRN hH hGC hB hGB _ hcl
  choose wC hwm hwb using fun δ => EichlerShimuraIwahori.DiagonalHodgeTateBasis.exists_weights_hb_of_goodC hRN hGC δ
  refine ⟨wC, a, hGC.1.1, fun δ => ⟨hwb δ, fun a' => ⟨(hB a').1.1, EichlerShimuraIwahori.DiagonalHodgeTateBasis.hb_character_of_crystallineChar (hB a') δ⟩⟩, ?_, ?_⟩
  · intro a' b' e _ hne U' hU'
    exact genEps n₀ H χ b a β hL hH hB hGB a' b' e hne U' hU'
  · intro δ a' b' e l l' he hll h
    rcases hcl δ with hm | ⟨S, -, hS, hSx⟩
    · subst hm
      exact hll (Subsingleton.elim l l')
    have hn0 : 1 ≤ n₀ := Nat.one_le_iff_ne_zero.2 fun h0 => by subst h0; exact a'.elim0
    have hm0 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by subst h0; exact l.elim0
    have hN : (1 : ℤ) ≤ (n₀ : ℤ) * m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have h4 : (4 : ℤ) * n₀ * m = 4 * ((n₀ : ℤ) * m) := by ring
    have hGz : 4 * ((n₀ : ℤ) * m) < G := by
      have := hS a' a' Iff.rfl
      rw [sub_self, abs_zero, h4] at this; linarith
    have hG0 : 0 < G := by exact_mod_cast (show (0 : ℤ) < G by linarith)
    obtain ⟨k, hk, hkm, hkd⟩ := WeightDifferenceBound.wt_diff hG0 (hwm δ) hll
    refine WeightDifferenceBound.wt_core (x := a a' δ) (y := a b' δ) (N := (n₀ : ℤ) * m) (M := m) hk hkm hN he hGz ?_ (by linarith)
    by_cases ha : a' ∈ S <;> by_cases hb : b' ∈ S
    · left; have := hS a' b' (iff_of_true ha hb); rw [h4] at this; exact this
    · exact Or.inr (Or.inl (hSx a' ha b' hb))
    · exact Or.inr (Or.inr (hSx b' hb a' ha))
    · left; have := hS a' b' (iff_of_false ha hb); rw [h4] at this; exact this

end SemistableCompatibility
end
section

open PadicHodge PadicHodge.O SemistableCompatibility.RootsOfUnityResidueClasses SemistableCompatibility.OrthogonalTeichmullerIdempotents SemistableCompatibility.IdempotentThetaCompat
open scoped TensorProduct

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace IdempotentRelabelling

theorem exists_isPrimitiveRoot_pow_sub_one {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f)
    (hB : PeriodModule.Big H E) : ∃ ω : OE E, IsPrimitiveRoot (ω : Qp p) (p ^ f - 1) := by
  obtain ⟨η, hη⟩ := RootsOfUnityResidueClasses.ex_root (p := p) (p ^ f - 1) (m_pos hf.1.1)
  have hx := (WeilDeligneTwistLaws.residueDegreeFixesTeichmuller_holds₂ p) H f hH hf
  have h1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hfix : ∀ g ∈ H, g η = η := fun g hg => hx.2 g hg η (by
    calc η ^ p ^ f = η ^ (p ^ f - 1) * η := by rw [← pow_succ, Nat.sub_add_cancel h1]
    _ = η := by rw [hη.pow_eq_one, one_mul])
  have hE : η ∈ E := by simpa using hB η hfix 1
  exact ⟨⟨η, hE, (norm_root hη (m_pos hf.1.1)).le⟩, hη⟩

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {f : ℕ}

theorem J_pow {H : Subgroup (Γ p)} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hfix : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a)
    (ψ : SpecialFibreComponents E) (a : OE E) : ψ a ^ p ^ f = ψ a := by
  have ha : ∀ g ∈ H, g (a : Qp p) = a := fun g hg => hfix g hg E.val ⟨a, a.2.1⟩
  have h1 := hf.2 (a : Qp p) ha a.2.2
  have : ψ (a ^ p ^ f - a) = 0 := J_small ψ (by simpa using h1)
  rw [map_sub, map_pow, sub_eq_zero] at this
  exact this

theorem prim (hf0 : 0 < f) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ f - 1)) (ψ : SpecialFibreComponents E) :
    IsPrimitiveRoot (ψ ω) (p ^ f - 1) := by
  refine IsPrimitiveRoot.mk_of_lt _ (m_pos hf0) ?_ fun k h0 h1 => ne_one hf0 hω ψ h0 h1
  have : ω ^ (p ^ f - 1) = 1 := Subtype.ext (by simpa using hω.pow_eq_one)
  rw [← map_pow, this, map_one]

theorem pw {H : Subgroup (Γ p)} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hfix : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a)
    {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ f - 1)) (ψ : SpecialFibreComponents E) (a : OE E) :
    ψ a = 0 ∨ ∃ i, ψ a = ψ ω ^ i := by
  by_cases h0 : ψ a = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have h1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e : ψ a ^ (p ^ f - 1) = 1 := by
    have := J_pow hf hfix ψ a
    rw [← Nat.sub_add_cancel h1, pow_succ] at this
    exact mul_left_cancel₀ h0 (by rw [mul_one, mul_comm]; exact this)
  have : NeZero (p ^ f - 1) := ⟨(m_pos hf.1).ne'⟩
  obtain ⟨i, -, hi⟩ := (prim hf.1 hω ψ).eq_pow_of_pow_eq_one e
  exact ⟨i, hi.symm⟩

theorem J_eq {H : Subgroup (Γ p)} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hfix : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a)
    {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ f - 1)) {ψ ψ' : SpecialFibreComponents E} (h : ψ ω = ψ' ω) : ψ = ψ' :=
  AlgHom.ext fun a => by
    rcases pw hf hfix hω ψ a with h0 | ⟨i, hi⟩
    · rw [h0, ker_same ψ ψ' h0]
    · have h2 : ψ (a - ω ^ i) = 0 := by rw [map_sub, map_pow, hi, sub_self]
      have h3 := ker_same ψ ψ' h2
      rw [map_sub, map_pow, sub_eq_zero] at h3
      rw [h3, ← h, hi]

theorem jS_fixed_of_fixes_embedding {g : Γ p} {σ : Sg E} (hg : ∀ a, g (σ a) = σ a) (a : OE E) : σF g (jS σ a) = jS σ a := by
  change σF g (residueDatum _) = residueDatum _
  rw [PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.residue_galois_equivariant₂]
  congr 1
  apply Subtype.ext
  change σC g (thS σ (algebraMap _ _ a)) = thS σ (algebraMap _ _ a)
  rw [thetaEmbedding_algebraMap]
  change σC g ((σ ⟨a, a.2.1⟩ : Qp p) : ℂ_[p]) = ((σ ⟨a, a.2.1⟩ : Qp p) : ℂ_[p])
  rw [σC_coe, hg]

theorem J_fix {H : Subgroup (Γ p)} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hfix : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a)
    {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ f - 1)) {g : Γ p} (hg : g ∈ H) (ψ : SpecialFibreComponents E) (a : OE E) :
    σF g (ψ a) = ψ a := by
  have h0 : σF g (jS E.val ω) = jS E.val ω := jS_fixed_of_fixes_embedding (hfix g hg E.val) ω
  have h1 : σF g (ψ ω) = ψ ω := by rw [cl_spec hf.1 hω (jS E.val) ψ, map_pow, h0]
  rcases pw hf hfix hω ψ a with e | ⟨i, e⟩
  · rw [e, map_zero]
  · rw [e, map_pow, h1]

theorem eps_fix {g : Γ p} (hg : ∀ (ψ : SpecialFibreComponents E) a, σF g (ψ a) = ψ a) (ψ : SpecialFibreComponents E) :
    coeffTensorMap _ (σA g) (eps ψ) = eps ψ :=
  idem_eq ((eps_idem ψ).map _) (eps_idem ψ) fun ψ' => by
    have e := RingHom.congr_fun (T_ext (f := (red ψ').toRingHom.comp (coeffTensorMap _ (σA g)).toRingHom)
      (g := (σF g).comp (red ψ').toRingHom)
      (fun a => by simp [coeffTensorMap_tmul, red_tmul, hg]) fun b => by simp [cmap_iT_eq_iT_map, reduction_ainfInclusion]; rfl) (eps ψ)
    refine e.trans ?_
    change σF g (red ψ' _) = _
    rw [red_eps]; split_ifs <;> simp

theorem epR_fixed {F : ℕ} {E₁ : PadicCoeffField p} (ω₁ : OE E₁) (h' : E₁ ≤ E) (ψ₀ : SpecialFibreComponents E) {g : Γ p}
    (hg : ∀ (ψ : SpecialFibreComponents E) a, σF g (ψ a) = ψ a) (k : ZMod F) :
    (mσ (OE E) g).R (epR F ω₁ h' ψ₀ k) = epR F ω₁ h' ψ₀ k := by
  rw [R_alg _ (fun _ => rfl)]
  congr 1
  classical
  unfold frobeniusClassIdempotent
  rw [map_sum]
  exact Finset.sum_congr rfl fun ψ _ => eps_fix hg ψ

theorem idempotent_mul_epR_eq_zero_or_eq (hf0 : 0 < f) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ f - 1))
    (hinj : ∀ ψ ψ' : SpecialFibreComponents E, ψ ω = ψ' ω → ψ = ψ') (ψ₀ : SpecialFibreComponents E) {x : AinfWithCoefficients p (OE E)} (hx : IsIdempotentElem x)
    (k : ZMod f) : x * epR f ω le_rfl ψ₀ k = 0 ∨ x * epR f ω le_rfl ψ₀ k = epR f ω le_rfl ψ₀ k := by
  obtain ⟨t, rfl⟩ := (integersTensorAinf_to_completedAinf_bijective E).2 x
  have ht : IsIdempotentElem t := (integersTensorAinf_to_completedAinf_bijective E).1 (by rw [map_mul, hx.eq])
  obtain ⟨ψ, hψ⟩ := cl_surj ω le_rfl ψ₀ hf0 hω k
  have hcl : ∀ χ, residueMapFrobeniusClass f (inc le_rfl ω) ψ₀ χ = k → χ = ψ := fun χ hχ => hinj χ ψ (by
    have hω' : IsPrimitiveRoot ((inc le_rfl ω : OE E) : Qp p) (p ^ f - 1) := hω
    have a1 := cl_spec hf0 hω' ψ₀ χ
    have a2 := cl_spec hf0 hω' ψ₀ ψ
    rw [hχ] at a1
    rw [hψ] at a2
    exact a1.trans a2.symm)
  have hid := ht.mul (isIdempotentElem_frobeniusClassIdempotent ω le_rfl ψ₀ k)
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (ht.map (red ψ)) with h0 | h1
  · refine Or.inl ?_
    rw [epR, ← map_mul, idem_eq hid IsIdempotentElem.zero fun χ => ?_, map_zero]
    rw [map_mul, residue_frobeniusClassIdempotent, map_zero]
    split_ifs with h
    · rw [hcl χ h]; simpa using h0
    · rw [mul_zero]
  · refine Or.inr ?_
    rw [epR, ← map_mul, idem_eq hid (isIdempotentElem_frobeniusClassIdempotent ω le_rfl ψ₀ k) fun χ => ?_]
    rw [map_mul, residue_frobeniusClassIdempotent]
    split_ifs with h
    · rw [hcl χ h]; simpa using h1
    · rw [mul_zero]

theorem exists_shift_idempotent_eq_sum_fiber {R : Type} [CommRing R] {F f : ℕ} [NeZero F] [NeZero f] (hFf : F ∣ f) (φ : R →+* R)
    {e : ZMod F → R} {u : ZMod f → R} (he : CompleteOrthogonalIdempotents e)
    (hu : CompleteOrthogonalIdempotents u) (hφe : ∀ ψ, φ (e ψ) = e (ψ + 1)) (hφu : ∀ k, φ (u k) = u (k + 1))
    (hne : ∀ k, u k ≠ 0) (hpr : ∀ ψ k, e ψ * u k = 0 ∨ e ψ * u k = u k) :
    ∃ c : ZMod f, ∀ ψ, e ψ = ∑ j, if ZMod.castHom hFf (ZMod F) j = ψ then u (j - c) else 0 := by
  have ex : ∀ k, ∃ ψ, e ψ * u k = u k := fun k => by
    by_contra hc
    push Not at hc
    have : ∑ ψ, e ψ * u k = 0 := Finset.sum_eq_zero fun ψ _ => (hpr ψ k).resolve_right (hc ψ)
    rw [← Finset.sum_mul, he.complete, one_mul] at this
    exact hne k this
  have uq : ∀ k ψ ψ', e ψ * u k = u k → e ψ' * u k = u k → ψ = ψ' := fun k ψ ψ' a b => by
    by_contra hne'
    have : u k = 0 := by
      calc u k = e ψ * (e ψ' * u k) := by rw [b, a]
      _ = (e ψ * e ψ') * u k := by ring
      _ = 0 := by rw [he.ortho hne', zero_mul]
    exact hne k this
  choose τ hτ using ex
  have step : ∀ k, τ (k + 1) = τ k + 1 := fun k => uq (k + 1) _ _ (hτ (k + 1)) (by
    rw [← hφe, ← hφu, ← map_mul, hτ k])
  have hn : ∀ n : ℕ, τ (n : ZMod f) = τ 0 + (n : ZMod F) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, step, ih, Nat.cast_succ, add_assoc]
  refine ⟨((τ 0).val : ZMod f), fun ψ => ?_⟩
  have hk : ∀ k, τ k = ZMod.castHom hFf (ZMod F) (k + ((τ 0).val : ZMod f)) := fun k => by
    rw [map_add, map_natCast, ZMod.natCast_zmod_val, ← ZMod.natCast_zmod_val k, hn, map_natCast, add_comm]
  have e1 : e ψ = ∑ k, if τ k = ψ then u k else 0 := by
    conv_lhs => rw [← mul_one (e ψ), ← hu.complete, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [← h]; exact hτ k
    · exact (hpr ψ k).resolve_right fun h' => h (uq k _ _ (hτ k) h')
  rw [e1]
  refine Fintype.sum_equiv (Equiv.addRight ((τ 0).val : ZMod f)) _ _ fun k => ?_
  rw [hk k, Equiv.coe_addRight, add_sub_cancel_right]

theorem exists_refined_idempotents {E₀ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₀] (h : E₀ ≤ E) {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) {F : ℕ} [NeZero f] [NeZero F] (hf : PeriodModule.RDx H f) (hFf : F ∣ f)
    (hB : PeriodModule.Big H E) (hfix : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a) {ε : ZMod F → AinfWithCoefficients p (OE E₀)}
    (he : Eps E₀ F ε) :
    ∃ ε' : ZMod f → AinfWithCoefficients p (OE E), Eps E f ε' ∧ (∀ g ∈ H, ∀ j, (mσ _ g).R (ε' j) = ε' j) ∧
      ∀ ψ, (mx (inc h)).R (ε ψ) = ∑ j, if ZMod.castHom hFf (ZMod F) j = ψ then ε' j else 0 := by
  obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_pow_sub_one hH hf hB
  have hf0 : 0 < f := hf.1.1
  set u := epR f ω le_rfl (jS E.val)
  have hu : Eps E f u := eps_R ω le_rfl (jS E.val) hf0 hω
  have hinj : ∀ ψ ψ' : SpecialFibreComponents E, ψ ω = ψ' ω → ψ = ψ' := fun ψ ψ' => J_eq hf.1 hfix hω
  obtain ⟨c, hc⟩ := exists_shift_idempotent_eq_sum_fiber hFf (mφ p (OE E)).R (e := fun ψ => (mx (inc h)).R (ε ψ)) (u := u)
    (he.idem.map (mx (inc h)).R) hu.idem (fun ψ => by rw [← mx_R_comm_frobenius, he.phi]) hu.phi
    (fun k hk => by
      have := hu.ne k 1 (by rw [hk, zero_mul])
      exact one_ne_zero this)
    (fun ψ k => idempotent_mul_epR_eq_zero_or_eq hf0 hω hinj _ ((he.idem.idem ψ).map _) k)
  refine ⟨fun j => u (j - c), ⟨?_, fun j => ?_, fun j => hu.pi _, fun j => hu.sm _, fun j => hu.ne _, ?_⟩,
    fun g hg j => epR_fixed ω le_rfl _ (fun ψ a => J_fix hf.1 hfix hω hg ψ a) _, hc⟩
  · exact (CompleteOrthogonalIdempotents.equiv (Equiv.subRight c)).2 hu.idem
  · change (mφ p _).R (u (j - c)) = u (j + 1 - c)
    rw [hu.phi, sub_add_eq_add_sub]
  · obtain ⟨cl, hcl⟩ := hu.dR
    refine ⟨fun σ => cl σ + c, fun j => ?_⟩
    rw [hcl]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [eq_sub_iff_add_eq]

end IdempotentRelabelling
end
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z BreuilKisin

noncomputable section
namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime]
namespace FrobeniusProductExtension

theorem isWD_of_eqOn {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (h : IsWeilDeligneRepOf H ρ r N) (e : ∀ g ∈ H, ρ' g = ρ g) : IsWeilDeligneRepOf H ρ' r N := by
  obtain ⟨⟨ho, hm, hc⟩, H'', W, a, b, c, d, f⟩ := h
  have ea : ∀ g ∈ H, act σS ρ' g W.val = act σS ρ g W.val := fun g hg => by unfold act; rw [e g hg]
  refine ⟨⟨ho, fun x hx y hy => ?_, hc.congr fun g hg => ?_⟩, H'', W, a, b, fun g hg => ?_, d,
    fun g hg u v w => ?_⟩
  · rw [e _ (H.mul_mem hx hy), e x hx, e y hy, hm x hx y hy]
  · simp only [e g hg]
  · rw [ea g (b hg)]; exact c g hg
  · rw [ea g hg]; exact f g hg u v w

theorem pow_root {F : ℕ} (x β : Qp p) (hx : x ^ F = β) (z : ℤ) : (x ^ z) ^ F = β ^ z := by
  rw [← hx, ← zpow_natCast, ← zpow_natCast x F, ← zpow_mul, ← zpow_mul, mul_comm]

theorem prod_frobenius_inc_eq_pow {E₀ E : PadicCoeffField p} (hE : E₀ ≤ E) {m F f : ℕ} [NeZero F] [NeZero f] (hFf : F ∣ f)
    (α : ZMod F → Fin m → OE E₀) (l : Fin m) :
    ((∏ j, inc hE (α (ZMod.castHom hFf (ZMod F) j) l) : OE E) : Qp p) = ((∏ ψ, α ψ l : OE E₀) : Qp p) ^ (f / F) := by
  have e : ∀ a : OE E₀, ((inc hE a : OE E) : Qp p) = (a : Qp p) := fun _ => rfl
  push_cast
  simp only [e]
  exact FibreCardDatumExtension.prod_cast hFf (fun ψ => ((α ψ l : OE E₀) : Qp p))

end FrobeniusProductExtension

theorem goodChain (hW : T.WeilDeligneOfDiagonalFrobenius p) : T.GoodChain p := by
  intro m H C J G hC
  obtain ⟨-, -, -, E₀, hE₀, lam, δ, N, F, hF, ε, α, ν, cs, blk, lev, β, hG, hTy, -, hfix, hmul, hcs,
    ⟨ρ₀, hgal, hρ⟩, hprod, hβ0, hind, hiff, hmono, hblk⟩ := id hC
  have := hE₀
  have := hF
  have hex : ∀ a, ∃ x : Qp p, x ^ F = β a := fun a =>
    IsAlgClosed.exists_pow_nat_eq (β a) (Nat.pos_of_ne_zero (NeZero.ne F))
  choose rt hrt using hex
  refine ⟨H, fun j => rt (blk j) * (p : Qp p) ^ lev j, rt, blk, lev, le_rfl, hgal.op, hC, ?_, ?_,
    fun j => rfl, ?_, hblk, hmono⟩
  · refine ⟨E₀, hE₀, fun H' hH' hop f hf E _ hE hBig hfixE => ?_⟩
    have hg' := GaloisMonodromyMonotone.galN_of_open_le hgal hop hH'
    obtain ⟨hFf, -⟩ := hW E₀ m lam δ N F ε α ν H' ρ₀ f hG.eps hG.A0 hG.mon
      (fun h hh ψ => hfix h (hH' hh) ψ) hg' hf.1
    have hf0 : NeZero f := ⟨hf.1.1.ne'⟩
    obtain ⟨ε', he', hfix', hε'⟩ := IdempotentRelabelling.exists_refined_idempotents hE hop hf hFf hBig hfixE hG.eps
    obtain ⟨δ', hA', hN', hTy', hgal', hg3'⟩ :=
      FibreCardDatumExtension.trans_dat hE hFf hG.A0 hG.mon hε' hg' hfixE J hTy cs hG.g3
    set c := ZMod.castHom hFf (ZMod F) with hc
    set K := f / F with hK
    have hFK : F * K = f := FibreCardDatumExtension.mul_div' hFf
    have hK0 : 0 < K := FibreCardDatumExtension.div_pos' hFf
    have hpr : ∀ l, ((∏ j, inc hE (α (c j) l) : OE E) : Qp p) = ((∏ ψ, α ψ l : OE E₀) : Qp p) ^ K :=
      fun l => FrobeniusProductExtension.prod_frobenius_inc_eq_pow hE hFf α l
    refine ⟨fun σ => lam (σ.comp (IntermediateField.inclusion hE)), δ', N.map (mx (inc hE)).B, hf0, ε',
      fun j l => inc hE (α (c j) l), fun j => (ν (c j)).map (inc hE),
      fun σ => cs (σ.comp (IntermediateField.inclusion hE)),
      fun g => Matrix.GeneralLinearGroup.map (inc hE).toRingHom (ρ₀ g),
      ⟨he', hA', hN', hgal'.mon, fun j a b hab => ?_, ?_, ?_, hg3'⟩, hTy', hgal', fun g hg => ?_, hfix',
      fun σ => hmul _, fun σ => hcs _, fun l => ?_⟩
    · simp [Matrix.map_apply, hG.upper _ a b hab]
    · exact InitialSegmentEigenvalues.coord_eq_zero_of_ne_initialSegmentSubset (F := f) (fun j l => inc hE (α (c j) l)) _ blk lev (fun a => β a ^ K)
        (fun l => by rw [hpr, hprod, mul_pow, ← pow_mul, ← hFK]; ring) (fun a => pow_ne_zero _ (hβ0 a))
        (fun e k j hk h => hind e (K * k) j (Nat.mul_pos hK0 hk) (by
          rw [← h]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [← zpow_natCast (β a) K, ← zpow_mul]
          congr 1
          push_cast
          ring)) hmono
    · intro k Y hk h1 h2
      have hd : (Matrix.diagonal fun l => ((∏ j, inc hE (α (c j) l) : OE E) : Qp p)) =
          (Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E₀) : Qp p)) ^ K := by
        rw [Matrix.diagonal_pow]
        congr 1
        funext l
        exact hpr l
      have hν : ((ν (c 0)).map (inc hE)).map (fun x : OE E => (x : Qp p)) =
          (ν 0).map (fun x : OE E₀ => (x : Qp p)) := by
        rw [map_zero, Matrix.map_map]
        rfl
      rw [hd, ← pow_mul] at h1
      rw [hν] at h2
      refine hG.g2 (K * k) Y (Nat.mul_pos hK0 hk) ?_ h2
      rwa [← mul_assoc, hFK]
    · rw [toAlgClosure_inclusion]
      exact hρ g (hH' hg)
    · rw [hpr, hprod, ← hrt (blk l), ← hFK]
      ring
  · intro H' hH' hop f hf
    have hg' := GaloisMonodromyMonotone.galN_of_open_le hgal hop hH'
    obtain ⟨hFf, r, N₀, Y, hwd, hr, hN⟩ := hW E₀ m lam δ N F ε α ν H' ρ₀ f hG.eps hG.A0 hG.mon
      (fun h hh ψ => hfix h (hH' hh) ψ) hg' hf.1
    refine ⟨r, N₀, Y, FrobeniusProductExtension.isWD_of_eqOn hwd fun g hg => hρ g (hH' hg), fun g hg hd => ?_, fun j j' => ?_⟩
    · rw [hr g hg hd, Matrix.diagonal_pow]
      congr 1
      funext l
      obtain ⟨k, rfl⟩ := hFf
      rw [Pi.pow_apply, hprod l, ← hrt (blk l), Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero (NeZero.ne F))]
      ring
    · rw [hN, Matrix.map_apply, ne_eq, ZeroMemClass.coe_eq_zero, ← ne_eq, hiff j' j]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
  · intro e' k j hk h
    refine hind e' k (j * F) hk ?_
    have h2 := congrArg (· ^ F) h
    rw [← Finset.prod_pow] at h2
    rw [← Finset.prod_congr rfl fun x _ => FrobeniusProductExtension.pow_root (rt x) (β x) (hrt x) (e' x * k), h2,
      ← zpow_natCast, ← zpow_mul]
end SemistableCompatibility
end
end
section

namespace SemistableCompatibility.D
variable (p : ℕ) [Fact p.Prime]
theorem goodChainC : T.GoodChain p := _root_.SemistableCompatibility.goodChain (_root_.SemistableCompatibility.weilDeligneDiagonal p)
end SemistableCompatibility.D

end
section

open PadicHodge

namespace SemistableCompatibility
namespace CyclotomicCharacterValues
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ch1_eps : ch1 (epsL : Γ p → (Qp p)ˣ) = PeriodModule.chL (PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter (⊥ : PadicCoeffField p)) := by
  funext g
  refine Units.ext ?_
  rw [PeriodModule.CharacterGroupOperations.charRep_val]
  rfl

theorem chrB_epsL (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) : IsIntegralCrystallineCharacter H epsL (p : Qp p)⁻¹ fun _ => -1 := by
  have hC := fun (H' : Subgroup (Γ p)) f (ho : IsOpen (H' : Set (Γ p))) =>
    PeriodModule.CrystallineDataRestriction.crystallineChar_cyclotomic (PhiModuleTheory.T.deRhamBasis_laws p) (PeriodModule.cycFAll p) (⊥ : PadicCoeffField p) (H := H') f ho
  unfold IsIntegralCrystallineCharacter
  rw [ch1_eps]
  have c0 := hC H 1 hH
  refine ⟨c0.2.1, fun g _ i j => ?_, inv_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), fun δ => ?_,
    fun H' _ hH' f _ => ?_⟩
  · fin_cases i; fin_cases j
    simp only [PeriodModule.CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq]
    exact ((PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter (⊥ : PadicCoeffField p) g : OE (⊥ : PadicCoeffField p))).2.2
  · exact c0.2.2.2 δ
  · have := (hC H' f hH').2.2.1
    rwa [inv_pow]

end
end CyclotomicCharacterValues
end SemistableCompatibility
end
section

namespace SemistableCompatibility
variable (p : ℕ) [Fact p.Prime]

theorem chrL_holds : SemistableCompatibility.T.CrystallineCharacterLaws₂ p where
  frob := ResidueDegreeFrobenius.frob
  eps := CyclotomicCharacterValues.chrB_epsL
  unr := UnitDecompositionUnramified.exists_chrB_weight_zero_of_norm_eq_one
  wt := CrystallineCharacterWeights.exists_chrB_integral_finite_coeff
  frb := CrystallineFrobeniusCharacter.exists_crystallineChar_with_frobenius (PeriodModule.ramChr p)
  nrm := CrystallineCharacterNormalisation.exists_chrB_frobenius_congr_prod

end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.CharacterRelationPath
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open EichlerShimuraIwahori.ShrunkSubgroupWeightSum EichlerShimuraIwahori.LocalCharacterIngredients EichlerShimuraIwahori.StepCharacterWeights EichlerShimuraIwahori.StepCharacterOrderMonotone

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

theorem chi_zero (k : Fin Ks) (hk : k.val = 0) : (step I k).chi 0 = chS I 0 := by
  funext x h
  show chS I k.val x h * I.θ k x h ^ 0 = chS I 0 x h
  rw [pow_zero, mul_one, hk]

theorem chi_one (k : Fin Ks) : (step I k).chi 1 = chS I (k.val + 1) := by
  funext x h
  show chS I k.val x h * I.θ k x h ^ 1 = chS I (k.val + 1) x h
  rw [pow_one, chS_succ_eq_mul]

theorem chr_start : PhiModuleTheory.P.Chr I.H' (chS I 0) I.a' := by
  have h := PeriodModule.BreakReindexing.character_tuple_of_crystallineCharacter (PeriodModule.hodgeTateWeightsCharacterSum_holds p) I.op (w := fun δ x => aS I 0 x δ) fun x => crystallineChar_chS I 0 x
  have e : (fun δ x => aS I 0 x δ) = I.a' := by
    funext δ x; simp [aS, wS]
  rwa [e] at h

theorem chr_end : PhiModuleTheory.P.Chr I.H' (chS I Ks) (aE I.a' I.a) := by
  have h := PeriodModule.BreakReindexing.character_tuple_of_crystallineCharacter (PeriodModule.hodgeTateWeightsCharacterSum_holds p) I.op (w := fun δ x => aS I Ks x δ) fun x => crystallineChar_chS I Ks x
  have e : (fun δ x => aS I Ks x δ) = aE I.a' I.a := by
    funext δ x; simp [aS, wS, (cls δ).2]
  rwa [e] at h

theorem not_brk_aE : ∀ k, 0 < k → k < n₀ → ¬ PhiModuleTheory.P.Brk (aE I.a' I.a) k := by
  rintro k h0 h1 ⟨S, hS, hL⟩
  exact I.brk' k h0 h1 ⟨S, hS, fun δ i hi j hj =>
    (EichlerShimuraIwahori.PairOrderRank.ordTr_lt (I.inj' δ) (I.inj δ) i j).2 (hL δ i hi j hj)⟩

theorem rel_end (hPD : PhiModuleTheory.P.PDp p) : Rel (dgL (chS I Ks)) (dgL χ) :=
  hPD n₀ I.H' (chS I Ks) χ (aE I.a' I.a) I.a (chr_end I) (PeriodModule.BreakReindexing.chr_res I.chr I.le I.op)
    (fun δ => EichlerShimuraIwahori.PairOrderRank.ordTr_inj (I.inj δ)) (fun _ => EichlerShimuraIwahori.PairOrderRank.ordTr_range _ _)
    (PeriodModule.BreakReindexing.break_iff_of_no_interior_break (not_brk_aE I) I.notBreak)

theorem rel_start (hS : PhiModuleTheory.P.Same p) : Rel (dgL χ') (dgL (chS I 0)) :=
  hS n₀ H I.H' χ' (chS I 0) I.a' I.chr' (chr_start I)

theorem relT_swap_points : EichlerShimuraIwahori.SwapPointRelationStatements.EndpointRelations (p := p) (n₀ := n₀) (m := m) := by
  intro H C J G χ' χ c Ks cls I _ hS hPD _
  have r0 := rel_start I hS
  have r1 := rel_end I hPD
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · show SemistableCompatibility.OrbitConnected _ _ (SemistableCompatibility.sumCharTensor ((step I k).chi 0) _)
    rw [chi_zero I k hk]
    exact SemistableCompatibility.HodgeTateWeightTwist.relN_sumCharTensor I.gC.1 I.gC.2.1 I.gC.2.2.1 r0
  · show SemistableCompatibility.OrbitConnected _ (SemistableCompatibility.sumCharTensor ((step I k).chi 1) _) _
    rw [chi_one I k, hk]
    exact SemistableCompatibility.HodgeTateWeightTwist.relN_sumCharTensor I.gC.1 I.gC.2.1 I.gC.2.2.1 r1
  · rw [chi_zero I k hk]; exact r0
  · rw [chi_one I k, hk]; exact r1

end
end SemistableCompatibility.CharacterRelationPath

theorem SemistableCompatibility.relT {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} : EichlerShimuraIwahori.SwapPointRelationStatements.EndpointRelations (p := p) (n₀ := n₀) (m := m) :=
  SemistableCompatibility.CharacterRelationPath.relT_swap_points
end
section

open scoped Matrix Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.MonodromyRankConjugation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem rank_pow_conj {F : Type} [Field F] {N N' : Matrix (Fin n) (Fin n) F} (Y : GL (Fin n) F)
    (h : N' * Y.val = Y.val * N) (i : ℕ) : (N' ^ i).rank = (N ^ i).rank := by
  have sc : SemiconjBy Y.val N N' := h.symm
  have e : N' ^ i * Y.val = Y.val * N ^ i := (sc.pow_right i).symm
  have hY : IsUnit Y.val.det := (Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det Y.val (N' ^ i) hY, e,
    Matrix.rank_mul_eq_right_of_isUnit_det Y.val (N ^ i) hY]

theorem rk_of_wd {H : Subgroup (Γ p)} {ρ : LRep p n} {J₁ J₂ : Matrix (Fin n) (Fin n) ℤ} {r₁ r₂}
    (h1 : IsWeilDeligneRepOf H ρ r₁ (J₁.map (Int.castRingHom _))) (h2 : IsWeilDeligneRepOf H ρ r₂ (J₂.map (Int.castRingHom _))) (i : ℕ) :
    rkJ J₁ i = rkJ J₂ i := by
  obtain ⟨Y, hY⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).uq n H ρ _ _ _ _ h1 h2
  have n1 := ((SemistableCompatibility.A.weilDeligneLaws_holds p).str n H ρ _ _ h1).1
  have n2 := ((SemistableCompatibility.A.weilDeligneLaws_holds p).str n H ρ _ _ h2).1
  have j1 := ((SemistableCompatibility.A.weilDeligneLaws_holds p).jordanForm (Qp p) n _ 0 n1).2.2 J₁
  have j2 := ((SemistableCompatibility.A.weilDeligneLaws_holds p).jordanForm (Qp p) n _ 0 n2).2.2 J₂
  rw [← j1.2 i, ← j2.2 i, rank_pow_conj Y hY.1 i]

theorem rk_move {K k : Fld} [FiniteDimensional ℚ k] (hKk : K ≤ k) {R : Rep n (Ol p)} (rep : IsHom (Gal K) R)
    {P P₀ : Ideal Zb} (hP : P.IsMaximal) {j' j : Qb →+* Ql p} (hj' : Ind j' P) (hj : Ind j P₀) (hs : Same K P P₀)
    {H : Subgroup (Γ p)} (oH : IsOpen (H : Set (Γ p))) {J₁ J₂ : Matrix (Fin n) (Fin n) ℤ}
    (h1 : SemistableCompatibility.TyL J₁ H (localPullbackRep j' R)) (h2 : SemistableCompatibility.TyL J₂ (localGaloisComap j k P₀) (localPullbackRep j R)) (i : ℕ) :
    rkJ J₁ i = rkJ J₂ i := by
  obtain ⟨s, hsK, rfl⟩ := hs
  have hjs : Ind (j.comp (s : Qb →+* Qb)) P := PadicHodge.Ind.smul hj
  obtain ⟨γ, eγ⟩ := LarsenPink.exists_gal hP hj' hjs
  have key : ∀ δ : Γ p, res j' (γ⁻¹ * δ * γ) = s⁻¹ * res j δ * s := fun δ => by
    rw [← LarsenPink.res_conj eγ δ, PadicHodge.res_comp]
  let U : Subgroup (Γ p) := localGaloisComap j k (s • P) ⊓ EichlerShimuraIwahori.LocalPropertyConjugation.cj γ⁻¹ H
  have mU : ∀ g ∈ U, γ⁻¹ * g * γ ∈ H := fun g hg => by
    simpa using EichlerShimuraIwahori.LocalPropertyConjugation.mem_conjSubgroup_galois_iff.1 hg.2
  have oU : IsOpen (U : Set (Γ p)) := (LarsenPink.isOpen_localGaloisSubgroup hj k).inter (EichlerShimuraIwahori.LocalPropertyConjugation.isOpen_conjSubgroup_galois oH)
  have inK : ∀ g ∈ U, res j' (γ⁻¹ * g * γ) ∈ Gal K := fun g hg => by
    rw [key]
    have hg' : res j g ∈ Gal K := IntermediateField.fixingSubgroup_le hKk ((LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg.1)
    exact (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hsK) hg') hsK
  have eq : ∀ g ∈ U, localPullbackRep j R g = gen R s * localPullbackRep j' R (γ⁻¹ * g * γ) * (gen R s)⁻¹ := fun g hg => by
    have e : res j g = s * res j' (γ⁻¹ * g * γ) * s⁻¹ := by rw [key]; group
    show gen R (res j g) = gen R s * gen R (res j' (γ⁻¹ * g * γ)) * (gen R s)⁻¹
    rw [e]
    exact SemistableCompatibility.GenericFibreConjugation.gen_conj rep hsK (inK g hg)
  obtain ⟨r₁, w1⟩ := h1
  obtain ⟨r₂, w2⟩ := h2
  have v1 := ((PadicHodge.local_admissibility_laws p).res n H U (localPullbackRep j' R) (localPullbackRep j R) (gen R s) γ oU mU eq).2.2.2.2 _ _ w1
  have v2 := (EichlerShimuraIwahori.LocalPropertyRestriction.rs oU inf_le_left).2.2.2 _ _ w2
  exact rk_of_wd v1 v2 i

end SemistableCompatibility.MonodromyRankConjugation
end
end
section

open scoped Matrix Classical Kronecker
open PadicHodge

namespace SemistableCompatibility.ScalarTwistBase
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {N : ℕ}

theorem scalarTwist_inv_val {R : Type} [CommRing R] (c : Rˣ) (M : GL (Fin N) R) :
    ((ScalarTwistIntegral.scU c M)⁻¹).val = ((c⁻¹ : Rˣ) : R) • (M⁻¹).val := by
  simp [ScalarTwistIntegral.scU, mul_inv_rev, Matrix.smul_eq_mul_diagonal]

theorem toL_scalarTwist (c : Γ p → (OE E)ˣ) (ρ₀ : Γ p → GL (Fin N) (OE E)) (g : Γ p) :
    (toL (fun h => ScalarTwistIntegral.scU (c h) (ρ₀ h)) g).val = (((c g : (OE E)ˣ) : OE E) : Qp p) • (toL ρ₀ g).val := by
  ext i j
  simp [toL, ScalarTwistIntegral.scU_val]

theorem wdg_scalar_twist (c : Γ p → (OE E)ˣ) (ρ₀ : Γ p → GL (Fin N) (OE E)) (η₀ : Γ p → (OE E)ˣ) (i : ℕ) :
    PeriodModule.twistedExteriorPower₂ i (fun h => (ScalarTwistIntegral.scU (c h) (ρ₀ h)).val) (fun h => η₀ h * c h ^ i) = PeriodModule.twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀ := by
  funext g
  simp only [PeriodModule.twistedExteriorPower₂, ScalarTwistIntegral.scU_val, PeriodModule.CrystallineDataRestriction.cmp_smul, smul_smul]
  congr 1
  have : ((η₀ g * c g ^ i)⁻¹ : (OE E)ˣ) * c g ^ i = (η₀ g)⁻¹ := by
    rw [mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]
  rw [← this, Units.val_mul, Units.val_pow_eq_pow_val]

theorem adR_scalarTwist (c : Γ p → (OE E)ˣ) (ρ₀ : Γ p → GL (Fin N) (OE E)) :
    PeriodModule.adR (fun h => ScalarTwistIntegral.scU (c h) (ρ₀ h)) = PeriodModule.adR ρ₀ := by
  funext g
  simp only [PeriodModule.adR, ScalarTwistIntegral.scU_val, scalarTwist_inv_val, Matrix.transpose_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul]
  rw [Units.inv_mul, one_smul]

theorem dBs_mul_pow {ψ κ : Γ p → (Qp p)ˣ} {δ : Γ p} {w : Fin 1 → ℤ} (hκ : PhiModuleTheory.T.DBs (ch1 κ) δ ![0])
    (h : PhiModuleTheory.T.DBs (ch1 ψ) δ w) (j : ℕ) : PhiModuleTheory.T.DBs (ch1 fun g => ψ g * κ g ^ j) δ w := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ScalarTwistIntegral.dBs_of_character_twist hκ (IntegralCrystallineCharacter.ch1_mul (fun g => ψ g * κ g ^ j) κ) ih
    convert this using 3 with g
    rw [pow_succ, mul_assoc]

def twE (N : ℕ) (c : Γ p → (OE E)ˣ) (η₀ : ℕ → Γ p → (OE E)ˣ) : ℕ → Γ p → (OE E)ˣ :=
  fun i h => η₀ i h * c h ^ (if i ≤ N then i else 0)

theorem baseOK_scalar_twist [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {g : ℕ} {IsB : Sg E → Prop}
    {kB : ℕ → Sg E → ℕ} {IsA : Γ p → Prop} {lo hi : Γ p → ℤ} {wt : Γ p → Fin N → ℤ} {ew : ℕ → Γ p → ℤ}
    {ρ₀ : Γ p → GL (Fin N) (OE E)} {η₀ : ℕ → Γ p → (OE E)ˣ} {κ : Γ p → (Qp p)ˣ} {u : Qp p}
    (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (c : Γ p → (OE E)ˣ) (hc : ∀ h, ((c h : OE E) : Qp p) = κ h)
    (hp : ∀ h ∈ H, ∀ a b, (p : OE E) ∣ ((ScalarTwistIntegral.scU (c h) (ρ₀ h)).val - 1) a b)
    (hB : PeriodModule.BasePointHypotheses H N g IsB kB IsA lo hi ρ₀ η₀ wt ew) :
    PeriodModule.BasePointHypotheses H N g IsB kB IsA lo hi (fun h => ScalarTwistIntegral.scU (c h) (ρ₀ h)) (twE N c η₀) wt ew := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hB
  have eL : ∀ h, (toL (fun h => ScalarTwistIntegral.scU (c h) (ρ₀ h)) h).val = ((κ h : (Qp p)ˣ) : Qp p) • (toL ρ₀ h).val :=
    fun h => by rw [toL_scalarTwist, hc]
  have hw : ∀ i, 1 ≤ i → i ≤ N → PeriodModule.twistedExteriorPower₂ i (fun h => (ScalarTwistIntegral.scU (c h) (ρ₀ h)).val) (twE N c η₀ i) =
      PeriodModule.twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i) := fun i _ hi => by
    have : twE N c η₀ i = fun h => η₀ i h * c h ^ i := by funext h; simp [twE, hi]
    rw [this, wdg_scalar_twist]
  refine ⟨HodgeTateWeightTwist.deRham_twist hκ eL h1, hp, h3, fun δ => ScalarTwistIntegral.dBs_of_character_twist (hκ.2.2.2.1 δ) eL (h4 δ), fun i δ => ?_, h6, h7,
    fun δ hA => HodgeTateWeightTwist.isTauDeRham_tw hκ eL (h8 δ hA), h9, h10, fun i hi hi' => by rw [hw i hi hi']; exact h11 i hi hi',
    fun i σ hi hi' hb => by rw [hw i hi hi']; exact h12 i σ hi hi' hb,
    fun i hi hi' => by rw [hw i hi hi']; exact h13 i hi hi',
    fun i hi hi' x x' => by rw [hw i hi hi']; exact h14 i hi hi' x x', fun g' => by rw [adR_scalarTwist]; exact h15 g'⟩
  have e : PeriodModule.chL (twE N c η₀ i) = ch1 fun h => Units.map (OE E).val.toMonoidHom (η₀ i h) *
      κ h ^ (if i ≤ N then i else 0) := by
    unfold PeriodModule.chL
    congr 1
    funext _ h
    apply Units.ext
    simp only [twE]
    split_ifs <;> simp [hc]
  rw [e]
  exact dBs_mul_pow (hκ.2.2.2.1 δ) (h5 i δ) _

end
end SemistableCompatibility.ScalarTwistBase
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.IntegralScalarTwist
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {N : ℕ}

def cOE (E : PadicCoeffField p) (κ : Γ p → (Qp p)ˣ) (hm : ∀ h, ((κ h : (Qp p)ˣ) : Qp p) ∈ E)
    (hn : ∀ h, ‖((κ h : (Qp p)ˣ) : Qp p)‖ = 1) (h : Γ p) : (OE E)ˣ :=
  ⟨⟨κ h, hm h, (hn h).le⟩, ⟨((κ h)⁻¹ : (Qp p)ˣ), by rw [Units.val_inv_eq_inv_val]; exact inv_mem (hm h),
    by rw [Units.val_inv_eq_inv_val, norm_inv, hn h, inv_one]⟩,
    Subtype.ext (Units.mul_inv (κ h)), Subtype.ext (Units.inv_mul (κ h))⟩

theorem coe_cOE (κ : Γ p → (Qp p)ˣ) (hm : ∀ h, ((κ h : (Qp p)ˣ) : Qp p) ∈ E)
    (hn : ∀ h, ‖((κ h : (Qp p)ˣ) : Qp p)‖ = 1) (h : Γ p) : ((cOE E κ hm hn h : OE E) : Qp p) = κ h := rfl

theorem coe_cOE_inv (κ : Γ p → (Qp p)ˣ) (hm : ∀ h, ((κ h : (Qp p)ˣ) : Qp p) ∈ E)
    (hn : ∀ h, ‖((κ h : (Qp p)ˣ) : Qp p)‖ = 1) (h : Γ p) :
    ((((cOE E κ hm hn h)⁻¹ : (OE E)ˣ) : OE E) : Qp p) = ((κ h)⁻¹ : (Qp p)ˣ) := rfl

theorem scalarTwist_scalarTwist_inv {R : Type} [CommRing R] (c : Rˣ) (M : GL (Fin N) R) : ScalarTwistIntegral.scU c (ScalarTwistIntegral.scU c⁻¹ M) = M := by
  apply Units.ext
  rw [ScalarTwistIntegral.scU_val, ScalarTwistIntegral.scU_val, smul_smul, Units.mul_inv, one_smul]

theorem p_dvd {y : OE E} (h : ‖(y : Qp p)‖ ≤ ‖(p : Qp p)‖) : (p : OE E) ∣ y := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpE : (p : Qp p) ∈ E := by
    have := E.algebraMap_mem (p : ℚ_[p]); rwa [map_natCast] at this
  refine ⟨⟨(y : Qp p) / p, div_mem y.2.1 hpE, ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 hp)]; exact h
  · change (y : Qp p) = (p : Qp p) * ((y : Qp p) / p)
    field_simp

theorem near_inv {x : Qp p} {a : Qp p} (hx : ‖x - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) (ha : ‖a‖ ≤ ‖(p : Qp p)‖)
    {b : Qp p} (hb : ‖b‖ ≤ 1) : ‖x * a + (x - 1) * b‖ ≤ ‖(p : Qp p)‖ := by
  have hp1 := TupleTwistSwap.p_lt (p := p)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, TupleTwistSwap.norm_one' hx, one_mul]; exact ha
  · rw [norm_mul]
    calc ‖x - 1‖ * ‖b‖ ≤ ‖(p : Qp p)‖ ^ 2 * 1 := mul_le_mul hx hb (norm_nonneg _) (by positivity)
      _ ≤ ‖(p : Qp p)‖ := by rw [mul_one, sq]; exact mul_le_of_le_one_right (norm_nonneg _) hp1.le

theorem dvd_tw (c : (OE E)ˣ) (hc : (p : OE E) ∣ (((c⁻¹ : (OE E)ˣ) : OE E) - 1)) (M : GL (Fin N) (OE E))
    (hM : ∀ a b, (p : OE E) ∣ (M.val - 1) a b) : ∀ a b, (p : OE E) ∣ ((ScalarTwistIntegral.scU c⁻¹ M).val - 1) a b := by
  intro a b
  have e : ((ScalarTwistIntegral.scU c⁻¹ M).val - 1) a b =
      ((c⁻¹ : (OE E)ˣ) : OE E) * (M.val - 1) a b + (((c⁻¹ : (OE E)ˣ) : OE E) - 1) * (1 : Matrix (Fin N) (Fin N) (OE E)) a b := by
    rw [ScalarTwistIntegral.scU_val]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left (hM a b) _) (Dvd.dvd.mul_right hc _)

theorem near_tw {κ : (Qp p)ˣ} (hκ : ‖(κ : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) {X : Matrix (Fin N) (Fin N) (Qp p)} {a b : Fin N}
    (h : ‖((κ : Qp p) • X - 1) a b‖ ≤ ‖(p : Qp p)‖) : ‖(X - 1) a b‖ ≤ ‖(p : Qp p)‖ := by
  have e : (X - 1) a b = ((κ⁻¹ : (Qp p)ˣ) : Qp p) * ((κ : Qp p) • X - 1) a b +
      (((κ⁻¹ : (Qp p)ˣ) : Qp p) - 1) * (1 : Matrix (Fin N) (Fin N) (Qp p)) a b := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hinv : ((κ⁻¹ : (Qp p)ˣ) : Qp p) * (κ : Qp p) = 1 := Units.inv_mul κ
    linear_combination (-(X a b)) * hinv
  rw [e]
  refine near_inv (TupleTwistSwap.inv_near hκ) h ?_
  rw [Matrix.one_apply]; split_ifs <;> simp

end
end SemistableCompatibility.IntegralScalarTwist
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.UnramifiedScalarTwist
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} {E : PadicCoeffField p}

def unE (N : ℕ) (c : Γ p → (OE E)ˣ) (η : ℕ → Γ p → (OE E)ˣ) : ℕ → Γ p → (OE E)ˣ :=
  fun i h => if i ≤ N then η i h * (c h)⁻¹ ^ i else η i h

theorem twE_unE (N : ℕ) (c : Γ p → (OE E)ˣ) (η : ℕ → Γ p → (OE E)ˣ) : ScalarTwistBase.twE N c (unE N c η) = η := by
  funext i h
  simp only [ScalarTwistBase.twE, unE]
  split_ifs
  · rw [mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one]
  · rw [pow_zero, mul_one]

theorem wdg_eq_scalar_untwist {N : ℕ} (c : Γ p → (OE E)ˣ) (ρ : Γ p → GL (Fin N) (OE E)) (η : ℕ → Γ p → (OE E)ˣ) {i : ℕ}
    (hi : i ≤ N) : PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) (η i) =
      PeriodModule.twistedExteriorPower₂ i (fun h => (ScalarTwistIntegral.scU (c h)⁻¹ (ρ h)).val) (unE N c η i) := by
  have e1 : (fun h => (ρ h).val) = fun h => (ScalarTwistIntegral.scU (c h) (ScalarTwistIntegral.scU (c h)⁻¹ (ρ h))).val :=
    funext fun h => by rw [IntegralScalarTwist.scalarTwist_scalarTwist_inv]
  have e2 : η i = fun h => unE N c η i h * c h ^ i := by
    have := congrFun (twE_unE N c η) i
    rw [← this]; funext h; simp [ScalarTwistBase.twE, hi]
  rw [e1, e2, ScalarTwistBase.wdg_scalar_twist]

variable {κ : Γ p → (Qp p)ˣ}

theorem toL_scalarTwist_inv {N : ℕ} (hm : ∀ h, ((κ h : (Qp p)ˣ) : Qp p) ∈ E) (hn : ∀ h, ‖((κ h : (Qp p)ˣ) : Qp p)‖ = 1)
    (ρ : Γ p → GL (Fin N) (OE E)) (h : Γ p) :
    (toL (fun h => ScalarTwistIntegral.scU (IntegralScalarTwist.cOE E κ hm hn h)⁻¹ (ρ h)) h).val =
      (((κ h)⁻¹ : (Qp p)ˣ) : Qp p) • (toL ρ h).val := by
  rw [ScalarTwistBase.toL_scalarTwist (fun h => (IntegralScalarTwist.cOE E κ hm hn h)⁻¹), IntegralScalarTwist.coe_cOE_inv]

theorem coe_unE_eq_mul_inv_pow {N : ℕ} (hm : ∀ h, ((κ h : (Qp p)ˣ) : Qp p) ∈ E) (hn : ∀ h, ‖((κ h : (Qp p)ˣ) : Qp p)‖ = 1)
    (η : ℕ → Γ p → (OE E)ˣ) {i : ℕ} (hi : i ≤ N) (h : Γ p) :
    (((unE N (IntegralScalarTwist.cOE E κ hm hn) η i h : (OE E)ˣ) : OE E) : Qp p) =
      (((η i h : (OE E)ˣ) : OE E) : Qp p) * ((((κ h)⁻¹ : (Qp p)ˣ) : Qp p)) ^ i := by
  simp only [unE, hi, if_true, Units.val_mul, Units.val_pow_eq_pow_val, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
    IntegralScalarTwist.coe_cOE_inv]

theorem ok_twist {S : WeightChangeStepData p n₀ m} {H : Subgroup (Γ p)} {C : Fin n₀ → LRep p m} {c : ℕ} {u : Qp p}
    (hS : S.Ok H C c) (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (hκ1 : ∀ g, ‖((κ g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) :
    (S.tw κ u).Ok H C c := by
  have hn : ∀ g, ‖((κ g : (Qp p)ˣ) : Qp p)‖ = 1 := fun g => TupleTwistSwap.norm_one' (hκ1 g)
  have hκ' := IntegralCrystallineCharacter.chrB_inv_weight_zero hκ hn
  have hκH := IntegralCrystallineCharacter.chrB_restrict hκ hS.op
  have ePt : ∀ k g, ((S.tw κ u).pt C k g).val = ((κ g : (Qp p)ˣ) : Qp p) • (S.pt C k g).val := fun k g => by
    rw [TupleTwistSwap.pt_tw, TupleTwistSwap.sumCharTensor_tw]; rfl
  have ePt' : ∀ k g, (S.pt C k g).val = (((κ g)⁻¹ : (Qp p)ˣ) : Qp p) • ((S.tw κ u).pt C k g).val := fun k g => by
    rw [ePt, smul_smul, Units.inv_mul, one_smul]
  have hpc : ∀ (E : PadicCoeffField p) (hm : ∀ h, ((κ h : (Qp p)ˣ) : Qp p) ∈ E) h,
      (p : OE E) ∣ ((((IntegralScalarTwist.cOE E κ hm hn h)⁻¹ : (OE E)ˣ) : OE E) - 1) := fun E hm h => IntegralScalarTwist.p_dvd (by
    change ‖(((κ h)⁻¹ : (Qp p)ˣ) : Qp p) - 1‖ ≤ _
    refine (TupleTwistSwap.inv_near (hκ1 h)).trans ?_
    rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) TupleTwistSwap.p_lt.le)
  obtain ⟨E₁, fd₁, hE₁⟩ := IntegralCrystallineCharacter.fld_chr hκ.1.1
  refine ⟨hS.op, hS.emb, hS.cong, hS.inv, hS.repC, fun a => ⟨ScalarTwistIntegral.rep_tw (hS.repχ a).1 hκH.1.1 (IntegralCrystallineCharacter.ch1_mul _ κ),
    ScalarTwistIntegral.int_tw (hS.repχ a).2 (fun g _ => (hn g).le) (IntegralCrystallineCharacter.ch1_mul _ κ)⟩, hS.th, fun i hi => ?_, hS.pole, hS.box,
    fun hm1 k hk f hf a b hab => ?_, ?_, ?_,
    fun k hk H' hH' ho f hf => ?_⟩
  · show IsIntegralCrystallineCharacter H (fun h => S.η i h * κ h ^ i) (∏ l : Fin (n₀ * m), if l.val < i then S.β l * u else 1) (S.ew i)
    rw [TupleTwistSwap.prod_tw _ _ hi]
    exact IntegralCrystallineCharacter.chrB_mul_pow_weight_zero (hS.et i hi) hκH i
  · rw [TupleTwistSwap.bet_twist, TupleTwistSwap.bet_twist, mul_pow, mul_pow]
    intro h
    refine hS.gen hm1 k hk f hf a b hab (mul_right_cancel₀ (pow_ne_zero f hκ.2.2.1) ?_)
    rw [h]; ring
  · obtain ⟨E₀, fd₀, hb⟩ := hS.base
    refine ⟨E₀ ⊔ E₁, inferInstance, fun k hk H' hH' ho E _ ρ η hE hBig hρ hη hη1 hp hchi => ?_⟩
    have hm : ∀ h, ((κ h : (Qp p)ˣ) : Qp p) ∈ E := fun h => hE ((le_sup_right : E₁ ≤ E₀ ⊔ E₁) (hE₁ h))
    set cc := IntegralScalarTwist.cOE E κ hm hn
    have hB := hb k hk H' hH' ho E (fun h => ScalarTwistIntegral.scU (cc h)⁻¹ (ρ h)) (unE (n₀ * m) cc η)
      ((le_sup_left : E₀ ≤ E₀ ⊔ E₁).trans hE) hBig (fun h hh => Units.ext (by
        rw [toL_scalarTwist_inv hm hn, hρ h hh, ePt']))
      (fun i hi h hh => by rw [coe_unE_eq_mul_inv_pow hm hn η hi, hη i hi h hh, TupleTwistSwap.eta_tw, Units.val_inv_eq_inv_val, Units.val_mul,
        Units.val_pow_eq_pow_val, mul_assoc,
        ← mul_pow, mul_inv_cancel₀ (Units.ne_zero _), one_pow, mul_one])
      (fun i hi => by funext h; simp only [unE, not_le.2 hi, if_false]; exact congrFun (hη1 i hi) h)
      (fun h hh => IntegralScalarTwist.dvd_tw (cc h) (hpc E hm h) (ρ h) (hp h hh)) hchi
    have := ScalarTwistBase.baseOK_scalar_twist hκ cc (fun h => rfl) (fun h hh => by
      rw [IntegralScalarTwist.scalarTwist_scalarTwist_inv]; exact hp h hh) hB
    have eρ : (fun h => ScalarTwistIntegral.scU (cc h) (ScalarTwistIntegral.scU (cc h)⁻¹ (ρ h))) = ρ := funext fun h => IntegralScalarTwist.scalarTwist_scalarTwist_inv _ _
    rw [eρ, twE_unE] at this
    exact this
  · obtain ⟨E₀, fd₀, hb⟩ := hS.curveCondition
    refine ⟨E₀ ⊔ E₁, inferInstance, fun k H' hH' ho E _ ρ η hE hBig hρ hη hnear hchi => ?_⟩
    have hm : ∀ h, ((κ h : (Qp p)ˣ) : Qp p) ∈ E := fun h => hE ((le_sup_right : E₁ ≤ E₀ ⊔ E₁) (hE₁ h))
    set cc := IntegralScalarTwist.cOE E κ hm hn
    obtain ⟨h1, h2⟩ := hb k H' hH' ho E (fun h => ScalarTwistIntegral.scU (cc h)⁻¹ (ρ h)) (unE (n₀ * m) cc η)
      ((le_sup_left : E₀ ≤ E₀ ⊔ E₁).trans hE) hBig (fun h hh => Units.ext (by
        rw [toL_scalarTwist_inv hm hn, hρ h hh, ePt']))
      (fun i hi h hh => by rw [coe_unE_eq_mul_inv_pow hm hn η hi, hη i hi h hh, TupleTwistSwap.eta_tw, Units.val_inv_eq_inv_val, Units.val_mul,
        Units.val_pow_eq_pow_val, mul_assoc,
        ← mul_pow, mul_inv_cancel₀ (Units.ne_zero _), one_pow, mul_one])
      (fun h hh a b => IntegralScalarTwist.near_tw (hκ1 h) (by rw [← ePt]; exact hnear h hh a b)) hchi
    refine ⟨fun i hi hi' => by rw [wdg_eq_scalar_untwist cc ρ η hi']; exact h1 i hi hi', fun δ hδ => ?_⟩
    refine HodgeTateWeightTwist.isTauDeRham_tw hκ (fun h => ?_) (h2 δ hδ)
    rw [toL_scalarTwist_inv hm hn, smul_smul, Units.mul_inv, one_smul]
  · have := AdmissibleOrderTwist.admO_twist hf hκ hκ' (ePt k) (ePt' k) (hS.adm k hk H' hH' ho f hf)
    convert this using 2 with l
    rw [TupleTwistSwap.bet_twist, mul_pow]

end
end SemistableCompatibility.UnramifiedScalarTwist
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.TwistedPointRelations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} {κ : Γ p → (Qp p)ˣ} {u : Qp p}

theorem rel_rev {n : ℕ} {H : Subgroup (Γ p)} (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (ho : IsOpen (H : Set (Γ p)))
    {χ : Fin n → Γ p → (Qp p)ˣ} (hc : Crys H (dgL χ)) : Rel (dgL fun a g => χ a g * κ g) (dgL χ) := by
  obtain ⟨a, ha⟩ := ConjugationStepCharacters.chr_of (local_admissibility_laws p) (((local_admissibility_laws p).diag n H χ ho).1.1 hc)
  have hκc := (IntegralCrystallineCharacter.chrB_restrict hκ ho).1
  refine PhiModuleTheory.P.same p n H H _ χ a (fun l => ⟨HodgeTateWeightTwist.crystalline_character_mul (ha l).1 hκc, fun γ => ?_⟩) ha
  have := (ConjugationStepCharacters.chr_mul (local_admissibility_laws p) (ha l).1 hκc (γ := γ)).2 ((ha l).2 γ) (HodgeTateWeightTwist.ht0 hκ ho γ)
  simpa using this

theorem pts_tw {N : ℕ} {H : Subgroup (Γ p)} {J : Matrix (Fin N) (Fin N) ℤ} {x x' : LRep p N}
    (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (hκ' : IsIntegralCrystallineCharacter ⊤ (fun g => (κ g)⁻¹) u⁻¹ fun _ => 0)
    (hn : ∀ g, ‖((κ g : (Qp p)ˣ) : Qp p)‖ = 1)
    (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val)
    (h : SSt H x ∧ IsIntegralRepOn H x ∧ TyL J H x ∧ ∀ H'' ≤ H, IsOpen (H'' : Set (Γ p)) → IsWeilDeligneGeneric H'' x) :
    SSt H x' ∧ IsIntegralRepOn H x' ∧ TyL J H x' ∧ ∀ H'' ≤ H, IsOpen (H'' : Set (Γ p)) → IsWeilDeligneGeneric H'' x' := by
  have e' : ∀ g, (x g).val = (((κ g)⁻¹ : (Qp p)ˣ) : Qp p) • (x' g).val := fun g => by
    rw [e, smul_smul, Units.inv_mul, one_smul]
  exact ⟨AdmissibleOrderTwist.semistable_twist_weight_zero hκ e h.1, ScalarTwistIntegral.int_tw h.2.1 (fun g _ => (hn g).le) e, AdmissibleOrderTwist.tyL_twist_weight_zero hκ e h.2.2.1,
    fun H'' hle ho => AdmissibleOrderTwist.genL_twist_weight_zero ho hκ' e' (h.2.2.2 H'' hle ho)⟩

theorem twU_holds₂ : T.TwU p (n₀ := n₀) (m := m) := by
  intro H' C J χ' χ c Ks cls S κ u hκ hκ1 hSSt hInt hTy hY
  obtain ⟨ho, hP, hIsB, hHT, hR0, hR1, hr0, hr1, hCr, hGD, hPts⟩ := hY
  have hn : ∀ g, ‖((κ g : (Qp p)ˣ) : Qp p)‖ = 1 := fun g => TupleTwistSwap.norm_one' (hκ1 g)
  have hκ' := IntegralCrystallineCharacter.chrB_inv_weight_zero hκ hn
  have hκ'' : IsIntegralCrystallineCharacter ⊤ (fun g => ((κ g)⁻¹)⁻¹) u⁻¹⁻¹ fun _ => 0 := by simpa using hκ
  have hu : u ≠ 0 := hκ.2.2.1
  have e : ∀ k s g, (((S k).tw κ u).pt (fun _ => C) s g).val = ((κ g : (Qp p)ˣ) : Qp p) • ((S k).pt (fun _ => C) s g).val :=
    fun k s g => by rw [TupleTwistSwap.pt_tw, TupleTwistSwap.sumCharTensor_tw]; rfl
  have eR : ∀ k s g, ((S k).pt (fun _ => C) s g).val =
      (((κ g)⁻¹ : (Qp p)ˣ) : Qp p) • (((S k).tw κ u).pt (fun _ => C) s g).val := fun k s g => by
    rw [e, smul_smul, Units.inv_mul, one_smul]
  have eP : ∀ k s, ((S k).tw κ u).pt (fun _ => C) s = sumCharTensor (fun a h => (S k).chi s a h * κ h) fun _ => C :=
    fun k s => TupleTwistSwap.pt_tw _ _ _ _ _
  refine ⟨ho, ⟨hP.pos, fun k => UnramifiedScalarTwist.ok_twist (hP.ok k) hκ hκ1, hP.part, fun k k' hk a h hh => ?_,
    fun k hk H'' hle ho'' f hf α hα => ?_, fun k k' hk f hf => ?_⟩, hIsB, fun k δ => ⟨?_, ?_⟩, fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k s hs => ?_, fun k => ⟨?_, ?_⟩, fun k P hPm => ?_⟩
  · show (S k').χ a h * κ h = _
    rw [TupleTwistSwap.chi_tw, hP.mid k k' hk a h hh]
  · have hx := AdmissibleOrderTwist.admO_twist hf hκ' hκ'' (eR k 0) (fun g => by rw [inv_inv, ← e]) hα
    have := TupleTwistSwap.swap_scale (pow_ne_zero f hu) (hP.admissibleOrderMovesToFirstStep k hk H'' hle ho'' f hf _ hx)
    convert this using 1
    · funext l; rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, mul_one]
    · funext l; rw [TupleTwistSwap.bet_twist, mul_pow]
  · have := TupleTwistSwap.swap_scale (pow_ne_zero f hu) (hP.swp k k' hk f hf)
    convert this using 1 <;> funext l <;> rw [TupleTwistSwap.bet_twist, mul_pow]
  · have h0 := (hPts k _ (Set.mem_insert _ _)).1
    exact HodgeTateWeightTwist.ht_tw hκ ho (e k 0) (RestrictedTypeWeight.isHodgeTateLocal_of_semistable (local_admissibility_laws p) (SemistableCompatibility.A.lawN p) h0) (hHT k δ).1
  · have h1 := (hPts k _ (Set.mem_insert_of_mem _ rfl)).1
    exact HodgeTateWeightTwist.ht_tw hκ ho (e k 1) (RestrictedTypeWeight.isHodgeTateLocal_of_semistable (local_admissibility_laws p) (SemistableCompatibility.A.lawN p) h1) (hHT k δ).2
  · rw [eP]
    exact (hR0 k hk).trans (HodgeTateWeightTwist.relN_sumCharTensor hSSt hInt hTy (HodgeTateWeightTwist.rel_diagonal_twist hκ ho (hCr k 0 (by norm_num))))
  · rw [eP]
    exact (HodgeTateWeightTwist.relN_sumCharTensor hSSt hInt hTy (rel_rev hκ ho (hCr k 1 le_rfl))).trans (hR1 k hk)
  · rw [TupleTwistSwap.chi_tw]
    exact (hr0 k hk).trans (HodgeTateWeightTwist.rel_diagonal_twist hκ ho (hCr k 0 (by norm_num)))
  · rw [TupleTwistSwap.chi_tw]
    exact (rel_rev hκ ho (hCr k 1 le_rfl)).trans (hr1 k hk)
  · rw [TupleTwistSwap.chi_tw]
    exact HodgeTateWeightTwist.crystalline_diagonal_twist hκ ho (hCr k s hs)
  · rw [TupleTwistSwap.chi_tw]
    exact HodgeTateWeightTwist.genData_tw hκ ho (hGD k).1
  · rw [TupleTwistSwap.chi_tw]
    exact HodgeTateWeightTwist.genData_tw hκ ho (hGD k).2
  · rcases hPm with rfl | hPm
    · exact pts_tw hκ hκ' hn (e k 0) (hPts k _ (Set.mem_insert _ _))
    · rw [Set.mem_singleton_iff] at hPm
      subst hPm
      exact pts_tw hκ hκ' hn (e k 1) (hPts k _ (Set.mem_insert_of_mem _ rfl))

end
end SemistableCompatibility.TwistedPointRelations

theorem SemistableCompatibility.twU {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} : SemistableCompatibility.T.TwU p (n₀ := n₀) (m := m) := SemistableCompatibility.TwistedPointRelations.twU_holds₂
end
section

namespace SemistableCompatibility.BlockY
theorem tanAtS : T.TanAtS := tanAtS_of BlockC.boxSLaw
theorem atPWS_of_localDataAtPlaceWithRelations (hY : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), T.LocalDataAtPlaceWithRelations p (n₀ := n₀) (m := m)) : T.SemistableLocalConditionsAtP :=
  atPW_semistable_of_localData hY BlockC.famSt tanAtS (fun p _ => genericEigenvalueElement_holds₂ p) Main0.locS (fun _ _ _ _ => twU) (fun _ _ => farK) genClOf
end SemistableCompatibility.BlockY
end
section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SemistableCompatibility.BlockY
theorem localDataAtPlaceWithRelations_of' (p : ℕ) [Fact p.Prime] (n₀ m : ℕ) (hTB : T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) :
    T.LocalDataAtPlaceWithRelations p (n₀ := n₀) (m := m) :=
  localDataAtPlaceWithRelations_of p n₀ m (by first | exact chrL_holds | exact chrL_holds p) Main0.locS (A.realN p) (by first | exact D.goodChainC | exact D.goodChainC p) hTB
    (tupCrv p) (tupAdm p) (baseCj p) (admConj p) tupSwp swpOrd (genTup p) genDat (PhiModuleTheory.P.same p)
    (by first | exact PhiModuleTheory.P.crystalline_character_sums_potentially_connected | exact PhiModuleTheory.P.crystalline_character_sums_potentially_connected p) (by first | exact stepProperties_holds | exact stepProperties_holds p) (by first | exact stepSwaps_holds | exact stepSwaps_holds p) (by first | exact ptT | exact ptT p)
    (by first | exact relT | exact relT p) (by first | exact genT | exact genT p)
theorem atPWS_of_tupleTensorBasePointSingle (hTB : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) : T.SemistableLocalConditionsAtP :=
  atPWS_of_localDataAtPlaceWithRelations fun p _ n₀ m => localDataAtPlaceWithRelations_of' p n₀ m (hTB p n₀ m)
end SemistableCompatibility.BlockY
end
section

open scoped Matrix Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink EichlerShimuraIwahori

noncomputable section
namespace SemistableCompatibility.RowOrderAssembly

theorem assembleR (hY : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), SemistableCompatibility.T.LocalPlaceDataWithRows p (n₀ := n₀) (m := m))
    (hF : SemistableCompatibility.T.FamSt) (hT : SemistableCompatibility.T.TanAtS) (hG : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.GenericEigenvalueElement p) (hL : SemistableCompatibility.T.SemistableLocalLaws)
    (hTw : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), SemistableCompatibility.T.TwU p (n₀ := n₀) (m := m))
    (hFar : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.UnramifiedCharLargePrimeDegree p) (hGen : GenericClauseScalars.GenClOf) : SemistableCompatibility.T.SemistableConditionsWithRows := by
  intro l n₀ m _ ι K μ μ' R R' lo hi P₀ hP₀ hlP₀ h1 fdK repR repR' drR drR' pure base box
  have := fdK
  obtain ⟨T, hT1, hT2, hT3⟩ := PlacesOverPrimeRepresentatives.places (Fact.out : l.Prime) K fdK
  have hj : ∀ w : T, ∃ j : Qb →+* Ql l, Ind j w.1 := fun w => exists_ind (hT1 _ w.2).1 (hT1 _ w.2).2
  choose j hj using hj
  have s1 := fun w : T => DecompositionGroupTupleTwist.stage1 (n₀ := n₀) (m := m) base K (hj w)
  choose H₁ C J G χ χ' o₁ le₁ gC t' t rR rR' using s1
  have yb := fun w : T => hY l n₀ m (H₁ w) (C w) (J w) (G w) (gC w)
  choose β rT hβ using yb
  obtain ⟨P₂, hP₂T, hP₂⟩ := hT3 P₀ hP₀ hlP₀
  let w₂ : T := ⟨P₂, hP₂T⟩
  let row := RowTypeRankChoice.pick K T β w₂
  have rowS : ∀ (w : T) {P : Ideal Zb}, Same K w.1 P → row P = β w := fun w _ h => RowTypeRankChoice.pick_same hT2 β w₂ h
  let Ks := 1 + ∑ w : T, Nat.card (Γ l ⧸ H₁ w)
  have hcard : ∀ w, Nat.card (Γ l ⧸ H₁ w) ≤ Ks := fun w => by
    have := Finset.single_le_sum (f := fun w : T => Nat.card (Γ l ⧸ H₁ w)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ w)
    simp only [Ks]; omega
  have hKs : 0 < Ks := by simp only [Ks]; omega
  choose cls hc1 hc2 using fun w => EmbeddingClassesFinite.cls_ex (o₁ w) Ks (hcard w)
  have ne : Nonempty T := ⟨w₂⟩
  have hlh : lo ≤ hi := by
    obtain ⟨w⟩ := ne
    have hh := (drR' w.1 (hT1 _ w.2).1 (hT1 _ w.2).2).2 (j w) (hj w)
    have card := hh.2.card ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ hh.1)
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [card]; omega)
    exact (fun z => le_trans z.1 z.2) (box (j w) x (Multiset.mem_add.2 (Or.inr hx)))
  refine ⟨row, RowTypeRankChoice.pick_inv K T β w₂, ⟨Ks, fun c => ?_⟩, ?_⟩
  swap
  · intro j₀ k J' hj₀ hKk fdk hty
    have := fdk
    rw [rowS w₂ hP₂]
    obtain ⟨H', S, -, yo, -⟩ := hβ w₂ (χ' w₂) (χ w₂) 0 Ks (cls w₂) hKs (t' w₂) (t w₂) (hc1 w₂) (hc2 w₂)
    obtain ⟨H, oH, hH⟩ := RowTypeRankChoice.exists_open_tyL_kronecker hKs yo (rR w₂)
    exact RowTypeRankChoice.rowTy_rk (rT w₂)
      (MonodromyRankConjugation.rk_move hKk repR.1 (hT1 _ hP₂T).1 (hj w₂) hj₀ hP₂ oH hH hty)
  have y2 : ∀ w, ∃ H' S, H' ≤ H₁ w ∧ SemistableCompatibility.LocalWeightChangeConclusion H' (C w) (fun _ => C w) (J w) (χ' w) (χ w) c Ks (cls w) S ∧
      SemistableCompatibility.RowAt (β w) S := fun w => hβ w (χ' w) (χ w) c Ks (cls w) hKs (t' w) (t w) (hc1 w) (hc2 w)
  choose H' S le' yo ra using y2
  have pts : ∀ i : T × Fin Ks × Fin 2, IsRepL (H' i.1) ((S i.1 i.2.1).pt (fun _ => C i.1) i.2.2.val) := by
    rintro ⟨w, k, e⟩
    have pr := (yo w).2.2.2.2.2.2.2.2.2.2 k
    fin_cases e
    · exact (pr _ (Set.mem_insert _ _)).1.1
    · exact (pr _ (Set.mem_insert_of_mem _ rfl)).1.1
  obtain ⟨E₁, fdE, hE⟩ := FixedFieldOpenSubgroup.fld_ex (fun i : T × Fin Ks × Fin 2 => H' i.1)
    (fun i => (S i.1 i.2.1).pt (fun _ => C i.1) i.2.2.val) pts
  obtain ⟨κ, u, hκ1, hκ2, hκ3, hκ4⟩ := hFar l ((n₀ * m) ^ 2 * Module.finrank ℚ_[l] E₁)
  have yo2 : ∀ w, SemistableCompatibility.LocalWeightChangeConclusion (H' w) (C w) (fun _ => C w) (J w) (χ' w) (χ w) c Ks (cls w) fun k => (S w k).tw κ u :=
    fun w => by
      have g := CrystallineRestrictionMonotone.goodC_restrict_openSubgroup (gC w) (le' w) (yo w).1
      exact hTw l n₀ m (H' w) (C w) (J w) (χ' w) (χ w) c Ks (cls w) (S w) κ u hκ1 hκ2 g.1 g.2.1 g.2.2.1 (yo w)
  have s2 := fun w : T => LocalOutputExistence.stage2 hL (hj w) (hT1 _ w.2).1 (hT1 _ w.2).2 drR drR'
    (pure w.1 (j w) (hT1 _ w.2).1 (hT1 _ w.2).2 (hj w)) ((le' w).trans (le₁ w)) ⟨rR w, rR' w⟩ (yo2 w)
  choose X ok using s2
  obtain ⟨fam1, fam2, Ncl⟩ := GlobalisationOfLocalData.semistableBox_and_tangentDim hF hT fdK repR repR' drR' box hlh (fun w : T => w.1) j hj _ ok
  let k0 : Fin Ks := ⟨0, hKs⟩
  let χu : T → Fin (Ks + 1) → Fin n₀ → Γ l → (Qp l)ˣ := fun w s =>
    Fin.cases ((S w k0).chi 0) (fun k => (S w k).chi 1) s
  have tw : ∀ w (k : Fin Ks) (e : ℕ), ∀ h ∈ H' w, ((S w k).tw κ u).pt (fun _ => C w) e h =
      GenericClauseScalars.scU (κ h) * (S w k).pt (fun _ => C w) e h := fun w k e h _ =>
    DecompositionGroupTupleTwist.sumCharTensor_tw _ κ fun a => by
      simp only [SemistableCompatibility.WeightChangeStepData.chi, SemistableCompatibility.WeightChangeStepData.tw]; rw [mul_comm (κ h), mul_assoc, mul_assoc, mul_comm (κ h)]
  have n0 : 0 < n₀ := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have gen := hGen l n₀ m T (fun w : T => w.1) j Ks X H' C χu κ u E₁ n0 (hG l)
    (fun w => ⟨hj w, (hT1 _ w.2).1, (yo w).1⟩)
    (fun w s => Fin.cases ((yo w).2.2.2.2.2.2.2.2.2.1 k0).1 (fun k => ((yo w).2.2.2.2.2.2.2.2.2.1 k).2) s)
    (fun w s => Fin.cases (fun h hh => ((ok w).2.1.1 k0 rfl h hh).trans (tw w k0 0 h hh))
      (fun k h hh => ((ok w).2.1.2 k h hh).trans (tw w k 1 h hh)) s)
    fdE (fun w s => Fin.cases (fun h hh a b => hE ⟨w, k0, 0⟩ h hh a b) (fun k h hh a b => hE ⟨w, k, 1⟩ h hh a b) s)
    hκ1 hκ3 hκ4
  exact ⟨T, inferInstance, fun w => w.1, j, H', fun w _ => C w, fun w k => (S w k).tw κ u, X,
    fun w => ⟨(hT1 _ w.2).1, hj w, (ok w).1.2.1, (ok w).1.2.2⟩,
    fun w => (rowS w (Same.refl K w.1)).symm ▸ RowOrderTwist.rowAt_tw (ra w) κ hκ1.2.2.1, fun P' hm hl => PlacesOverPrimeRepresentatives.uniq hT2 (hT3 P' hm hl),
    fun w => (ok w).2.1, fun w δ => (ok w).2.2.1 δ, fam1, fam2, Ncl, gen⟩

end SemistableCompatibility.RowOrderAssembly

namespace SemistableCompatibility.BlockY
theorem _root_.SemistableCompatibility.atPWRS_of_localPlaceDataWithRows (hY : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), T.LocalPlaceDataWithRows p (n₀ := n₀) (m := m)) :
    T.SemistableConditionsWithRows :=
  RowOrderAssembly.assembleR hY BlockC.famSt tanAtS (fun p _ => genericEigenvalueElement_holds₂ p) Main0.locS (fun _ _ _ _ => twU) (fun _ _ => farK)
    genClOf
end SemistableCompatibility.BlockY
end
end
