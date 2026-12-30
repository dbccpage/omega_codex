import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.WeightBounds
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CharacterHodgeTateWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.DecompositionGroupTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.BlockSums
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ConjugatePartition
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility
namespace BlockSwapPaths
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem swapPath_of_ordMono_blocks {n₀ m : ℕ} (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (b : Fin n₀ → Qp p)
    (o o' : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (f : ℕ) (hf : 0 < f) (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (hb : ∀ x, b x ≠ 0) (hβ : ∀ j, β (blk j) ≠ 0)
    (hG : IsGenericFrobeniusValues b β) (ho : OrdMono o) (ho' : OrdMono o') :
    SwapPath ((p : Qp p) ^ f) (fun l => (b (o l).1 * γ (o l).2) ^ f) fun l => (b (o' l).1 * γ (o' l).2) ^ f := by
  set lam : Fin (n₀ * m) → Qp p := fun l => (b (o l).1 * γ (o l).2) ^ f with hlam
  have hlamf : ∀ x, lam x = (b (o x).1 * (β (blk (o x).2) * (p : Qp p) ^ lev (o x).2)) ^ f :=
    fun x => by simp only [hlam, hγ]
  have hrat : ∀ x y (k0 : ℤ), lam x = (p : Qp p) ^ ((f : ℤ) * k0) * lam y → (o x).1 = (o y).1 ∧
      blk (o x).2 = blk (o y).2 ∧ (lev (o x).2 : ℤ) = k0 + lev (o y).2 := fun x y k0 h => by
    rw [hlamf, hlamf] at h
    exact EigenvalueProductRelation.lam_rel hG hb hf (hβ _) (hβ _) h
  have hinjl : Function.Injective lam := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := hrat x y 0 (by rw [mul_zero, zpow_zero, one_mul]; exact h)
    have h4 : (o x).2 = (o y).2 := by
      rcases lt_trichotomy (o x).2 (o y).2 with h5 | h5 | h5
      · have := hlev _ _ h2 h5; omega
      · exact h5
      · have := hlev _ _ h2.symm h5; omega
    exact o.injective (Prod.ext h1 h4)
  let R : Fin (n₀ * m) → Fin (n₀ * m) → Prop := fun x y => (o x).1 = (o y).1 ∧ (o x).2 < (o y).2
  have hq : ∀ x y, lam x = (p : Qp p) ^ f * lam y → R y x := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := hrat x y 1 (by rw [mul_one, zpow_natCast]; exact h)
    refine ⟨h1.symm, ?_⟩
    rcases lt_trichotomy (o y).2 (o x).2 with h5 | h5 | h5
    · exact h5
    · rw [h5] at h3; omega
    · have := hlev _ _ h2 h5; omega
  have key := linExt (n₀ * m) R ((p : Qp p) ^ f) lam 1 (o'.trans o.symm)
    (fun x y hxy h => by
      have := hinjl h
      subst this
      exact lt_irrefl _ hxy.2)
    (fun x y hne hxy hyx => ⟨fun h => hne (hinjl h), fun h => hyx (.single (hq x y h)),
      fun h => hxy (.single (hq y x h))⟩)
    (fun i j h => by simpa using OrderedSwapChains.chain_lt o o ho h)
    (fun i j h => by simpa using OrderedSwapChains.chain_lt o o' ho' h)
    hinjl
  have e1 : lam ∘ ⇑(1 : Equiv.Perm (Fin (n₀ * m))) = fun l => (b (o l).1 * γ (o l).2) ^ f := by
    funext l; simp [hlam]
  have e2 : lam ∘ ⇑(o'.trans o.symm) = fun l => (b (o' l).1 * γ (o' l).2) ^ f := by
    funext l; simp [hlam]
  rw [e1, e2] at key
  exact key

end
end BlockSwapPaths
end SemistableCompatibility

namespace SemistableCompatibility
namespace BlockSwapPaths
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open EichlerShimuraIwahori.LocalCharacterIngredients EichlerShimuraIwahori.StepCharacterWeights

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks}

theorem beta_ne (I : LocalChoiceData H C J G χ' χ c Ks cls) (j : Fin m) : I.β (I.blk j) ≠ 0 := by
  have h := (I.hζ j).2.2.1
  rw [I.γeq j] at h
  exact left_ne_zero_of_mul h

theorem ord_cond (I : LocalChoiceData H C J G χ' χ c Ks cls) (k : Fin Ks) (l l' : Fin (n₀ * m))
    (h1 : (oS I k l).1 = (oS I k l').1) (h2 : I.blk (oS I k l).2 = I.blk (oS I k l').2)
    (h3 : I.lev (oS I k l).2 < I.lev (oS I k l').2) : l < l' := by
  refine (EichlerShimuraIwahori.StepCharacterOrderMonotone.ordMono I k l l' h1).2 ?_
  rcases lt_trichotomy (oS I k l).2 (oS I k l').2 with h5 | h5 | h5
  · exact h5
  · rw [h5] at h3; exact absurd h3 (lt_irrefl _)
  · have := I.mL _ _ h2.symm h5; omega

theorem blk_inj (I : LocalChoiceData H C J G χ' χ c Ks cls) : Function.Injective fun j => (I.blk j, I.lev j) := by
  intro j j' h
  simp only [Prod.mk.injEq] at h
  rcases lt_trichotomy j j' with h5 | h5 | h5
  · have := I.mL _ _ h.1 h5; omega
  · exact h5
  · have := I.mL _ _ h.1.symm h5; omega

theorem chi_zero (I : LocalChoiceData H C J G χ' χ c Ks cls) (k : Fin Ks) : (step I k).chi 0 = chS I k.val := by
  funext x h; simp [WeightChangeStepData.chi, step]

theorem swapPath_of_tupleSwapConnected (hTS : SemistableCompatibility.T.TupleSwapConnected p (n₀ := n₀) (m := m)) (hAC : SemistableCompatibility.T.AdmConj p) (I : LocalChoiceData H C J G χ' χ c Ks cls)
    (k : Fin Ks) {H' : Subgroup (Γ p)} (hle : H' ≤ I.H') (hop : IsOpen (H' : Set (Γ p))) {f : ℕ} (hrd : PeriodModule.RDx H' f)
    {α : Fin (n₀ * m) → Qp p} (hA : IsStableFlagFrobeniusEigenvalues H' f ((step I k).pt (fun _ => C) 0) α) :
    SwapPath ((p : Qp p) ^ f) α fun l => (step I k).twistedFrobeniusEigenvalue 0 l ^ f := by
  have hA' : IsStableFlagFrobeniusEigenvalues H' f (sumCharTensorOrdered (oS I k) (chS I k.val) fun _ => C) α := by
    refine hAC _ f H' _ _ (EichlerShimuraIwahori.CharacterTupleKronecker.pm ((oS I k).trans finProdFinEquiv)) α (fun g _ => ?_) hA
    rw [EichlerShimuraIwahori.CharacterTupleKronecker.sumCharTensorOrdered_conj, WeightChangeStepData.pt, chi_zero]
  have key := hTS I.H' H' f (fun _ => C) (fun _ => I.γ) (fun _ => I.blk) (fun _ => I.lev) (chS I k.val) (bS I k.val)
    (fun x δ => aS I k.val x δ) I.β (oS I k) α hle hop hrd hrd.1.1
    (fun _ => ⟨I.gC.1.1, I.chain H' hle hop f hrd⟩) (fun x => EichlerShimuraIwahori.StepCharacterOrderMonotone.crystallineChar_chS I k.val x) (EichlerShimuraIwahori.StepCharacterOrderMonotone.genB_bS I k)
    (fun _ j => I.γeq j) (fun _ => blk_inj I) (fun l l' h1 h2 h3 => ord_cond I k l l' h1 h2 h3) hA'
  have e : (fun l => (step I k).twistedFrobeniusEigenvalue 0 l ^ f) = fun l => (bS I k.val (oS I k l).1 * I.γ (oS I k l).2) ^ f := by
    funext l; simp [WeightChangeStepData.twistedFrobeniusEigenvalue, step]
  rw [e]; exact key

end
end BlockSwapPaths
end SemistableCompatibility

namespace SemistableCompatibility
namespace BlockSwapPaths
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open EichlerShimuraIwahori.LocalCharacterIngredients EichlerShimuraIwahori.StepCharacterWeights

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks}

theorem swapPath_succ_step (I : LocalChoiceData H C J G χ' χ c Ks cls) (k k' : Fin Ks) (hk : k'.val = k.val + 1) (f : ℕ) (hf : 0 < f) :
    SwapPath ((p : Qp p) ^ f) (fun l => (step I k).twistedFrobeniusEigenvalue 1 l ^ f) fun l => (step I k').twistedFrobeniusEigenvalue 0 l ^ f := by
  have hb : ∀ x, bS I k.val x * I.bθ k x ≠ 0 := fun x =>
    mul_ne_zero (EichlerShimuraIwahori.StepCharacterOrderMonotone.crystallineChar_chS I k.val x).2.2.1 (I.hθ k x).2.2.1
  have key := swapPath_of_ordMono_blocks I.γ I.β I.blk I.lev (fun x => bS I k.val x * I.bθ k x) (oS I k) (oS I k') f hf I.γeq I.mL hb
    (beta_ne I) (EichlerShimuraIwahori.StepCharacterOrderMonotone.genB_bS_mul I k) (EichlerShimuraIwahori.StepCharacterOrderMonotone.ordMono I k) (EichlerShimuraIwahori.StepCharacterOrderMonotone.ordMono I k')
  have e1 : (fun l => (step I k).twistedFrobeniusEigenvalue 1 l ^ f) =
      fun l => (bS I k.val (oS I k l).1 * I.bθ k (oS I k l).1 * I.γ (oS I k l).2) ^ f := by
    funext l; simp only [WeightChangeStepData.twistedFrobeniusEigenvalue, WeightChangeStepData.blk, step, pow_one]; ring
  have e2 : (fun l => (step I k').twistedFrobeniusEigenvalue 0 l ^ f) =
      fun l => (bS I k.val (oS I k' l).1 * I.bθ k (oS I k' l).1 * I.γ (oS I k' l).2) ^ f := by
    funext l; simp only [WeightChangeStepData.twistedFrobeniusEigenvalue, step, pow_zero, mul_one]
    rw [hk]; simp only [bS]; rw [EichlerShimuraIwahori.StepCharacterOrderMonotone.cb_succ_eq_mul]; ring
  rw [e1, e2]; exact key

end
end BlockSwapPaths

theorem stepSwaps_holds {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} : EichlerShimuraIwahori.SwapPointRelationStatements.StepSwaps (p := p) (n₀ := n₀) (m := m) := by
  intro H C J G χ' χ c Ks cls I hTS hAC _
  exact ⟨fun k _ H' hle hop f hrd α hA => BlockSwapPaths.swapPath_of_tupleSwapConnected hTS hAC I k hle hop hrd hA,
    fun k k' hk f hf => BlockSwapPaths.swapPath_succ_step I k k' hk f hf⟩

end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility
namespace TwistingCharacterGenericity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open EichlerShimuraIwahori EichlerShimuraIwahori.ShrunkSubgroupWeightSum EichlerShimuraIwahori.LocalCharacterIngredients EichlerShimuraIwahori.StepCharacterWeights

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

theorem chrB_step_chi (k : Fin Ks) (s : ℕ) (x : Fin n₀) :
    SemistableCompatibility.IsIntegralCrystallineCharacter I.H' ((step I k).chi s x) (bS I k.val x * I.bθ k x ^ s)
      (fun δ => aS I k.val x δ + (s : ℤ) * auxiliaryDerivationDatum cls I.a' I.a k x δ) := by
  have h := CrystallineCharacterProducts.crystallineChar_mul (StepCharacterOrderMonotone.crystallineChar_chS I k.val x) (CrystallineCharacterProducts.crystallineChar_pow (I.hθ k x) I.op s)
  convert h using 1
  · funext δ; rfl

theorem chi_gen (k : Fin Ks) (s : ℕ) (hs : s ≤ 1) : SemistableCompatibility.IsGenericFrobeniusValues (fun x => bS I k.val x * I.bθ k x ^ s) I.β := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl
  · simpa using StepCharacterOrderMonotone.genB_bS I k
  · simpa using StepCharacterOrderMonotone.genB_bS_mul I k

theorem crys_chi (hL : SemistableCompatibility.T.SemistableLocalLaws) (k : Fin Ks) (s : ℕ) : Crys I.H' (dgL ((step I k).chi s)) :=
  DiagonalCrystallineSemistable.crystalline_diagonalRep₂ (hL p).2.2.2.2.1 I.op fun x => (chrB_step_chi I k s x).1

theorem semistable_step_pt (hL : SemistableCompatibility.T.SemistableLocalLaws) (k : Fin Ks) (s : ℕ) : SSt I.H' ((step I k).pt (fun _ => C) s) :=
  DiagonalCrystallineSemistable.sSt_sumCharTensor (hL p).1 (hL p).2.2.2.2.1 I.op (fun x => (chrB_step_chi I k s x).1) I.gC.1

theorem step_weight_multiset (k : Fin Ks) (s : ℕ) (δ : Γ p) :
    Finset.univ.val.map ((step I k).wt s δ) =
      (Finset.univ : Finset (Fin (n₀ * m))).val.map (fun t =>
        (aS I k.val (finProdFinEquiv.symm t).1 δ + (s : ℤ) * auxiliaryDerivationDatum cls I.a' I.a k (finProdFinEquiv.symm t).1 δ) +
          (((finProdFinEquiv.symm t).2.val * G : ℕ) : ℤ)) := by
  refine Eq.trans ?_ (DiagonalHodgeTateBasis.multiset_map_univ_comp_equiv ((oS I k).trans finProdFinEquiv) _)
  congr 1
  funext l
  simp only [WeightChangeStepData.wt, WeightChangeStepData.blk, step, wP, Equiv.trans_apply, Equiv.symm_apply_apply]
  ring

theorem ht_chi (hRN : SemistableCompatibility.T.MonodromyDatumPoints p) (hL : SemistableCompatibility.T.SemistableLocalLaws) (k : Fin Ks) (s : ℕ) (δ : Γ p) :
    HasHT I.H' ((step I k).pt (fun _ => C) s) δ (Finset.univ.val.map ((step I k).wt s δ)) := by
  obtain ⟨wC, hw, hC⟩ := DiagonalHodgeTateBasis.exists_weights_hb_of_goodC hRN I.gC δ
  have hb := DiagonalHodgeTateBasis.hb_sumCharTensor (fun x => chrB_step_chi I k s x) hC
  have h1 := W.HasWeightEigenbasis₂.has hb (semistable_step_pt I hL k s).1
  rw [DiagonalHodgeTateBasis.multiset_map_finProdFinEquiv (fun x => aS I k.val x δ + (s : ℤ) * auxiliaryDerivationDatum cls I.a' I.a k x δ) wC G hw] at h1
  rw [step_weight_multiset I k s δ]
  exact h1

theorem intL_step_pt (k : Fin Ks) (s : ℕ) : IsIntegralRepOn I.H' ((step I k).pt (fun _ => C) s) :=
  DiagonalCrystallineSemistable.integral_sumCharTensor (fun x => (chrB_step_chi I k s x).2.1) I.gC.2.1

theorem tyL_step_pt (hL : SemistableCompatibility.T.SemistableLocalLaws) (k : Fin Ks) (s : ℕ) :
    SemistableCompatibility.TyL (SemistableCompatibility.reindexedKronecker₂ 1 J) I.H' ((step I k).pt (fun _ => C) s) :=
  DiagonalCrystallineSemistable.monodromyType_sumCharTensor (hL p).1 (hL p).2.1 (hL p).2.2.2.2.1 I.op (fun x => (chrB_step_chi I k s x).1) I.gC.2.2.1

theorem genL_step_pt (hL : SemistableCompatibility.T.SemistableLocalLaws) (hGT : SemistableCompatibility.T.TupleGenericOfChainMonodromy p) (k : Fin Ks) (s : ℕ) (hs : s ≤ 1) :
    ∀ H'' ≤ I.H', IsOpen (H'' : Set (Γ p)) → SemistableCompatibility.IsWeilDeligneGeneric H'' ((step I k).pt (fun _ => C) s) :=
  hGT n₀ m I.H' C J G I.γ I.β I.blk I.lev ((step I k).chi s) (fun x => bS I k.val x * I.bθ k x ^ s)
    (fun x δ => aS I k.val x δ + (s : ℤ) * auxiliaryDerivationDatum cls I.a' I.a k x δ) hL I.op I.gC I.chain I.γeq I.mB I.mL
    (fun x => chrB_step_chi I k s x) (chi_gen I k s hs)

end
end TwistingCharacterGenericity

theorem ptT {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} : EichlerShimuraIwahori.SwapPointRelationStatements.PtT (p := p) (n₀ := n₀) (m := m) := by
  intro H C J G χ' χ c Ks cls I hL hRN hGT _ k s hs
  exact ⟨fun δ => TwistingCharacterGenericity.ht_chi I hRN hL k s δ, TwistingCharacterGenericity.crys_chi I hL k s, TwistingCharacterGenericity.semistable_step_pt I hL k s,
    TwistingCharacterGenericity.intL_step_pt I k s, TwistingCharacterGenericity.tyL_step_pt I hL k s, TwistingCharacterGenericity.genL_step_pt I hL hGT k s hs⟩
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace SemistableCompatibility.Z.BlockMatrixWeilDeligne
open SemistableCompatibility PhiModuleTheory.G.BlockSumMatrixProperties PhiModuleTheory.G.BlockSumRepresentation₂ PhiModuleTheory.G.PermutationConjugation PhiModuleTheory.G.EmptyRepresentation PhiModuleTheory.G.BlockMatrixSucc PhiModuleTheory.G.BlockSumInduction

variable {p : ℕ} [Fact p.Prime]

theorem blkM_apply {I : Type} [Fintype I] [DecidableEq I] {N d : ℕ} (e : Fin N ≃ I × Fin d)
    (A : I → Matrix (Fin d) (Fin d) (Qp p)) (s t : Fin N) :
    reindexedBlockDiagonal e A s t = if (e s).1 = (e t).1 then A (e s).1 (e s).2 (e t).2 else 0 := by
  simp only [reindexedBlockDiagonal, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodComm_apply, Matrix.blockDiagonal_apply,
    Prod.fst_swap, Prod.snd_swap]

theorem blkM_eq_submatrix {I : Type} [Fintype I] [DecidableEq I] {N d : ℕ} (e e' : Fin N ≃ I × Fin d)
    (A : I → Matrix (Fin d) (Fin d) (Qp p)) :
    reindexedBlockDiagonal e A = (reindexedBlockDiagonal e' A).submatrix (e.trans e'.symm) (e.trans e'.symm) := by
  ext s t
  simp only [blkM_apply, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem bsum_blkM_castSucc_last {k n₁ d : ℕ} (e₁ : Fin n₁ ≃ Fin k × Fin d) (A : Fin (k + 1) → Matrix (Fin d) (Fin d) (Qp p)) :
    reindexedBlockSum (reindexedBlockDiagonal e₁ fun i => A i.castSucc) (A (Fin.last k)) = reindexedBlockDiagonal (eSucc e₁) A := by
  ext s t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) s <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) t <;>
    simp only [blkM_apply, eSucc_castAdd, eSucc_natAdd, blockSum_castAdd_castAdd, blockSum_castAdd_natAdd, blockSum_natAdd_castAdd, blockSum_natAdd_natAdd,
      Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', if_true, if_false]

theorem wd_blk (hW : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (k : ℕ) :
    ∀ (N d : ℕ) (e : Fin N ≃ Fin k × Fin d) (ρ : Fin k → LRep p d) (τ : LRep p N)
      (R : Fin k → Γ p → Matrix (Fin d) (Fin d) (Qp p)) (Nm : Fin k → Matrix (Fin d) (Fin d) (Qp p)),
      IsBlk (H : Set (Γ p)) e ρ τ → (∀ i, IsWeilDeligneRepOf H (ρ i) (R i) (Nm i)) →
      IsWeilDeligneRepOf H τ (fun g => reindexedBlockDiagonal e fun i => R i g) (reindexedBlockDiagonal e Nm) := by
  induction k with
  | zero =>
    intro N d e ρ τ R Nm _ _
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_prod, zero_mul] at h
    subst h
    exact isWD_fin_zero hH τ _ _
  | succ k ih =>
    intro N d e ρ τ R Nm hb hw
    let e₁ : Fin (k * d) ≃ Fin k × Fin d := finProdFinEquiv.symm
    have h1 := ih (k * d) d e₁ (fun i => ρ i.castSucc) (blkRep e₁ _) (fun i => R i.castSucc) (fun i => Nm i.castSucc)
      (isBlk_blkRep e₁ _ _) (fun i => hw _)
    have h2 := hW.sum _ _ H _ _ _ _ _ _ _
      (isSum_sumRep H (blkRep e₁ fun i : Fin k => ρ i.castSucc) (ρ (Fin.last k))) h1 (hw (Fin.last k))
    have hb' := isBlk_sumRep e₁ ρ _ (isBlk_blkRep e₁ (H : Set (Γ p)) (fun i : Fin k => ρ i.castSucc))
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_prod] at h
    rw [add_mul, one_mul] at h
    subst h
    have hτ : ∀ g ∈ H, τ g = permGL (e.trans (eSucc e₁).symm) *
        sumRep (blkRep e₁ fun i : Fin k => ρ i.castSucc) (ρ (Fin.last k)) g * (permGL (e.trans (eSucc e₁).symm))⁻¹ :=
      fun g hg => by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, permGL_conj]
        ext s t
        rw [Matrix.submatrix_apply, hb g hg s t, hb' g hg]
        simp
    have h3 := hW.conj _ H τ _ _ (permGL (e.trans (eSucc e₁).symm))⁻¹ (SemistableCompatibility.WeilDeligneConjugationInvariance.isWeilDeligne_conj₂ _ hτ h2)
    simp only [inv_inv, permGL_conj] at h3
    have eR : (fun g => reindexedBlockDiagonal e fun i => R i g) = fun g =>
        (reindexedBlockSum (reindexedBlockDiagonal e₁ fun i : Fin k => R i.castSucc g) (R (Fin.last k) g)).submatrix
          (e.trans (eSucc e₁).symm) (e.trans (eSucc e₁).symm) :=
      funext fun g => by rw [bsum_blkM_castSucc_last e₁ (fun i => R i g)]; exact blkM_eq_submatrix e _ _
    have eN : reindexedBlockDiagonal e Nm = (reindexedBlockSum (reindexedBlockDiagonal e₁ fun i : Fin k => Nm i.castSucc) (Nm (Fin.last k))).submatrix
        (e.trans (eSucc e₁).symm) (e.trans (eSucc e₁).symm) := by
      rw [bsum_blkM_castSucc_last e₁ Nm]; exact blkM_eq_submatrix e _ _
    rw [eR, eN]
    exact h3

end SemistableCompatibility.Z.BlockMatrixWeilDeligne
end
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility
namespace RowOrderAtPlace
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open EichlerShimuraIwahori.LocalCharacterIngredients EichlerShimuraIwahori.StepCharacterWeights IteratedMapHeight RowSizePartition

theorem lt_of_transGen {N : ℕ} {R : Fin N → Fin N → Prop} {g : Fin N → ℕ} (h : ∀ x y, R x y → g x < g y) {x y : Fin N}
    (hxy : Relation.TransGen R x y) : g x < g y := by
  induction hxy with
  | single h1 => exact h _ _ h1
  | tail _ h2 ih => exact ih.trans (h _ _ h2)

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks}

theorem rowAt (I : LocalChoiceData H C J G χ' χ c Ks cls) : RowAt (blocks I.blk I.lev n₀) (step I) := by
  intro k _
  have hinj := BlockSwapPaths.blk_inj I
  let B : Fin n₀ → Qp p := fun x => bS I k.val x * I.bθ k x
  have hB : ∀ x, B x ≠ 0 := fun x =>
    mul_ne_zero (EichlerShimuraIwahori.StepCharacterOrderMonotone.crystallineChar_chS I k.val x).2.2.1 (I.hθ k x).2.2.1
  have hG : IsGenericFrobeniusValues B I.β := EichlerShimuraIwahori.StepCharacterOrderMonotone.genB_bS_mul I k
  let lamv : Fin n₀ × Fin m → Qp p := fun q => B q.1 * I.γ q.2
  let o := oS I k
  let o' := sortPairsByHeight I.blk I.lev n₀
  refine ⟨fun l => lamv (o' l), fun f hf => ?_⟩
  have hrat : ∀ (q q' : Fin n₀ × Fin m) (k0 : ℤ), lamv q ^ f = (p : Qp p) ^ ((f : ℤ) * k0) * lamv q' ^ f →
      q.1 = q'.1 ∧ I.blk q.2 = I.blk q'.2 ∧ (I.lev q.2 : ℤ) = k0 + I.lev q'.2 := fun q q' k0 h => by
    have h' : (B q.1 * (I.β (I.blk q.2) * (p : Qp p) ^ I.lev q.2)) ^ f =
        (p : Qp p) ^ ((f : ℤ) * k0) * (B q'.1 * (I.β (I.blk q'.2) * (p : Qp p) ^ I.lev q'.2)) ^ f := by
      rw [← I.γeq, ← I.γeq]; exact h
    exact EigenvalueProductRelation.lam_rel hG hB hf (BlockSwapPaths.beta_ne I _) (BlockSwapPaths.beta_ne I _) h'
  have hq1 : ∀ q q', lamv q ^ f = (p : Qp p) ^ f * lamv q' ^ f →
      q'.1 = q.1 ∧ I.blk q'.2 = I.blk q.2 ∧ I.lev q.2 = I.lev q'.2 + 1 := fun q q' h => by
    have := hrat q q' 1 (by rw [mul_one, zpow_natCast]; exact h)
    exact ⟨this.1.symm, this.2.1.symm, by omega⟩
  refine ⟨?_, fun a b hab hbl h => ?_⟩
  · let lam : Fin (n₀ * m) → Qp p := fun l => lamv (o l) ^ f
    have hinjl : Function.Injective lam := fun x y h => by
      have := hrat (o x) (o y) 0 (by rw [mul_zero, zpow_zero, one_mul]; exact h)
      exact o.injective (Prod.ext this.1 (hinj (by simp only [Prod.mk.injEq]; exact ⟨this.2.1, by omega⟩)))
    let R : Fin (n₀ * m) → Fin (n₀ * m) → Prop := fun x y =>
      (o x).1 = (o y).1 ∧ I.blk (o x).2 = I.blk (o y).2 ∧ I.lev (o y).2 = I.lev (o x).2 + 1
    have hRh : ∀ x y, R x y → ht I.blk I.lev (o x).2 < ht I.blk I.lev (o y).2 := fun x y h => by
      have := ht_succ hinj h.2.1 h.2.2; omega
    have key := linExt (n₀ * m) R ((p : Qp p) ^ f) lam 1 (o'.trans o.symm)
      (fun x y hxy h => by
        have := hinjl h
        subst this
        omega)
      (fun x y hne hxy hyx => ⟨fun h => hne (hinjl h), fun h => hyx (.single (hq1 _ _ h)),
        fun h => hxy (.single (hq1 _ _ h))⟩)
      (fun i j h => by
        have := lt_of_transGen (g := Fin.val) (fun x y h =>
          BlockSwapPaths.ord_cond I k x y h.1 h.2.1 (lt_of_lt_of_eq (Nat.lt_succ_self _) h.2.2.symm)) h
        simpa using this)
      (fun i j h => by
        have h1 := lt_of_transGen hRh h
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, o] at h1
        by_contra h2
        have h3 := ht_srt_monotone (blk := I.blk) (lev := I.lev) n₀ (not_lt.1 h2)
        exact absurd h1 (not_lt.2 h3))
      hinjl
    have e1 : lam ∘ ⇑(1 : Equiv.Perm (Fin (n₀ * m))) = fun l => (step I k).twistedFrobeniusEigenvalue 1 l ^ f := by
      funext l; simp only [Function.comp, Equiv.Perm.coe_one, id, lam, lamv, B, o, WeightChangeStepData.twistedFrobeniusEigenvalue, WeightChangeStepData.blk, step, pow_one]
      ring
    have e2 : lam ∘ ⇑(o'.trans o.symm) = fun l => lamv (o' l) ^ f := by
      funext l; simp [lam, o]
    rw [e1, e2] at key
    exact key
  · have e : ht I.blk I.lev (o' a).2 = ht I.blk I.lev (o' b).2 := congrArg Fin.val hbl
    have h4 := hq1 (o' a) (o' b) h
    have h5 := ht_succ hinj h4.2.1 h4.2.2
    omega

end
end RowOrderAtPlace
end SemistableCompatibility
end
