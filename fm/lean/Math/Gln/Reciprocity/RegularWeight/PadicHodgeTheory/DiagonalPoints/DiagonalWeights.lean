import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.HodgeTateInvariance
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z



namespace PeriodModule
namespace GenericValuesReindexing
variable {p : ℕ} [Fact p.Prime]

theorem isGenericTuple_comp_equiv {M N : ℕ} {v : Fin N → Qp p} (h : IsGenericTuple v) (e : Fin M ≃ Fin N) : IsGenericTuple (v ∘ e) := by
  intro c k j hk hp
  have h2 : ∏ l, v l ^ ((c ∘ e.symm) l * k) = (p : Qp p) ^ j := by
    rw [← hp, ← Equiv.prod_comp e]
    simp
  have := h (c ∘ e.symm) k j hk h2
  funext l
  have := congrFun this (e l)
  simpa using this

theorem isGenericTuple_congr {N : ℕ} {v v' : Fin N → Qp p} (h : IsGenericTuple v) (hv : ∀ l, v' l = v l) : IsGenericTuple v' := by
  have : v' = v := funext hv
  rw [this]; exact h

theorem univ_val_map_comp_equiv {α β γ : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    Finset.univ.val.map (fun a => f (e a)) = Finset.univ.val.map f := by
  have h : (Finset.univ.map e.toEmbedding) = (Finset.univ : Finset β) := Finset.map_univ_equiv e
  rw [← h, Finset.map_val, Multiset.map_map]
  rfl

theorem prod_single {N : ℕ} (v : Fin N → Qp p) (a : Fin N) (f : ℕ) :
    ∏ l, v l ^ ((Pi.single a (1 : ℤ) : Fin N → ℤ) l * (f : ℤ)) = v a ^ f := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem isGenericTuple_pow_ne_zpow_mul {N : ℕ} {v : Fin N → Qp p} (h : IsGenericTuple v) (hv : ∀ l, v l ≠ 0) {f : ℕ} (hf : 0 < f) {a b : Fin N}
    (hab : a ≠ b) (j : ℤ) : v a ^ f ≠ (p : Qp p) ^ (j * f) * v b ^ f := by
  intro hj
  have e0 : ((Pi.single a (1 : ℤ) - Pi.single b 1 : Fin N → ℤ)) ≠ 0 := by
    intro h0
    have := congrFun h0 a
    simp [Pi.single_apply, hab] at this
  apply e0
  apply h _ f (j * f) hf
  have hb : v b ^ f ≠ 0 := pow_ne_zero _ (hv b)
  have split : ∀ l, v l ^ (((Pi.single a (1 : ℤ) - Pi.single b 1 : Fin N → ℤ)) l * (f : ℤ)) =
      v l ^ ((Pi.single a (1 : ℤ) : Fin N → ℤ) l * (f : ℤ)) / v l ^ ((Pi.single b (1 : ℤ) : Fin N → ℤ) l * (f : ℤ)) := by
    intro l
    rw [Pi.sub_apply, sub_mul, zpow_sub₀ (hv l)]
  simp only [split, Finset.prod_div_distrib, prod_single]
  rw [hj, mul_div_assoc, div_self hb, mul_one]

theorem isGenericTuple_pow_ne {N : ℕ} {v : Fin N → Qp p} (h : IsGenericTuple v) (hv : ∀ l, v l ≠ 0) {f : ℕ} (hf : 0 < f) {a b : Fin N}
    (hab : a ≠ b) : v a ^ f ≠ v b ^ f ∧ v a ^ f ≠ (p : Qp p) ^ f * v b ^ f ∧ v b ^ f ≠ (p : Qp p) ^ f * v a ^ f := by
  refine ⟨fun e => isGenericTuple_pow_ne_zpow_mul h hv hf hab 0 (by simpa using e), fun e => isGenericTuple_pow_ne_zpow_mul h hv hf hab 1 (by simpa using e),
    fun e => isGenericTuple_pow_ne_zpow_mul h hv hf (Ne.symm hab) 1 (by simpa using e)⟩

theorem isGenericTuple_pow_injective {N : ℕ} {v : Fin N → Qp p} (h : IsGenericTuple v) (hv : ∀ l, v l ≠ 0) {f : ℕ} (hf : 0 < f) :
    Function.Injective fun l => v l ^ f := by
  intro a b e
  by_contra hab
  exact (isGenericTuple_pow_ne h hv hf hab).1 e
end GenericValuesReindexing
end PeriodModule




namespace PeriodModule
namespace GenericValuesReindexing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def wtA (B : Γ p → Prop) (a' : Γ p → Fin n → ℤ) : Γ p → Fin n → ℤ := fun δ => if B δ then sortIncreasing (a' δ) else sortDecreasing (a' δ)
def wtM (B : Γ p → Prop) (a' a : Γ p → Fin n → ℤ) : Γ p → Fin n → ℤ :=
  fun δ => if B δ then sortIncreasing (a δ) else sortDecreasing (a' δ)
def piecewiseSortedWeights (B : Γ p → Prop) (a : Γ p → Fin n → ℤ) : Γ p → Fin n → ℤ := fun δ => if B δ then sortIncreasing (a δ) else sortDecreasing (a δ)

variable (hS : SortingNoBreak p) {B : Γ p → Prop} {a' a : Γ p → Fin n → ℤ}
  (ha' : ∀ γ, Function.Injective (a' γ)) (ha : ∀ γ, Function.Injective (a γ))
include hS ha'

theorem wtA_mono (δ : Γ p) : (B δ → StrictMono (wtA B a' δ)) ∧ (¬ B δ → StrictAnti (wtA B a' δ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [wtA, if_pos h]; exact (hS.1 n _ (ha' δ)).1
  · simp only [wtA, if_neg h]; exact (hS.1 n _ (ha' δ)).2.1

theorem weight_multiset_eq₂ (δ : Γ p) : Finset.univ.val.map (wtA B a' δ) = Finset.univ.val.map (a' δ) := by
  by_cases h : B δ
  · simp only [wtA, if_pos h]; exact (hS.1 n _ (ha' δ)).2.2.1
  · simp only [wtA, if_neg h]; exact (hS.1 n _ (ha' δ)).2.2.2

include ha

theorem wtM_mono (δ : Γ p) : (B δ → StrictMono (wtM B a' a δ)) ∧ (¬ B δ → StrictAnti (wtM B a' a δ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [wtM, if_pos h]; exact (hS.1 n _ (ha δ)).1
  · simp only [wtM, if_neg h]; exact (hS.1 n _ (ha' δ)).2.1

omit ha' in
theorem piecewiseSortedWeights_strictMono_strictAnti (δ : Γ p) : (B δ → StrictMono (piecewiseSortedWeights B a δ)) ∧ (¬ B δ → StrictAnti (piecewiseSortedWeights B a δ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [piecewiseSortedWeights, if_pos h]; exact (hS.1 n _ (ha δ)).1
  · simp only [piecewiseSortedWeights, if_neg h]; exact (hS.1 n _ (ha δ)).2.1

omit ha' in
theorem piecewiseSortedWeights_multiset_eq (δ : Γ p) : Finset.univ.val.map (piecewiseSortedWeights B a δ) = Finset.univ.val.map (a δ) := by
  by_cases h : B δ
  · simp only [piecewiseSortedWeights, if_pos h]; exact (hS.1 n _ (ha δ)).2.2.1
  · simp only [piecewiseSortedWeights, if_neg h]; exact (hS.1 n _ (ha δ)).2.2.2

omit hS ha' ha in
theorem wtM_sub_A (δ : Γ p) (h : ¬ B δ) (x : Fin n) : wtM B a' a δ x - wtA B a' δ x = 0 := by
  simp [wtM, wtA, h]

omit hS ha' ha in
theorem wtZ_sub_M (δ : Γ p) (h : B δ) (x : Fin n) : piecewiseSortedWeights B a δ x - wtM B a' a δ x = 0 := by
  simp [wtM, piecewiseSortedWeights, h]

omit hS ha' ha in
theorem wt_inv {K : Subgroup (Γ p)} (hB : ∀ δ δ', Classicality.SameFixedFieldEmbedding K δ δ' → (B δ ↔ B δ'))
    (hi' : ∀ δ δ', Classicality.SameFixedFieldEmbedding K δ δ' → a' δ = a' δ') (hi : ∀ δ δ', Classicality.SameFixedFieldEmbedding K δ δ' → a δ = a δ') {δ δ' : Γ p}
    (h : Classicality.SameFixedFieldEmbedding K δ δ') : wtA B a' δ = wtA B a' δ' ∧ wtM B a' a δ = wtM B a' a δ' ∧ piecewiseSortedWeights B a δ = piecewiseSortedWeights B a δ' := by
  simp only [wtA, wtM, piecewiseSortedWeights, hi' δ δ' h, hi δ δ' h]
  by_cases hb : B δ
  · have hb' := (hB δ δ' h).1 hb; simp [hb, hb']
  · have hb' : ¬ B δ' := fun x => hb ((hB δ δ' h).2 x); simp [hb, hb']
end
end GenericValuesReindexing
end PeriodModule




namespace PeriodModule
namespace GenericValuesReindexing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def finMulOneEquivProd (n : ℕ) : Fin (n * 1) ≃ Fin n × Fin 1 := (finCongr (Nat.mul_one n)).trans (Equiv.prodUnique (Fin n) (Fin 1)).symm
def oB (n : ℕ) : Fin (n * 1) ≃ Fin n × Fin 1 :=
  ((finCongr (Nat.mul_one n)).trans Fin.revPerm).trans (Equiv.prodUnique (Fin n) (Fin 1)).symm

theorem oA_fst_eq_cast (l : Fin (n * 1)) : (finMulOneEquivProd n l).1 = Fin.cast (Nat.mul_one n) l := rfl
theorem oB_fst_eq_rev_cast (l : Fin (n * 1)) : (oB n l).1 = Fin.rev (Fin.cast (Nat.mul_one n) l) := rfl

def mkStep (IsB : Γ p → Prop) (o : Fin (n * 1) ≃ Fin n × Fin 1) (χ θ : Fin n → Γ p → (Qp p)ˣ) (b bθ : Fin n → Qp p)
    (wa dθ : Fin n → Γ p → ℤ) (g : ℕ) (L : ℤ) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) : SemistableCompatibility.WeightChangeStepData p n 1 where
  IsB := IsB
  χ := χ
  θ := θ
  bθ := bθ
  dθ := dθ
  ord := o
  β := fun l => b (o l).1
  w := fun δ l => wa (o l).1 δ
  η := fun i h => ∏ l : Fin (n * 1), if l.val < i then χ (o l).1 h else 1
  ew := fun i δ => partialWeightSum (fun l => wa (o l).1 δ) i
  g := g
  kB := fun _ δ => if IsB δ then g else 0
  lo := fun _ => -L
  hi := fun _ => L
  f := f
  T := T
  π := π

section
variable (IsB : Γ p → Prop) (o : Fin (n * 1) ≃ Fin n × Fin 1) (χ θ : Fin n → Γ p → (Qp p)ˣ) (b bθ : Fin n → Qp p)
  (wa dθ : Fin n → Γ p → ℤ) (g : ℕ) (L : ℤ) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p)
theorem mk_blk (l : Fin (n * 1)) : (mkStep IsB o χ θ b bθ wa dθ g L f T π).blk l = (o l).1 := rfl
theorem mk_chi (e : ℕ) (a : Fin n) (h : Γ p) : (mkStep IsB o χ θ b bθ wa dθ g L f T π).chi e a h = χ a h * θ a h ^ e := rfl
theorem mkStep_bet (e : ℕ) (l : Fin (n * 1)) :
    (mkStep IsB o χ θ b bθ wa dθ g L f T π).twistedFrobeniusEigenvalue e l = b (o l).1 * bθ (o l).1 ^ e := rfl
theorem mk_wt (e : ℕ) (δ : Γ p) (l : Fin (n * 1)) :
    (mkStep IsB o χ θ b bθ wa dθ g L f T π).wt e δ l = wa (o l).1 δ + e * dθ (o l).1 δ := rfl
end

theorem mono_A {W : Fin n → ℤ} (h : StrictMono W) : StrictMono fun l : Fin (n * 1) => W (finMulOneEquivProd n l).1 := by
  intro a b hab; apply h; simp only [oA_fst_eq_cast, Fin.lt_def, Fin.coe_cast]; exact hab
theorem anti_A {W : Fin n → ℤ} (h : StrictAnti W) : StrictAnti fun l : Fin (n * 1) => W (finMulOneEquivProd n l).1 := by
  intro a b hab; apply h; simp only [oA_fst_eq_cast, Fin.lt_def, Fin.coe_cast]; exact hab
theorem mono_B {W : Fin n → ℤ} (h : StrictAnti W) : StrictMono fun l : Fin (n * 1) => W (oB n l).1 := by
  intro a b hab; apply h; simp only [oB_fst_eq_rev_cast]; rw [Fin.rev_lt_rev]; simp only [Fin.lt_def, Fin.coe_cast]; exact hab
theorem anti_B {W : Fin n → ℤ} (h : StrictMono W) : StrictAnti fun l : Fin (n * 1) => W (oB n l).1 := by
  intro a b hab; apply h; simp only [oB_fst_eq_rev_cast]; rw [Fin.rev_lt_rev]; simp only [Fin.lt_def, Fin.coe_cast]; exact hab

def fstE (o : Fin (n * 1) ≃ Fin n × Fin 1) : Fin (n * 1) ≃ Fin n := o.trans (Equiv.prodUnique (Fin n) (Fin 1))
theorem fstE_apply (o : Fin (n * 1) ≃ Fin n × Fin 1) (l : Fin (n * 1)) : fstE o l = (o l).1 := rfl

theorem univ_val_map_fst_equiv (o : Fin (n * 1) ≃ Fin n × Fin 1) (W : Fin n → ℤ) :
    Finset.univ.val.map (fun l => W (o l).1) = Finset.univ.val.map W :=
  GenericValuesReindexing.univ_val_map_comp_equiv (fstE o) W
end
end GenericValuesReindexing
end PeriodModule




namespace PeriodModule
namespace GenericValuesReindexing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem sameEmbedding_refl (K : Subgroup (Γ p)) (δ : Γ p) : Classicality.SameFixedFieldEmbedding K δ δ := fun _ _ => rfl
theorem sameEmbedding_symm {K : Subgroup (Γ p)} {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding K δ δ') : Classicality.SameFixedFieldEmbedding K δ' δ :=
  fun a ha => (h a ha).symm
theorem sameEmbedding_trans {K : Subgroup (Γ p)} {a b c : Γ p} (h : Classicality.SameFixedFieldEmbedding K a b) (h' : Classicality.SameFixedFieldEmbedding K b c) : Classicality.SameFixedFieldEmbedding K a c :=
  fun x hx => (h x hx).trans (h' x hx)
theorem sameEmbedding_mono {K K' : Subgroup (Γ p)} (hl : K' ≤ K) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding K' δ δ') : Classicality.SameFixedFieldEmbedding K δ δ' :=
  fun a ha => h a fun g hg => ha g (hl hg)
theorem sameEmbedding_mul_of_mem {K : Subgroup (Γ p)} (δ : Γ p) {s : Γ p} (hs : s ∈ K) : Classicality.SameFixedFieldEmbedding K (δ * s) δ := by
  intro a ha
  show (δ * s) a = δ a
  rw [AlgEquiv.mul_apply, ha s hs]

theorem abs_partialSum_le_sum_abs {m : ℕ} (w : Fin m → ℤ) (i : ℕ) : |partialWeightSum w i| ≤ ∑ l, |w l| := by
  unfold partialWeightSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  split_ifs <;> simp

theorem not_transGen_false {N : ℕ} {a b : Fin N} (h : Relation.TransGen (fun _ _ : Fin N => False) a b) : False := by
  induction h with
  | single h => exact h
  | tail _ h _ => exact h

theorem swapPath_of_isGenericTuple {N : ℕ} {v : Fin N → Qp p} (hg : IsGenericTuple v) (hv : ∀ l, v l ≠ 0) {f : ℕ} (hf : 0 < f)
    (s t : Equiv.Perm (Fin N)) : SemistableCompatibility.SwapPath ((p : Qp p) ^ f) (fun l => v (s l) ^ f) (fun l => v (t l) ^ f) := by
  have := SemistableCompatibility.linExt (p := p) N (fun _ _ => False) ((p : Qp p) ^ f) (fun l => v l ^ f) s t (fun _ _ h => h.elim)
    (fun x y hxy _ _ => GenericValuesReindexing.isGenericTuple_pow_ne hg hv hf hxy) (fun _ _ h => (not_transGen_false h).elim) (fun _ _ h => (not_transGen_false h).elim)
    (GenericValuesReindexing.isGenericTuple_pow_injective hg hv hf)
  exact this

end
end GenericValuesReindexing
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z
open PeriodModule.GenericValuesReindexing

namespace PeriodModule
namespace DiagonalLocalAssembly
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem diagLoc_of (hDeg : ExistsOpenSubgroupTwoEmbeddings p) (hSort : SortingNoBreak p) (hChr : CrystallineCharactersWithWeights p) (hLaw : CharacterProductRestriction p) (hCrE : CrystallineFormsOverFiniteExtension p)
    (hTw : GenericUnramifiedTwists p) (hOk : DiagonalStepGenericFrobenius p) (hAdm : DiagonalAdmissibleOrders p) (hRel : DiagonalPointsRelated p) (hKap : CrystallineCharacterUnitCongruence p) (hKapF : CrystallineFrobeniusCongruence p)
    (hInv : HodgeTateWeightsEmbeddingInvariant p) (hHT : HodgeTateWeightsCharacterSum p) : DiagLoc p := by
  intro n c H χ' χ a' a E₀ _ hH hn hχ' hχ ha'i hai hb' hb
  obtain ⟨H₁, hH₁, hH₁o, δ₀, δ₁, hne⟩ := hDeg H hH
  set B : Γ p → Prop := fun δ => Classicality.SameFixedFieldEmbedding H₁ δ δ₀ with hBdef
  have hBs : ∀ δ δ', Classicality.SameFixedFieldEmbedding H₁ δ δ' → (B δ ↔ B δ') := fun δ δ' h =>
    ⟨fun hb => sameEmbedding_trans (sameEmbedding_symm h) hb, fun hb => sameEmbedding_trans h hb⟩
  have hB0 : B δ₀ := sameEmbedding_refl _ _
  have hB1 : ¬ B δ₁ := fun h => hne (sameEmbedding_symm h)
  have ia' : ∀ δ δ', Classicality.SameFixedFieldEmbedding H₁ δ δ' → a' δ = a' δ' := fun δ δ' h => hInv n H χ' a' hH hχ' δ δ' (sameEmbedding_mono hH₁ h)
  have ia : ∀ δ δ', Classicality.SameFixedFieldEmbedding H₁ δ δ' → a δ = a δ' := fun δ δ' h => hInv n H χ a hH hχ δ δ' (sameEmbedding_mono hH₁ h)
  set W0 := wtA B a' with hW0
  set W1 := wtM B a' a with hW1
  set W2 := piecewiseSortedWeights B a with hW2
  have hWi : ∀ δ δ', Classicality.SameFixedFieldEmbedding H₁ δ δ' → W0 δ = W0 δ' ∧ W1 δ = W1 δ' ∧ W2 δ = W2 δ' :=
    fun δ δ' h => wt_inv hBs ia' ia h
  set D0 : Fin n → Γ p → ℤ := fun x δ => W0 δ x with hD0
  set D1 : Fin n → Γ p → ℤ := fun x δ => W1 δ x - W0 δ x with hD1
  set D2 : Fin n → Γ p → ℤ := fun x δ => W2 δ x - W1 δ x with hD2
  set D : Fin 3 → Fin n → Γ p → ℤ := ![D0, D1, D2] with hD
  set d : Fin (3 * n) → Γ p → ℤ := fun i => D (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 with hd
  have hdi : ∀ i δ, ∀ s ∈ H₁, d i (δ * s) = d i δ := by
    intro i δ s hs
    obtain ⟨e0, e1, e2⟩ := hWi _ _ (sameEmbedding_mul_of_mem δ hs)
    simp only [hd]
    generalize finProdFinEquiv.symm i = q
    obtain ⟨j, x⟩ := q
    fin_cases j <;> simp [hD, hD0, hD1, hD2, e0, e1, e2]
  obtain ⟨H', f, T, π, θ, bθ, hH'1, hEmb, hθ⟩ := hChr c (3 * n) H₁ d hH₁o hdi
  have hH'o : IsOpen (H' : Set (Γ p)) := hEmb.op
  have hf : RDx H' f := hEmb.rd
  set th : Fin 3 → Fin n → Γ p → (Qp p)ˣ := fun j x => θ (finProdFinEquiv (j, x)) with hth_def
  set bt : Fin 3 → Fin n → Qp p := fun j x => bθ (finProdFinEquiv (j, x)) with hbt_def
  have hth : ∀ j x, SemistableCompatibility.IsIntegralCrystallineCharacter H' (th j x) (bt j x) (D j x) ∧
      (∀ h ∈ H', ‖((th j x h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
      ‖bt j x ^ f / ∏ δ ∈ T, π δ ^ D j x δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖ := by
    intro j x
    have h := hθ (finProdFinEquiv (j, x))
    have e : d (finProdFinEquiv (j, x)) = D j x := by simp only [hd, Equiv.symm_apply_apply]
    rw [e] at h
    exact h
  set Ψ : Fin 3 → Fin n → Γ p → (Qp p)ˣ := ![th 0, fun x => th 0 x * th 1 x, fun x => th 0 x * th 1 x * th 2 x] with hΨ_def
  set Bv : Fin 3 → Fin n → Qp p := ![bt 0, fun x => bt 0 x * bt 1 x, fun x => bt 0 x * bt 1 x * bt 2 x] with hBv_def
  set Wv : Fin 3 → Fin n → Γ p → ℤ := ![D 0, fun x => D 0 x + D 1 x, fun x => D 0 x + D 1 x + D 2 x] with hWv_def
  have hΨ : ∀ j x, SemistableCompatibility.IsIntegralCrystallineCharacter H' (Ψ j x) (Bv j x) (Wv j x) := by
    intro j x
    fin_cases j
    · exact (hth 0 x).1
    · exact hLaw.1 _ _ _ _ _ _ _ (hth 0 x).1 (hth 1 x).1
    · exact hLaw.1 _ _ _ _ _ _ _ (hLaw.1 _ _ _ _ _ _ _ (hth 0 x).1 (hth 1 x).1) (hth 2 x).1
  obtain ⟨z, u, hu, hgen⟩ := hTw 3 n f c H' E₀ Ψ Bv Wv hH'o hf hΨ
  have hΨu : ∀ j x, SemistableCompatibility.IsIntegralCrystallineCharacter H' (Ψ j x * u x) (Bv j x * z x) (Wv j x) := by
    intro j x
    have h := hLaw.1 _ _ _ _ _ _ _ (hΨ j x) (hu x).1
    rwa [add_zero] at h
  have hbne : ∀ j x, Bv j x * z x ≠ 0 := fun j x => (hΨu j x).2.2.1
  set L : ℤ := ∑ δ' ∈ T, ∑ x, (|W0 δ' x| + |W1 δ' x| + |W2 δ' x|) with hL_def
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hLs : ∀ δ, ∑ x, (|W0 δ x| + |W1 δ x| + |W2 δ x|) ≤ L := by
    intro δ
    obtain ⟨δ', ⟨hδ'T, hs⟩, -⟩ := hEmb.rep δ
    obtain ⟨e0, e1, e2⟩ := hWi δ δ' (sameEmbedding_mono hH'1 hs)
    rw [e0, e1, e2]
    exact Finset.single_le_sum (f := fun δ'' => ∑ x, (|W0 δ'' x| + |W1 δ'' x| + |W2 δ'' x|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hδ'T
  have hL1 : ∀ δ x, |W0 δ x| + |W1 δ x| + |W2 δ x| ≤ L := fun δ x =>
    (Finset.single_le_sum (f := fun x' => |W0 δ x'| + |W1 δ x'| + |W2 δ x'|) (fun _ _ => by positivity)
      (Finset.mem_univ x)).trans (hLs δ)
  set g : ℕ := (2 * ((n : ℤ) + 1) * (L + n)).toNat with hg_def
  have hg : 2 * ((n : ℤ) + 1) * (L + n) ≤ (g : ℤ) := by
    rw [hg_def]; exact Int.self_le_toNat _
  set χ0 : Fin n → Γ p → (Qp p)ˣ := fun x => th 0 x * u x with hχ0
  set b0 : Fin n → Qp p := fun x => bt 0 x * z x with hb0
  set S0 := mkStep B (finMulOneEquivProd n) χ0 (th 1) b0 (bt 1) D0 D1 g (L + n) f T π with hS0
  set S1 := mkStep (fun δ => ¬ B δ) (oB n) (fun x => χ0 x * th 1 x) (th 2) (fun x => b0 x * bt 1 x) (bt 2)
    (fun x δ => W1 δ x) D2 g (L + n) f T π with hS1
  set S : Fin 2 → SemistableCompatibility.WeightChangeStepData p n 1 := ![S0, S1] with hS
  have c00 : (∀ x, S0.chi 0 x = Ψ 0 x * u x) ∧ (∀ l, S0.twistedFrobeniusEigenvalue 0 l = Bv 0 (S0.blk l) * z (S0.blk l)) ∧
      (∀ δ l, S0.wt 0 δ l = Wv 0 (S0.blk l) δ) := by
    refine ⟨fun x => ?_, fun l => ?_, fun δ l => ?_⟩
    · funext h; apply Units.ext
      simp [hS0, mk_chi, hχ0, hΨ_def]
    · simp [hS0, mkStep_bet, mk_blk, hb0, hBv_def]
    · simp [hS0, mk_wt, mk_blk, hWv_def, hD]
  have c01 : (∀ x, S0.chi 1 x = Ψ 1 x * u x) ∧ (∀ l, S0.twistedFrobeniusEigenvalue 1 l = Bv 1 (S0.blk l) * z (S0.blk l)) ∧
      (∀ δ l, S0.wt 1 δ l = Wv 1 (S0.blk l) δ) := by
    refine ⟨fun x => ?_, fun l => ?_, fun δ l => ?_⟩
    · funext h; apply Units.ext
      simp [hS0, mk_chi, hχ0, hΨ_def]; ring
    · simp [hS0, mkStep_bet, mk_blk, hb0, hBv_def]; ring
    · simp [hS0, mk_wt, mk_blk, hWv_def, hD]
  have c10 : (∀ x, S1.chi 0 x = Ψ 1 x * u x) ∧ (∀ l, S1.twistedFrobeniusEigenvalue 0 l = Bv 1 (S1.blk l) * z (S1.blk l)) ∧
      (∀ δ l, S1.wt 0 δ l = Wv 1 (S1.blk l) δ) := by
    refine ⟨fun x => ?_, fun l => ?_, fun δ l => ?_⟩
    · funext h; apply Units.ext
      simp [hS1, mk_chi, hχ0, hΨ_def]; ring
    · simp [hS1, mkStep_bet, mk_blk, hb0, hBv_def]; ring
    · simp [hS1, mk_wt, mk_blk, hWv_def, hD, hD0, hD1]
  have c11 : (∀ x, S1.chi 1 x = Ψ 2 x * u x) ∧ (∀ l, S1.twistedFrobeniusEigenvalue 1 l = Bv 2 (S1.blk l) * z (S1.blk l)) ∧
      (∀ δ l, S1.wt 1 δ l = Wv 2 (S1.blk l) δ) := by
    refine ⟨fun x => ?_, fun l => ?_, fun δ l => ?_⟩
    · funext h; apply Units.ext
      simp [hS1, mk_chi, hχ0, hΨ_def]; ring
    · simp [hS1, mkStep_bet, mk_blk, hb0, hBv_def]; ring
    · simp [hS1, mk_wt, mk_blk, hWv_def, hD, hD0, hD1, hD2]
  have key : ∀ (k : Fin 2) (e : ℕ), e ≤ 1 → ∃ j : Fin 3, (∀ x, (S k).chi e x = Ψ j x * u x) ∧
      (∀ l, (S k).twistedFrobeniusEigenvalue e l = Bv j ((S k).blk l) * z ((S k).blk l)) ∧
      (∀ δ l, (S k).wt e δ l = Wv j ((S k).blk l) δ) := by
    intro k e he
    fin_cases k <;> interval_cases e
    · exact ⟨0, c00⟩
    · exact ⟨1, c01⟩
    · exact ⟨1, c10⟩
    · exact ⟨2, c11⟩
  have hsum : ∀ (o : Fin (n * 1) ≃ Fin n × Fin 1) (W : Γ p → Fin n → ℤ) δ,
      (W = W0 ∨ W = W1 ∨ W = W2) → ∑ l, |W δ (o l).1| ≤ L := by
    intro o W δ hW
    rw [show (∑ l, |W δ (o l).1|) = ∑ x, |W δ x| from Equiv.sum_comp (fstE o) (fun x => |W δ x|)]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hLs δ)
    rcases hW with rfl | rfl | rfl <;> linarith [abs_nonneg (W0 δ x), abs_nonneg (W1 δ x),
      abs_nonneg (W2 δ x)]
  have hpole : ∀ (o : Fin (n * 1) ≃ Fin n × Fin 1) (W : Γ p → Fin n → ℤ) δ (i : ℕ), (W = W0 ∨ W = W1 ∨ W = W2) →
      i ≤ n * 1 → partialWeightSum (fun l => W δ (o l).1) i ≤ (g : ℤ) + (i : ℤ) * -(L + n) := by
    intro o W δ i hW hi
    have h1 := (le_abs_self _).trans ((abs_partialSum_le_sum_abs (fun l => W δ (o l).1) i).trans (hsum o W δ hW))
    have hi' : (i : ℤ) ≤ n := by rw [Nat.mul_one] at hi; exact_mod_cast hi
    have hn0 : (0 : ℤ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hi' (add_nonneg hL0 hn0)]
  have hbnd : ∀ (W : Γ p → Fin n → ℤ) δ x, (W = W0 ∨ W = W1 ∨ W = W2) →
      -(L + n) + ((n * 1 : ℕ) : ℤ) ≤ W δ x ∧ W δ x + ((n * 1 : ℕ) : ℤ) ≤ L + n := by
    intro W δ x hW
    have h := hL1 δ x
    rw [Nat.mul_one]
    suffices |W δ x| ≤ L by constructor <;> linarith [abs_le.mp this]
    rcases hW with rfl | rfl | rfl <;> linarith [abs_nonneg (W0 δ x), abs_nonneg (W1 δ x), abs_nonneg (W2 δ x)]
  have hgv : ∀ (k : Fin 2) (e : ℕ), e ≤ 1 → IsGenericTuple ((S k).twistedFrobeniusEigenvalue e) := by
    intro k e he
    obtain ⟨j, -, hb, -⟩ := key k e he
    have o := GenericValuesReindexing.isGenericTuple_comp_equiv (hgen j).1 (fstE (S k).ord)
    exact GenericValuesReindexing.isGenericTuple_congr o fun l => by rw [hb l]; rfl
  have hinv : ∀ δ, ∀ s ∈ H', (B (δ * s) ↔ B δ) ∧ W0 (δ * s) = W0 δ ∧ W1 (δ * s) = W1 δ ∧ W2 (δ * s) = W2 δ := by
    intro δ s hs
    have h := sameEmbedding_mono hH'1 (sameEmbedding_mul_of_mem δ hs)
    exact ⟨hBs _ _ h, hWi _ _ h⟩
  have wt00 : ∀ δ, S0.wt 0 δ = fun l => W0 δ (finMulOneEquivProd n l).1 := by
    intro δ; funext l; simp [hS0, mk_wt, hD0]
  have wt01 : ∀ δ, S0.wt 1 δ = fun l => W1 δ (finMulOneEquivProd n l).1 := by
    intro δ; funext l; simp [hS0, mk_wt, hD0, hD1]
  have wt10 : ∀ δ, S1.wt 0 δ = fun l => W1 δ (oB n l).1 := by
    intro δ; funext l; simp [hS1, mk_wt]
  have wt11 : ∀ δ, S1.wt 1 δ = fun l => W2 δ (oB n l).1 := by
    intro δ; funext l; simp [hS1, mk_wt, hD2]
  have hm0 : ∀ (e : ℕ) δ, e ≤ 1 → (B δ → StrictMono (S0.wt e δ)) ∧ (¬ B δ → StrictAnti (S0.wt e δ)) := by
    intro e δ he
    interval_cases e
    · rw [wt00]; exact ⟨fun h => mono_A ((wtA_mono hSort ha'i δ).1 h), fun h => anti_A ((wtA_mono hSort ha'i δ).2 h)⟩
    · rw [wt01]
      exact ⟨fun h => mono_A ((wtM_mono hSort ha'i hai δ).1 h), fun h => anti_A ((wtM_mono hSort ha'i hai δ).2 h)⟩
  have hm1 : ∀ (e : ℕ) δ, e ≤ 1 → (¬ B δ → StrictMono (S1.wt e δ)) ∧ (¬ ¬ B δ → StrictAnti (S1.wt e δ)) := by
    intro e δ he
    interval_cases e
    · rw [wt10]
      exact ⟨fun h => mono_B ((wtM_mono hSort ha'i hai δ).2 h), fun h => anti_B ((wtM_mono hSort ha'i hai δ).1 (not_not.mp h))⟩
    · rw [wt11]
      exact ⟨fun h => mono_B ((piecewiseSortedWeights_strictMono_strictAnti hSort hai δ).2 h), fun h => anti_B ((piecewiseSortedWeights_strictMono_strictAnti hSort hai δ).1 (not_not.mp h))⟩
  have hvalidZero : S0.Ok H' (fun _ => 1) c := by
    refine hOk n c S0 H' b0 D0 hH'o hEmb (fun a => hΨu 0 a) (fun l => rfl) (fun δ l => rfl)
      (fun a => ⟨(hth 1 a).1, fun δ hδ => wtM_sub_A δ hδ a⟩) (fun a => ⟨(hth 1 a).2.1, (hth 1 a).2.2⟩)
      (fun i h => rfl) (fun i δ => rfl) (fun i δ => rfl) ?_ ?_ ?_ ?_ (fun e he => hgv 0 e he)
    · intro δ l _; exact hbnd W0 δ _ (Or.inl rfl)
    · intro i δ _ hi _; exact hpole (finMulOneEquivProd n) W0 δ i (Or.inl rfl) hi
    · intro δ s hs
      obtain ⟨hb, e0, e1, -⟩ := hinv δ s hs
      refine ⟨hb, fun a => ⟨?_, ?_⟩, rfl, rfl⟩
      · show W0 (δ * s) a = W0 δ a; rw [e0]
      · show W1 (δ * s) a - W0 (δ * s) a = W1 δ a - W0 δ a; rw [e0, e1]
    · exact hm0
  have hvalidOne : S1.Ok H' (fun _ => 1) c := by
    refine hOk n c S1 H' (fun x => b0 x * bt 1 x) (fun x δ => W1 δ x) hH'o hEmb (fun a => ?_) (fun l => rfl)
      (fun δ l => rfl)
      (fun a => ⟨(hth 2 a).1, fun δ hδ => wtZ_sub_M δ (not_not.mp hδ) a⟩) (fun a => ⟨(hth 2 a).2.1, (hth 2 a).2.2⟩)
      (fun i h => rfl) (fun i δ => rfl) (fun i δ => rfl) ?_ ?_ ?_ ?_ (fun e he => hgv 1 e he)
    · have h := hΨu 1 a
      have e : Wv 1 a = fun δ => W1 δ a := by funext δ; simp [hWv_def, hD, hD0, hD1]
      rw [e] at h
      convert h using 1
      · funext h'; apply Units.ext; simp [hS1, mkStep, hχ0, hΨ_def]; ring
      · simp [hb0, hBv_def]; ring
    · intro δ l _; exact hbnd W1 δ _ (Or.inr (Or.inl rfl))
    · intro i δ _ hi _; exact hpole (oB n) W1 δ i (Or.inr (Or.inl rfl)) hi
    · intro δ s hs
      obtain ⟨hb, -, e1, e2⟩ := hinv δ s hs
      refine ⟨not_congr hb, fun a => ⟨?_, ?_⟩, rfl, rfl⟩
      · show W1 (δ * s) a = W1 δ a; rw [e1]
      · show W2 (δ * s) a - W1 (δ * s) a = W2 δ a - W1 δ a; rw [e1, e2]
    · exact hm1
  have hchiS : ∀ (k : Fin 2) (e : ℕ), e ≤ 1 → ∃ j : Fin 3, (S k).chi e = (fun x => Ψ j x * u x) ∧
      (∀ l, (S k).twistedFrobeniusEigenvalue e l = Bv j ((S k).blk l) * z ((S k).blk l)) ∧
      (∀ δ l, (S k).wt e δ l = Wv j ((S k).blk l) δ) := by
    intro k e he
    obtain ⟨j, h1, h2, h3⟩ := key k e he
    exact ⟨j, funext h1, h2, h3⟩
  have hpt : ∀ (k : Fin 2) (e : ℕ) (j : Fin 3), (S k).chi e = (fun x => Ψ j x * u x) →
      (S k).pt (fun _ => 1) e = SemistableCompatibility.sumCharTensor (fun x => Ψ j x * u x) fun _ => 1 := by
    intro k e j h
    show SemistableCompatibility.sumCharTensor ((S k).chi e) _ = _
    rw [h]
  have hWv1 : ∀ x, Wv 1 x = fun δ => W1 δ x := by intro x; funext δ; simp [hWv_def, hD, hD0, hD1]
  have hWv2 : ∀ x, Wv 2 x = fun δ => W2 δ x := by intro x; funext δ; simp [hWv_def, hD, hD0, hD1, hD2]
  have hne0 : ∀ j x, Bv j x * z x ≠ 0 := hbne
  refine ⟨H', S, hH'1.trans hH₁, hH'o, ⟨δ₀, hB0⟩, ⟨δ₁, hB1⟩, ?_, ?_, ?_, ?_, ?_, hgv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨by norm_num, fun k => ?_, fun δ => ?_, ?_, ?_, ?_⟩
    · fin_cases k
      · exact hvalidZero
      · exact hvalidOne
    · by_cases h : B δ
      · refine ⟨0, h, fun k hk => ?_⟩
        fin_cases k
        · rfl
        · exact (hk h).elim
      · refine ⟨1, h, fun k hk => ?_⟩
        fin_cases k
        · exact (h hk).elim
        · rfl
    · intro k k' hkk' a h _
      fin_cases k <;> fin_cases k' <;> simp at hkk'
      show (χ0 a * th 1 a) h = χ0 a h * th 1 a h ^ 1
      rw [pow_one]; rfl
    · intro k hk H'' hH'' hH''o f'' hf'' α hα
      fin_cases k
      · have hα' : SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H'' f'' (SemistableCompatibility.sumCharTensor (fun x => Ψ 0 x * u x) fun _ => 1) α := by
          rw [← hpt 0 0 0 (funext c00.1)]; exact hα
        obtain ⟨s, hs⟩ := hAdm n f'' H'' (fun x => Ψ 0 x * u x) (fun x => Bv 0 x * z x) (Wv 0) α hH''o hf'' hf''.1.1
          (fun x => hLaw.2.2 H' H'' _ _ _ hH'' hH''o (hΨu 0 x)) (hgen 0).1 hα'
        set v : Fin (n * 1) → Qp p := fun l => Bv 0 (fstE (finMulOneEquivProd n) l) * z (fstE (finMulOneEquivProd n) l) with hv
        have hg' : IsGenericTuple v := GenericValuesReindexing.isGenericTuple_comp_equiv (hgen 0).1 (fstE (finMulOneEquivProd n))
        have h := swapPath_of_isGenericTuple hg' (fun l => hne0 0 _) hf''.1.1 (s.trans (fstE (finMulOneEquivProd n)).symm) (Equiv.refl _)
        convert h using 1
        · funext l; simp [hv, hs l]
        · funext l; show S0.twistedFrobeniusEigenvalue 0 l ^ f'' = _; rw [c00.2.1 l]; rfl
      · simp at hk
    · intro k k' hkk' f'' hf''
      fin_cases k <;> fin_cases k' <;> simp at hkk'
      set v : Fin (n * 1) → Qp p := fun l => Bv 1 (fstE (finMulOneEquivProd n) l) * z (fstE (finMulOneEquivProd n) l) with hv
      have hg' : IsGenericTuple v := GenericValuesReindexing.isGenericTuple_comp_equiv (hgen 1).1 (fstE (finMulOneEquivProd n))
      have h := swapPath_of_isGenericTuple hg' (fun l => hne0 1 _) hf'' (Equiv.refl _) ((fstE (oB n)).trans (fstE (finMulOneEquivProd n)).symm)
      convert h using 1
      · funext l; show S0.twistedFrobeniusEigenvalue 1 l ^ f'' = _; rw [c01.2.1 l]; rfl
      · funext l; show S1.twistedFrobeniusEigenvalue 0 l ^ f'' = _; rw [c10.2.1 l]; simp [hv]; rfl
  ·
    intro k e δ he
    obtain ⟨j, hc, -, hw⟩ := hchiS k e he
    have hHT' := hHT n H' (fun x => Ψ j x * u x) (fun x => Bv j x * z x) (Wv j) hH'o (hΨu j) δ
    have hms : Finset.univ.val.map ((S k).wt e δ) = Finset.univ.val.map fun x => Wv j x δ := by
      rw [show (S k).wt e δ = fun l => Wv j ((S k).ord l).1 δ from funext (hw δ)]
      exact univ_val_map_fst_equiv (S k).ord fun x => Wv j x δ
    refine ⟨?_, ?_, by rw [hpt k e j hc, hms]; exact hHT'⟩
    · fin_cases k
      · exact (hm0 e δ he).1
      · exact (hm1 e δ he).1
    · fin_cases k
      · exact (hm0 e δ he).2
      · exact (hm1 e δ he).2
  ·
    intro δ
    refine ⟨?_, ?_, ?_⟩
    · show Finset.univ.val.map (S0.wt 0 δ) = _
      rw [wt00, univ_val_map_fst_equiv, weight_multiset_eq₂ hSort ha'i]
    · show Finset.univ.val.map (S1.wt 0 δ) = Finset.univ.val.map (S0.wt 1 δ)
      rw [wt10, wt01, univ_val_map_fst_equiv, univ_val_map_fst_equiv]
    · show Finset.univ.val.map (S1.wt 1 δ) = _
      rw [wt11, univ_val_map_fst_equiv, piecewiseSortedWeights_multiset_eq hSort hai]
  ·
    have hinj : ∀ γ, Function.Injective (W0 γ) := fun γ => by
      by_cases h : B γ
      · exact ((wtA_mono hSort ha'i γ).1 h).injective
      · exact ((wtA_mono hSort ha'i γ).2 h).injective
    have hnb := hSort.2 n B W0 ⟨δ₀, hB0⟩ ⟨δ₁, hB1⟩ (fun γ h => (wtA_mono hSort ha'i γ).1 h)
      (fun γ h => (wtA_mono hSort ha'i γ).2 h)
    have h := (hRel n H H' χ' a' (fun x => Ψ 0 x * u x) (fun x => Bv 0 x * z x) W0 hH (hH'1.trans hH₁) hH'o hχ'
      (fun x => hΨu 0 x) ha'i hinj (fun γ => weight_multiset_eq₂ hSort ha'i γ) hb' hnb).1
    rw [hpt 0 0 0 (funext c00.1)]
    exact h
  ·
    have hinj : ∀ γ, Function.Injective (W2 γ) := fun γ => by
      by_cases h : B γ
      · exact ((piecewiseSortedWeights_strictMono_strictAnti hSort hai γ).1 h).injective
      · exact ((piecewiseSortedWeights_strictMono_strictAnti hSort hai γ).2 h).injective
    have hnb := hSort.2 n B W2 ⟨δ₀, hB0⟩ ⟨δ₁, hB1⟩ (fun γ h => (piecewiseSortedWeights_strictMono_strictAnti hSort hai γ).1 h)
      (fun γ h => (piecewiseSortedWeights_strictMono_strictAnti hSort hai γ).2 h)
    have h := (hRel n H H' χ a (fun x => Ψ 2 x * u x) (fun x => Bv 2 x * z x) W2 hH (hH'1.trans hH₁) hH'o hχ
      (fun x => by rw [← hWv2 x]; exact hΨu 2 x) hai hinj (fun γ => piecewiseSortedWeights_multiset_eq hSort hai γ) hb hnb).2
    rw [hpt 1 1 2 (funext c11.1)]
    exact h
  ·
    intro k e g dd he hg hdd hdeg heps x y ee hxy
    obtain ⟨j, hc, -, -⟩ := hchiS k e he
    rw [hc]
    exact ((hgen j).2 g hg dd hdd hdeg).1 heps x y ee hxy
  ·
    intro k k' e e' g g' dd dd' he he' hg hg' hdd hdd' hdeg hdeg' x y
    obtain ⟨j, hc, -, -⟩ := hchiS k e he
    obtain ⟨j', hc', -, -⟩ := hchiS k' e' he'
    rw [hc, hc']
    exact ⟨(((hgen j).2 g hg dd hdd hdeg).2 x).1, (((hgen j).2 g hg dd hdd hdeg).2 x).2 j' y dd' g' hg' hdd' hdeg'⟩
  ·
    intro k
    fin_cases k
    · exact ⟨fun δ l _ => hbnd W0 δ _ (Or.inl rfl), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · exact ⟨fun δ l _ => hbnd W1 δ _ (Or.inr (Or.inl rfl)), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  ·
    intro k b H'' f'' T'' ϖ hle ho hrd hT hϖ hn
    fin_cases k
    · exact hKapF c H' (th 1 b) (bt 1 b) (D 1 b) hH'o (hth 1 b).1 (hth 1 b).2.1 H'' f'' T'' ϖ hle ho hrd hT hϖ hn
    · exact hKapF c H' (th 2 b) (bt 2 b) (D 2 b) hH'o (hth 2 b).1 (hth 2 b).2.1 H'' f'' T'' ϖ hle ho hrd hT hϖ hn
  ·
    obtain ⟨E, hE, ψE, hE0, hBig, hψE⟩ := hCrE (3 * n) H' f E₀
      (fun i => Ψ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 * u (finProdFinEquiv.symm i).2)
      (fun i => Bv (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 * z (finProdFinEquiv.symm i).2)
      (fun i => Wv (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) hH'o hf (fun i => hΨu _ _)
    refine ⟨E, hE, hE0, hBig, fun k e he => ?_⟩
    obtain ⟨j, hc, hbt, hw⟩ := hchiS k e he
    refine ⟨fun x => ψE (finProdFinEquiv (j, (S k).blk x)), fun x => ⟨?_, fun h hh => ?_⟩⟩
    · have h := (hψE (finProdFinEquiv (j, (S k).blk x))).1
      simp only [Equiv.symm_apply_apply] at h
      have hf' : (S k).f = f := by fin_cases k <;> rfl
      rw [hf']
      convert h using 2
      · exact hbt x
      · exact hw _ x
    · have h := (hψE (finProdFinEquiv (j, (S k).blk x))).2 h hh
      simp only [Equiv.symm_apply_apply] at h
      rw [h, hc]
  ·
    intro k i δ _ hi _
    fin_cases k
    · exact hpole (finMulOneEquivProd n) W0 δ i (Or.inl rfl) hi
    · exact hpole (oB n) W1 δ i (Or.inr (Or.inl rfl)) hi
  ·
    intro k b H'' T hle ho hT x hx hfix
    fin_cases k
    · exact hKap c H' (th 1 b) (bt 1 b) (D 1 b) hH'o (hth 1 b).1 (hth 1 b).2.1 H'' T hle ho hT x hx hfix
    · exact hKap c H' (th 2 b) (bt 2 b) (D 2 b) hH'o (hth 2 b).1 (hth 2 b).2.1 H'' T hle ho hT x hx hfix

end
end DiagonalLocalAssembly
theorem atPWCr_of_diagEx (h : DiagEx) : SemistableCompatibility.T.CrystallineWeightChangeAtP := by
  intro l n _ K μ μ' R R' lo hi hn hK hR hR' hP hP' hreg hnb hnb' hbox
  unfold SemistableCompatibility.WeightChangeHypothesisAtL
  refine ⟨2, fun c => ?_⟩
  obtain ⟨W, hW, P, j, H, S, X, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    h l n K μ μ' R R' lo hi hn hK hR hR' hP hP' hreg hnb hnb' hbox c
  exact ⟨W, hW, P, j, H, fun _ _ => 1, S, X, h1, h2, h3, h4, h5, h6, h7, h8⟩

end PeriodModule
end
section

open scoped Matrix Classical TensorProduct
open PadicHodge

namespace PeriodModule.TrivialWeilDeligne
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem monodromy_baseChange_one : BstMonodromy.baseChange (Qp p) (1 : Qp p ⊗[ℤ_[p]] Bst p) = 0 := by
  rw [Algebra.TensorProduct.one_def]
  simp [BstMonodromy]

theorem one_map_frobenius_iterate (k : ℕ) :
    (1 : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bst p)).map (algClosureTensorMap (φS (p := p)))^[k] = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', ← Matrix.map_map, ih]
    exact Matrix.map_one _ (map_zero _) (map_one _)

theorem wd_one (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    IsWeilDeligneRepOf H (fun _ => (1 : GL (Fin 1) (Qp p))) (fun _ => 1) 0 := by
  refine ⟨⟨hH, fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩, H, 1, hH, le_rfl, fun g _ => ?_, ?_, fun g _ a b _ => ?_⟩
  · simp [act, Matrix.map_one, map_zero, map_one]
  · rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
    ext i j
    simp only [Units.val_one, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs
    · exact monodromy_baseChange_one (p := p)
    · exact map_zero _
  · have e : act σS (fun _ => (1 : GL (Fin 1) (Qp p))) g (1 : GL (Fin 1) (Qp p ⊗[ℤ_[p]] Bst p)).val = 1 := by
      simp [act, Matrix.map_one, map_zero, map_one]
    rw [e, Units.val_one, one_map_frobenius_iterate, one_map_frobenius_iterate, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

end
end PeriodModule.TrivialWeilDeligne
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule.DiagonalAdmissibleTuple
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sumCharTensorOrdered_std {n : ℕ} (ψ : Fin n → Γ p → (Qp p)ˣ) :
    SemistableCompatibility.sumCharTensorOrdered (finProdFinEquiv.symm : Fin (n * 1) ≃ Fin n × Fin 1) ψ (fun _ => 1) = SemistableCompatibility.sumCharTensor ψ (fun _ => 1) := by
  funext g
  apply Units.ext
  simp [SemistableCompatibility.sumCharTensorOrdered, Matrix.reindex_apply]

theorem pow_inj {n f : ℕ} (b : Fin n → Qp p) (hb : ∀ a, b a ≠ 0) (hG : IsGenericTuple b) (hf0 : 0 < f) {x y : Fin n}
    (h : b x ^ f = b y ^ f) : x = y := by
  by_contra hxy
  set e : Fin n → ℤ := Pi.single x 1 - Pi.single y 1 with he
  have hterm : ∀ l, b l ^ (e l * (f : ℤ)) =
      (if l = x then b x ^ (f : ℤ) else 1) * (if l = y then (b y ^ (f : ℤ))⁻¹ else 1) := fun l => by
    by_cases h1 : l = x
    · subst h1
      simp [he, hxy]
    · by_cases h2 : l = y
      · subst h2
        simp [he, h1, zpow_neg]
      · simp [he, h1, h2]
  have hp : ∏ l, b l ^ (e l * (f : ℤ)) = (p : Qp p) ^ (0 : ℤ) := by
    rw [Finset.prod_congr rfl fun l _ => hterm l, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp only [Finset.mem_univ, if_true, zpow_natCast, h, zpow_zero]
    exact mul_inv_cancel₀ (pow_ne_zero _ (hb y))
  have := congrFun (hG e f 0 hf0 (by exact_mod_cast hp)) x
  simp [he, hxy] at this

theorem exists_equiv_eq_pow_of_admissible_ordering {n f : ℕ} {H : Subgroup (Γ p)} {ψ : Fin n → Γ p → (Qp p)ˣ} {b : Fin n → Qp p}
    {w : Fin n → Γ p → ℤ} {α : Fin (n * 1) → Qp p} (hH : IsOpen (H : Set (Γ p))) (hf : PeriodModule.RDx H f) (hf0 : 0 < f)
    (hψ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ a) (b a) (w a)) (hG : IsGenericTuple b) (hadm : SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f (SemistableCompatibility.sumCharTensor ψ fun _ => 1) α) :
    ∃ s : Fin (n * 1) ≃ Fin n, ∀ l, α l = b (s l) ^ f := by
  set o : Fin (n * 1) ≃ Fin n × Fin 1 := finProdFinEquiv.symm with ho
  rw [← sumCharTensorOrdered_std] at hadm
  obtain ⟨r₀, N₀, Z, hWD, hdiag, -⟩ := SemistableCompatibility.TupleWeilDeligne.sumCharTensorOrdered_wd (C := fun _ => 1) (γ := fun _ _ => 1)
    (r := fun _ _ => 1) (N := fun _ => 0) (Y := fun _ => 1) o le_rfl hH hf hψ
    (fun _ => PeriodModule.TrivialWeilDeligne.wd_one H hH) (fun _ g _ _ => by simp)
  obtain ⟨g0, hg0, hd0⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  have hb : ∀ a, b a ≠ 0 := fun a => (hψ a).2.2.1
  set lam : Fin (n * 1) → Qp p := fun l => (b (o l).1 * 1) ^ f with hlam
  have hlam0 : ∀ l, lam l ≠ 0 := fun l => pow_ne_zero _ (mul_ne_zero (hb _) one_ne_zero)
  have hinjl : Function.Injective lam := fun x y h => by
    simp only [hlam, mul_one] at h
    have h1 := pow_inj b hb hG hf0 h
    exact o.injective (Prod.ext h1 (Subsingleton.elim _ _))
  obtain ⟨Y', hY'1, hY'2, hY'3⟩ := (hadm.2 r₀ N₀ hWD).2
  obtain ⟨hT, hTd⟩ := hY'1 g0 hg0 hd0
  have eD := SemistableCompatibility.TupleSwapPath.conj_inv_mul_conj Z Y' (r₀ g0)
  rw [hdiag g0 hg0 hd0] at eD
  have eN := SemistableCompatibility.TupleSwapPath.conj_inv_mul_conj Z Y' N₀
  obtain ⟨s, hs, -⟩ := SemistableCompatibility.FlagColumnPermutation.flag_perm lam hinjl (Z⁻¹.val * N₀ * Z.val) (Z⁻¹ * Y')
    (fun j => (Y'⁻¹.val * r₀ g0 * Y'.val) j j) (by rw [eD]; exact hT) (fun j => congrFun (congrFun eD j) j)
    (by rw [eN]; exact hY'2) (fun j => by rw [eN]; exact hY'3 j)
  have hα : α = lam ∘ s := by
    rw [← hs]
    refine SemistableCompatibility.TupleSwapPath.diag_eq α _ (fun j => by
      have := congrFun hs j
      simp only [Function.comp] at this
      rw [this]; exact hlam0 _) fun j => ?_
    have := hTd j
    simpa using this
  refine ⟨s.trans (o.trans (Equiv.prodUnique (Fin n) (Fin 1))), fun l => ?_⟩
  rw [hα]
  simp [hlam]

end
end PeriodModule.DiagonalAdmissibleTuple

namespace PeriodModule

theorem diagonalAdmissibleOrders_holds (p : ℕ) [Fact p.Prime] : DiagonalAdmissibleOrders p :=
  fun _ _ _ _ _ _ _ hH hf hf0 hψ hG hadm => DiagonalAdmissibleTuple.exists_equiv_eq_pow_of_admissible_ordering hH hf hf0 hψ hG hadm

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace LocalRepresentationRestriction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isRepL_res {H H' : Subgroup (Γ p)} {N : ℕ} {ρ : LRep p N} (h : IsRepL H ρ) (hle : H' ≤ H)
    (ho : IsOpen (H' : Set (Γ p))) : IsRepL H' ρ :=
  ⟨ho, fun a ha b hb => h.2.1 a (hle ha) b (hle hb), h.2.2.mono fun _ hx => hle hx⟩

theorem curveCondition (S : SemistableCompatibility.WeightChangeStepData p n 1) (hL : CharacterProductRestriction p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    (hf0 : RDx H S.f) {b : Fin n → Qp p} {wa : Fin n → Γ p → ℤ} (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.χ a) (b a) (wa a))
    (hθ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.θ a) (S.bθ a) (S.dθ a)) (hdθ : ∀ a δ, ¬ S.IsB δ → S.dθ a δ = 0)
    (hw : ∀ δ l, S.w δ l = wa (S.blk l) δ)
    (hη : ∀ i h, S.η i h = ∏ l : Fin (n * 1), if l.val < i then S.χ (S.blk l) h else 1)
    (hkB : ∀ i δ, S.kB i δ = if S.IsB δ then S.g else 0)
    (hbox : ∀ δ l, ¬ S.IsB δ → S.lo δ ≤ S.w δ l ∧ S.w δ l ≤ S.hi δ) :
    ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ k : ℕ, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n * 1)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E →
    (∀ h ∈ H', toL ρ h = S.pt (fun _ => 1) k h) →
    (∀ i ≤ n * 1, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) →
    (∀ h ∈ H', ∀ a b, ‖((S.pt (fun _ => 1) 0 h).val - 1) a b‖ ≤ ‖(p : Qp p)‖) →
    (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    (∀ i, 1 ≤ i → i ≤ n * 1 → PeriodModule.HasPer H' (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) S.g
      fun σ => S.kB i (SemistableCompatibility.dOf σ)) ∧ ∀ δ, ¬ S.IsB δ → PhiModuleTheory.T.IsTauDeRham H' (toL ρ) δ (S.lo δ) (S.hi δ) := by
  refine ⟨⊥, inferInstance, fun k H' hle ho E _ ρ η _ _ hρ hηE _ _ => ?_⟩
  have hchi := CrystallineCharacterProduct.crystallineCharacter_chi S hL hH hf0 hχ hθ k
  have hρ' : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x =>
      ((S.chi k (finProdFinEquiv.symm x).1 h : (Qp p)ˣ) : Qp p) := fun h hh => by
    rw [hρ h hh]; exact DiagonalRepresentationEntries.sumCharTensor_val _ h
  constructor
  · intro i _ hi
    refine DiagonalPeriodMatrix.per_diag (DiagonalRepresentationEntries.dE ρ) (η i) ρ (fun h hh => DiagonalRepresentationEntries.eq_diagonal_of_toL_diagonal hρ' hh) (BlockPositionProduct.sI S i hi)
      (fun h hh => ?_) S.g _ (fun σ => by rw [hkB]; split_ifs <;> omega)
    apply Units.ext; apply Subtype.ext
    rw [hηE i hi h hh, BlockPositionProduct.eta_prod S hη, Units.coe_prod, Units.coe_prod]
    rw [show (((∏ a ∈ (BlockPositionProduct.sI S i hi).1, ((DiagonalRepresentationEntries.dE ρ a h : (OE E)ˣ) : OE E) : OE E) : Qp p)) =
      ∏ a ∈ (BlockPositionProduct.sI S i hi).1, (((DiagonalRepresentationEntries.dE ρ a h : (OE E)ˣ) : OE E) : Qp p) from
      map_prod (OE E).subtype _ _]
    rw [BlockPositionProduct.prod_eq_prod_initialSegment_pos]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [DiagonalRepresentationEntries.coe_dE_eq_of_diagonal hρ' hh, BlockPositionProduct.blk_pos]
  · intro δ hδ
    refine DiagonalDeRhamBasis.isTauDeRham_diag (PhiModuleTheory.T.deRhamBasis_laws p) ho hρ' (fun x => isRepL_res (hchi _).1.1 hle ho) δ
      (fun x => wa (finProdFinEquiv.symm x).1 δ + k * S.dθ (finProdFinEquiv.symm x).1 δ)
      (fun x => (hchi _).2.2.2.1 δ) _ _ (fun x => ?_)
    have hb := hbox δ (S.ord.symm ((finProdFinEquiv.symm x).1, 0)) hδ
    rw [hw] at hb
    simp only [SemistableCompatibility.WeightChangeStepData.blk, Equiv.apply_symm_apply] at hb
    rw [hdθ _ δ hδ, mul_zero, add_zero]
    exact hb

end
end LocalRepresentationRestriction
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace CrystallineRepresentationCongr
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {N : ℕ} {H : Subgroup (Γ p)} {ρ₁ ρ₂ : LRep p N}

theorem isRepL_congr (he : ∀ g ∈ H, ρ₁ g = ρ₂ g) (h : IsRepL H ρ₁) : IsRepL H ρ₂ := by
  obtain ⟨ho, hm, hc⟩ := h
  refine ⟨ho, fun a ha b hb => ?_, hc.congr fun g hg => (congrArg Units.val (he g hg)).symm⟩
  rw [← he _ (H.mul_mem ha hb), ← he a ha, ← he b hb]; exact hm a ha b hb

theorem crys_congr (he : ∀ g ∈ H, ρ₁ g = ρ₂ g) (h : Crys H ρ₁) : Crys H ρ₂ := by
  obtain ⟨hr, W, hW⟩ := h
  refine ⟨isRepL_congr he hr, W, fun g hg => ?_⟩
  have := hW g hg
  unfold act at this ⊢
  rwa [← he g hg]

theorem frobeniusMatrix_congr₃ {f : ℕ} {A : Matrix (Fin N) (Fin N) (Qp p)} (he : ∀ g ∈ H, ρ₁ g = ρ₂ g) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ₁ f A) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H ρ₂ f A := by
  obtain ⟨W, hW, h2⟩ := h
  refine ⟨W, fun g hg => ?_, h2⟩
  have := hW g hg
  unfold act at this ⊢
  rwa [← he g hg]
end

theorem crys_res {N : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p N} (h : Crys H ρ) (hle : H' ≤ H)
    (ho : IsOpen (H' : Set (Γ p))) : Crys H' ρ := by
  obtain ⟨hr, W, hW⟩ := h
  exact ⟨LocalRepresentationRestriction.isRepL_res hr hle ho, W, fun g hg => hW g (hle hg)⟩

theorem character_rep_eq_of_coe_eq {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (OE E)ˣ} {ψ : Γ p → (Qp p)ˣ}
    (hv : ∀ h ∈ H, (((η h : (OE E)ˣ) : OE E) : Qp p) = ψ h) : ∀ h ∈ H, chL η h = SemistableCompatibility.ch1 ψ h := by
  intro h hh
  apply Units.ext
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1; funext _
  simpa using hv h hh

theorem rp1 {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (OE E)ˣ} (h : Crys H (chL η)) :
    Rp H (fun g => Matrix.diagonal fun _ : Fin 1 => ((η g : (OE E)ˣ) : OE E)) := by
  refine ⟨h.1.1, ?_, fun a ha b hb => ?_, fun k => ?_⟩
  · rw [WedgeTwistCrystalline.crystalline_character_one h]; simp
  · rw [WedgeTwistCrystalline.crystalline_character_mul₂ h a ha b hb, Matrix.diagonal_mul_diagonal]; simp
  · obtain ⟨U, hU, hd⟩ := WedgeTwistCrystalline.crystalline_character_padic_continuous h k
    refine ⟨U, hU, fun g hg gH a b => ?_⟩
    fin_cases a; fin_cases b
    simpa [Matrix.sub_apply] using hd g hg gH

end
end CrystallineRepresentationCongr
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace IndicatorProductGenericity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

def ind (s : Finset (Fin N)) (l : Fin N) : ℤ := if l ∈ s then 1 else 0

theorem prod_ind (u : Fin N → Qp p) (s : Finset (Fin N)) (f : ℕ) :
    ∏ l, u l ^ (ind s l * f) = ∏ l ∈ s, u l ^ f := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ s)]
  have e1 : ∏ l ∈ Finset.univ.filter (· ∈ s), u l ^ (ind s l * f) = ∏ l ∈ s, u l ^ f := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [ind, if_pos hl, one_mul, zpow_natCast]
  have e2 : ∏ l ∈ Finset.univ.filter (fun l => ¬ l ∈ s), u l ^ (ind s l * f) = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    rw [ind, if_neg (Finset.mem_filter.1 hl).2, zero_mul, zpow_zero]
  rw [e1, e2, mul_one]

theorem prod_diff (u : Fin N → Qp p) (hu : ∀ l, u l ≠ 0) (s t : Finset (Fin N)) (f : ℕ) :
    ∏ l, u l ^ ((ind s l - ind t l) * f) = (∏ l ∈ s, u l ^ f) / ∏ l ∈ t, u l ^ f := by
  rw [← prod_ind u s f, ← prod_ind u t f, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [sub_mul, zpow_sub₀ (hu l)]

theorem subset_eq {v : Fin N → Qp p} (hv : IsGenericTuple v) (hu : ∀ l, v l ≠ 0) {f : ℕ} (hf : 0 < f)
    (s t : Finset (Fin N)) (h : ∏ l ∈ s, v l ^ f = ∏ l ∈ t, v l ^ f) : s = t := by
  have ht : ∏ l ∈ t, v l ^ f ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hu l)
  have e := hv (fun l => ind s l - ind t l) f 0 hf (by rw [prod_diff v hu, h, div_self ht, zpow_zero])
  ext l
  have el := congrFun e l
  simp only [Pi.zero_apply, sub_eq_zero, ind] at el
  by_cases hs : l ∈ s <;> by_cases ht' : l ∈ t <;> simp_all

theorem isGenericTuple_pow_ne_p_pow_mul {v : Fin N → Qp p} (hv : IsGenericTuple v) (hu : ∀ l, v l ≠ 0) {f : ℕ} (hf : 0 < f) (a b : Fin N) :
    v a ^ f ≠ (p : Qp p) ^ f * v b ^ f := by
  intro h
  have hp : (p : Qp p) ^ f ≠ 1 := by
    intro h1
    have := SemistableCompatibility.FrobeniusElementResidueDegree.norm_q (p := p) hf
    push_cast at this
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  by_cases hab : a = b
  · subst hab
    exact hp (mul_right_cancel₀ (pow_ne_zero _ (hu a)) (by rw [one_mul]; exact h.symm))
  · have hb : v b ^ f ≠ 0 := pow_ne_zero _ (hu b)
    have e := hv (fun l => ind {a} l - ind {b} l) f f hf (by
      rw [prod_diff v hu, Finset.prod_singleton, Finset.prod_singleton, h, mul_div_assoc, div_self hb, mul_one,
        zpow_natCast])
    have ea := congrFun e a
    simp [ind, hab] at ea

end
end IndicatorProductGenericity
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace PermutationMatrixInitialSegment
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pmR (R : Type) [CommRing R] {N : ℕ} (π : Equiv.Perm (Fin N)) : GL (Fin N) R :=
  ⟨π.symm.toPEquiv.toMatrix, π.toPEquiv.toMatrix, by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl], by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]⟩

theorem permMatrix_mul_diagonal_comp_mul_inv (R : Type) [CommRing R] {N : ℕ} (π : Equiv.Perm (Fin N)) (d : Fin N → R) :
    (pmR R π).val * Matrix.diagonal (d ∘ π) * (pmR R π)⁻¹.val = Matrix.diagonal d := by
  change π.symm.toPEquiv.toMatrix * Matrix.diagonal (d ∘ π) * π.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
  rw [Function.comp_id, Function.id_comp, Matrix.submatrix_diagonal_equiv]
  congr 1; funext l; simp

theorem baseOK_of_weights_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {m g : ℕ} {IsB : Sg E → Prop}
    {kB : ℕ → Sg E → ℕ} {IsA : Γ p → Prop} {lo hi : Γ p → ℤ} {ρ₀ : Γ p → GL (Fin m) (OE E)}
    {η₁ η₂ : ℕ → Γ p → (OE E)ˣ} {wt : Γ p → Fin m → ℤ} {ew₁ ew₂ : ℕ → Γ p → ℤ}
    (h : BasePointHypotheses H m g IsB kB IsA lo hi ρ₀ η₁ wt ew₁) (he : ∀ i, 1 ≤ i → i ≤ m → η₂ i = η₁ i)
    (hw : ∀ i, 1 ≤ i → i ≤ m → ew₂ i = ew₁ i) (hd : ∀ i δ, PhiModuleTheory.T.DBs (chL (η₂ i)) δ ![ew₂ i δ]) :
    BasePointHypotheses H m g IsB kB IsA lo hi ρ₀ η₂ wt ew₂ := by
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  refine ⟨h1, h2, h3, h4, hd, h6, h7, h8, h9, fun i δ σ i1 i2 hc hb => ?_, fun i i1 i2 => ?_,
    fun i σ i1 i2 hb => ?_, fun i i1 i2 => ?_, fun i i1 i2 => ?_, h15⟩
  · rw [hw i i1 i2]; exact h10 i δ σ i1 i2 hc hb
  · rw [he i i1 i2]; exact h11 i i1 i2
  · rw [he i i1 i2]; exact h12 i σ i1 i2 hb
  · rw [he i i1 i2]; exact h13 i i1 i2
  · rw [he i i1 i2]; exact h14 i i1 i2

theorem cmp_coset {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hB : Big H E)
    {δ δ' : Γ p} {σ : Sg E} (h1 : Cmp δ σ) (h2 : Cmp δ' σ) : δ⁻¹ * δ' ∈ H := by
  have hg : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  rw [← hg]
  rintro ⟨x, hx⟩
  have hxE : δ' x ∈ E := hB x (fun h hh => hx ⟨h, hh⟩) δ'
  have e1 := h1 ⟨δ' x, hxE⟩
  have e2 := h2 ⟨δ' x, hxE⟩
  change (δ⁻¹ * δ') x = x
  have e : δ⁻¹ (δ' x) = δ'⁻¹ (δ' x) := e1.symm.trans e2
  rw [AlgEquiv.mul_apply, e]
  change δ'.symm (δ' x) = x
  exact δ'.symm_apply_apply x

theorem invariant_iff_of_compatible_embedding {E : PadicCoeffField p} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (hB : Big H E) {Q : Γ p → Prop}
    (hQ : ∀ δ, ∀ s ∈ H, Q (δ * s) ↔ Q δ) {δ : Γ p} {σ : Sg E} (hc : Cmp δ σ) : Q (SemistableCompatibility.dOf σ) ↔ Q δ := by
  have hd : Cmp (SemistableCompatibility.dOf σ) σ := Classical.epsilon_spec (DiagonalExactPeriod.cmp_ex σ)
  have hs := cmp_coset ho hB hc hd
  have e : SemistableCompatibility.dOf σ = δ * (δ⁻¹ * SemistableCompatibility.dOf σ) := by group
  rw [e]; exact hQ δ _ hs

variable {n : ℕ} (S : SemistableCompatibility.WeightChangeStepData p n 1)

theorem sum_block_eq_mul_sum_count (k i : ℕ) (δ : Γ p) :
    ∑ l ∈ CrystallineCharacterProduct.initialPositions i, (k : ℤ) * S.dθ (S.blk l) δ = k * ∑ a, (S.cnt i a : ℤ) * S.dθ a δ := by
  rw [← Finset.mul_sum, ← Finset.sum_fiberwise (CrystallineCharacterProduct.initialPositions i) S.blk fun l => S.dθ (S.blk l) δ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2], Finset.sum_const, nsmul_eq_mul]
  congr 2
  simp only [SemistableCompatibility.WeightChangeStepData.cnt, CrystallineCharacterProduct.initialPositions, Finset.filter_filter]

theorem ewt_eq_sum_initialSegment (hew : ∀ i δ, S.ew i δ = partialWeightSum (S.w δ) i) (k i : ℕ) (δ : Γ p) :
    S.shiftedStepWeight k i δ = ∑ l ∈ CrystallineCharacterProduct.initialPositions i, S.wt k δ l := by
  rw [SemistableCompatibility.WeightChangeStepData.shiftedStepWeight, hew, partialWeightSum, CrystallineCharacterProduct.sum_ite_lt_eq_sum_initialSegment, ← sum_block_eq_mul_sum_count, ← Finset.sum_add_distrib]
  rfl

theorem partialSum_eq_sum_initialSegment (k i : ℕ) (δ : Γ p) : partialWeightSum (S.wt k δ) i = ∑ l ∈ CrystallineCharacterProduct.initialPositions i, S.wt k δ l := by
  rw [partialWeightSum, CrystallineCharacterProduct.sum_ite_lt_eq_sum_initialSegment]

theorem initialSegment_min (i : ℕ) : CrystallineCharacterProduct.initialPositions (n := n) (min i (n * 1)) = CrystallineCharacterProduct.initialPositions i := by
  ext l
  simp only [CrystallineCharacterProduct.initialPositions, Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, and_iff_left_iff_imp]
  intro _; exact l.isLt

end
end PermutationMatrixInitialSegment
end PeriodModule
end
