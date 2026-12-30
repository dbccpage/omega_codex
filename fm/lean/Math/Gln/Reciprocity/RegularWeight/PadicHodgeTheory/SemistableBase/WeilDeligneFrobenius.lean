import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
section

open scoped Matrix TensorProduct
open PadicHodge Matrix PeriodModule.SemistableToCrystallineMap

namespace PeriodModule
namespace WeilDeligneFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem r_pow (hL : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {C : LRep p m} {r : Γ p → Matrix (Fin m) (Fin m) (Qp p)}
    {N : Matrix (Fin m) (Fin m) (Qp p)} (hW : IsWeilDeligneRepOf H C r N) {g₀ : Γ p} (hg : g₀ ∈ H) {f : ℕ} (hd : Deg g₀ 0 f)
    (k : ℕ) : r (g₀ ^ (k + 1)) = r g₀ ^ (k + 1) := by
  obtain ⟨-, -, hmul, -⟩ := hL.str m H C r N hW
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ g₀, hmul _ (H.pow_mem hg _) _ hg ⟨_, _, PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd _⟩ ⟨_, _, hd⟩, ih, ← pow_succ]

theorem conj_pow (Y : GL (Fin m) (Qp p)) (A D : Matrix (Fin m) (Fin m) (Qp p)) (h : Y⁻¹.val * A * Y.val = D)
    (n : ℕ) : A ^ n * Y.val = Y.val * D ^ n := by
  have hAY : A * Y.val = Y.val * D := by
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, hAY, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

theorem frobenius_iterate_weilDeligneBasis (hL : SemistableCompatibility.T.WeilDeligneLaws p) {H H₀ : Subgroup (Γ p)} {C : LRep p m}
    {r : Γ p → Matrix (Fin m) (Fin m) (Qp p)} {N : Matrix (Fin m) (Fin m) (Qp p)}
    (hW : IsWeilDeligneRepOf H C r N) (W : GL (Fin m) (BstTensorQpBar p)) (hinv : ∀ g ∈ H₀, act σS C g W.val = W.val)
    (hfr : ∀ g ∈ H, ∀ a b, Deg g a b → (act σS C g W.val).map (algClosureTensorMap φS)^[b] =
      W.val.map (algClosureTensorMap φS)^[a] * (r g).map (algebraMap _ _))
    (hle : H₀ ≤ H) (Y : GL (Fin m) (Qp p)) (γ : Fin m → Qp p) {f : ℕ} {g₀ : Γ p} (hg : g₀ ∈ H)
    (hd : Deg g₀ 0 f) (hY : Y⁻¹.val * r g₀ * Y.val = diagonal fun j => γ j ^ f) {M : ℕ} (hM0 : 0 < M)
    (hM : g₀ ^ M ∈ H₀) :
    (W.val * Y.val.map (algebraMap (Qp p) (BstTensorQpBar p))).map (algClosureTensorMap φS)^[f * M] =
      W.val * Y.val.map (algebraMap (Qp p) (BstTensorQpBar p)) *
        (diagonal fun j => γ j ^ (f * M)).map (algebraMap (Qp p) (BstTensorQpBar p)) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have d1 : Deg (g₀ ^ (k + 1)) 0 (f * (k + 1)) := by simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd (k + 1)
  have e1 := hfr _ (hle hM) 0 (f * (k + 1)) d1
  rw [hinv _ hM, r_pow hL hW hg hd k] at e1
  simp only [Function.iterate_zero] at e1
  rw [Matrix.map_id] at e1
  have e2 : r g₀ ^ (k + 1) * Y.val = Y.val * diagonal fun j => γ j ^ (f * (k + 1)) := by
    rw [conj_pow Y _ _ hY, diagonal_pow]
    congr 2
    funext j
    rw [Pi.pow_apply, ← pow_mul]
  rw [← AlgHom.coe_pow, SemistablePeriodColumn.mapA_mul, AlgHom.coe_pow, e1, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.map_mul, e2, Matrix.map_mul]

end
end WeilDeligneFrobenius
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge Matrix PeriodModule.SemistableToCrystallineMap

namespace PeriodModule
namespace WeilDeligneBlockData
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem blkData (hL : SemistableCompatibility.T.WeilDeligneLaws p) {H' : Subgroup (Γ p)} {f : ℕ} {C : LRep p m} {γ : Fin m → Qp p}
    {blk lev : Fin m → ℕ} (hC : SemistableCompatibility.ChainC H' f C γ blk lev) :
    ∃ (Wm Wi : Matrix (Fin m) (Fin m) (BstTensorQpBar p)) (U : Subgroup (Γ p)), IsOpen (U : Set (Γ p)) ∧ U ≤ H' ∧
      Wi * Wm = 1 ∧ (∀ g ∈ U, act σS C g Wm = Wm) ∧
      ∀ g₀ ∈ H', Deg g₀ 0 f → ∀ M, 0 < M → g₀ ^ M ∈ U →
        Wm.map (algClosureTensorMap φS ^ (f * M)) = Wm * (diagonal fun j => γ j ^ (f * M)).map (algebraMap (Qp p) (BstTensorQpBar p)) := by
  obtain ⟨r, N, Y, hW, hY, -⟩ := hC
  have hW' := hW
  obtain ⟨-, U, W, hUo, hUle, hinv, -, hfr⟩ := hW'
  refine ⟨W.val * Y.val.map (algebraMap (Qp p) (BstTensorQpBar p)),
    Y⁻¹.val.map (algebraMap (Qp p) (BstTensorQpBar p)) * W⁻¹.val, U, hUo, hUle, ?_, fun g hg => ?_,
    fun g₀ hg hd M hM0 hM => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W⁻¹.val, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [SemistablePeriodColumn.act_mul_map_algebraMap, hinv g hg]
  · rw [AlgHom.coe_pow]
    exact WeilDeligneFrobenius.frobenius_iterate_weilDeligneBasis hL hW W hinv hfr hUle Y γ hg hd (hY g₀ hg hd) hM0 hM

end
end WeilDeligneBlockData
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace BlockPositionCount
noncomputable section

section comb
variable {n₀ m : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

def cnt (i : ℕ) (a : Fin n₀) : ℕ := (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i ∧ (o l).1 = a).card

variable {o}

theorem lt_of_blk (hO : SemistableCompatibility.OrdMono o) {l l' : Fin (n₀ * m)} (h : (o l).1 = (o l').1) (hj : (o l).2 < (o l').2) :
    l < l' := (hO l l' h).2 hj

theorem j_lt_cnt (hO : SemistableCompatibility.OrdMono o) {i : ℕ} {l : Fin (n₀ * m)} (hl : l.val < i) : (o l).2.val < cnt o i (o l).1 := by
  classical
  have hsub : (Finset.univ.filter fun j' : Fin m => j' ≤ (o l).2).image (fun j' => o.symm ((o l).1, j')) ⊆
      Finset.univ.filter fun l' : Fin (n₀ * m) => l'.val < i ∧ (o l').1 = (o l).1 := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨j', hj', rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    refine ⟨?_, by simp⟩
    rcases hj'.lt_or_eq with h | h
    · have : o.symm ((o l).1, j') < l := lt_of_blk hO (by simp) (by simpa using h)
      exact lt_trans (Fin.lt_def.1 this) hl
    · have : o.symm ((o l).1, j') = l := by rw [h]; simp
      rw [this]; exact hl
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at hcard
  have : ((Finset.univ.filter fun j' : Fin m => j' ≤ (o l).2)).card = (o l).2.val + 1 := by
    rw [show (Finset.univ.filter fun j' : Fin m => j' ≤ (o l).2) = Finset.Iic (o l).2 by ext; simp]
    simp
  unfold cnt
  omega

theorem lt_of_j_lt (hO : SemistableCompatibility.OrdMono o) {i : ℕ} {a : Fin n₀} {j : Fin m} (hj : j.val < cnt o i a) :
    (o.symm (a, j)).val < i := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ.filter fun l' : Fin (n₀ * m) => l'.val < i ∧ (o l').1 = a).image (fun l' => (o l').2) ⊆
      Finset.univ.filter fun j' : Fin m => j' < j := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨l', ⟨hl', ha⟩, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : l' < o.symm (a, j) := Fin.lt_def.2 (lt_of_lt_of_le hl' hcon)
    have := (hO l' (o.symm (a, j)) (by simp [ha])).1 h1
    simpa using this
  have hinj : Set.InjOn (fun l' => (o l').2)
      ↑(Finset.univ.filter fun l' : Fin (n₀ * m) => l'.val < i ∧ (o l').1 = a) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    apply o.injective
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  have : (Finset.univ.filter fun j' : Fin m => j' < j).card = j.val := by
    rw [show (Finset.univ.filter fun j' : Fin m => j' < j) = Finset.Iio j by ext; simp]
    simp
  unfold cnt at hj
  omega

end comb

section sums
variable {α : Type} [LinearOrder α]

theorem sum_initial_segment_le_of_strictMono (T I S : Finset α) (f : α → ℤ) (hf : StrictMonoOn f T) (hI : I ⊆ T)
    (hini : ∀ u ∈ I, ∀ t ∈ T, t < u → t ∈ I) (hS : S ⊆ T) (hc : S.card = I.card) :
    ∑ x ∈ I, f x ≤ ∑ x ∈ S, f x ∧ (∑ x ∈ S, f x = ∑ x ∈ I, f x → S = I) := by
  classical
  have hkey : ∀ s ∈ S \ I, ∀ t ∈ I \ S, f t < f s := by
    intro s hs t ht
    rw [Finset.mem_sdiff] at hs ht
    have hst : t < s := by
      rcases lt_or_ge s t with h | h
      · exact absurd (hini t ht.1 s (hS hs.1) h) hs.2
      · exact lt_of_le_of_ne h (fun e => hs.2 (e ▸ ht.1))
    exact hf (hI ht.1) (hS hs.1) hst
  have hcd : (S \ I).card = (I \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S I
    have h2 := Finset.card_sdiff_add_card_inter I S
    rw [Finset.inter_comm] at h2
    omega
  have eS : ∑ x ∈ S, f x = ∑ x ∈ S \ I, f x + ∑ x ∈ S ∩ I, f x := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : S ∩ I ⊆ S)]
    congr 2; ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have eI : ∑ x ∈ I, f x = ∑ x ∈ I \ S, f x + ∑ x ∈ S ∩ I, f x := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right : S ∩ I ⊆ I)]
    congr 2; ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rcases (I \ S).eq_empty_or_nonempty with he | hne
  · have he' : S \ I = ∅ := Finset.card_eq_zero.1 (by rw [hcd, he, Finset.card_empty])
    refine ⟨by simp [eS, eI, he, he'], fun _ => ?_⟩
    have h1 : S ⊆ I := Finset.sdiff_eq_empty_iff_subset.1 he'
    have h2 : I ⊆ S := Finset.sdiff_eq_empty_iff_subset.1 he
    exact Finset.Subset.antisymm h1 h2
  · obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image (I \ S) f hne
    have hlt : ∑ x ∈ I \ S, f x < ∑ x ∈ S \ I, f x := by
      have h1 : ∑ x ∈ I \ S, f x ≤ (I \ S).card • f t₀ := Finset.sum_le_card_nsmul _ _ _ hmax
      have h2 : (S \ I).card • (f t₀ + 1) ≤ ∑ x ∈ S \ I, f x :=
        Finset.card_nsmul_le_sum _ _ _ fun s hs => hkey s hs t₀ ht₀
      have hpos : 0 < (I \ S).card := Finset.card_pos.2 hne
      rw [hcd] at h2
      simp only [nsmul_eq_mul, mul_add, mul_one] at h1 h2
      have : (0 : ℤ) < ((I \ S).card : ℤ) := by exact_mod_cast hpos
      linarith
    refine ⟨by rw [eS, eI]; linarith, fun h => ?_⟩
    rw [eS, eI] at h
    linarith

end sums

end
end BlockPositionCount
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge Finset

namespace PeriodModule
namespace BlockCountDetermination
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

def nz (β : ℕ → Qp p) (x : ℕ) : Qp p := if β x = 0 then 1 else β x

theorem nz_ne (β : ℕ → Qp p) (x : ℕ) : nz β x ≠ 0 := by
  unfold nz; split_ifs with h
  · exact one_ne_zero
  · exact h

theorem nz_eq {β : ℕ → Qp p} {x : ℕ} (h : β x ≠ 0) : nz β x = β x := by
  unfold nz; rw [if_neg h]

theorem prod_single {ι : Type} (β' : ℕ → Qp p) (hβ : ∀ x, β' x ≠ 0) (k : ℕ) (T : Finset ι) (h : ι → ℕ) :
    (∑ l ∈ T, Finsupp.single (h l) (1 : ℤ)).prod (fun x n => β' x ^ (n * (k : ℤ))) = ∏ l ∈ T, β' (h l) ^ k := by
  rw [← Finsupp.prod_finsetSum_index]
  · refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finsupp.prod_single_index (by simp)]
    simp
  · intro x; simp
  · intro x n₁ n₂; rw [add_mul, zpow_add₀ (hβ x)]

theorem single_apply_sum {ι : Type} (T : Finset ι) (h : ι → ℕ) (x : ℕ) :
    (∑ l ∈ T, Finsupp.single (h l) (1 : ℤ)) x = ((T.filter fun l => h l = x).card : ℤ) := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_boole]

theorem prod_fib {ι κ : Type} [DecidableEq κ] [Fintype κ] (T : Finset ι) (q : ι → κ) (b : κ → Qp p) :
    ∏ l ∈ T, b (q l) = ∏ a, b a ^ (T.filter fun l => q l = a).card := by
  rw [← Finset.prod_fiberwise T q (fun l => b (q l))]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_congr rfl (fun l hl => by rw [(Finset.mem_filter.1 hl).2]), Finset.prod_const]

theorem p_zpow_eq_one {j : ℤ} (h : (p : Qp p) ^ j = 1) : j = 0 := by
  have e2 := congrArg norm h
  rw [norm_zpow, norm_one] at e2
  have hp0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hlt : ‖(p : Qp p)‖ < 1 := by
    have : (p : Qp p) = ((p : ℚ_[p]) : Qp p) := by simp
    rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
  exact zpow_right_injective₀ hp0 hlt.ne (e2.trans (zpow_zero _).symm)

variable (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

def pr (b : Fin n₀ → Qp p) (γ : Fin n₀ → Fin m → Qp p) (T : Finset (Fin (n₀ * m))) : Qp p :=
  ∏ l ∈ T, b (o l).1 * γ (o l).1 (o l).2

variable {o}

theorem prod_frobeniusEigenvalues_eq (b : Fin n₀ → Qp p) (γ : Fin n₀ → Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ)
    (hβ : ∀ j, β (blk j) ≠ 0) (hγ : ∀ a j, γ a j = β (blk j) * (p : Qp p) ^ lev j) (k : ℕ) (T : Finset (Fin (n₀ * m))) :
    pr o b γ T ^ k = (∏ a, b a ^ ((T.filter fun l => (o l).1 = a).card * k)) *
      (∏ l ∈ T, nz β (blk (o l).2) ^ k) * (p : Qp p) ^ ((∑ l ∈ T, lev (o l).2) * k) := by
  unfold pr
  have e1 : ∀ l ∈ T, b (o l).1 * γ (o l).1 (o l).2 =
      b (o l).1 * nz β (blk (o l).2) * (p : Qp p) ^ lev (o l).2 := fun l _ => by
    rw [hγ, nz_eq (hβ _), mul_assoc]
  rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    mul_pow, mul_pow, prod_fib T (fun l => (o l).1) b, ← Finset.prod_pow, ← Finset.prod_pow, ← pow_mul]
  congr 2
  exact Finset.prod_congr rfl fun a _ => by rw [← pow_mul]

theorem counts (b : Fin n₀ → Qp p) (γ : Fin n₀ → Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ)
    (hb : ∀ a, b a ≠ 0) (hβ : ∀ j, β (blk j) ≠ 0) (hG : SemistableCompatibility.IsGenericFrobeniusValues b β)
    (hγ : ∀ a j, γ a j = β (blk j) * (p : Qp p) ^ lev j) (k : ℕ) (hk : 0 < k) (S I : Finset (Fin (n₀ * m)))
    (h : pr o b γ S ^ k = pr o b γ I ^ k) :
    (∀ a, (S.filter fun l => (o l).1 = a).card = (I.filter fun l => (o l).1 = a).card) ∧
    (∀ x, (S.filter fun l => blk (o l).2 = x).card = (I.filter fun l => blk (o l).2 = x).card) ∧
    ∑ l ∈ S, lev (o l).2 = ∑ l ∈ I, lev (o l).2 := by
  set cS : ℕ →₀ ℤ := ∑ l ∈ S, Finsupp.single (blk (o l).2) (1 : ℤ) with hcS
  set cI : ℕ →₀ ℤ := ∑ l ∈ I, Finsupp.single (blk (o l).2) (1 : ℤ) with hcI
  set e : Fin n₀ → ℤ := fun a => ((S.filter fun l => (o l).1 = a).card : ℤ) - (I.filter fun l => (o l).1 = a).card
  set j : ℤ := ((∑ l ∈ I, lev (o l).2 : ℕ) : ℤ) * k - ((∑ l ∈ S, lev (o l).2 : ℕ) : ℤ) * k
  have hnz : ∀ x, nz β x ≠ 0 := nz_ne β
  have hX : ∏ a, b a ^ (e a * k) = (∏ a, b a ^ ((S.filter fun l => (o l).1 = a).card * k)) /
      ∏ a, b a ^ ((I.filter fun l => (o l).1 = a).card * k) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [e]
    rw [sub_mul, zpow_sub₀ (hb a)]
    norm_cast
  have hsupp : ∀ x ∈ (cS - cI).support, β x ≠ 0 := by
    intro x hx
    by_contra h0
    have h1 : ∀ l ∈ S, blk (o l).2 ≠ x := fun l _ e1 => hβ _ (e1 ▸ h0)
    have h2 : ∀ l ∈ I, blk (o l).2 ≠ x := fun l _ e1 => hβ _ (e1 ▸ h0)
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, hcS, hcI, single_apply_sum, single_apply_sum,
      Finset.filter_false_of_mem h1, Finset.filter_false_of_mem h2] at hx
    simp at hx
  have hY : ∏ x ∈ (cS - cI).support, β x ^ ((cS - cI) x * k) =
      (∏ l ∈ S, nz β (blk (o l).2) ^ k) / ∏ l ∈ I, nz β (blk (o l).2) ^ k := by
    have e1 : ∏ x ∈ (cS - cI).support, β x ^ ((cS - cI) x * k) =
        (cS - cI).prod fun x n => nz β x ^ (n * (k : ℤ)) := by
      unfold Finsupp.prod
      exact Finset.prod_congr rfl fun x hx => by show _ = nz β x ^ _; rw [nz_eq (hsupp x hx)]
    have e2 : (-cI).prod (fun x n => nz β x ^ (n * (k : ℤ))) = (cI.prod fun x n => nz β x ^ (n * (k : ℤ)))⁻¹ := by
      rw [Finsupp.prod_neg_index (fun x => by simp)]
      unfold Finsupp.prod
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun x _ => by simp only; rw [neg_mul, zpow_neg]
    rw [e1, sub_eq_add_neg, Finsupp.prod_add_index' (fun x => by simp)
      (fun x n₁ n₂ => by rw [add_mul, zpow_add₀ (hnz x)]), e2, ← div_eq_mul_inv, hcS, hcI,
      prod_single _ hnz, prod_single _ hnz]
  have key : (∏ a, b a ^ (e a * k)) * (∏ x ∈ (cS - cI).support, β x ^ ((cS - cI) x * k)) = (p : Qp p) ^ j := by
    rw [hX, hY]
    have hS := prod_frobeniusEigenvalues_eq (o := o) b γ β blk lev hβ hγ k S
    have hI := prod_frobeniusEigenvalues_eq (o := o) b γ β blk lev hβ hγ k I
    rw [h, hI] at hS
    have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hB0 : ∀ T : Finset (Fin (n₀ * m)), (∏ a, b a ^ ((T.filter fun l => (o l).1 = a).card * k)) ≠ 0 :=
      fun T => Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hb a)
    have hN0 : ∀ T : Finset (Fin (n₀ * m)), (∏ l ∈ T, nz β (blk (o l).2) ^ k) ≠ 0 :=
      fun T => Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hnz _)
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (hB0 I) (hN0 I))]
    simp only [j]
    rw [zpow_sub₀ hp0]
    field_simp
    have := hS.symm
    rw [← zpow_natCast, ← zpow_natCast] at this
    push_cast at this ⊢
    linear_combination this
  obtain ⟨he, he'⟩ := hG e (cS - cI) k j hk key
  refine ⟨fun a => ?_, fun x => ?_, ?_⟩
  · have := congrFun he a
    simp only [e, Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  · have := congrArg (fun c : ℕ →₀ ℤ => c x) he'
    simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero, hcS, hcI, single_apply_sum] at this
    exact_mod_cast this
  · rw [he, he'] at key
    simp only [Pi.zero_apply, zero_mul, zpow_zero, Finset.prod_const_one, Finsupp.support_zero, Finset.prod_empty,
      mul_one] at key
    have h0 := p_zpow_eq_one key.symm
    simp only [j, sub_eq_zero] at h0
    have := mul_right_cancel₀ (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0) h0
    exact_mod_cast this.symm

end
end BlockCountDetermination
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge Finset

namespace PeriodModule
namespace InitialBlockSegments
noncomputable section
variable {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}

def initialSegment₂ (n : ℕ) (i : ℕ) : Finset (Fin n) := univ.filter fun l => l.val < i

theorem mem_initialSegment_iff {n i : ℕ} (l : Fin n) : l ∈ initialSegment₂ n i ↔ l.val < i := by simp [initialSegment₂]

theorem blk_le_iff (blk : Fin m → ℕ) (hm : Monotone blk) (x : ℕ) (j : Fin m) :
    blk j ≤ x ↔ j.val < (univ.filter fun j' : Fin m => blk j' ≤ x).card := by
  constructor
  · intro h
    have hsub : Finset.Iic j ⊆ univ.filter fun j' : Fin m => blk j' ≤ x := by
      intro j' hj'
      simp only [Finset.mem_Iic] at hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hm hj').trans h
    have := Finset.card_le_card hsub
    simp at this
    omega
  · intro h
    by_contra hc
    push Not at hc
    have hsub : (univ.filter fun j' : Fin m => blk j' ≤ x) ⊆ Finset.Iio j := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [Finset.mem_Iio]
      by_contra h2
      push Not at h2
      have := hm h2
      omega
    have := Finset.card_le_card hsub
    simp at this
    omega

theorem ps_le (hO : SemistableCompatibility.OrdMono o) (blk : Fin m → ℕ) (hm : Monotone blk) (i : ℕ) (S : Finset (Fin (n₀ * m)))
    (h1 : ∀ a, (S.filter fun l => (o l).1 = a).card = ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a).card)
    (a : Fin n₀) (x : ℕ) :
    (S.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card ≤
      ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card := by
  set c := ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a).card with hc
  set e := (univ.filter fun j' : Fin m => blk j' ≤ x).card with he
  have hcnt : c = BlockPositionCount.cnt o i a := by
    simp only [hc, BlockPositionCount.cnt, initialSegment₂, Finset.filter_filter]
  have hSe : (S.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card ≤ e := by
    refine Finset.card_le_card_of_injOn (fun l => (o l).2) (fun l hl => ?_) (fun l hl l' hl' hll => ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
      simp [hl.2.2]
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl hl'
      exact o.injective (Prod.ext (hl.2.1.trans hl'.2.1.symm) hll)
  have hSc : (S.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card ≤ c := by
    rw [hc, ← h1 a]
    exact Finset.card_le_card fun l hl => by
      simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1⟩
  rcases le_or_gt c e with hce | hce
  ·
    refine hSc.trans (le_of_eq ?_)
    rw [hc]; congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, initialSegment₂]
    constructor
    · rintro ⟨hl, ha⟩
      refine ⟨hl, ha, (blk_le_iff blk hm x _).2 ?_⟩
      have := BlockPositionCount.j_lt_cnt hO hl
      rw [ha, ← hcnt] at this
      omega
    · rintro ⟨hl, ha, -⟩; exact ⟨hl, ha⟩
  ·
    refine hSe.trans ?_
    rw [he]
    refine Finset.card_le_card_of_injOn (fun j => o.symm (a, j)) (fun j hj => ?_) (fun j _ j' _ hjj => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      have hj' := (blk_le_iff blk hm x j).1 hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_initialSegment_iff, Equiv.apply_symm_apply]
      refine ⟨?_, trivial, hj⟩
      refine BlockPositionCount.lt_of_j_lt hO ?_
      rw [← hcnt]; omega
    · have := congrArg o hjj
      simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and] at this
      exact this

end
end InitialBlockSegments
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge Finset

namespace PeriodModule
namespace InitialSegmentUniqueness
noncomputable section
variable {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
open InitialBlockSegments

theorem card_le_sum {T : Finset (Fin (n₀ * m))} (blk : Fin m → ℕ) (x : ℕ) :
    (T.filter fun l => blk (o l).2 ≤ x).card = ∑ x' ∈ range (x + 1), (T.filter fun l => blk (o l).2 = x').card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => blk (o l).2) (t := range (x + 1))]
  · refine Finset.sum_congr rfl fun x' hx' => ?_
    congr 1; ext l
    simp only [Finset.mem_filter, Finset.mem_range] at hx' ⊢
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at hl ⊢
    omega

theorem card_blk_sum {T : Finset (Fin (n₀ * m))} (blk : Fin m → ℕ) (x : ℕ) :
    (T.filter fun l => blk (o l).2 ≤ x).card = ∑ a, (T.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => (o l).1) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]
  congr 1; ext l; simp only [Finset.mem_filter]; tauto

theorem ps_eq (hO : SemistableCompatibility.OrdMono o) (blk : Fin m → ℕ) (hm : Monotone blk) (i : ℕ) (S : Finset (Fin (n₀ * m)))
    (h1 : ∀ a, (S.filter fun l => (o l).1 = a).card = ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a).card)
    (h2 : ∀ x, (S.filter fun l => blk (o l).2 = x).card = ((initialSegment₂ (n₀ * m) i).filter fun l => blk (o l).2 = x).card)
    (a : Fin n₀) (x : ℕ) :
    (S.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card =
      ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card := by
  have htot : ∑ a, (S.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card =
      ∑ a, ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card := by
    rw [← card_blk_sum, ← card_blk_sum, card_le_sum, card_le_sum]
    exact Finset.sum_congr rfl fun x' _ => h2 x'
  have hle := ps_le hO blk hm i S h1
  exact (Finset.sum_eq_sum_iff_of_le fun a _ => hle a x).1 htot a (mem_univ a)

theorem cnt_split (T : Finset (Fin (n₀ * m))) (blk : Fin m → ℕ) (a : Fin n₀) (x : ℕ) :
    (T.filter fun l => (o l).1 = a ∧ blk (o l).2 = x).card +
      (if x = 0 then 0 else (T.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x - 1).card) =
    (T.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := T.filter fun l => (o l).1 = a ∧ blk (o l).2 ≤ x)
    (fun l => blk (o l).2 = x), Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1; ext l; simp only [Finset.mem_filter]; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨h2, by omega⟩, h3⟩
    · rintro ⟨h1, ⟨h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · split_ifs with hx
    · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro l - ⟨⟨-, h⟩, h'⟩; omega
    · congr 1; ext l; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨h2, by omega⟩, by omega⟩
      · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨h1, h2, by omega⟩

theorem ax_eq (hO : SemistableCompatibility.OrdMono o) (blk : Fin m → ℕ) (hm : Monotone blk) (i : ℕ) (S : Finset (Fin (n₀ * m)))
    (h1 : ∀ a, (S.filter fun l => (o l).1 = a).card = ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a).card)
    (h2 : ∀ x, (S.filter fun l => blk (o l).2 = x).card = ((initialSegment₂ (n₀ * m) i).filter fun l => blk (o l).2 = x).card)
    (a : Fin n₀) (x : ℕ) :
    (S.filter fun l => (o l).1 = a ∧ blk (o l).2 = x).card =
      ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a ∧ blk (o l).2 = x).card := by
  have e1 := cnt_split (o := o) S blk a x
  have e2 := cnt_split (o := o) (initialSegment₂ (n₀ * m) i) blk a x
  have p1 := ps_eq hO blk hm i S h1 h2 a x
  split_ifs at e1 e2 with hx
  · omega
  · have p2 := ps_eq hO blk hm i S h1 h2 a (x - 1); omega

theorem eq_initial_segment_of_sum_eq (hO : SemistableCompatibility.OrdMono o) (blk lev : Fin m → ℕ) (hm : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (i : ℕ) (S : Finset (Fin (n₀ * m)))
    (h1 : ∀ a, (S.filter fun l => (o l).1 = a).card = ((initialSegment₂ (n₀ * m) i).filter fun l => (o l).1 = a).card)
    (h2 : ∀ x, (S.filter fun l => blk (o l).2 = x).card = ((initialSegment₂ (n₀ * m) i).filter fun l => blk (o l).2 = x).card)
    (h3 : ∑ l ∈ S, lev (o l).2 = ∑ l ∈ initialSegment₂ (n₀ * m) i, lev (o l).2) : S = initialSegment₂ (n₀ * m) i := by
  set I := initialSegment₂ (n₀ * m) i with hI
  let key : Fin (n₀ * m) → Fin n₀ × ℕ := fun l => ((o l).1, blk (o l).2)
  let F : Fin (n₀ * m) → ℤ := fun l => (lev (o l).2 : ℤ)
  have exists_place_above₆ : ∀ T : Finset (Fin (n₀ * m)), ∑ l ∈ T, F l = ∑ y ∈ univ.image key, ∑ l ∈ T.filter (fun l => key l = y), F l :=
    fun T => (Finset.sum_fiberwise_of_maps_to (fun l _ => mem_image_of_mem key (mem_univ l)) _).symm
  have hkey : ∀ (T : Finset (Fin (n₀ * m))) (y : Fin n₀ × ℕ),
      T.filter (fun l => key l = y) = T.filter (fun l => (o l).1 = y.1 ∧ blk (o l).2 = y.2) := by
    intro T y; congr 1; ext l; simp only [key, Prod.ext_iff]
  have hone : ∀ y, ∑ l ∈ I.filter (fun l => key l = y), F l ≤ ∑ l ∈ S.filter (fun l => key l = y), F l ∧
      (∑ l ∈ S.filter (fun l => key l = y), F l = ∑ l ∈ I.filter (fun l => key l = y), F l →
        S.filter (fun l => key l = y) = I.filter (fun l => key l = y)) := by
    intro y
    refine BlockPositionCount.sum_initial_segment_le_of_strictMono (univ.filter fun l => key l = y) _ _ F ?_ ?_ ?_ ?_ ?_
    · intro l hl l' hl' hll
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hl hl'
      have hA : (o l).1 = (o l').1 := by have := congrArg Prod.fst (hl.trans hl'.symm); simpa [key] using this
      have hB : blk (o l).2 = blk (o l').2 := by have := congrArg Prod.snd (hl.trans hl'.symm); simpa [key] using this
      have hj := (hO l l' hA).1 hll
      simp only [F]
      exact_mod_cast hlev _ _ hB hj
    · exact Finset.filter_subset_filter _ (Finset.subset_univ _)
    · intro u hu t ht htu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hI, mem_initialSegment_iff] at hu ht ⊢
      exact ⟨lt_trans (Fin.lt_def.1 htu) hu.1, ht⟩
    · exact Finset.filter_subset_filter _ (Finset.subset_univ _)
    · rw [hkey, hkey]; exact ax_eq hO blk hm i S h1 h2 y.1 y.2
  have htot : ∑ y ∈ univ.image key, ∑ l ∈ I.filter (fun l => key l = y), F l =
      ∑ y ∈ univ.image key, ∑ l ∈ S.filter (fun l => key l = y), F l := by
    rw [← exists_place_above₆, ← exists_place_above₆]; simp only [F]; exact_mod_cast h3.symm
  have heach := (Finset.sum_eq_sum_iff_of_le fun y _ => (hone y).1).1 htot
  ext l
  have e := (hone (key l)).2 (heach (key l) (mem_image_of_mem key (mem_univ l))).symm
  constructor
  · intro hl
    have : l ∈ S.filter (fun l' => key l' = key l) := Finset.mem_filter.2 ⟨hl, rfl⟩
    rw [e] at this; exact (Finset.mem_filter.1 this).1
  · intro hl
    have : l ∈ I.filter (fun l' => key l' = key l) := Finset.mem_filter.2 ⟨hl, rfl⟩
    rw [← e] at this; exact (Finset.mem_filter.1 this).1

theorem simple {p : ℕ} [Fact p.Prime] (hO : SemistableCompatibility.OrdMono o) (b : Fin n₀ → Qp p) (γ : Fin n₀ → Fin m → Qp p) (β : ℕ → Qp p)
    (blk lev : Fin m → ℕ) (hb : ∀ a, b a ≠ 0) (hβ : ∀ j, β (blk j) ≠ 0) (hG : SemistableCompatibility.IsGenericFrobeniusValues b β)
    (hγ : ∀ a j, γ a j = β (blk j) * (p : Qp p) ^ lev j) (hm : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (k : ℕ) (hk : 0 < k) (i : ℕ) (S : Finset (Fin (n₀ * m)))
    (h : BlockCountDetermination.pr o b γ S ^ k = BlockCountDetermination.pr o b γ (initialSegment₂ (n₀ * m) i) ^ k) : S = initialSegment₂ (n₀ * m) i := by
  obtain ⟨h1, h2, h3⟩ := BlockCountDetermination.counts b γ β blk lev hb hβ hG hγ k hk S _ h
  exact eq_initial_segment_of_sum_eq hO blk lev hm hlev i S h1 h2 h3

end
end InitialSegmentUniqueness
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace BlockCopiesTriangular
noncomputable section
variable {n₀ m : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)

def eo : Fin (n₀ * m) ≃ (Σ _ : Fin n₀, Fin m) := o.trans (Equiv.sigmaEquivProd (Fin n₀) (Fin m)).symm

def bT {R : Type} [Zero R] (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) R :=
  (Matrix.blockDiagonal' fun _ : Fin n₀ => M).submatrix (eo o) (eo o)

variable {o}

theorem bT_apply_eq_ite {R : Type} [Zero R] (M : Matrix (Fin m) (Fin m) R) (l l' : Fin (n₀ * m)) :
    bT o M l l' = if (o l).1 = (o l').1 then M (o l).2 (o l').2 else 0 := by
  by_cases h : (o l).1 = (o l').1
  · simp [bT, eo, Matrix.blockDiagonal'_apply, h]
  · simp [bT, eo, Matrix.blockDiagonal'_apply, h]

theorem bT_mul_bT {R : Type} [CommRing R] (M M' : Matrix (Fin m) (Fin m) R) : bT o M * bT o M' = bT o (M * M') := by
  unfold bT
  rw [Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_mul]

theorem bT_one_eq_one {R : Type} [CommRing R] : bT o (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  unfold bT
  show (Matrix.blockDiagonal' (1 : ∀ _ : Fin n₀, Matrix (Fin m) (Fin m) R)).submatrix _ _ = 1
  rw [Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

theorem bT_map_eq_bT_map {R S : Type} [Zero R] [Zero S] (M : Matrix (Fin m) (Fin m) R) (f : R → S) (hf : f 0 = 0) :
    (bT o M).map f = bT o (M.map f) := by
  ext l l'
  simp only [Matrix.map_apply, bT_apply_eq_ite]
  split_ifs <;> simp [hf]

theorem bT_smul_eq_smul {R : Type} [CommRing R] (c : R) (M : Matrix (Fin m) (Fin m) R) : bT o (c • M) = c • bT o M := by
  ext l l'; simp only [bT_apply_eq_ite, Matrix.smul_apply]; split_ifs <;> simp

theorem bT_add_eq_add {R : Type} [CommRing R] (M M' : Matrix (Fin m) (Fin m) R) : bT o (M + M') = bT o M + bT o M' := by
  ext l l'; simp only [bT_apply_eq_ite, Matrix.add_apply]; split_ifs <;> simp

theorem bT_finset_sum {R ι : Type} [CommRing R] (s : Finset ι) (M : ι → Matrix (Fin m) (Fin m) R) :
    bT o (∑ k ∈ s, M k) = ∑ k ∈ s, bT o (M k) := by
  ext l l'; simp only [bT_apply_eq_ite, Matrix.sum_apply]; split_ifs <;> simp

theorem bT_diagonal {R : Type} [CommRing R] (d : Fin m → R) :
    bT o (Matrix.diagonal d) = Matrix.diagonal fun l => d (o l).2 := by
  ext l l'
  simp only [bT_apply_eq_ite, Matrix.diagonal_apply]
  by_cases h : l = l'
  · subst h; simp
  · have : o l ≠ o l' := fun e => h (o.injective e)
    by_cases h1 : (o l).1 = (o l').1
    · have h2 : (o l).2 ≠ (o l').2 := fun e => this (Prod.ext h1 e)
      simp [h1, h2, h]
    · simp [h1, h]

theorem diag_comm {R : Type} [CommRing R] (d : Fin n₀ → R) (M : Matrix (Fin m) (Fin m) R) :
    Matrix.diagonal (fun l => d (o l).1) * bT o M = bT o M * Matrix.diagonal (fun l => d (o l).1) := by
  ext l l'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, bT_apply_eq_ite]
  split_ifs with h
  · rw [h]; ring
  · simp

theorem bT_apply_eq_zero_of_upperTriangular (hO : SemistableCompatibility.OrdMono o) {R : Type} [Zero R] (M : Matrix (Fin m) (Fin m) R)
    (hM : ∀ a b, b < a → M a b = 0) (l l' : Fin (n₀ * m)) (h : l' < l) : bT o M l l' = 0 := by
  rw [bT_apply_eq_ite]
  split_ifs with h1
  · exact hM _ _ ((hO l' l h1.symm).1 h)
  · rfl

theorem bT_apply_self {R : Type} [Zero R] (M : Matrix (Fin m) (Fin m) R) (l : Fin (n₀ * m)) :
    bT o M l l = M (o l).2 (o l).2 := by
  rw [bT_apply_eq_ite, if_pos rfl]

end
end BlockCopiesTriangular
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace CompatibleEmbeddingCoset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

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

end
end CompatibleEmbeddingCoset
end PeriodModule
end
