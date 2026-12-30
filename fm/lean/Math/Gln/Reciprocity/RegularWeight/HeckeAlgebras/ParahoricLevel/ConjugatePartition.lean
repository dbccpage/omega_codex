import Gln.Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.GaleRyser
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
section

open scoped Classical

noncomputable section
namespace SemistableCompatibility
namespace PartitionOfConjugate
open Finset

section
variable (d : ℕ → ℕ) (R : ℕ)

def cl (t : ℕ) : ℕ := ((range R).filter fun i => t < d i).card

variable {d R} (ha : ∀ i, d (i + 1) ≤ d i) (hz : ∀ i, R ≤ i → d i = 0)
include ha hz

theorem cl_iff (t i : ℕ) : i < cl d R t ↔ t < d i := by
  have hA : Antitone d := antitone_nat_of_succ_le ha
  constructor
  · intro h
    by_contra h'
    have hs : (range R).filter (fun i' => t < d i') ⊆ range i := fun i' hi' => by
      simp only [mem_filter, mem_range] at hi' ⊢
      by_contra h2
      exact h' (lt_of_lt_of_le hi'.2 (hA (by omega)))
    have := card_le_card hs
    rw [card_range] at this
    unfold cl at h; omega
  · intro h
    have hiR : i < R := by
      by_contra h2; rw [hz i (by omega)] at h; omega
    have hs : range (i + 1) ⊆ (range R).filter (fun i' => t < d i') := fun i' hi' => by
      simp only [mem_filter, mem_range] at hi' ⊢
      exact ⟨by omega, lt_of_lt_of_le h (hA (by omega))⟩
    have := card_le_card hs
    rw [card_range] at this
    unfold cl; omega

omit ha hz in
theorem cl_le (t : ℕ) : cl d R t ≤ R := by
  unfold cl; exact (card_filter_le _ _).trans (card_range R).le

theorem cl_filter (t : ℕ) : (range R).filter (fun i => t < d i) = range (cl d R t) := by
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · intro h; exact (cl_iff ha hz t i).2 h.2
  · intro h; exact ⟨lt_of_lt_of_le h (cl_le t), (cl_iff ha hz t i).1 h⟩

end

def lamP (d : ℕ → ℕ) (R : ℕ) : Multiset ℕ := (range (d 0)).val.map (cl d R)

variable {d : ℕ → ℕ} {R : ℕ} (ha : ∀ i, d (i + 1) ≤ d i) (hp : ∀ i < R, 0 < d i) (hz : ∀ i, R ≤ i → d i = 0)
include ha hz

theorem conj_eq (i : ℕ) : ((lamP d R).filter fun x => i < x).card = d i := by
  have hA : Antitone d := antitone_nat_of_succ_le ha
  rw [lamP, Multiset.filter_map, Multiset.card_map]
  have e : Multiset.filter ((fun x => i < x) ∘ cl d R) (range (d 0)).val = ((range (d 0)).filter fun t => t < d i).val := by
    rw [Finset.filter_val]
    exact Multiset.filter_congr fun t _ => by simp only [Function.comp]; exact cl_iff ha hz t i
  rw [e, Finset.card_val]
  have : (range (d 0)).filter (fun t => t < d i) = range (d i) := by
    ext t; simp only [mem_filter, mem_range]
    have := hA (Nat.zero_le i); constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [this, card_range]

theorem rank_eq (k : ℕ) : NormFunctor.GaleRyserInequalities.jordanTypePowerRank (lamP d R) k = ∑ i ∈ (range R).filter (fun i => k ≤ i), d i := by
  have hA : Antitone d := antitone_nat_of_succ_le ha
  have e1 : ∀ t, cl d R t - k = ∑ i ∈ range R, if k ≤ i ∧ t < d i then 1 else 0 := fun t => by
    rw [← card_filter]
    have : (range R).filter (fun i => k ≤ i ∧ t < d i) = ((range R).filter fun i => t < d i).filter fun i => k ≤ i := by
      rw [filter_filter]; exact filter_congr fun i _ => and_comm
    rw [this, cl_filter ha hz]
    have : (range (cl d R t)).filter (fun i => k ≤ i) = Ico k (cl d R t) := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]
  rw [NormFunctor.GaleRyserInequalities.jordanTypePowerRank, lamP, Multiset.map_map]
  change ((range (d 0)).val.map fun t => cl d R t - k).sum = _
  rw [← Finset.sum_eq_multiset_sum]
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hk : k ≤ i
  · simp only [hk, true_and, if_true]
    rw [← card_filter]
    have : (range (d 0)).filter (fun t => t < d i) = range (d i) := by
      ext t; simp only [mem_filter, mem_range]
      have := hA (Nat.zero_le i); constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [this, card_range]
  · simp [hk]

include hp in
theorem sup_eq : (lamP d R).sup = R := by
  have hL0 : cl d R 0 = R := by
    unfold cl; rw [filter_true_of_mem fun i hi => hp i (mem_range.1 hi), card_range]
  apply le_antisymm
  · refine Multiset.sup_le.2 fun x hx => ?_
    rw [lamP, Multiset.mem_map] at hx
    obtain ⟨t, -, rfl⟩ := hx
    exact cl_le t
  · by_cases h0 : d 0 = 0
    · by_contra h; exact absurd (hp 0 (by omega)) (by omega)
    · calc R = cl d R 0 := hL0.symm
        _ ≤ _ := Multiset.le_sup (Multiset.mem_map.2 ⟨0, by simp; omega, rfl⟩)

end PartitionOfConjugate
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
section loc
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
def RowAt (β : SymplecticTransfer.Blocks (n₀ * m)) {Ks : ℕ} (S : Fin Ks → WeightChangeStepData p n₀ m) : Prop :=
  ∀ k : Fin Ks, k.val + 1 = Ks → ∃ ρ : Fin (n₀ * m) → Qp p, ∀ f, 0 < f →
    SwapPath ((p : Qp p) ^ f) (fun l => (S k).twistedFrobeniusEigenvalue 1 l ^ f) (fun l => ρ l ^ f) ∧
    ∀ a b, a ≠ b → β.blk a = β.blk b → ρ a ^ f ≠ (p : Qp p) ^ f * ρ b ^ f
def IsRowType {N : ℕ} (β : SymplecticTransfer.Blocks N) (J : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  ∃ lam : Multiset ℕ, lam.sum = N ∧ (∀ k, NormFunctor.GaleRyserInequalities.jordanTypePowerRank lam k ≤ rkJ J k) ∧ β.r = lam.sup ∧
    ∀ i : Fin lam.sup, AutomorphicTensorProduct.sz β i = NormFunctor.GaleRyserInequalities.conjugatePartitionParts lam i
end loc
section glob
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n₀ m : ℕ}
def RowInv {N : ℕ} (K : Fld) (row : Ideal Zb → SymplecticTransfer.Blocks N) : Prop := ∀ g ∈ Gal K, ∀ P, row (g • P) = row P
def LocalConditionsWithRows (K : Fld) (R' R : Rep (n₀ * m) (Ol l)) (ν' ν : HodgeTateWeightFamily l) (𝒞 : FramedDeformation.LocalRepCondition l (n₀ * m))
    (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * m)) : Prop := ∃ Ks : ℕ, ∀ c : ℕ,
  ∃ (W : Type) (_ : Fintype W) (P : W → Ideal Zb) (j : W → Qb →+* Ql l) (H : W → Subgroup (Γ l))
    (C : W → Fin n₀ → LRep l m) (S : W → Fin Ks → WeightChangeStepData l n₀ m) (X : W → Fin (Ks + 1) → Rep (n₀ * m) (Ol l)),
    (∀ w, (P w).IsMaximal ∧ PadicHodge.Ind (j w) (P w) ∧ H w ≤ localGaloisComap (j w) K (P w) ∧ LocalWeightChangeData (H w) (C w) c Ks (S w)) ∧
    (∀ w, RowAt (row (P w)) (S w)) ∧
    (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃! w, Same K (P w) P') ∧
    (∀ w, (∀ k : Fin Ks, k.val = 0 → Real (j w) (H w) (X w 0) ((S w k).pt (C w) 0)) ∧
      ∀ k : Fin Ks, Real (j w) (H w) (X w k.succ) ((S w k).pt (C w) 1)) ∧
    (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (j w))) ∧
      (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (j w))) ∧
      ∀ (k k' : Fin Ks), k'.val = k.val + 1 → Finset.univ.val.map ((S w k').wt 0 δ) = Finset.univ.val.map ((S w k).wt 1 δ)) ∧
    𝒞.Fam P (fun _ => R') (fun w => X w 0) ∧ 𝒞.Fam P (fun w => X w (Fin.last Ks)) (fun _ => R) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ w (k : Fld), FiniteDimensional ℚ k → loc k (P w) ≤ Gal N →
      ∀ σ ∈ insert R' (Set.range (X w)), IsRep (loc k (P w)) σ ∧ 𝒞 k (P w) σ ∧
        𝒞.TanAt k (P w) σ (PerfectRingCohomology.deg l k (P w) * (n₀ * m * (n₀ * m - 1) / 2))) ∧
    ∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, P (v t) = γ t • P₀) → ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        ∀ t s, ∃ lam : Fin (n₀ * m) → Ql l, (gen (X (v t) s) (γ t * g * (γ t)⁻¹)).val.charpoly =
          ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * m) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, (gen (X (v t') s) (γ t' * g * (γ t')⁻¹)).val.charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))
end glob
namespace T
def SemistableConditionsWithRows : Prop :=
  ∀ (l n₀ m : ℕ) [Fact l.Prime] (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ) (K : CharactersWithLocalConditions.Fld) (μ μ' : LocalLiftingRing.HodgeTateWeightFamily l) (R R' : AutomorphyLiftingStatement.Rep (n₀ * m) (AutomorphyLiftingStatement.Ol l)) (lo hi : ℤ) (P₀ : Ideal CharactersWithLocalConditions.Zb),
  P₀.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P₀ →
  1 < n₀ * m → FiniteDimensional ℚ K → AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) R → AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) R' → DrW K μ R → DrW K μ' R' →
  (∀ (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql l), P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H w, IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) → StBase R' R → (∀ j, ∀ x ∈ μ j + μ' j, lo ≤ x ∧ x ≤ hi) →
  ∃ row : Ideal CharactersWithLocalConditions.Zb → SymplecticTransfer.Blocks (n₀ * m), RowInv K row ∧ LocalConditionsWithRows K R' R μ' μ (semistableBox l (n₀ * m) lo hi) row ∧
    ∀ (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql l) (k : CharactersWithLocalConditions.Fld) J, PadicHodge.Ind j P₀ → K ≤ k → FiniteDimensional ℚ k →
      TyL J (PadicHodge.localGaloisComap j k P₀) (PadicHodge.localPullbackRep j R) → IsRowType (row P₀) J
end T
end SemistableCompatibility
end
end
section

open scoped Classical

noncomputable section
namespace SemistableCompatibility
namespace IteratedMapHeight
variable {m : ℕ} (blk lev : Fin m → ℕ)

def ht (j : Fin m) : ℕ :=
  if h : ∃ j', blk j' = blk j ∧ lev j = lev j' + 1 then ht h.choose + 1 else 0
termination_by lev j
decreasing_by have := h.choose_spec.2; omega

def dn (j : Fin m) : Fin m := if h : ∃ j', blk j' = blk j ∧ lev j = lev j' + 1 then h.choose else j

variable {blk lev}

theorem ht_eq (j : Fin m) : ht blk lev j =
    if h : ∃ j', blk j' = blk j ∧ lev j = lev j' + 1 then ht blk lev h.choose + 1 else 0 := by
  rw [ht]

theorem ht_pos_iff (j : Fin m) : 0 < ht blk lev j ↔ ∃ j', blk j' = blk j ∧ lev j = lev j' + 1 := by
  rw [ht_eq]; split_ifs with h <;> simp [h]

theorem dn_spec {j : Fin m} (h : 0 < ht blk lev j) : blk (dn blk lev j) = blk j ∧
    lev j = lev (dn blk lev j) + 1 ∧ ht blk lev j = ht blk lev (dn blk lev j) + 1 := by
  have h' := (ht_pos_iff j).1 h
  simp only [dn, dif_pos h']
  refine ⟨h'.choose_spec.1, h'.choose_spec.2, ?_⟩
  rw [ht_eq, dif_pos h']

section inj
variable (hinj : Function.Injective fun j => (blk j, lev j))
include hinj

theorem ht_succ {j j' : Fin m} (h1 : blk j' = blk j) (h2 : lev j = lev j' + 1) :
    ht blk lev j = ht blk lev j' + 1 := by
  have hp : 0 < ht blk lev j := (ht_pos_iff j).2 ⟨j', h1, h2⟩
  obtain ⟨e1, e2, e3⟩ := dn_spec hp
  have : dn blk lev j = j' := hinj (by simp only [Prod.mk.injEq]; exact ⟨by rw [e1, h1], by omega⟩)
  rw [e3, this]

theorem dn_inj {j j' : Fin m} (hj : 0 < ht blk lev j) (hj' : 0 < ht blk lev j')
    (h : dn blk lev j = dn blk lev j') : j = j' := by
  obtain ⟨a1, a2, -⟩ := dn_spec hj
  obtain ⟨b1, b2, -⟩ := dn_spec hj'
  exact hinj (by simp only [Prod.mk.injEq]; exact ⟨by rw [← a1, ← b1, h], by rw [a2, b2, h]⟩)

theorem iter_inj (k : ℕ) {j j' : Fin m} (hj : k ≤ ht blk lev j) (hj' : k ≤ ht blk lev j')
    (h : (dn blk lev)^[k] j = (dn blk lev)^[k] j') : j = j' := by
  induction k generalizing j j' with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    have e := (dn_spec (blk := blk) (lev := lev) (j := j) (by omega)).2.2
    have e' := (dn_spec (blk := blk) (lev := lev) (j := j') (by omega)).2.2
    exact dn_inj hinj (by omega) (by omega) (ih (by omega) (by omega) h)
end inj

theorem ht_iter (k : ℕ) {j : Fin m} (hk : k ≤ ht blk lev j) : ht blk lev ((dn blk lev)^[k] j) + k = ht blk lev j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have e := (dn_spec (blk := blk) (lev := lev) (j := j) (by omega)).2.2
    have := ih (j := dn blk lev j) (by omega)
    omega

end IteratedMapHeight
end SemistableCompatibility
end
end
section

open scoped Classical Matrix

noncomputable section
namespace SemistableCompatibility
namespace NilpotentColumnRankBound
open Finset IteratedMapHeight
variable {m : ℕ} {blk lev : Fin m → ℕ} (hinj : Function.Injective fun j => (blk j, lev j))

section mat
variable {K : Type} [Field K] {M : Matrix (Fin m) (Fin m) K}
  (hM : ∀ j j', M j' j ≠ 0 ↔ blk j = blk j' ∧ lev j = lev j' + 1)
include hinj hM

theorem colD {j : Fin m} (hj : 0 < ht blk lev j) :
    M *ᵥ Pi.single j 1 = M (dn blk lev j) j • Pi.single (dn blk lev j) 1 ∧ M (dn blk lev j) j ≠ 0 := by
  obtain ⟨e1, e2, -⟩ := dn_spec hj
  have hne : M (dn blk lev j) j ≠ 0 := (hM j _).2 ⟨e1.symm, e2⟩
  refine ⟨funext fun i => ?_, hne⟩
  have hmv : (M *ᵥ Pi.single j 1) i = M i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmv, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]
    by_contra h'
    obtain ⟨h1, h2⟩ := (hM j i).1 h'
    exact h (hinj (by simp only [Prod.mk.injEq]; exact ⟨by rw [e1, h1], by omega⟩))

theorem pow_col (k : ℕ) {j : Fin m} (hk : k ≤ ht blk lev j) :
    ∃ c : K, c ≠ 0 ∧ (M ^ k) *ᵥ Pi.single j 1 = c • Pi.single ((dn blk lev)^[k] j) 1 := by
  induction k generalizing j with
  | zero => exact ⟨1, one_ne_zero, by rw [pow_zero, Matrix.one_mulVec, one_smul, Function.iterate_zero_apply]⟩
  | succ k ih =>
    have hj : 0 < ht blk lev j := by omega
    have e3 := (dn_spec (blk := blk) (lev := lev) hj).2.2
    obtain ⟨c, hc, hcv⟩ := ih (j := dn blk lev j) (by omega)
    obtain ⟨hcol, hne⟩ := colD hinj hM hj
    refine ⟨M (dn blk lev j) j * c, mul_ne_zero hne hc, ?_⟩
    rw [pow_succ, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_smul, hcv, smul_smul, Function.iterate_succ_apply]

theorem card_le_rank (k : ℕ) : (univ.filter fun j => k ≤ ht blk lev j).card ≤ (M ^ k).rank := by
  let v : {j // k ≤ ht blk lev j} → (Fin m → K) := fun s => Pi.single ((dn blk lev)^[k] s.1) 1
  have hv : LinearIndependent K v := by
    have := (Pi.basisFun K (Fin m)).linearIndependent.comp (fun s : {j // k ≤ ht blk lev j} => (dn blk lev)^[k] s.1)
      (fun s s' h => Subtype.ext (iter_inj hinj k s.2 s'.2 h))
    convert this using 1
    funext s; simp [v]
  have hmem : ∀ s, v s ∈ LinearMap.range (M ^ k).mulVecLin := fun s => by
    obtain ⟨c, hc, hcv⟩ := pow_col hinj hM k s.2
    refine ⟨c⁻¹ • Pi.single s.1 1, ?_⟩
    rw [map_smul, Matrix.mulVecLin_apply, hcv, smul_smul, inv_mul_cancel₀ hc, one_smul]
  let w : {j // k ≤ ht blk lev j} → LinearMap.range (M ^ k).mulVecLin := fun s => ⟨v s, hmem s⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp (LinearMap.range (M ^ k).mulVecLin).subtype hv
  have := hw.fintype_card_le_finrank
  rw [Fintype.card_subtype] at this
  exact this
end mat

theorem conj_rank {K : Type} [Field K] (Y : GL (Fin m) K) (A : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    ((Y⁻¹.val * A * Y.val) ^ k).rank = (A ^ k).rank := by
  have e : (Y⁻¹.val * A * Y.val) ^ k = Y⁻¹.val * A ^ k * Y.val := by
    have := Units.conj_pow Y⁻¹ A k
    rwa [inv_inv] at this
  have hY : IsUnit Y.val.det := (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit Y)
  have hY' : IsUnit Y⁻¹.val.det := (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit Y⁻¹)
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hY, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hY']

section wd
open PadicHodge
variable {p : ℕ} [Fact p.Prime]
include hinj

theorem rk_bound (hW : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {f : ℕ}
    {γ : Fin m → Qp p} (hty : TyL J H C) (hch : ChainC H f C γ blk lev) (k : ℕ) :
    (univ.filter fun j => k ≤ ht blk lev j).card ≤ rkJ J k := by
  have hch' := hch
  obtain ⟨r, N, Y, hwd, -, hpat⟩ := hch'
  have hty' := hty
  obtain ⟨r', hwd'⟩ := hty'
  have hu := hW.uq m H C r N r' _ hwd hwd'
  obtain ⟨Y', hY', -⟩ := hu
  have hnil := (hW.str m H C r N hwd).1
  have hj := hW.jordanForm (Qp p) m N N hnil
  have hJ := (hj.2.2 J).2 k
  have e : N = Y'⁻¹.val * J.map (Int.castRingHom (Qp p)) * Y'.val := by
    rw [mul_assoc, hY', ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  calc (univ.filter fun j => k ≤ ht blk lev j).card ≤ ((Y⁻¹.val * N * Y.val) ^ k).rank := card_le_rank hinj hpat k
    _ = (N ^ k).rank := conj_rank Y N k
    _ = ((J.map (Int.castRingHom (Qp p))) ^ k).rank := by rw [e, conj_rank]
    _ = rkJ J k := hJ
end wd

end NilpotentColumnRankBound
end SemistableCompatibility
end
end
section

open scoped Classical

noncomputable section
namespace SemistableCompatibility
namespace RowSizePartition
open Finset IteratedMapHeight
variable {m : ℕ} {blk lev : Fin m → ℕ} (n₀ : ℕ)

variable (blk lev) in
def nr : ℕ := (univ : Finset (Fin n₀ × Fin m)).sup fun q => ht blk lev q.2 + 1

variable (blk lev) in
def rs (i : ℕ) : ℕ := (univ.filter fun q : Fin n₀ × Fin m => ht blk lev q.2 = i).card

variable (blk lev) in
def sortPairsByHeight : Fin (n₀ * m) ≃ Fin n₀ × Fin m :=
  (Tuple.sort fun l : Fin (n₀ * m) => ht blk lev (finProdFinEquiv.symm l).2).trans finProdFinEquiv.symm

theorem ht_srt_monotone : Monotone fun l => ht blk lev (sortPairsByHeight blk lev n₀ l).2 :=
  Tuple.monotone_sort fun l : Fin (n₀ * m) => ht blk lev (finProdFinEquiv.symm l).2

theorem ht_lt (q : Fin n₀ × Fin m) : ht blk lev q.2 < nr blk lev n₀ :=
  Nat.lt_of_succ_le (le_sup (f := fun q : Fin n₀ × Fin m => ht blk lev q.2 + 1) (mem_univ q))

theorem rs_eq_zero_of_le (i : ℕ) (hi : nr blk lev n₀ ≤ i) : rs blk lev n₀ i = 0 := by
  unfold rs; rw [card_eq_zero, filter_eq_empty_iff]
  intro q _ h; have := ht_lt (blk := blk) (lev := lev) n₀ q; omega

variable {n₀}
variable (hinj : Function.Injective fun j => (blk j, lev j))
include hinj

theorem rs_succ_le (i : ℕ) : rs blk lev n₀ (i + 1) ≤ rs blk lev n₀ i := by
  unfold rs
  refine card_le_card_of_injOn (fun q => (q.1, dn blk lev q.2)) (fun q hq => ?_) (fun q hq q' hq' h => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    have := (dn_spec (blk := blk) (lev := lev) (j := q.2) (by omega)).2.2; omega
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (dn_inj hinj (by omega) (by omega) h.2)

omit hinj in
theorem exists_ht {i : ℕ} (hi : i < nr blk lev n₀) : ∃ q : Fin n₀ × Fin m, ht blk lev q.2 = i := by
  obtain ⟨q, -, hq⟩ := (Finset.lt_sup_iff (f := fun q : Fin n₀ × Fin m => ht blk lev q.2 + 1)).1 hi
  refine ⟨(q.1, (dn blk lev)^[ht blk lev q.2 - i] q.2), ?_⟩
  have := ht_iter (blk := blk) (lev := lev) (ht blk lev q.2 - i) (j := q.2) (by omega)
  simp only at hq ⊢; omega

omit hinj in
theorem rs_pos (i : ℕ) (hi : i < nr blk lev n₀) : 0 < rs blk lev n₀ i := by
  obtain ⟨q, hq⟩ := exists_ht hi
  unfold rs; exact card_pos.2 ⟨q, by simp [hq]⟩

omit hinj in
variable (blk lev n₀) in
def blocks : SymplecticTransfer.Blocks (n₀ * m) where
  r := nr blk lev n₀
  blk l := ⟨ht blk lev (sortPairsByHeight blk lev n₀ l).2, ht_lt n₀ _⟩
  mono := fun _ _ h => Fin.mk_le_mk.2 (ht_srt_monotone n₀ h)
  surj := fun i => by
    obtain ⟨q, hq⟩ := exists_ht i.2
    exact ⟨(sortPairsByHeight blk lev n₀).symm q, Fin.ext (by simp [hq])⟩

omit hinj in
theorem blocks_blk (l : Fin (n₀ * m)) : ((blocks blk lev n₀).blk l : ℕ) = ht blk lev (sortPairsByHeight blk lev n₀ l).2 := rfl

omit hinj in
theorem sz_eq (i : ℕ) : AutomorphicTensorProduct.sz (blocks blk lev n₀) i = rs blk lev n₀ i := by
  unfold AutomorphicTensorProduct.sz rs
  refine card_equiv (sortPairsByHeight blk lev n₀) fun l => ?_
  rw [mem_filter, mem_filter, blocks_blk]
  simp only [mem_univ, true_and]

omit hinj in
theorem card_ge (k : ℕ) : (univ.filter fun q : Fin n₀ × Fin m => k ≤ ht blk lev q.2).card =
    n₀ * (univ.filter fun j => k ≤ ht blk lev j).card := by
  have : (univ.filter fun q : Fin n₀ × Fin m => k ≤ ht blk lev q.2) =
      (univ : Finset (Fin n₀)) ×ˢ (univ.filter fun j => k ≤ ht blk lev j) := by
    ext q; simp
  rw [this, card_product, card_univ, Fintype.card_fin]

omit hinj in
theorem sum_rs_eq_card (k : ℕ) : ∑ i ∈ (range (nr blk lev n₀)).filter (fun i => k ≤ i), rs blk lev n₀ i =
    (univ.filter fun q : Fin n₀ × Fin m => k ≤ ht blk lev q.2).card := by
  rw [card_eq_sum_card_fiberwise (f := fun q : Fin n₀ × Fin m => ht blk lev q.2)
    (t := (range (nr blk lev n₀)).filter (fun i => k ≤ i))]
  · refine sum_congr rfl fun i hi => ?_
    simp only [mem_filter] at hi
    unfold rs; rw [filter_filter]
    exact congrArg card (filter_congr fun q _ => by constructor <;> intro h <;> omega)
  · intro q hq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_range] at hq ⊢
    exact ⟨ht_lt n₀ q, hq⟩

theorem rowTy (J : Matrix (Fin m) (Fin m) ℤ) (hrk : ∀ k, (univ.filter fun j => k ≤ ht blk lev j).card ≤ rkJ J k) :
    IsRowType (blocks blk lev n₀) (reindexedKronecker₂ (1 : Matrix (Fin n₀) (Fin n₀) ℤ) J) := by
  have ha := rs_succ_le (n₀ := n₀) hinj
  have hz := rs_eq_zero_of_le (blk := blk) (lev := lev) n₀
  have hp := rs_pos (blk := blk) (lev := lev) (n₀ := n₀)
  refine ⟨PartitionOfConjugate.lamP (rs blk lev n₀) (nr blk lev n₀), ?_, fun k => ?_, (PartitionOfConjugate.sup_eq ha hp hz).symm,
    fun i => ?_⟩
  · have h := PartitionOfConjugate.rank_eq ha hz 0
    rw [sum_rs_eq_card, card_ge] at h
    have e : NormFunctor.GaleRyserInequalities.jordanTypePowerRank (PartitionOfConjugate.lamP (rs blk lev n₀) (nr blk lev n₀)) 0 =
        (PartitionOfConjugate.lamP (rs blk lev n₀) (nr blk lev n₀)).sum := by simp [NormFunctor.GaleRyserInequalities.jordanTypePowerRank]
    rw [← e, h]; simp
  · rw [PartitionOfConjugate.rank_eq ha hz, sum_rs_eq_card, card_ge, SemistableCompatibility.CopiesMonodromyType.rkRight]
    exact Nat.mul_le_mul_left _ (hrk k)
  · rw [sz_eq, NormFunctor.GaleRyserInequalities.conjugatePartitionParts, PartitionOfConjugate.conj_eq ha hz]

end RowSizePartition
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility.T
variable (p : ℕ) [Fact p.Prime] {n₀ m : ℕ}
def LocalPlaceDataWithRows : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ),
  IsRealisedByMonodromyDatum H C J G → ∃ β : SymplecticTransfer.Blocks (n₀ * m), IsRowType β (reindexedKronecker₂ (1 : Matrix (Fin n₀) (Fin n₀) ℤ) J) ∧
  ∀ (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks), 0 < Ks → IsAdmissibleCharacterTuple H m G χ' → IsAdmissibleCharacterTuple H m G χ →
  (∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) → (∀ δ δ', cls δ = cls δ' → Classicality.SameFixedFieldEmbedding H δ δ') →
  ∃ (H' : Subgroup (Γ p)) (S : Fin Ks → WeightChangeStepData p n₀ m), H' ≤ H ∧ LocalWeightChangeConclusion H' C (fun _ => C) J χ' χ c Ks cls S ∧ RowAt β S
end SemistableCompatibility.T
end
end
section

open PadicHodge

noncomputable section
namespace SemistableCompatibility.RowOrderTwist
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem bet_twist₂ (S : WeightChangeStepData p n₀ m) (κ : Γ p → (Qp p)ˣ) (u : Qp p) (l : Fin (n₀ * m)) :
    (S.tw κ u).twistedFrobeniusEigenvalue 1 l = S.twistedFrobeniusEigenvalue 1 l * u := by
  simp only [WeightChangeStepData.twistedFrobeniusEigenvalue, WeightChangeStepData.tw, WeightChangeStepData.blk]
  ring

theorem rowAt_tw {β : SymplecticTransfer.Blocks (n₀ * m)} {Ks : ℕ} {S : Fin Ks → WeightChangeStepData p n₀ m} (h : RowAt β S)
    (κ : Γ p → (Qp p)ˣ) {u : Qp p} (hu : u ≠ 0) : RowAt β fun k => (S k).tw κ u := by
  intro k hk
  obtain ⟨ρ, hρ⟩ := h k hk
  refine ⟨fun l => ρ l * u, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hρ f hf
  have hu' : u ^ f ≠ 0 := pow_ne_zero _ hu
  refine ⟨?_, fun a b hab hb e => h2 a b hab hb ?_⟩
  · have := SemistableCompatibility.TupleTwistSwap.swap_scale hu' h1
    simpa only [bet_twist₂, mul_pow] using this
  · rw [mul_pow, mul_pow, ← mul_assoc] at e
    exact mul_right_cancel₀ hu' e

end SemistableCompatibility.RowOrderTwist
end
end
