import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.GaleRyser
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.MonodromyRanks

open scoped Classical
noncomputable section
namespace NormFunctor.GaleRyserInequalities

def conjugatePartitionParts (lam : Multiset ℕ) : Fin lam.sup → ℕ := fun i => (lam.filter fun m => (i : ℕ) < m).card

def jordanTypePowerRank (lam : Multiset ℕ) (k : ℕ) : ℕ := (lam.map fun m => m - k).sum

theorem monodromyRank_eq_jordanTypePowerRank (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (k : ℕ) :
    PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf x) k φ = jordanTypePowerRank (AutomorphyLifting.MonodromyCompatibility.parameterJordanType φ) k := by
  induction φ using Multiset.induction_on with
  | empty => simp [PhiModuleTheory.N.rkP, jordanTypePowerRank, AutomorphyLifting.MonodromyCompatibility.parameterJordanType]
  | cons a φ ih =>
    simp only [PhiModuleTheory.N.rkP, jordanTypePowerRank, AutomorphyLifting.MonodromyCompatibility.parameterJordanType, Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind,
      Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul] at ih ⊢
    rw [ih]
    simp [WeilDeligneTheory.locOf]

theorem sum_filter {s : ℕ} (lam : Multiset ℕ) (I : Finset (Fin s)) :
    ∑ i ∈ I, (lam.filter fun m => (i : ℕ) < m).card = (lam.map fun m => (I.filter fun i => i.val < m).card).sum := by
  induction lam using Multiset.induction_on with
  | empty => simp
  | cons a lam ih =>
    simp only [Multiset.filter_cons, Multiset.map_cons, Multiset.sum_cons]
    rw [← ih, add_comm, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [add_comm]

theorem card_lt {s : ℕ} (c : ℕ) : ((Finset.univ : Finset (Fin s)).filter fun i => i.val < c).card = min c s := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < c then 1 else 0), ← Finset.card_filter]
  rw [show (Finset.range s).filter (fun i => i < c) = Finset.range (min c s) by ext; simp; omega]
  simp

theorem card_le {s : ℕ} (I : Finset (Fin s)) (m : ℕ) : (I.filter fun i => i.val < m).card ≤ min m I.card := by
  refine le_min ?_ (Finset.card_le_card (Finset.filter_subset _ _))
  calc (I.filter fun i => i.val < m).card = ((I.filter fun i => i.val < m).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; simp at hi ⊢; exact hi.2
    _ = m := Finset.card_range m

theorem min_add (m k : ℕ) : min m k + (m - k) = m := by omega

theorem sum_min (lam : Multiset ℕ) (k : ℕ) : (lam.map fun m => min m k).sum + jordanTypePowerRank lam k = lam.sum := by
  induction lam using Multiset.induction_on with
  | empty => simp [jordanTypePowerRank]
  | cons a lam ih => simp only [jordanTypePowerRank, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; have := min_add a k; omega

theorem sum_min_fin {r : ℕ} (l : Fin r → ℕ) (k : ℕ) : ∑ j, min (l j) k + ∑ j, (l j - k) = ∑ j, l j := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => min_add _ _

theorem conjugatePartitionParts_pos (lam : Multiset ℕ) (i : Fin lam.sup) : 0 < conjugatePartitionParts lam i := by
  simp only [conjugatePartitionParts]; rw [Multiset.card_pos]
  intro h
  have : lam.sup ≤ i := Multiset.sup_le.2 fun m hm => by
    by_contra h'
    have : m ∈ lam.filter fun m => (i : ℕ) < m := Multiset.mem_filter.2 ⟨hm, by omega⟩
    rw [h] at this; exact Multiset.notMem_zero _ this
  exact absurd i.2 (by omega)

theorem sum_conjugatePartitionParts (lam : Multiset ℕ) : ∑ i, conjugatePartitionParts lam i = lam.sum := by
  simp only [conjugatePartitionParts]; rw [sum_filter]
  conv_rhs => rw [← Multiset.map_id lam]
  congr 1
  refine Multiset.map_congr rfl fun m hm => ?_
  rw [card_lt, min_eq_left (Multiset.le_sup hm)]; rfl

theorem ineq_iff {r : ℕ} (l : Fin r → ℕ) (lam : Multiset ℕ) (hs : ∑ j, l j = lam.sum) :
    AutomorphyLifting.Y.GaleRyserZeroOneMatrices.Ineq l (conjugatePartitionParts lam) ↔ ∀ k, ∑ j, (l j - k) ≤ jordanTypePowerRank lam k := by
  constructor
  · intro h k
    have e := h ((Finset.univ : Finset (Fin lam.sup)).filter fun i => i.val < min k lam.sup)
    simp only [conjugatePartitionParts] at e; rw [sum_filter, card_lt, min_eq_left (min_le_right _ _)] at e
    have e1 : (lam.map fun m => (((Finset.univ : Finset (Fin lam.sup)).filter fun i => i.val < min k lam.sup).filter
        fun i => i.val < m).card).sum = (lam.map fun m => min m k).sum := by
      congr 1; refine Multiset.map_congr rfl fun m hm => ?_
      have := Multiset.le_sup hm
      rw [Finset.filter_filter, Finset.filter_congr (q := fun i : Fin lam.sup => i.val < min m k)
        (fun i _ => by omega), card_lt]
      omega
    rw [e1] at e
    have e2 : ∑ j, min (l j) (min k lam.sup) ≤ ∑ j, min (l j) k :=
      Finset.sum_le_sum fun j _ => min_le_min_left _ (min_le_left _ _)
    have := sum_min lam k; have := sum_min_fin l k; omega
  · intro h I
    simp only [conjugatePartitionParts]; rw [sum_filter]
    calc (lam.map fun m => (I.filter fun i => i.val < m).card).sum ≤ (lam.map fun m => min m I.card).sum :=
          Multiset.sum_map_le_sum_map _ _ fun m _ => card_le I m
      _ ≤ ∑ j, min (l j) I.card := by
          have := sum_min lam I.card; have := sum_min_fin l I.card; have := h I.card; omega

end NormFunctor.GaleRyserInequalities

end
