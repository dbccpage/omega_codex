import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.LatticeFiltration
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace ColumnDeterminantVector
variable {N c : ℕ}

theorem sum_det (A : Matrix (Fin c) (Fin N) ℂ) (D : Matrix (Fin N) (Fin c) ℂ) :
    ∑ q : Fin c → Fin N, (∏ i, A i (q i)) * (of fun i k => D (q i) k).det = (A * D).det := by
  simp only [det_apply', of_apply, mul_apply, Finset.prod_univ_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.piFinset_univ]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun q => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.symm_symm]
  rw [← Equiv.prod_comp σ (fun i => A i (q i)), mul_left_comm, ← Finset.prod_mul_distrib]
  rfl

def ind (hc : c ≤ N) (q : Fin c → Fin N) : Matrix (Fin c) (Fin c) ℂ := of fun i k => if q i = Fin.castLE hc k then 1 else 0

theorem col_sum (hc : c ≤ N) (g : Matrix (Fin N) (Fin N) ℂ) (p : Fin c → Fin N) :
    ∑ q : Fin c → Fin N, (∏ i, g (p i) (q i)) * (ind hc q).det = (of fun i k => g (p i) (Fin.castLE hc k)).det := by
  rw [show (of fun i k => g (p i) (Fin.castLE hc k)) = (of fun i l => g (p i) l) *
    of fun l k => if l = Fin.castLE hc k then (1 : ℂ) else 0 by ext i k; simp [mul_apply], ← sum_det]
  rfl

theorem col_tri (hc : c ≤ N) (b : Matrix (Fin N) (Fin N) ℂ) (hb : b.BlockTriangular id) (p : Fin c → Fin N) :
    (of fun i k => b (p i) (Fin.castLE hc k)).det = (∏ k : Fin c, b (Fin.castLE hc k) (Fin.castLE hc k)) * (ind hc p).det := by
  have e : (of fun i k => b (p i) (Fin.castLE hc k)) = ind hc p * of fun l k => b (Fin.castLE hc l) (Fin.castLE hc k) := by
    ext i k
    simp only [of_apply, mul_apply, ind, ite_mul, one_mul, zero_mul]
    by_cases h : ∃ l, p i = Fin.castLE hc l
    · obtain ⟨l, hl⟩ := h
      rw [Finset.sum_eq_single l, if_pos hl, hl]
      · intro l' _ hl'
        rw [if_neg]
        rw [hl]
        exact fun e => hl' (Fin.castLE_injective hc e).symm
      · simp
    · simp only [not_exists] at h
      rw [Finset.sum_eq_zero fun l _ => if_neg (h l)]
      have hp : c ≤ (p i).val := by
        by_contra hlt
        exact h ⟨(p i).val, by omega⟩ (Fin.ext rfl)
      exact hb (show Fin.castLE hc k < p i from Fin.lt_def.2 (by simp; omega))
  rw [e, det_mul, mul_comm, det_of_upperTriangular]
  · rfl
  · intro l k hkl
    exact hb (show Fin.castLE hc k < Fin.castLE hc l from hkl)

theorem ind_id (hc : c ≤ N) : (ind hc (Fin.castLE hc)).det = 1 := by
  have : ind hc (Fin.castLE hc) = 1 := by
    ext i k
    simp [ind, one_apply, (Fin.castLE_injective hc).eq_iff]
  rw [this, det_one]

end ColumnDeterminantVector
end AutomorphicCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace TensorHighestWeightVector
open AutomorphicCohomology.ColumnDeterminantVector
variable {N m : ℕ} (a : Fin N → ℤ)

def col (j : Fin (m + 1)) : ℕ := (Finset.univ.filter fun i : Fin N => (j : ℤ) < a i).card
theorem col_le (j : Fin (m + 1)) : col (m := m) a j ≤ N := (Finset.card_filter_le _ _).trans (by simp)
abbrev DiagramBox (a : Fin N → ℤ) (m : ℕ) : Type := Σ j : Fin (m + 1), Fin (col (m := m) a j)
def vec (q : DiagramBox a m → Fin N) : ℂ := ∏ j, (ind (col_le a j) fun i => q ⟨j, i⟩).det

theorem eig_box (b : Matrix (Fin N) (Fin N) ℂ) (hb : b.BlockTriangular id) (p : DiagramBox a m → Fin N) :
    ∑ q : DiagramBox a m → Fin N, (∏ s, b (p s) (q s)) * vec a q =
      (∏ j : Fin (m + 1), ∏ k : Fin (col a j), b (Fin.castLE (col_le a j) k) (Fin.castLE (col_le a j) k)) * vec a p := by
  rw [← Fintype.sum_equiv (Equiv.piCurry fun (j : Fin (m + 1)) (_ : Fin (col (m := m) a j)) => Fin N).symm
    (fun Q => ∏ j, ((∏ i, b (p ⟨j, i⟩) (Q j i)) * (ind (col_le a j) (Q j)).det)) _ fun Q => by
      simp only [vec, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
      rfl]
  rw [← Fintype.prod_sum (fun (j : Fin (m + 1)) (q : Fin (col a j) → Fin N) =>
    (∏ i, b (p ⟨j, i⟩) (q i)) * (ind (col_le a j) q).det), vec, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [col_sum, col_tri _ _ hb]

theorem mem_col (ha : Antitone a) (j : Fin (m + 1)) (i : Fin N) : (j : ℤ) < a i ↔ i.val < col (m := m) a j := by
  constructor
  · intro h
    have hs : Finset.Iic i ⊆ Finset.univ.filter fun i : Fin N => (j : ℤ) < a i := fun i' hi' => by
      simp only [Finset.mem_Iic] at hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le h (ha hi')
    have := Finset.card_le_card hs
    simp only [Fin.card_Iic] at this
    unfold col; omega
  · intro h
    by_contra hn
    have hs : (Finset.univ.filter fun i : Fin N => (j : ℤ) < a i) ⊆ Finset.Iio i := fun i' hi' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      simp only [Finset.mem_Iio]
      by_contra hle
      exact hn (lt_of_lt_of_le hi' (ha (not_lt.1 hle)))
    have := Finset.card_le_card hs
    simp only [Fin.card_Iio] at this
    unfold col at h; omega

theorem card_j (h0 : ∀ i, 0 ≤ a i) (hle : ∀ i, a i ≤ m) (i : Fin N) :
    (Finset.univ.filter fun j : Fin (m + 1) => (j : ℤ) < a i).card = (a i).toNat := by
  have hl : (a i).toNat < m + 1 := by have := hle i; omega
  rw [show (Finset.univ.filter fun j : Fin (m + 1) => (j : ℤ) < a i) = Finset.Iio ⟨(a i).toNat, hl⟩ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]; have := h0 i; omega]
  exact Fin.card_Iio _

theorem wt (ha : Antitone a) (h0 : ∀ i, 0 ≤ a i) (hle : ∀ i, a i ≤ m) (b : Matrix (Fin N) (Fin N) ℂ) :
    (∏ j : Fin (m + 1), ∏ k : Fin (col a j), b (Fin.castLE (col_le a j) k) (Fin.castLE (col_le a j) k)) = ∏ i, b i i ^ a i := by
  have s1 : ∀ j : Fin (m + 1), ∏ k : Fin (col a j), b (Fin.castLE (col_le a j) k) (Fin.castLE (col_le a j) k) =
      ∏ i ∈ Finset.univ.filter fun i : Fin N => (j : ℤ) < a i, b i i := fun j => by
    refine Finset.prod_bij (fun k _ => Fin.castLE (col_le a j) k) (fun k _ => ?_) (fun k _ k' _ e => Fin.castLE_injective _ e)
      (fun i hi => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_col a ha j _).2 k.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, (mem_col a ha j i).1 hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp only [s1]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun i => Finset.univ.filter fun j : Fin (m + 1) => (j : ℤ) < a i)
    (by intro x y; simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_const, card_j a h0 hle, ← zpow_natCast, Int.toNat_of_nonneg (h0 i)]

theorem card_diagramBox (h0 : ∀ i, 0 ≤ a i) (hm : ∑ i, a i = m) : Fintype.card (DiagramBox a m) = m := by
  have hle : ∀ i, a i ≤ m := fun i => hm ▸ Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, col, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter, card_j a h0 hle]
  zify
  simp only [Int.toNat_of_nonneg (h0 _), hm]

theorem vec_id : vec a (m := m) (fun s => Fin.castLE (col_le a s.1) s.2) = 1 :=
  Finset.prod_eq_one fun j _ => ind_id (col_le a j)

theorem exists_highestWeightVector_tensorPower (ha : Antitone a) (h0 : ∀ i, 0 ≤ a i) (hm : ∑ i, a i = m) :
    ∃ v : (Fin m → Fin N) → ℂ, v ≠ 0 ∧ ∀ b : Matrix (Fin N) (Fin N) ℂ, b.BlockTriangular id →
      tens m b *ᵥ v = (∏ i, b i i ^ a i) • v := by
  have hle : ∀ i, a i ≤ m := fun i => hm ▸ Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)
  let e : Fin m ≃ DiagramBox a m := (Fintype.equivFinOfCardEq (card_diagramBox a h0 hm)).symm
  refine ⟨fun p => vec a (p ∘ e.symm), fun hv => ?_, fun b hb => ?_⟩
  · have := congrFun hv ((fun s : DiagramBox a m => Fin.castLE (col_le a s.1) s.2) ∘ e)
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, Pi.zero_apply] at this
    rw [vec_id] at this
    exact one_ne_zero this
  · ext p
    simp only [mulVec, dotProduct, tens, Pi.smul_apply, smul_eq_mul]
    rw [← wt a ha h0 hle b, ← eig_box a b hb (p ∘ e.symm)]
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun q => ?_
    congr 1
    exact (Equiv.prod_comp e.symm (fun t => b (p t) (q t))).symm

end TensorHighestWeightVector
end AutomorphicCohomology
end
end
