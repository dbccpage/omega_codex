import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ClassicalAccumulation
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

namespace ChangeOfWeight
namespace LoAp
open Finset

def expo {d : ℕ} (K0 : ℕ) (k : Fin d → ℕ) (j : Fin d) : ℕ :=
  (∑ j', if j' ≤ j then k j' else 0) + if (j : ℕ) + 1 = d then K0 else 0

theorem triangularExponent_congr {d : ℕ} (K0 : ℕ) (k k' : Fin d → ℕ) (i : Fin d) (hk : ∀ j, j ≤ i → k j = k' j) :
    expo K0 k i = expo K0 k' i := by
  unfold expo
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ i
  · rw [if_pos hj, if_pos hj, hk j hj]
  · rw [if_neg hj, if_neg hj]

theorem le_expo {d : ℕ} (K0 : ℕ) (k : Fin d → ℕ) (i : Fin d) : k i ≤ expo K0 k i := by
  unfold expo
  have := Finset.single_le_sum (f := fun j' => if j' ≤ i then k j' else 0) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  simp only [le_refl, if_true] at this
  omega

theorem sum_ite_le {d : ℕ} (k : Fin d → ℕ) (j : Fin d) : (∑ j', if j' ≤ j then k j' else 0) ≤ ∑ j', k j' :=
  Finset.sum_le_sum fun j' _ => by split_ifs <;> omega

theorem expo_le_sum {d : ℕ} (K0 : ℕ) (k : Fin d → ℕ) (j : Fin d) (hj : ¬ (j : ℕ) + 1 = d) :
    expo K0 k j ≤ ∑ j', k j' := by
  unfold expo
  rw [if_neg hj, add_zero]
  exact sum_ite_le k j

theorem expo_last_eq_sum_add {d : ℕ} (K0 : ℕ) (k : Fin d → ℕ) (j : Fin d) (hj : (j : ℕ) + 1 = d) :
    expo K0 k j = (∑ j', k j') + K0 := by
  unfold expo
  rw [if_pos hj]
  congr 1
  refine Finset.sum_congr rfl fun j' _ => ?_
  have : j' ≤ j := Fin.mk_le_mk.2 (by omega)
  rw [if_pos this]

theorem norm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have e1 : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [e1, PadicAlgCl.norm_extends (p := l) _, Padic.norm_p]
  have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this

theorem coe_sq {l : ℕ} [Fact l.Prime] {E : Cf l} (ϖ : OE E) (c e : ℕ) :
    (((ϖ ^ c * ((l ^ e : ℕ) : OE E) : OE E)) : Ql l) = (ϖ : Ql l) ^ c * (l : Ql l) ^ e := by
  simp

theorem sq_ne {l : ℕ} [Fact l.Prime] {E : Cf l} (ϖ : OE E) (hϖ : ϖ ≠ 0) (c e : ℕ) :
    ϖ ^ c * ((l ^ e : ℕ) : OE E) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x : OE E => (x : Ql l)) h0
  simp only [coe_sq] at h1
  have hϖ' : (ϖ : Ql l) ≠ 0 := fun h => hϖ (Subtype.ext h)
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  simp at h1
  rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact hϖ h2
  · exact (Fact.out : l.Prime).ne_zero h2

end LoAp
end ChangeOfWeight
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Filter

namespace ChangeOfWeight
namespace LoAp
open Finset

theorem tend {l : ℕ} [Fact l.Prime] {E : Cf l} (ϖ : OE E) (c : ℕ) (e : ℕ → ℕ) (he : ∀ k', k' ≤ e k') :
    Tendsto (fun k' => ((ϖ ^ c * ((l ^ (e k') : ℕ) : OE E) : OE E) : Ql l)) atTop (nhds 0) := by
  have hl := norm_l_lt l
  refine squeeze_zero_norm (a := fun k' => ‖(ϖ : Ql l)‖ ^ c * ‖(l : Ql l)‖ ^ k') (fun k' => ?_) ?_
  · rw [coe_sq, norm_mul, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hl.le (he k')) (by positivity)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl).const_mul (‖(ϖ : Ql l)‖ ^ c)

end LoAp

theorem powerSeriesAccumulation_of_iterDens (hI : ChangeOfWeight.T.IterDens) : ChangeOfWeight.T.PowerSeriesAccumulation := by
  intro l _ E ϖ Em _ m r h c₁ S ν₀ δ n₀ t M hE hϖ hν hδ0 hlast ht f hf
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    have hdv := hϖ.2 (l : OE E) (by simpa using LoAp.norm_l_lt l)
    rw [h0, zero_dvd_iff] at hdv
    have := congrArg (fun x : OE E => (x : Ql l)) hdv
    simp at this
    exact (Fact.out : l.Prime).ne_zero this
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i e k, (δ i e k).natAbs ≤ B :=
    ⟨_, fun i e k => Finset.single_le_sum (f := fun x : Fin (r' + 1) × Em × Fin m => (δ x.1 x.2.1 x.2.2).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, e, k))⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, ∀ i, n₀ i ≤ Z :=
    ⟨_, fun i => Finset.single_le_sum (f := n₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  have hlp := (Fact.out : l.Prime)
  obtain ⟨k, y, hsq, hyf⟩ := hI l E ϖ (r' + 1 - t) M
    (fun k j => ϖ ^ c₁ * ((l ^ LoAp.expo (h + 1 + r' * ((Z + 1) * (2 * B))) k j : ℕ) : OE E)) hE hϖ
    (fun i k k' hk => by simp only [LoAp.triangularExponent_congr _ k k' i hk])
    (fun k i => LoAp.sq_ne ϖ hϖ0 c₁ _)
    (fun i k => LoAp.tend ϖ c₁ _ fun k' => by
        have := LoAp.le_expo (h + 1 + r' * ((Z + 1) * (2 * B))) (Function.update k i k') i
        simpa using this)
    f hf
  refine ⟨fun i => if hi : t ≤ (i : ℕ) then n₀ i + l ^ LoAp.expo (h + 1 + r' * ((Z + 1) * (2 * B))) k
    ⟨(i : ℕ) - t, by have := i.isLt; omega⟩ else n₀ i, y, ?_, ?_, ?_, hyf⟩
  · have hP : 1 ≤ l ^ (∑ j, k j) := Nat.one_le_pow _ _ hlp.pos
    refine LoAn.bigG_wtN_of_le_last h S ν₀ δ _ (Z + l ^ (∑ j, k j)) B hν hδ0
      (fun e he => hlast (Fin.last r') (by simp) e he) hB (fun i => ?_) ?_
    · split_ifs with hi
      · have h1 := hZ i.castSucc
        have h2 := LoAp.expo_le_sum (h + 1 + r' * ((Z + 1) * (2 * B))) k ⟨(i.castSucc : ℕ) - t, by
          have := i.castSucc.isLt; omega⟩ (by
          show ¬ ((i.castSucc : ℕ) - t + 1 = r' + 1 - t)
          have hi' : t ≤ (i : ℕ) := by simpa using hi
          rw [Fin.val_castSucc]; have := i.isLt; omega)
        have h3 := Nat.pow_le_pow_right hlp.pos h2
        omega
      · have h1 := hZ i.castSucc
        omega
    · rw [dif_pos (by simp; omega), LoAp.expo_last_eq_sum_add _ k _ (by simp; omega), pow_add]
      exact le_trans (LoAn.nat_big l h r' Z B _ hlp.two_le hP) (Nat.le_add_left _ _)
  · intro i hi
    dsimp only
    rw [dif_neg (by omega)]
  · intro j i hij
    dsimp only
    rw [dif_pos (by omega)]
    have hj : (⟨(i : ℕ) - t, by have := i.isLt; omega⟩ : Fin (r' + 1 - t)) = j := Fin.ext (by simp; omega)
    rw [hj]
    have := hsq j
    rw [← this]
    push_cast
    ring

end ChangeOfWeight
end
