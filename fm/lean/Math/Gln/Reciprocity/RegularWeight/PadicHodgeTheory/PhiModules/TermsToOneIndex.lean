import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.MorphismsSectionsBaseChange
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.PositiveSlopeEigenvectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.LatticeModification
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.RootExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.DiagonalDominance
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.IndexDigitSumsCarries
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.PadicFiltrationLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.RootAdjunctionMaps
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.TeichmullerDigits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.PrincipalIdealDomainMatrices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.FrobeniusPowerSums
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.SequenceLemma
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.EisensteinExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.PrincipalIdealApproximation
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace ExponentialTermBound
open FrobeniusEquivalence BoundedDigitSeries CarryBound₂
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]
variable (A : AnnulusRings p F)

theorem bound_one_eq_exp (b : ℝ) (l : ℤ) : digitBound p 1 b l = Real.exp (b * (p : ℝ) ^ (l : ℝ)) := by
  simp [digitBound]

theorem rZpow {i j : ℤ} (h : i ≤ j) : (A.ρ ^ p) ^ j ≤ (A.ρ ^ p) ^ i :=
  zpow_le_zpow_right_of_le_one₀ (pow_pos A.ρ0 _)
    (pow_lt_one₀ A.ρ0.le A.ρ1 (Fact.out : p.Prime).ne_zero).le h

theorem colOne (hMg : A.Merge) {ι : Type} (t : Finset ι) (c : ι → F) (s k : ι → ℤ) (b M : ℝ)
    (i : ℤ) (hb : 0 ≤ b) (h1 : ∀ j ∈ t, ‖c j‖ ≤ Real.exp (b * (p : ℝ) ^ (k j : ℝ)))
    (h2 : ∀ j ∈ t, ‖c j‖ * (A.ρ ^ p) ^ k j ≤ M)
    (h3 : Real.exp (b * (p : ℝ) ^ (i : ℝ)) * (A.ρ ^ p) ^ i ≤ M) : ∃ r,
      Eqv A 1 M (∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (c j) (k j)))
        (A.a1 (A.trm (∑ j ∈ t, (s j : F) * frob p (i - k j) (c j)) i) + r) ∧
      Bdd A 1 (b / (p : ℝ) ^ A.e) r ∧ ‖r‖ ≤ M := by
  have hp : (0 : ℝ) < p := by linarith [pOne (p := p)]
  have hr0 : 0 < A.ρ ^ p := pow_pos A.ρ0 _
  have hC0 : 0 < Real.exp (b * (p : ℝ) ^ (i : ℝ)) := Real.exp_pos _
  have hM0 : 0 ≤ M := le_trans (mul_nonneg hC0.le (zpow_nonneg hr0.le _)) h3
  have e : ∀ j, k j + ((1 : ℕ) : ℤ) * (i - k j) = i := fun j => by push_cast; ring
  have hc' : ∀ j ∈ t, ‖frob p (i - k j) (c j)‖ ≤ Real.exp (b * (p : ℝ) ^ (i : ℝ)) := by
    intro j hj
    have := frobBound (d := 1) one_pos (b := b) (k := k j) (c := c j)
      (by rw [bound_one_eq_exp]; exact h1 j hj) (i - k j)
    rwa [e, bound_one_eq_exp] at this
  have hval : ∀ j ∈ t, ‖frob p (i - k j) (c j)‖ * (A.ρ ^ p) ^ i ≤ M := fun j hj =>
    (mul_le_mul_of_nonneg_right (hc' j hj) (zpow_nonneg hr0.le _)).trans h3
  obtain ⟨q, hq, hs⟩ := carryAt A t (fun j => frob p (i - k j) (c j)) s i hC0.le hc'
  have hmv := eqvMoveSum A (d := 1) hM0 t c s k (fun j => i - k j) h2
    (fun j hj => by rw [e]; exact hval j hj)
  simp only [e] at hmv
  refine ⟨∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (frob p (i - k j) (c j)) i) -
    A.a1 (A.trm (∑ j ∈ t, (s j : F) * frob p (i - k j) (c j)) i), ?_, ?_, ?_⟩
  · have e6 : A.a1 (A.trm (∑ j ∈ t, (s j : F) * frob p (i - k j) (c j)) i) +
        (∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (frob p (i - k j) (c j)) i) -
          A.a1 (A.trm (∑ j ∈ t, (s j : F) * frob p (i - k j) (c j)) i)) =
        ∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (frob p (i - k j) (c j)) i) := by ring
    rw [e6]
    exact hmv
  · have hb' : 0 ≤ b / (p : ℝ) ^ A.e := by positivity
    refine bddHsum A hMg one_pos hb' _ _ hs fun n => bounded_inner_term A _ _ ?_
    have e5 : b / (p : ℝ) ^ A.e = b * (p : ℝ) ^ (-(A.e : ℝ) / ((1 : ℕ) : ℝ)) := by
      rw [Nat.cast_one, div_one, Real.rpow_neg hp.le, Real.rpow_natCast, div_eq_mul_inv]
    rw [e5]
    exact carryBdd one_pos hb (by rw [bound_one_eq_exp]; exact hq n) A.e n
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM0 fun j hj => ?_
      refine (normInt _ _).trans ?_
      rw [normT1]
      exact hval j hj
    · rw [norm_neg, normT1]
      refine (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hr0.le _)).trans h3
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0.le fun j hj => ?_
      exact (normInt _ _).trans (hc' j hj)

theorem exists_terms_to_one_index_bound (hMg : A.Merge) (d : ℕ) (b W : ℝ) (y : A.B1) (i : ℤ) (hd : 0 < d) (hb : 0 < b)
    (hy : Bdd A d b y)
    (hW : Real.exp (b * (p : ℝ) ^ (((i : ℝ) + d) / d)) * (A.ρ ^ p) ^ i ≤ W) :
    ∃ (ω : ℤ →₀ F) (r : A.B1),
      Eqv A d (max ‖y‖ W) y (A.a1 (A.ds ω) + r) ∧ (∀ k, ω k ≠ 0 → i ≤ k ∧ k < i + d) ∧
      (∀ k : ℤ, ‖ω k‖ ≤ Real.exp (b * (p : ℝ) ^ ((k : ℝ) / d))) ∧
      Bdd A d (b * (p : ℝ) ^ (-(A.e : ℝ) / d)) r ∧ ‖A.a1 (A.ds ω) + r‖ ≤ W := by
  classical
  have hp : (0 : ℝ) < p := by linarith [pOne (p := p)]
  have hr0 : 0 < A.ρ ^ p := pow_pos A.ρ0 _
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hb' : 0 < b * (p : ℝ) ^ (-(A.e : ℝ) / d) := mul_pos hb (Real.rpow_pos_of_pos hp _)
  have hW0 : 0 < W := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (zpow_pos hr0 _)) hW
  obtain ⟨ε0, hε0, hsm⟩ := bddSmall A d _ hd hb'
  obtain ⟨x, hx, hxb⟩ := hy (min ε0 W) (lt_min hε0 hW0)
  have hrem : ‖y - A.a1 (A.ds x)‖ < W := hx.trans_le (min_le_right _ _)
  have hremB := hsm _ (hx.trans_le (min_le_left _ _))
  have hM0 : 0 ≤ max ‖y‖ W := le_max_of_le_right hW0.le
  have hds : ‖A.a1 (A.ds x)‖ ≤ max ‖y‖ W := by
    have : A.a1 (A.ds x) = y + -(y - A.a1 (A.ds x)) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_left _ _) ?_)
    rw [norm_neg]
    exact le_max_of_le_right hrem.le
  let n : ℤ → ℤ := fun k => -((k - i) / (d : ℤ))
  let w : ℤ → ℤ := fun k => k + (d : ℤ) * n k
  have hwe : ∀ k, w k = i + (k - i) % (d : ℤ) := by
    intro k
    simp only [w, n]
    linarith [Int.emod_add_mul_ediv (k - i) (d : ℤ)]
  have hw : ∀ k, i ≤ w k ∧ w k < i + d := by
    intro k
    rw [hwe]
    have h1 := Int.emod_nonneg (k - i) hdz.ne'
    have h2 := Int.emod_lt_of_pos (k - i) hdz
    constructor <;> omega
  have hc' : ∀ k, ‖frob p (n k) (x k)‖ ≤ digitBound p d b (w k) := fun k => frobBound hd (hxb k) _
  have hwin : ∀ k, ‖frob p (n k) (x k)‖ * (A.ρ ^ p) ^ (w k) ≤ W := by
    intro k
    have e1 : digitBound p d b (w k) ≤ Real.exp (b * (p : ℝ) ^ (((i : ℝ) + d) / d)) := by
      have := bound_mono_index (p := p) hd hb.le (i := w k) (j := i + d) (hw k).2.le
      refine this.trans_eq ?_
      simp [digitBound]
    exact (mul_le_mul ((hc' k).trans e1) (rZpow A (hw k).1) (zpow_nonneg hr0.le _)
      (Real.exp_pos _).le).trans hW
  have hmv := eqvMoveSum A (d := d) hM0 x.support x (fun _ => 1) id n
    (fun j _ => (A.orth1 x j).trans hds) (fun j _ => (hwin j).trans (le_max_right _ _))
  simp only [Int.cast_one, one_mul, id] at hmv
  have hsx : ∑ j ∈ x.support, A.a1 (A.trm (x j) j) = A.a1 (A.ds x) := by rw [digitSum_eq_sum, map_sum]
  rw [hsx] at hmv
  have hmv' : Eqv A d (max ‖y‖ W) (A.a1 (A.ds x))
      (∑ k ∈ x.support, A.a1 (A.trm (frob p (n k) (x k)) (w k))) := hmv
  let fib : ℤ → Finset ℤ := fun m => x.support.filter (fun k => w k = m)
  let z : ℤ → F := fun m => ∑ k ∈ fib m, frob p (n k) (x k)
  let Q : ℤ → A.B1 := fun m =>
    ∑ k ∈ fib m, A.a1 (A.trm (frob p (n k) (x k)) m) - A.a1 (A.trm (z m) m)
  have hfb : ∀ m, ∀ k ∈ fib m, ‖frob p (n k) (x k)‖ ≤ digitBound p d b m := by
    intro m k hk
    have : w k = m := (Finset.mem_filter.1 hk).2
    exact this ▸ hc' k
  have hz : ∀ m, ‖z m‖ ≤ digitBound p d b m := fun m =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le (hfb m)
  have hQ : ∀ m, Bdd A d (b * (p : ℝ) ^ (-(A.e : ℝ) / d)) (Q m) := by
    intro m
    obtain ⟨q, hq, hs⟩ := carryAt A (fib m) (fun k => frob p (n k) (x k)) (fun _ => 1) m
      (Real.exp_pos _).le (hfb m)
    simp only [Int.cast_one, one_mul] at hs
    exact bddHsum A hMg hd hb'.le _ _ hs fun l => bounded_inner_term A _ _ (carryBdd hd hb.le (hq l) A.e l)
  obtain ⟨ω, hω1, hω2, hω3⟩ := trunc A (Finset.Ico i (i + (d : ℤ))) z
  have key : A.a1 (A.ds ω) + ((y - A.a1 (A.ds x)) + ∑ m ∈ Finset.Ico i (i + (d : ℤ)), Q m) =
      (y - A.a1 (A.ds x)) + ∑ k ∈ x.support, A.a1 (A.trm (frob p (n k) (x k)) (w k)) := by
    have h1 : ∑ k ∈ x.support, A.a1 (A.trm (frob p (n k) (x k)) (w k)) =
        ∑ m ∈ Finset.Ico i (i + (d : ℤ)), ∑ k ∈ fib m, A.a1 (A.trm (frob p (n k) (x k)) m) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := x.support) (t := Finset.Ico i (i + (d : ℤ)))
        (g := w) (fun k _ => Finset.mem_Ico.2 (hw k))]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.1 hk).2]
    rw [h1, hω2, map_sum]
    simp only [Q, Finset.sum_sub_distrib]
    ring
  refine ⟨ω, (y - A.a1 (A.ds x)) + ∑ m ∈ Finset.Ico i (i + (d : ℤ)), Q m, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key]
    have := eqvAdd A (eqvRefl A (d := d) (y - A.a1 (A.ds x)) hM0) hmv'
    rwa [sub_add_cancel] at this
  · intro k hk
    exact Finset.mem_Ico.1 (hω3 k hk)
  · intro k
    exact (hω1 k).trans (max_le (hz k) (Real.exp_pos _).le)
  · exact bddAdd A hMg hd hb'.le hremB (bddFs A hMg hd hb'.le _ _ fun m _ => hQ m)
  · rw [key]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hrem.le ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hW0.le fun k _ => ?_
    rw [normT1]
    exact hwin k

end ExponentialTermBound
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
open FrobeniusEquivalence BoundedDigitSeries ExponentialTermBound

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tBdd (h1 : T.AnnulusIndexTheory p F) (h2 : T.TMerge p F) : T.BoundedElementsClosureTheorem p F := fun A =>
  { zero := fun d b => bddZero A d b
    add := fun _ _ _ _ hd hb hy hy' => bddAdd A (h2 A) hd hb hy hy'
    neg := fun _ _ _ hd hb hy => bddNeg A (h2 A) hd hb hy
    mono := fun _ _ _ _ h hy => bddMono A h hy
    closed := fun d b => bddClosed A d b
    trm := fun _ _ c i h => bounded_inner_term A c i h
    hsum := fun _ _ _ g y hd hb hs h => bddHsum A (h2 A) hd hb g y hs h
    small := fun d b hd hb => bddSmall A d b hd hb
    ex := fun d y hd => bddEx A (h2 A) d y hd
    refl := fun _ _ y hM => eqvRefl A y hM
    trans := fun _ _ _ _ _ h h' => eqvTrans A h h'
    eadd := fun _ M _ _ w h => by
      obtain ⟨z, e, h1, h2⟩ := h
      exact ⟨z, by rw [← e]; ring, h1, h2⟩
    emono := fun _ _ _ _ _ hM h => by
      obtain ⟨z, e, h1, h2⟩ := h
      exact ⟨z, e, h1.trans hM, h2.trans hM⟩
    boundedSummation := fun _ M y y' hM h => exists_hasSum_sub_of_eqv A M y y' hM h
    col1 := fun _ t c s k b M i hb g1 g2 g3 => colOne A (h2 A) t c s k b M i hb g1 g2 g3
    boundedMergeWindow := fun d b W y i hd hb hy hW => exists_terms_to_one_index_bound A (h2 A) d b W y i hd hb hy hW }

end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C.RealPowerExponentValues
noncomputable section

def primeRpowDivSucc (p m : ℕ) (e : ℤ) : ℝ := (p : ℝ) ^ ((e : ℝ) / ((m : ℝ) + 1))

variable {p m : ℕ}

theorem one_lt_p (hp : 2 ≤ p) : (1 : ℝ) < p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

theorem zero_lt_uval (hp : 2 ≤ p) (e : ℤ) : 0 < primeRpowDivSucc p m e :=
  Real.rpow_pos_of_pos (by linarith [one_lt_p hp]) _

theorem rpow_eq_primeRpowDivSucc_pow (hp : 2 ≤ p) (e : ℤ) :
    (p : ℝ) ^ ((m : ℝ) * e / ((m : ℝ) + 1)) = primeRpowDivSucc p m e ^ m := by
  have h0 : (0 : ℝ) ≤ p := by linarith [one_lt_p hp]
  unfold primeRpowDivSucc
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  congr 1
  ring

theorem uval_pow_succ_eq_zpow (hp : 2 ≤ p) (e : ℤ) : primeRpowDivSucc p m e ^ (m + 1) = (p : ℝ) ^ e := by
  have h0 : (0 : ℝ) ≤ p := by linarith [one_lt_p hp]
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold primeRpowDivSucc
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_intCast]
  congr 1
  push_cast
  field_simp

theorem uval_add_mul_eq_mul_zpow (hp : 2 ≤ p) (e : ℤ) (k : ℤ) :
    primeRpowDivSucc p m (e + (m + 1) * k) = primeRpowDivSucc p m e * (p : ℝ) ^ k := by
  have h0 : (0 : ℝ) < p := by linarith [one_lt_p hp]
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold primeRpowDivSucc
  rw [← Real.rpow_intCast, ← Real.rpow_add h0]
  congr 1
  push_cast
  field_simp

theorem uval_lt_uval_of_lt (hp : 2 ≤ p) {e f : ℤ} (h : e < f) : primeRpowDivSucc p m e < primeRpowDivSucc p m f := by
  unfold primeRpowDivSucc
  apply Real.rpow_lt_rpow_of_exponent_lt (one_lt_p hp)
  have : (e : ℝ) < f := by exact_mod_cast h
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  gcongr

theorem window (hp : 2 ≤ p) (m : ℕ) {lo hi : ℝ} (hlo : 0 < lo) : ∃ N N' : ℕ, ∀ e : ℤ,
    lo ≤ primeRpowDivSucc p m e → primeRpowDivSucc p m e ≤ hi → -(N : ℤ) ≤ e ∧ e ≤ N' := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / lo) (one_lt_p hp)
  obtain ⟨n', hn'⟩ := pow_unbounded_of_one_lt hi (one_lt_p hp)
  have hp0 : (0 : ℝ) < p := by linarith [one_lt_p hp]
  have u0 : primeRpowDivSucc p m 0 = 1 := by simp [primeRpowDivSucc]
  refine ⟨(m + 1) * n, (m + 1) * n', fun e h1 h2 => ⟨?_, ?_⟩⟩
  · by_contra hc
    have hlt : e < 0 + ((m : ℤ) + 1) * (-(n : ℤ)) := by
      push_cast at hc
      linarith
    have := uval_lt_uval_of_lt (m := m) hp hlt
    rw [uval_add_mul_eq_mul_zpow hp, u0, one_mul, zpow_neg, zpow_natCast] at this
    have h3 : (p : ℝ) ^ n * lo > 1 := by
      rw [div_lt_iff₀ hlo] at hn
      exact hn
    have h4 : ((p : ℝ) ^ n)⁻¹ < lo := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      linarith
    linarith
  · by_contra hc
    have hlt : 0 + ((m : ℤ) + 1) * (n' : ℤ) < e := by
      push_cast at hc
      linarith
    have := uval_lt_uval_of_lt (m := m) hp hlt
    rw [uval_add_mul_eq_mul_zpow hp, u0, one_mul, zpow_natCast] at this
    linarith

theorem am_gm_mul_pow_sub_le (hm : 0 < m) {A χ u : ℝ} (hA : 0 < A) (hχ : 0 < χ) (hu : 0 < u) :
    A * u ^ m - χ * u ^ (m + 1) ≤ amGmConstant m * A ^ (m + 1) / χ ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set w : ℝ := m * A / (((m : ℝ) + 1) * χ) with hw
  have hw0 : 0 < w := by positivity
  have hb := one_add_mul_le_pow (a := w / u - 1) (by have : 0 < w / u := by positivity
                                                     linarith) (m + 1)
  have key : ((m : ℝ) + 1) * w * u ^ m - m * u ^ (m + 1) ≤ w ^ (m + 1) := by
    have h1 : (1 + (w / u - 1)) = w / u := by ring
    rw [h1, div_pow] at hb
    rw [le_div_iff₀ (by positivity)] at hb
    have e : (1 + ((m + 1 : ℕ) : ℝ) * (w / u - 1)) * u ^ (m + 1) =
        ((m : ℝ) + 1) * w * u ^ m - m * u ^ (m + 1) := by
      push_cast
      field_simp
      ring
    linarith
  have e1 : amGmConstant m * A ^ (m + 1) / χ ^ m = χ * w ^ (m + 1) / m := by
    rw [hw]
    unfold amGmConstant
    rw [div_pow, mul_pow, mul_pow]
    field_simp
    ring
  have e2 : A = ((m : ℝ) + 1) * χ * w / m := by
    rw [hw]
    field_simp
  rw [e1]
  rw [le_div_iff₀ hm0]
  have h3 := mul_le_mul_of_nonneg_left key hχ.le
  have e3 : (A * u ^ m - χ * u ^ (m + 1)) * m =
      χ * (((m : ℝ) + 1) * w * u ^ m - m * u ^ (m + 1)) := by
    have : A * m = ((m : ℝ) + 1) * χ * w := by
      rw [e2]
      field_simp
    calc _ = (A * m) * u ^ m - m * χ * u ^ (m + 1) := by ring
      _ = _ := by rw [this]; ring
  rw [e3]
  exact h3

def hfun (m : ℕ) (t : ℝ) : ℝ := ((m : ℝ) + 1) * t ^ m - m * t ^ (m + 1)

theorem monotoneOn_hfun_Icc (hm : 0 < m) : MonotoneOn (hfun m) (Set.Icc 0 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · unfold hfun
    fun_prop
  · unfold hfun
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (hfun (k + 1))
        ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) * x ^ k) -
          ((k + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) * x ^ (k + 1))) x := by
      unfold hfun
      have h1 := (hasDerivAt_pow (k + 1) x).const_mul (((k + 1 : ℕ) : ℝ) + 1)
      have h2 := (hasDerivAt_pow (k + 1 + 1) x).const_mul ((k + 1 : ℕ) : ℝ)
      refine (h1.fun_sub h2).congr_deriv ?_
      simp
    rw [hd.deriv]
    have : (0 : ℝ) ≤ x ^ k * (1 - x) := mul_nonneg (pow_nonneg hx.1.le _) (by linarith [hx.2])
    have h4 : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) := by positivity
    have h5 := mul_nonneg h4 this
    have e : (((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) * x ^ k) -
          ((k + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) * x ^ (k + 1)) =
        (((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) * (x ^ k * (1 - x)) := by
      push_cast
      ring
    rw [e]
    exact h5

theorem zero_lt_kapp (hm : 0 < m) : 0 < amGmConstant m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold amGmConstant
  positivity

theorem zero_lt_ctwo (hp : 2 ≤ p) (hm : 0 < m) : 0 < normalisedSecondConstant p m := by
  have h1 := one_lt_p hp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (m : ℝ) / p ≤ m := div_le_self hm0.le h1.le
  unfold normalisedSecondConstant
  have h3 : 0 < (m : ℝ) + 1 - m / p := by linarith
  have := zero_lt_kapp hm
  positivity

theorem ctwo_eq_kapp_mul_hfun (hp : 2 ≤ p) : normalisedSecondConstant p m = amGmConstant m * hfun m (1 / (p : ℝ)) := by
  have h0 : (p : ℝ) ≠ 0 := by linarith [one_lt_p hp]
  unfold normalisedSecondConstant hfun
  rw [div_pow, div_pow, one_pow, one_pow]
  field_simp
  ring

theorem value_eq (hm : 0 < m) {A χ t : ℝ} (hA : 0 < A) (hχ : 0 < χ) :
    A * (t * (m * A / (((m : ℝ) + 1) * χ))) ^ m -
        χ * (t * (m * A / (((m : ℝ) + 1) * χ))) ^ (m + 1) =
      amGmConstant m * A ^ (m + 1) * hfun m t / χ ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold amGmConstant hfun
  rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow]
  field_simp
  ring

theorem lower_exists (hp : 2 ≤ p) (hm : 0 < m) {A χ : ℝ} (hA : 0 < A) (hχ : 0 < χ) (s : ℤ) :
    ∃ e : ℤ, ((m : ℤ) + 1) ∣ e + s ∧
      normalisedSecondConstant p m * A ^ (m + 1) / χ ^ m ≤ A * primeRpowDivSucc p m e ^ m - χ * primeRpowDivSucc p m e ^ (m + 1) ∧
      m * A / (((m : ℝ) + 1) * χ) / p < primeRpowDivSucc p m e ∧
      primeRpowDivSucc p m e ≤ m * A / (((m : ℝ) + 1) * χ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := one_lt_p hp
  have hp0 : (0 : ℝ) < p := by linarith
  set w : ℝ := m * A / (((m : ℝ) + 1) * χ) with hw
  have hw0 : 0 < w := by positivity
  have hu0 := zero_lt_uval (m := m) hp (-s)
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (x := w / primeRpowDivSucc p m (-s)) (y := p) (by positivity) h1
  set e : ℤ := -s + ((m : ℤ) + 1) * k with he
  have hue : primeRpowDivSucc p m e = primeRpowDivSucc p m (-s) * (p : ℝ) ^ k := uval_add_mul_eq_mul_zpow hp _ _
  have hle : primeRpowDivSucc p m e ≤ w := by
    rw [hue]
    rw [le_div_iff₀ hu0] at hk1
    linarith
  have hlt : w / p < primeRpowDivSucc p m e := by
    rw [hue, div_lt_iff₀ hp0]
    rw [div_lt_iff₀ hu0, zpow_add_one₀ hp0.ne'] at hk2
    linarith
  refine ⟨e, ⟨k, by rw [he]; ring⟩, ?_, hlt, hle⟩
  set t : ℝ := primeRpowDivSucc p m e / w with ht
  have hut : primeRpowDivSucc p m e = t * w := by rw [ht]; field_simp
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hw0]; exact hle
  have ht0 : 1 / (p : ℝ) ≤ t := by
    rw [ht, div_le_div_iff₀ hp0 hw0, one_mul]
    rw [div_lt_iff₀ hp0] at hlt
    linarith
  have hpi : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp0]; exact h1.le
  have hmon := monotoneOn_hfun_Icc hm ⟨by positivity, hpi⟩ ⟨le_trans (by positivity) ht0, ht1⟩ ht0
  rw [hut, hw, value_eq hm hA hχ, ctwo_eq_kapp_mul_hfun hp]
  have hk := zero_lt_kapp hm
  have hAp : 0 < A ^ (m + 1) := by positivity
  have hc : 0 < χ ^ m := by positivity
  rw [div_le_div_iff_of_pos_right hc]
  calc amGmConstant m * hfun m (1 / (p : ℝ)) * A ^ (m + 1) = amGmConstant m * A ^ (m + 1) * hfun m (1 / (p : ℝ)) := by ring
    _ ≤ _ := by gcongr

end
end PhiModuleTheory.C.RealPowerExponentValues
end
section

open Polynomial

namespace PhiModuleTheory.C.AdditivePolynomialRoot
noncomputable section
variable (p : ℕ) [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem p_two : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem frob_add (m n : ℤ) (c : F) : frob p (m + n) c = frob p m (frob p n c) := by
  unfold frob
  rw [zpow_add]
  rfl

theorem frob_zero (c : F) : frob p 0 c = c := by
  unfold frob
  simp

theorem frob_one (c : F) : frob p 1 c = c ^ p := by
  unfold frob
  simp [frobenius_def]

theorem frob_nat (n : ℕ) (c : F) : frob p n c = c ^ (p ^ n) := by
  induction n with
  | zero => simpa using frob_zero p c
  | succ n ih =>
    push_cast
    rw [add_comm, frob_add, ih, frob_one, ← pow_mul, pow_succ]

theorem frob_map_zero (n : ℤ) : frob p n (0 : F) = 0 := by
  unfold frob
  simp

theorem norm_frob_nat (n : ℕ) (c : F) : ‖frob p n c‖ = ‖c‖ ^ ((p : ℝ) ^ n) := by
  rw [frob_nat, norm_pow, ← Real.rpow_natCast]
  push_cast
  rfl

theorem norm_frob (n : ℤ) (c : F) : ‖frob p n c‖ = ‖c‖ ^ ((p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by
    have := p_two p
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using norm_frob_nat p k c
  · have h1 : frob p k (frob p (-(k : ℤ)) c) = c := by
      rw [← frob_add]
      simpa using frob_zero p c
    have h2 := norm_frob_nat p k (frob p (-(k : ℤ)) c)
    rw [h1] at h2
    rw [h2, ← Real.rpow_mul (norm_nonneg _), zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity), Real.rpow_one]

def expo (p N : ℕ) (e : ℤ) : ℕ := p ^ (e + N).toNat

def poly (p : ℕ) (c : ℤ → F) (N N' : ℕ) : F[X] :=
  ∑ e ∈ Finset.Icc (-(N : ℤ)) N', C (c e) * X ^ expo p N e

variable {p}

theorem shiftedExponent_inj {N : ℕ} {e f : ℤ} (he : -(N : ℤ) ≤ e) (hf : -(N : ℤ) ≤ f)
    (h : expo p N e = expo p N f) : e = f := by
  have := Nat.pow_right_injective (p_two p) h
  omega

theorem coeff_poly (c : ℤ → F) (N N' i : ℕ) :
    (poly p c N N').coeff i =
      ∑ e ∈ Finset.Icc (-(N : ℤ)) N', if i = expo p N e then c e else 0 := by
  unfold poly
  rw [finsetSum_coeff]
  exact Finset.sum_congr rfl fun e _ => coeff_C_mul_X_pow _ _ _

theorem coeff_shiftedExponent (c : ℤ → F) {N N' : ℕ} {e : ℤ} (he : e ∈ Finset.Icc (-(N : ℤ)) N') :
    (poly p c N N').coeff (expo p N e) = c e := by
  rw [coeff_poly, Finset.sum_eq_single e]
  · simp
  · intro f hf hfe
    rw [if_neg]
    intro h
    exact hfe (shiftedExponent_inj (Finset.mem_Icc.1 hf).1 (Finset.mem_Icc.1 he).1 h.symm)
  · exact fun h => absurd he h

theorem coeff_ne (c : ℤ → F) {N N' i : ℕ} (h : (poly p c N N').coeff i ≠ 0) :
    ∃ e ∈ Finset.Icc (-(N : ℤ)) N', i = expo p N e := by
  by_contra hc
  push Not at hc
  apply h
  rw [coeff_poly]
  exact Finset.sum_eq_zero fun e he => if_neg (hc e he)

theorem coeff_poly_zero (c : ℤ → F) (N N' : ℕ) : (poly p c N N').coeff 0 = 0 := by
  by_contra h
  obtain ⟨e, -, he⟩ := coeff_ne c h
  have : 0 < expo p N e := pow_pos (Fact.out : p.Prime).pos _
  omega

theorem poly_ne (c : ℤ → F) {N N' : ℕ} {e : ℤ} (he : e ∈ Finset.Icc (-(N : ℤ)) N') (h : c e ≠ 0) :
    poly p c N N' ≠ 0 := by
  intro h0
  have := coeff_shiftedExponent (p := p) c he
  rw [h0] at this
  exact h (by simpa using this.symm)

theorem frob_term {N : ℕ} {e : ℤ} (he : -(N : ℤ) ≤ e) (a : F) :
    frob p e (frob p N a) = a ^ expo p N e := by
  rw [← frob_add]
  have : e + N = (((e + N).toNat : ℕ) : ℤ) := by omega
  rw [this, frob_nat]
  rfl

theorem eval_poly (c : ℤ → F) (N N' : ℕ) (a : F) :
    (poly p c N N').eval a = ∑ e ∈ Finset.Icc (-(N : ℤ)) N', c e * frob p e (frob p N a) := by
  unfold poly
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [frob_term (Finset.mem_Icc.1 he).1]
  simp

theorem root_solve (h : T.LeastAbsoluteValueRoot F) (c : ℤ → F) {N N' : ℕ} {e0 : ℤ}
    (he0 : e0 ∈ Finset.Icc (-(N : ℤ)) N') (h0 : c e0 ≠ 0) (c' : F) : ∃ x : F,
    ∑ e ∈ Finset.Icc (-(N : ℤ)) N', c e * frob p e x = c' ∧
      ∀ e ∈ Finset.Icc (-(N : ℤ)) N', ‖c e * frob p e x‖ ≤ ‖c'‖ := by
  obtain ⟨a, h1, h2⟩ := h (poly p c N N') c' (coeff_poly_zero c N N') (poly_ne c he0 h0)
  refine ⟨frob p N a, by rw [← eval_poly]; exact h1, fun e he => ?_⟩
  have := h2 (expo p N e)
  rw [coeff_shiftedExponent c he] at this
  rw [frob_term (Finset.mem_Icc.1 he).1, norm_mul, norm_pow]
  exact this

end
end PhiModuleTheory.C.AdditivePolynomialRoot
end
section

open Polynomial

namespace PhiModuleTheory.C.RootNormBetween
noncomputable section
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

def normAbsoluteValue₂ : AbsoluteValue F ℝ where
  toFun := norm
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le

theorem isNonarchimedean_nval : IsNonarchimedean (normAbsoluteValue₂ : AbsoluteValue F ℝ) :=
  fun x y => IsUltrametricDist.norm_add_le_max x y

def gnorm (P : F[X]) (r : ℝ) : ℝ := P.gaussNorm normAbsoluteValue₂ r

theorem gnorm_mul (P Q : F[X]) {r : ℝ} (hr : 0 < r) : gnorm (P * Q) r = gnorm P r * gnorm Q r :=
  gaussNorm_mul isNonarchimedean_nval hr P Q

theorem le_gnorm (P : F[X]) {r : ℝ} (hr : 0 < r) (i : ℕ) : ‖P.coeff i‖ * r ^ i ≤ gnorm P r :=
  P.le_gaussNorm normAbsoluteValue₂ hr.le i

theorem gnorm_nonneg (P : F[X]) {r : ℝ} (hr : 0 < r) : 0 ≤ gnorm P r :=
  P.gaussNorm_nonneg normAbsoluteValue₂ hr.le

theorem gnorm_attain (P : F[X]) (r : ℝ) : ∃ i, gnorm P r = ‖P.coeff i‖ * r ^ i :=
  P.exists_eq_gaussNorm normAbsoluteValue₂ r

theorem gnorm_C (a : F) (r : ℝ) : gnorm (C a) r = ‖a‖ := gaussNorm_C normAbsoluteValue₂ r a

theorem gnorm_lin (a : F) {r : ℝ} (hr : 0 < r) : gnorm (X - C a) r = max r ‖a‖ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := gnorm_attain (X - C a) r
    rw [hi]
    match i with
    | 0 => simp
    | 1 => simp [coeff_X]
    | (i + 2) =>
      have : (X - C a).coeff (i + 2) = 0 := by simp [coeff_X]
      rw [this]
      simp only [norm_zero, zero_mul]
      exact le_trans hr.le (le_max_left _ _)
  · apply max_le
    · have := le_gnorm (X - C a) hr 1
      simpa [coeff_X] using this
    · have := le_gnorm (X - C a) hr 0
      simpa using this

theorem gnorm_prod (s : Multiset F) {r : ℝ} (hr : 0 < r) :
    gnorm (s.map fun a => X - C a).prod r = (s.map fun a => max r ‖a‖).prod := by
  induction s using Multiset.induction with
  | empty =>
    have := gnorm_C (1 : F) r
    simpa using this
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [gnorm_mul _ _ hr, gnorm_lin a hr, ih]

theorem gnorm_roots [IsAlgClosed F] (P : F[X]) {r : ℝ} (hr : 0 < r) :
    gnorm P r = ‖P.leadingCoeff‖ * (P.roots.map fun a => max r ‖a‖).prod := by
  have h := (IsAlgClosed.splits P).eq_prod_roots
  calc gnorm P r = gnorm (C P.leadingCoeff * (P.roots.map fun a => X - C a).prod) r := by rw [← h]
    _ = _ := by rw [gnorm_mul _ _ hr, gnorm_C, gnorm_prod _ hr]

theorem prod_mid (s : Multiset F) {ra rm rb : ℝ} (h : ra * rb = rm ^ 2) (h1 : rb ≤ rm) (h2 : rm ≤ ra)
    (hs : ∀ a ∈ s, ‖a‖ < rb ∨ ra < ‖a‖) :
    (s.map fun a => max ra ‖a‖).prod * (s.map fun a => max rb ‖a‖).prod =
      ((s.map fun a => max rm ‖a‖).prod) ^ 2 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ih' := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hstep : max ra ‖a‖ * max rb ‖a‖ = (max rm ‖a‖) ^ 2 := by
      rcases hs a (Multiset.mem_cons_self a s) with h3 | h3
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), h]
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    calc _ = (max ra ‖a‖ * max rb ‖a‖) * ((s.map fun a => max ra ‖a‖).prod *
          (s.map fun a => max rb ‖a‖).prod) := by ring
      _ = _ := by rw [hstep, ih']; ring

theorem gnorm_mid [IsAlgClosed F] (P : F[X]) {ra rm rb : ℝ} (h0 : 0 < rb) (h : ra * rb = rm ^ 2)
    (h1 : rb ≤ rm) (h2 : rm ≤ ra) (hs : ∀ a ∈ P.roots, ‖a‖ < rb ∨ ra < ‖a‖) :
    gnorm P ra * gnorm P rb = gnorm P rm ^ 2 := by
  rw [gnorm_roots P (by linarith), gnorm_roots P h0, gnorm_roots P (by linarith)]
  have := prod_mid P.roots h h1 h2 hs
  calc _ = ‖P.leadingCoeff‖ ^ 2 * ((P.roots.map fun a => max ra ‖a‖).prod *
        (P.roots.map fun a => max rb ‖a‖).prod) := by ring
    _ = _ := by rw [this]; ring

section series
open AdditivePolynomialRoot
variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F] [CharP F p]

theorem radius_pow {N : ℕ} {e : ℤ} (he : -(N : ℤ) ≤ e) (χ : ℝ) :
    Real.exp (-χ / (p : ℝ) ^ N) ^ expo p N e = Real.exp (-χ * (p : ℝ) ^ e) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← Real.exp_nat_mul]
  congr 1
  have h1 : (p : ℝ) ^ e = (p : ℝ) ^ (e + N) / (p : ℝ) ^ N := by
    rw [zpow_add₀ hp, zpow_natCast]
    field_simp
  have h2 : ((expo p N e : ℕ) : ℝ) = (p : ℝ) ^ (e + N) := by
    have : e + N = (((e + N).toNat : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]
    unfold expo
    push_cast
    simp
  rw [h1, h2]
  ring

theorem gnorm_ge (c : ℤ → F) {N N' : ℕ} {e : ℤ} (he : e ∈ Finset.Icc (-(N : ℤ)) N') (χ : ℝ) :
    ‖c e‖ * Real.exp (-χ * (p : ℝ) ^ e) ≤ gnorm (poly p c N N') (Real.exp (-χ / (p : ℝ) ^ N)) := by
  have := le_gnorm (poly p c N N') (Real.exp_pos (-χ / (p : ℝ) ^ N)) (expo p N e)
  rwa [coeff_shiftedExponent c he, radius_pow (Finset.mem_Icc.1 he).1] at this

theorem gnorm_le (c : ℤ → F) {N N' : ℕ} {χ M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e ∈ Finset.Icc (-(N : ℤ)) N', ‖c e‖ * Real.exp (-χ * (p : ℝ) ^ e) ≤ M) :
    gnorm (poly p c N N') (Real.exp (-χ / (p : ℝ) ^ N)) ≤ M := by
  obtain ⟨i, hi⟩ := gnorm_attain (poly p c N N') (Real.exp (-χ / (p : ℝ) ^ N))
  rw [hi]
  by_cases h0 : (poly p c N N').coeff i = 0
  · simpa [h0] using hM
  · obtain ⟨e, he, rfl⟩ := coeff_ne c h0
    rw [coeff_shiftedExponent c he, radius_pow (Finset.mem_Icc.1 he).1]
    exact hm e he

theorem root_norm {N : ℕ} {a : F} {χa χb : ℝ} (h1 : Real.exp (-χb / (p : ℝ) ^ N) ≤ ‖a‖)
    (h2 : ‖a‖ ≤ Real.exp (-χa / (p : ℝ) ^ N)) :
    Real.exp (-χb) ≤ ‖frob p N a‖ ∧ ‖frob p N a‖ ≤ Real.exp (-χa) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ N := by positivity
  rw [norm_frob_nat]
  constructor
  · have := Real.rpow_le_rpow (Real.exp_pos _).le h1 hq.le
    rw [← Real.exp_mul] at this
    convert this using 2
    field_simp
  · have := Real.rpow_le_rpow (norm_nonneg _) h2 hq.le
    rw [← Real.exp_mul] at this
    convert this using 2
    field_simp

theorem root_between (c : ℤ → F) (N N' : ℕ) {χa χm χb Ma Mb Mm : ℝ} (h1 : χa ≤ χm) (h2 : χm ≤ χb)
    (h3 : χa + χb = 2 * χm) (hMa : 0 < Ma) (hMb : 0 < Mb) (hMm : 0 ≤ Mm)
    (ha : ∃ e ∈ Finset.Icc (-(N : ℤ)) N', Ma ≤ ‖c e‖ * Real.exp (-χa * (p : ℝ) ^ e))
    (hb : ∃ e ∈ Finset.Icc (-(N : ℤ)) N', Mb ≤ ‖c e‖ * Real.exp (-χb * (p : ℝ) ^ e))
    (hm : ∀ e ∈ Finset.Icc (-(N : ℤ)) N', ‖c e‖ * Real.exp (-χm * (p : ℝ) ^ e) ≤ Mm)
    (hlt : Mm ^ 2 < Ma * Mb) : ∃ x : F, ∑ e ∈ Finset.Icc (-(N : ℤ)) N', c e * frob p e x = 0 ∧
      Real.exp (-χb) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp (-χa) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ N := by positivity
  obtain ⟨ea, hea, hea'⟩ := ha
  obtain ⟨eb, heb, heb'⟩ := hb
  by_contra hno
  have hs : ∀ a ∈ (poly p c N N').roots, ‖a‖ < Real.exp (-χb / (p : ℝ) ^ N) ∨
      Real.exp (-χa / (p : ℝ) ^ N) < ‖a‖ := by
    intro a ha
    by_contra hc
    push Not at hc
    apply hno
    have h4 := root_norm hc.1 hc.2
    exact ⟨frob p N a, by rw [← eval_poly]; exact (mem_roots'.1 ha).2, h4.1, h4.2⟩
  have hmid := gnorm_mid (poly p c N N') (Real.exp_pos (-χb / (p : ℝ) ^ N))
    (rm := Real.exp (-χm / (p : ℝ) ^ N)) (by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      have : χb = 2 * χm - χa := by linarith
      rw [this]
      push_cast
      ring) (Real.exp_le_exp.2 (by gcongr)) (Real.exp_le_exp.2 (by gcongr)) hs
  have hga := hea'.trans (gnorm_ge (p := p) c hea χa)
  have hgb := heb'.trans (gnorm_ge (p := p) c heb χb)
  have hgm := gnorm_le (p := p) (N := N) (N' := N') c hMm hm
  have h5 := mul_le_mul hga hgb hMb.le (by linarith)
  rw [hmid] at h5
  have h6 := pow_le_pow_left₀ (gnorm_nonneg _ (Real.exp_pos _)) hgm 2
  linarith

end series

end
end PhiModuleTheory.C.RootNormBetween
end
section

namespace PhiModuleTheory.C.TermSizeWindow
noncomputable section
open RealPowerExponentValues AdditivePolynomialRoot
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

variable (p) in
def cterm (c : ℤ → F) (χ : ℝ) (e : ℤ) : ℝ := ‖c e‖ * Real.exp (-χ * (p : ℝ) ^ e)

theorem p_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem term_eq (c : ℤ → F) {x : F} {χ : ℝ} (hx : ‖x‖ = Real.exp (-χ)) (e : ℤ) :
    ‖c e * frob p e x‖ = cterm p c χ e := by
  unfold cterm
  rw [norm_mul, norm_frob, hx, ← Real.exp_mul]

theorem term_le (c : ℤ → F) {x : F} {χ : ℝ} (hx : ‖x‖ ≤ Real.exp (-χ)) (e : ℤ) :
    ‖c e * frob p e x‖ ≤ cterm p c χ e := by
  have hp := p_pos (p := p)
  unfold cterm
  rw [norm_mul, norm_frob, Real.exp_mul]
  gcongr

section
variable {m : ℕ} {c : ℤ → F} {A0 A1 : ℝ} {s : ℤ}

theorem cterm_up (hb : ∀ e : ℤ, ‖c e‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    (χ : ℝ) (e : ℤ) :
    cterm p c χ e ≤ Real.exp (A0 * primeRpowDivSucc p m e ^ m - χ * primeRpowDivSucc p m e ^ (m + 1)) := by
  have h2 := AdditivePolynomialRoot.p_two p
  unfold cterm
  rw [sub_eq_add_neg, Real.exp_add, uval_pow_succ_eq_zpow h2, ← rpow_eq_primeRpowDivSucc_pow h2, neg_mul_eq_neg_mul]
  gcongr
  exact hb e

theorem cterm_class (hc : ∀ e : ℤ, ((m : ℤ) + 1) ∣ e + s →
      ‖c e‖ = Real.exp (A1 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    (χ : ℝ) {e : ℤ} (he : ((m : ℤ) + 1) ∣ e + s) :
    cterm p c χ e = Real.exp (A1 * primeRpowDivSucc p m e ^ m - χ * primeRpowDivSucc p m e ^ (m + 1)) := by
  have h2 := AdditivePolynomialRoot.p_two p
  unfold cterm
  rw [sub_eq_add_neg, Real.exp_add, uval_pow_succ_eq_zpow h2, ← rpow_eq_primeRpowDivSucc_pow h2, neg_mul_eq_neg_mul, hc e he]

theorem cterm_le_exp_am_gm (hm : 0 < m) (hA0 : 0 < A0)
    (hb : ∀ e : ℤ, ‖c e‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    {χ : ℝ} (hχ : 0 < χ) (e : ℤ) :
    cterm p c χ e ≤ Real.exp (amGmConstant m * A0 ^ (m + 1) / χ ^ m) :=
  (cterm_up hb χ e).trans (Real.exp_le_exp.2
    (am_gm_mul_pow_sub_le hm hA0 hχ (zero_lt_uval (AdditivePolynomialRoot.p_two p) e)))

theorem cterm_out (hm : 0 < m) (hA0 : 0 < A0)
    (hb : ∀ e : ℤ, ‖c e‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    {b χ : ℝ} (hb0 : 0 < b) (hχ : 1 ≤ χ) {e : ℤ}
    (he : primeRpowDivSucc p m e < min 1 (b / A0) ∨ A0 < primeRpowDivSucc p m e) : cterm p c χ e ≤ Real.exp b := by
  have hu := zero_lt_uval (m := m) (AdditivePolynomialRoot.p_two p) e
  refine (cterm_up hb χ e).trans (Real.exp_le_exp.2 ?_)
  set u := primeRpowDivSucc p m e
  have hum : 0 < u ^ m := by positivity
  have hs : u ^ (m + 1) = u ^ m * u := pow_succ _ _
  rcases he with he | he
  · have h1 : u ≤ 1 := le_trans he.le (min_le_left _ _)
    have h2 : u ≤ b / A0 := le_trans he.le (min_le_right _ _)
    have h3 : u ^ m ≤ u := by
      calc u ^ m ≤ u ^ 1 := pow_le_pow_of_le_one hu.le h1 hm
        _ = u := pow_one u
    have h4 : A0 * u ≤ b := by
      rw [le_div_iff₀ hA0] at h2
      linarith
    have h5 : 0 ≤ χ * u ^ (m + 1) := by positivity
    have h6 : A0 * u ^ m ≤ A0 * u := by gcongr
    linarith
  · have h5 : u ^ (m + 1) ≤ χ * u ^ (m + 1) := by
      have : 0 < u ^ (m + 1) := by positivity
      nlinarith
    have h6 : A0 * u ^ m ≤ u ^ m * u := by
      rw [mul_comm]
      gcongr
    rw [hs] at h5
    rw [hs]
    linarith

theorem window_all (hm : 0 < m) (hA1 : 0 < A1) (hA : A1 ≤ A0)
    (hb : ∀ e : ℤ, ‖c e‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    (hc : ∀ e : ℤ, ((m : ℤ) + 1) ∣ e + s →
      ‖c e‖ = Real.exp (A1 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    {b R : ℝ} (hb0 : 0 < b) (hR : 1 ≤ R) (e0 : ℤ) : ∃ N N' : ℕ,
      e0 ∈ Finset.Icc (-(N : ℤ)) N' ∧
      (∀ χ : ℝ, 1 ≤ χ → χ ≤ R → ∃ e ∈ Finset.Icc (-(N : ℤ)) N', ((m : ℤ) + 1) ∣ e + s ∧
        Real.exp (normalisedSecondConstant p m * A1 ^ (m + 1) / χ ^ m) ≤ cterm p c χ e) ∧
      ∀ e ∉ Finset.Icc (-(N : ℤ)) N', ∀ χ : ℝ, 1 ≤ χ → cterm p c χ e ≤ Real.exp b := by
  have h2 := AdditivePolynomialRoot.p_two p
  have hA0 : 0 < A0 := by linarith
  have hp := p_pos (p := p)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set l1 : ℝ := min 1 (b / A0) with hl1
  set l2 : ℝ := m * A1 / (((m : ℝ) + 1) * R) / p with hl2
  set h3 : ℝ := m * A1 / ((m : ℝ) + 1) with hh3
  have hl1p : 0 < l1 := lt_min one_pos (by positivity)
  have hl2p : 0 < l2 := by positivity
  have hu0 := zero_lt_uval (m := m) h2 e0
  obtain ⟨N, N', hN⟩ := window (p := p) h2 m (lo := min l1 (min (primeRpowDivSucc p m e0) l2))
    (hi := max A0 (max (primeRpowDivSucc p m e0) h3)) (lt_min hl1p (lt_min hu0 hl2p))
  have hmem : ∀ e : ℤ, min l1 (min (primeRpowDivSucc p m e0) l2) ≤ primeRpowDivSucc p m e →
      primeRpowDivSucc p m e ≤ max A0 (max (primeRpowDivSucc p m e0) h3) → e ∈ Finset.Icc (-(N : ℤ)) N' :=
    fun e h h' => Finset.mem_Icc.2 (hN e h h')
  refine ⟨N, N', hmem e0 ((min_le_right _ _).trans (min_le_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _)), ?_, ?_⟩
  · intro χ h1 hχR
    have hχ : 0 < χ := by linarith
    obtain ⟨e, he, hv, hlo, hhi⟩ := lower_exists h2 hm hA1 hχ s
    refine ⟨e, hmem e ?_ ?_, he, ?_⟩
    · refine le_trans ((min_le_right _ _).trans (min_le_right _ _)) (le_trans ?_ hlo.le)
      rw [hl2]
      gcongr
    · refine le_trans hhi (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _)))
      rw [hh3, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (m : ℝ) * A1 * ((m : ℝ) + 1) * (χ - 1) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    · rw [cterm_class hc χ he]
      exact Real.exp_le_exp.2 hv
  · intro e he χ h1
    have hor : primeRpowDivSucc p m e < l1 ∨ A0 < primeRpowDivSucc p m e := by
      by_cases h5 : min l1 (min (primeRpowDivSucc p m e0) l2) ≤ primeRpowDivSucc p m e
      · by_cases h6 : primeRpowDivSucc p m e ≤ max A0 (max (primeRpowDivSucc p m e0) h3)
        · exact absurd (hmem e h5 h6) he
        · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) (not_le.1 h6))
      · exact Or.inl (lt_of_lt_of_le (not_le.1 h5) (min_le_left _ _))
    exact cterm_out hm hA0 hb hb0 h1 hor
end

end
end PhiModuleTheory.C.TermSizeWindow
end
section

namespace PhiModuleTheory.C.TermShiftStep
noncomputable section
open RealPowerExponentValues AdditivePolynomialRoot RootNormBetween TermSizeWindow
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

section
variable {m : ℕ} {c : ℤ → F} {A0 A1 : ℝ} {s : ℤ}

theorem le_pow_self {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 1 ≤ R) : R ≤ R ^ m := by
  calc R = R ^ 1 := (pow_one R).symm
    _ ≤ R ^ m := pow_le_pow_right₀ hR hm

theorem step_aux (h : T.LeastAbsoluteValueRoot F) (hm : 0 < m) (hA1 : 0 < A1) (hA : A1 ≤ A0)
    (hb : ∀ e : ℤ, ‖c e‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    (hc : ∀ e : ℤ, ((m : ℤ) + 1) ∣ e + s →
      ‖c e‖ = Real.exp (A1 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    {e0 : ℤ} (he0 : ((m : ℤ) + 1) ∣ e0 + s) {B b : ℝ} {c' : F} (hB : 0 < B)
    (hB0 : B < A1 * primeRpowDivSucc p m e0 ^ m - primeRpowDivSucc p m e0 ^ (m + 1)) (hb0 : 0 < b)
    (hc' : ‖c'‖ ≤ Real.exp B) :
    ∃ (x : F) (χ : ℝ) (L : Finset ℤ), 0 < χ ∧ ‖x‖ ≤ Real.exp (-χ) ∧
      normalisedSecondConstant p m * A1 ^ (m + 1) ≤ B * χ ^ m ∧ ∑ ε ∈ L, c ε * frob p ε x = c' ∧
      (∀ ε ∈ L, ‖c ε * frob p ε x‖ ≤ Real.exp B) ∧ ∀ ε ∉ L, ‖c ε * frob p ε x‖ ≤ Real.exp b := by
  have h2 := AdditivePolynomialRoot.p_two p
  set c2 : ℝ := normalisedSecondConstant p m * A1 ^ (m + 1) with hc2
  set R : ℝ := max 1 (c2 / B) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRB : c2 ≤ B * R ^ m := by
    have h3 : c2 / B ≤ R ^ m := (le_max_right _ _).trans (le_pow_self hm hR1)
    rw [div_le_iff₀ hB] at h3
    linarith
  obtain ⟨N, N', hL, hlow, hout⟩ := window_all (p := p) hm hA1 hA hb hc hb0 hR1 e0
  have hce0 : c e0 ≠ 0 := by
    intro h0
    have := hc e0 he0
    rw [h0, norm_zero] at this
    exact (Real.exp_pos _).ne this
  obtain ⟨x, hx1, hx2⟩ := root_solve (p := p) h c hL hce0 c'
  have hx3 : ∀ ε ∈ Finset.Icc (-(N : ℤ)) N', ‖c ε * frob p ε x‖ ≤ Real.exp B :=
    fun ε he => (hx2 ε he).trans hc'
  by_cases hx0 : x = 0
  · refine ⟨x, R, _, by linarith, ?_, hRB, hx1, hx3, fun ε _ => ?_⟩
    · rw [hx0, norm_zero]
      exact (Real.exp_pos _).le
    · rw [hx0, frob_map_zero, mul_zero, norm_zero]
      exact (Real.exp_pos _).le
  set χ : ℝ := -Real.log ‖x‖ with hχ
  have hxe : ‖x‖ = Real.exp (-χ) := by
    rw [hχ, neg_neg, Real.exp_log (norm_pos_iff.2 hx0)]
  have hχ1 : 1 < χ := by
    have h3 := hx3 e0 hL
    rw [term_eq c hxe, cterm_class hc χ he0, Real.exp_le_exp] at h3
    have hu : 0 < primeRpowDivSucc p m e0 ^ (m + 1) := pow_pos (zero_lt_uval h2 e0) _
    by_contra hcon
    push Not at hcon
    have : χ * primeRpowDivSucc p m e0 ^ (m + 1) ≤ 1 * primeRpowDivSucc p m e0 ^ (m + 1) := by gcongr
    linarith
  have hχ0 : 0 < χ := by linarith
  refine ⟨x, χ, _, hχ0, hxe.le, ?_, hx1, hx3, fun ε he => ?_⟩
  · by_cases hχR : χ ≤ R
    · obtain ⟨e, heL, -, he⟩ := hlow χ hχ1.le hχR
      have h3 := hx3 e heL
      rw [term_eq c hxe] at h3
      have h4 := Real.exp_le_exp.1 (he.trans h3)
      rw [div_le_iff₀ (by positivity)] at h4
      exact h4
    · have : R ^ m ≤ χ ^ m := by
        have := (not_le.1 hχR).le
        gcongr
      have : B * R ^ m ≤ B * χ ^ m := by gcongr
      linarith
  · rw [term_eq c hxe]
    exact hout ε he χ hχ1.le

end

end
end PhiModuleTheory.C.TermShiftStep
end
section

namespace PhiModuleTheory.C.ExponentialGapStart
noncomputable section
open RealPowerExponentValues AdditivePolynomialRoot RootNormBetween TermSizeWindow TermShiftStep
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

section
variable {m : ℕ} {c : ℤ → F} {A0 A1 : ℝ} {s : ℤ}

theorem exp_gap {m : ℕ} (hm : 0 < m) {c1 c2 R0 χa χb : ℝ} (hc2 : 0 < c2) (hχa : 0 < χa)
    (hχb : 0 < χb) (h2 : 2 ≤ R0) (h3 : 2 * c1 / c2 ≤ R0) :
    Real.exp (c1 / (R0 * χa) ^ m) ^ 2 < Real.exp (c2 / χa ^ m) * Real.exp (c2 / χb ^ m) := by
  have hR0 : 0 < R0 := by linarith
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
  have h4 : R0 ≤ R0 ^ m := le_pow_self hm (by linarith)
  have h5 : 2 * c1 ≤ c2 * R0 ^ m := by
    rw [div_le_iff₀ hc2] at h3
    nlinarith
  have h6 : ((2 : ℕ) : ℝ) * (c1 / (R0 * χa) ^ m) ≤ c2 / χa ^ m := by
    rw [mul_pow]
    have e : ((2 : ℕ) : ℝ) * (c1 / (R0 ^ m * χa ^ m)) = 2 * c1 / R0 ^ m / χa ^ m := by
      push_cast
      field_simp
    rw [e]
    have h7 : 2 * c1 / R0 ^ m ≤ c2 := by
      rw [div_le_iff₀ (by positivity)]
      exact h5
    gcongr
  have h8 : 0 < c2 / χb ^ m := by positivity
  linarith

theorem start_aux (h2 : 2 ≤ p) (hm : 0 < m) (hA1 : 0 < A1) (hA : A1 ≤ A0)
    (hb : ∀ e : ℤ, ‖c e‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    (hc : ∀ e : ℤ, ((m : ℤ) + 1) ∣ e + s →
      ‖c e‖ = Real.exp (A1 * (p : ℝ) ^ ((m : ℝ) * e / (m + 1))))
    {b0 η : ℝ} (hb0 : 0 < b0) (hη : 0 < η) : ∃ (x : F) (χ : ℝ) (L : Finset ℤ), 0 < χ ∧
      ‖x‖ = Real.exp (-χ) ∧ normalisedSecondConstant p m * A1 ^ (m + 1) < b0 * χ ^ m ∧
      ∑ ε ∈ L, c ε * frob p ε x = 0 ∧
      ∀ ε ∉ L, ‖c ε * frob p ε x‖ ≤ Real.exp (η * (normalisedSecondConstant p m * A1 ^ (m + 1) / χ ^ m)) := by
  have hA0 : 0 < A0 := by linarith
  set c1 : ℝ := amGmConstant m * A0 ^ (m + 1) with hc1
  set c2 : ℝ := normalisedSecondConstant p m * A1 ^ (m + 1) with hc2
  have hc2p : 0 < c2 := mul_pos (zero_lt_ctwo h2 hm) (by positivity)
  set χa : ℝ := max 1 (2 * c2 / b0) with hχa
  have hχ1 : 1 ≤ χa := le_max_left _ _
  have hχ0 : 0 < χa := by linarith
  have hχb0 : c2 < b0 * χa ^ m := by
    have h3 : 2 * c2 / b0 ≤ χa ^ m := (le_max_right _ _).trans (le_pow_self hm hχ1)
    rw [div_le_iff₀ hb0] at h3
    linarith
  set R0 : ℝ := max 2 (2 * c1 / c2) with hR0
  have hR2 : 2 ≤ R0 := le_max_left _ _
  set R : ℝ := 2 * R0 * χa with hR
  have hR1 : 1 ≤ R := by nlinarith
  have hRp : 0 < R := by linarith
  have hbp : 0 < η * c2 / R ^ m := by positivity
  obtain ⟨N, N', -, hlow, hout⟩ := window_all (p := p) hm hA1 hA hb hc hbp hR1 0
  have hmR : R0 * χa ≤ (2 * R0 - 1) * χa := by
    have : R0 ≤ 2 * R0 - 1 := by linarith
    gcongr
  have hbR : (2 * R0 - 1) * χa ≤ R := by
    rw [hR]
    have : 2 * R0 - 1 ≤ 2 * R0 := by linarith
    gcongr
  have hab : χa ≤ R0 * χa := by nlinarith
  have hχb1 : 1 ≤ (2 * R0 - 1) * χa := by linarith
  obtain ⟨ea, hea, -, hea'⟩ := hlow χa hχ1 (by linarith)
  obtain ⟨eb, heb, -, heb'⟩ := hlow ((2 * R0 - 1) * χa) hχb1 hbR
  obtain ⟨x, hx1, hx2, hx3⟩ := root_between (p := p) c N N' (χa := χa) (χm := R0 * χa)
    (χb := (2 * R0 - 1) * χa) hab hmR (by ring) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos (c1 / (R0 * χa) ^ m)).le ⟨ea, hea, hea'⟩ ⟨eb, heb, heb'⟩
    (fun e _ => cterm_le_exp_am_gm hm hA0 hb (by linarith) e)
    (exp_gap hm hc2p hχ0 (by linarith) hR2 (le_max_right _ _))
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (Real.exp_pos _) hx2
  set χ : ℝ := -Real.log ‖x‖ with hχ
  have hxe : ‖x‖ = Real.exp (-χ) := by rw [hχ, neg_neg, Real.exp_log hx0]
  have hχa' : χa ≤ χ := by
    rw [hxe] at hx3
    have := Real.exp_le_exp.1 hx3
    linarith
  have hχb' : χ ≤ (2 * R0 - 1) * χa := by
    rw [hxe] at hx2
    have := Real.exp_le_exp.1 hx2
    linarith
  have hχp : 0 < χ := by linarith
  refine ⟨x, χ, _, hχp, hxe, ?_, hx1, fun ε he => ?_⟩
  · have : χa ^ m ≤ χ ^ m := by gcongr
    have : b0 * χa ^ m ≤ b0 * χ ^ m := by gcongr
    linarith
  · rw [term_eq c hxe]
    refine (hout ε he χ (by linarith)).trans (Real.exp_le_exp.2 ?_)
    have h5 : χ ≤ R := by linarith
    have e : η * (c2 / χ ^ m) = η * c2 / χ ^ m := by ring
    rw [e]
    gcongr

end

end
end PhiModuleTheory.C.ExponentialGapStart

namespace PhiModuleTheory.C
open RealPowerExponentValues AdditivePolynomialRoot TermSizeWindow TermShiftStep ExponentialGapStart
variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tFld (h : T.LeastAbsoluteValueRoot F) : T.AdditiveSeriesBoundsTheorem p F := by
  intro m c A0 A1 s hm hA1 hA hb hc
  have h2 := AdditivePolynomialRoot.p_two p
  have hA0 : 0 < A0 := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨e0, he0, -, -, hle⟩ := lower_exists (p := p) h2 hm hA1 one_pos s
  have hu := zero_lt_uval (m := m) h2 e0
  have hlt : primeRpowDivSucc p m e0 < A1 := by
    refine lt_of_le_of_lt hle ?_
    rw [mul_one, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨fun x χ ε hχ hx => (term_le c hx ε).trans (cterm_le_exp_am_gm hm hA0 hb hχ ε), ?_,
    fun b0 η hb0 hη => start_aux h2 hm hA1 hA hb hc hb0 hη⟩
  refine ⟨A1 * primeRpowDivSucc p m e0 ^ m - primeRpowDivSucc p m e0 ^ (m + 1), ?_,
    fun B b c' hB hB0 hb0 hc' => step_aux h hm hA1 hA hb hc he0 hB hB0 hb0 hc'⟩
  have hum : 0 < primeRpowDivSucc p m e0 ^ m := by positivity
  rw [pow_succ]
  nlinarith

end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C.FrobeniusEigenBundleAssembly
variable (p : ℕ) [Fact p.Prime]

theorem keyAll (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharP F p] : T.TKey p F :=
  have hI := tIndx p F
  have hB := tBdd p F hI (tMerge p F)
  tKey p F hI hB (tFx p F hI) (tProd p F hI hB) (tFld p F (tRoot F)) (tNF p F hI hB)

theorem bundle (hp : ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharP F p], T.AnnulusPrincipalIdeal p F) : PeriodRingEigenvectorStatements.Bundle p := by
  intro F _ _ _ _
  have hI := tIndx p F
  have hM := tMerge p F
  have hAS := tAS p F hI
  have hPic := tPic p F hI hAS
  have hLT := abstractPeriodExists_of_indexTheory_tPic p F hI hPic
  have hL := tLine p F hI hAS hLT
  have hE := rootExtensionExists_of_indexTheory p F hI
  have hBn := lineSlopesBounded_of_indexTheory_tGen_tLine p F hI (tGen p F hI) hL
  have hO := tObj p F hI (hp F) hPic
  have hP := tPush p F hI (tExtI p F hI) hL
  have hS := tSn p F hI hL hBn hO hP hE (tExtR p F) (tKeyM p F hI hE (keyAll p F))
  exact ⟨hI, tBase p F (tNorm p), tIo p F hI, tKap p F hI, coordinateExtension_holds p F, tBrid p F hI (tPlus p F hI hM),
    tMod p F hI (hp F) hLT, tTn p F hI hL hBn hO hP hE (tExtR p F) (tExtT p F) hS, hE, hLT⟩

end PhiModuleTheory.C.FrobeniusEigenBundleAssembly
end
section

namespace PhiModuleTheory.C
variable (p : ℕ) [Fact p.Prime]

theorem bundleAll : PeriodRingEigenvectorStatements.Bundle p :=
  FrobeniusEigenBundleAssembly.bundle p fun F _ _ _ _ => annulusPrincipalIdeal_of_indexTheory p F (tIndx p F) (tMerge p F)

theorem classification_of_curve_modifications : PhiModuleTheory.I.LatticeModificationClassification p := curve_modifications_of_tilt_of_bundle p (tTilt p) (bundleAll p)

theorem curveLT : PhiModuleTheory.I.LubinTatePeriodExists p := lt0 p (tTilt p) (bundleAll p)

end PhiModuleTheory.C
end
