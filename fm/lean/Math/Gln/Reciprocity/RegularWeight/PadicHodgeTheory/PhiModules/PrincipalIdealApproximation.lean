import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

open scoped BigOperators

namespace PhiModuleTheory.C
namespace UltrametricIteration

theorem iter {R : Type} [NormedRing R] [CompleteSpace R] [IsUltrametricDist R]
    (S T : AddSubgroup R) (hS : IsClosed (S : Set R)) (hT : IsClosed (T : Set R))
    (f g : R) (c κ : ℝ) (hc : 0 ≤ c) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (step : ∀ q a, q ∈ S → a ∈ T → ∃ q' a', q' ∈ S ∧ a' ∈ T ∧ ‖q'‖ ≤ c * ‖g - q * f - a‖ ∧
      ‖g - q * f - a - q' * f - a'‖ ≤ κ * ‖g - q * f - a‖) :
    ∃ q a, q ∈ S ∧ a ∈ T ∧ ‖q‖ ≤ c * ‖g‖ ∧ g = q * f + a := by
  choose! Q' A' hQS hAT hQn hr using step
  let st : R × R → R × R := fun x => (x.1 + Q' x.1 x.2, x.2 + A' x.1 x.2)
  let u : ℕ → R × R := fun n => st^[n] (0, 0)
  have hu : ∀ n, u (n + 1) = st (u n) := fun n => Function.iterate_succ_apply' st n (0, 0)
  have inv : ∀ n, (u n).1 ∈ S ∧ (u n).2 ∈ T ∧
      ‖g - (u n).1 * f - (u n).2‖ ≤ κ ^ n * ‖g‖ ∧ ‖(u n).1‖ ≤ c * ‖g‖ := by
    intro n
    induction n with
    | zero =>
      refine ⟨S.zero_mem, T.zero_mem, by simp [u], ?_⟩
      simp only [u, Function.iterate_zero, id, norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [hu]
      refine ⟨S.add_mem h1 (hQS _ _ h1 h2), T.add_mem h2 (hAT _ _ h1 h2), ?_, ?_⟩
      · have e : g - (st (u n)).1 * f - (st (u n)).2 =
            g - (u n).1 * f - (u n).2 - Q' (u n).1 (u n).2 * f - A' (u n).1 (u n).2 := by
          simp only [st, add_mul]; abel
        rw [e]
        calc _ ≤ κ * ‖g - (u n).1 * f - (u n).2‖ := hr _ _ h1 h2
          _ ≤ κ * (κ ^ n * ‖g‖) := mul_le_mul_of_nonneg_left h3 hκ0
          _ = κ ^ (n + 1) * ‖g‖ := by ring
      · calc ‖(st (u n)).1‖ ≤ max ‖(u n).1‖ ‖Q' (u n).1 (u n).2‖ :=
              IsUltrametricDist.norm_add_le_max _ _
          _ ≤ c * ‖g‖ := by
            refine max_le h4 ((hQn _ _ h1 h2).trans ?_)
            refine mul_le_mul_of_nonneg_left (h3.trans ?_) hc
            exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hκ0 hκ.le)
  have hd1 : ∀ n, dist (u n).1 (u (n + 1)).1 ≤ (c * ‖g‖) * κ ^ n := by
    intro n; obtain ⟨h1, h2, h3, -⟩ := inv n
    rw [hu, dist_eq_norm]
    have e : (u n).1 - (st (u n)).1 = -(Q' (u n).1 (u n).2) := by simp [st]
    rw [e, norm_neg]
    calc _ ≤ c * ‖g - (u n).1 * f - (u n).2‖ := hQn _ _ h1 h2
      _ ≤ c * (κ ^ n * ‖g‖) := mul_le_mul_of_nonneg_left h3 hc
      _ = _ := by ring
  have hd2 : ∀ n, dist (u n).2 (u (n + 1)).2 ≤ ((2 + c * ‖f‖) * ‖g‖) * κ ^ n := by
    intro n; obtain ⟨h1, h2, h3, -⟩ := inv n
    obtain ⟨-, -, h3', -⟩ := inv (n + 1)
    rw [hu] at h3'
    rw [hu, dist_eq_norm]
    have e : (u n).2 - (st (u n)).2 = (g - (st (u n)).1 * f - (st (u n)).2) -
        (g - (u n).1 * f - (u n).2) + Q' (u n).1 (u n).2 * f := by
      simp only [st, add_mul]; abel
    rw [e]
    have hq' : ‖Q' (u n).1 (u n).2‖ ≤ c * (κ ^ n * ‖g‖) :=
      (hQn _ _ h1 h2).trans (mul_le_mul_of_nonneg_left h3 hc)
    have hk1 : κ ^ (n + 1) ≤ κ ^ n := pow_le_pow_of_le_one hκ0 hκ.le (Nat.le_succ n)
    calc _ ≤ ‖(g - (st (u n)).1 * f - (st (u n)).2) - (g - (u n).1 * f - (u n).2)‖ +
          ‖Q' (u n).1 (u n).2 * f‖ := norm_add_le _ _
      _ ≤ (‖g - (st (u n)).1 * f - (st (u n)).2‖ + ‖g - (u n).1 * f - (u n).2‖) +
          ‖Q' (u n).1 (u n).2‖ * ‖f‖ := add_le_add (norm_sub_le _ _) (norm_mul_le _ _)
      _ ≤ (κ ^ (n + 1) * ‖g‖ + κ ^ n * ‖g‖) + c * (κ ^ n * ‖g‖) * ‖f‖ := by gcongr
      _ ≤ (κ ^ n * ‖g‖ + κ ^ n * ‖g‖) + c * (κ ^ n * ‖g‖) * ‖f‖ := by gcongr
      _ = _ := by ring
  obtain ⟨qL, hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric κ _ hκ hd1)
  obtain ⟨aL, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric κ _ hκ hd2)
  have hr0 : Filter.Tendsto (fun n => g - (u n).1 * f - (u n).2) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun n => (inv n).2.2.1)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ).mul_const ‖g‖)
  have hrL : Filter.Tendsto (fun n => g - (u n).1 * f - (u n).2) Filter.atTop
      (nhds (g - qL * f - aL)) :=
    (tendsto_const_nhds.sub (hq.mul_const f)).sub ha
  have e := tendsto_nhds_unique hrL hr0
  refine ⟨qL, aL, hS.mem_of_tendsto hq (Filter.Eventually.of_forall fun n => (inv n).1),
    hT.mem_of_tendsto ha (Filter.Eventually.of_forall fun n => (inv n).2.1),
    le_of_tendsto hq.norm (Filter.Eventually.of_forall fun n => (inv n).2.2.2), ?_⟩
  rw [sub_sub, sub_eq_zero] at e; exact e

end UltrametricIteration
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace DigitSumSubring

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

theorem digitTerm_mul (a b : F) (i k : ℤ) : A.trm a i * A.trm b k = A.trm (a * b) (i + k) := by
  unfold AnnulusRings.trm
  rw [map_mul, zpow_add, Units.val_mul]; ring

theorem digitTerm_zero (i : ℤ) : A.trm 0 i = 0 := by
  unfold AnnulusRings.trm; rw [map_zero, zero_mul]

theorem term_one_zero_eq_one : A.trm 1 0 = 1 := by
  unfold AnnulusRings.trm; simp

theorem digitSum_eq_sum_digitTerm (x : ℤ →₀ F) : A.ds x = ∑ i ∈ x.support, A.trm (x i) i := rfl

theorem norm_term_eq_max₂ (c : F) (k : ℤ) :
    ‖A.trm c k‖ = max (‖c‖ * (A.ρ ^ p) ^ k) (‖c‖ * A.ρ ^ k) := by
  rw [A.nm]; unfold AnnulusRings.trm; rw [A.term1, A.term2]

theorem rad_le (hp : 1 ≤ p) (k : ℤ) (hk : 0 ≤ k) : (A.ρ ^ p) ^ k ≤ A.ρ ^ k := by
  rw [← zpow_natCast, ← zpow_mul]
  have h1 : (1 : ℤ) ≤ p := by exact_mod_cast hp
  exact zpow_le_zpow_right_of_le_one₀ A.ρ0 A.ρ1.le (by nlinarith)

theorem rad_ge (hp : 1 ≤ p) (k : ℤ) (hk : k ≤ 0) : A.ρ ^ k ≤ (A.ρ ^ p) ^ k := by
  rw [← zpow_natCast, ← zpow_mul]
  have h1 : (1 : ℤ) ≤ p := by exact_mod_cast hp
  exact zpow_le_zpow_right_of_le_one₀ A.ρ0 A.ρ1.le (by nlinarith)

theorem norm_term_of_nonneg (hp : 1 ≤ p) (c : F) (k : ℤ) (hk : 0 ≤ k) :
    ‖A.trm c k‖ = ‖c‖ * A.ρ ^ k := by
  rw [norm_term_eq_max₂]
  exact max_eq_right (mul_le_mul_of_nonneg_left (rad_le A hp k hk) (norm_nonneg c))

theorem norm_term_of_nonpos (hp : 1 ≤ p) (c : F) (k : ℤ) (hk : k ≤ 0) :
    ‖A.trm c k‖ = ‖c‖ * (A.ρ ^ p) ^ k := by
  rw [norm_term_eq_max₂]
  exact max_eq_left (mul_le_mul_of_nonneg_left (rad_ge A hp k hk) (norm_nonneg c))

def nonnegIndexTerms : Set A.B := {y | ∃ c k, 0 ≤ k ∧ y = A.trm c k}

def A0 : AddSubgroup A.B := (AddSubgroup.closure (nonnegIndexTerms A)).topologicalClosure

theorem A0_closed : IsClosed (A0 A : Set A.B) := AddSubgroup.isClosed_topologicalClosure _

theorem term_mem_A0_of_nonneg (c : F) (k : ℤ) (hk : 0 ≤ k) : A.trm c k ∈ A0 A :=
  AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure ⟨c, k, hk, rfl⟩)

theorem digitSum_mem_of_support_nonneg (x : ℤ →₀ F) (hx : ∀ i ∈ x.support, 0 ≤ i) : A.ds x ∈ A0 A := by
  rw [digitSum_eq_sum_digitTerm]; exact AddSubgroup.sum_mem _ fun i hi => term_mem_A0_of_nonneg A _ _ (hx i hi)

theorem term_mul_mem_A0 (c : F) (k : ℤ) (hk : 0 ≤ k) {a : A.B} (ha : a ∈ A0 A) :
    A.trm c k * a ∈ A0 A := by
  let S : AddSubgroup A.B := (A0 A).comap (AddMonoidHom.mulLeft (A.trm c k))
  have hS : IsClosed (S : Set A.B) :=
    (A0_closed A).preimage (continuous_const.mul continuous_id)
  have h1 : AddSubgroup.closure (nonnegIndexTerms A) ≤ S := by
    rw [AddSubgroup.closure_le]
    rintro y ⟨c', k', hk', rfl⟩
    show A.trm c k * A.trm c' k' ∈ A0 A
    rw [digitTerm_mul]; exact term_mem_A0_of_nonneg A _ _ (by omega)
  exact AddSubgroup.topologicalClosure_minimal _ h1 hS ha

end DigitSumSubring
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace DigitSumTruncation
open DigitSumSubring

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

def Rep (P : F → ℤ → Prop) (y : A.B) : Prop :=
  ∃ (n : ℕ) (c : Fin n → F) (s k : Fin n → ℤ), (∀ l, P (c l) (k l)) ∧
    y = ∑ l, (s l : A.B) * A.trm (c l) (k l)

variable {A}

theorem rep_zero (P : F → ℤ → Prop) : Rep A P 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun l => Fin.elim0 l, by simp⟩

theorem rep_intCast_mul_term {P : F → ℤ → Prop} {c : F} {k : ℤ} (h : P c k) (s : ℤ) :
    Rep A P ((s : A.B) * A.trm c k) :=
  ⟨1, fun _ => c, fun _ => s, fun _ => k, fun _ => h, by simp⟩

theorem rep_neg {P : F → ℤ → Prop} {y : A.B} (h : Rep A P y) : Rep A P (-y) := by
  obtain ⟨n, c, s, k, hP, rfl⟩ := h
  refine ⟨n, c, fun l => -s l, k, hP, ?_⟩
  simp [neg_mul, Finset.sum_neg_distrib]

theorem rep_add {P : F → ℤ → Prop} {y y' : A.B} (h : Rep A P y) (h' : Rep A P y') :
    Rep A P (y + y') := by
  obtain ⟨n, c, s, k, hP, rfl⟩ := h
  obtain ⟨n', c', s', k', hP', rfl⟩ := h'
  refine ⟨n + n', Fin.append c c', Fin.append s s', Fin.append k k', ?_, ?_⟩
  · intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa using hP l
    · simpa using hP' l
  · rw [Fin.sum_univ_add]; simp

theorem rep_of_closure {y : A.B} (hy : y ∈ AddSubgroup.closure (nonnegIndexTerms A)) :
    Rep A (fun _ k => 0 ≤ k) y := by
  induction hy using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, k, hk, rfl⟩ := hx
    simpa using rep_intCast_mul_term (A := A) (P := fun _ k => 0 ≤ k) hk 1
  | zero => exact rep_zero _
  | add x y _ _ hx hy => exact rep_add hx hy
  | neg x _ hx => exact rep_neg hx

theorem hasSum_trunc {g : ℤ → A.B} {y : A.B} (h : HasSum g y) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℤ, ‖y - ∑ i ∈ S, g i‖ < ε := by
  obtain ⟨S, hS⟩ := (h.eventually (Metric.ball_mem_nhds y hε)).exists
  refine ⟨S, ?_⟩
  rw [dist_comm, dist_eq_norm] at hS; exact hS

def cut (S : Finset ℤ) (g : ℤ → F) (P : ℤ → Prop) [DecidablePred P] : ℤ →₀ F :=
  Finsupp.onFinset S (fun i => if i ∈ S ∧ P i then g i else 0) (by
    intro i h; by_contra h'; exact h (if_neg (fun h2 => h' h2.1)))

theorem cut_supp {S : Finset ℤ} {g : ℤ → F} {P : ℤ → Prop} [DecidablePred P] {i : ℤ}
    (h : i ∈ (cut S g P).support) : P i := by
  rw [Finsupp.mem_support_iff] at h
  unfold cut at h; rw [Finsupp.onFinset_apply] at h
  by_contra h'; exact h (if_neg (fun h2 => h' h2.2))

theorem cut_apply {S : Finset ℤ} {g : ℤ → F} {P : ℤ → Prop} [DecidablePred P] {i : ℤ}
    (hS : i ∈ S) (hP : P i) : cut S g P i = g i := by
  unfold cut; rw [Finsupp.onFinset_apply, if_pos ⟨hS, hP⟩]

variable (A) in
theorem digitSum_cut (S : Finset ℤ) (g : ℤ → F) (P : ℤ → Prop) [DecidablePred P] :
    A.ds (cut S g P) = ∑ i ∈ S, if P i then A.trm (g i) i else 0 := by
  show (cut S g P).sum (fun i c => A.trm c i) = _
  unfold cut
  rw [Finsupp.onFinset_sum _ (fun i => digitTerm_zero A i)]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hP : P i
  · rw [if_pos ⟨hi, hP⟩, if_pos hP]
  · rw [if_neg (fun h => hP h.2), if_neg hP, digitTerm_zero]

theorem A0approx (hM : A.Merge) {a : A.B} (ha : a ∈ A0 A) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℤ →₀ F, (∀ i ∈ z.support, 0 ≤ i) ∧ ‖a - A.ds z‖ < ε := by
  rw [← SetLike.mem_coe, A0, AddSubgroup.topologicalClosure_coe, Metric.mem_closure_iff] at ha
  obtain ⟨y, hy, hay⟩ := ha (ε / 2) (by linarith)
  obtain ⟨n, c, s, k, hk, rfl⟩ := rep_of_closure hy
  obtain ⟨z, hz, hb⟩ := hM n c s k
  have he : (0 : ℤ) < A.e := by exact_mod_cast A.he
  have z0 : ∀ i < 0, z i = 0 := by
    intro i hi
    have h1 := hb i 0 le_rfl (fun l hl => absurd hl (by have := hk l; omega))
    rw [Finset.sum_eq_zero (fun l hl => absurd (Finset.mem_filter.1 hl).2
      (by have := hk l; omega)), sub_zero, norm_le_zero_iff] at h1
    exact h1
  obtain ⟨S, hS⟩ := hasSum_trunc hz (show 0 < ε / 2 by linarith)
  refine ⟨cut S z (fun i => 0 ≤ i), fun i hi => cut_supp hi, ?_⟩
  have hds : A.ds (cut S z (fun i => 0 ≤ i)) = ∑ i ∈ S, A.trm (z i) i := by
    rw [digitSum_cut]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ i
    · rw [if_pos h]
    · rw [if_neg h, z0 i (by omega), digitTerm_zero]
  rw [hds]
  rw [dist_eq_norm] at hay
  calc ‖a - ∑ i ∈ S, A.trm (z i) i‖
      = ‖(a - ∑ l, (s l : A.B) * A.trm (c l) (k l)) +
          ((∑ l, (s l : A.B) * A.trm (c l) (k l)) - ∑ i ∈ S, A.trm (z i) i)‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hay hS
    _ = ε := by ring

end DigitSumTruncation
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace LowIndexDecomposition
open DigitSumSubring

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

def GoodN (f : A.B) (w t B : ℝ) (g : A.B) : Prop :=
  ∃ h a ε, a ∈ A0 A ∧ ‖h‖ * w ≤ B ∧ ‖ε‖ ≤ t ∧ g = h * f + a + ε

variable {A}

theorem goodN_add {f : A.B} {w t B : ℝ} {g g' : A.B} (h1 : GoodN A f w t B g)
    (h2 : GoodN A f w t B g') (hw : 0 ≤ w) : GoodN A f w t B (g + g') := by
  obtain ⟨h, a, ε, ha, hh, he, rfl⟩ := h1
  obtain ⟨h', a', ε', ha', hh', he', rfl⟩ := h2
  refine ⟨h + h', a + a', ε + ε', (A0 A).add_mem ha ha', ?_, ?_, by ring⟩
  · calc ‖h + h'‖ * w ≤ max ‖h‖ ‖h'‖ * w :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hw
      _ = max (‖h‖ * w) (‖h'‖ * w) := max_mul_of_nonneg _ _ hw
      _ ≤ B := max_le hh hh'
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he he')

theorem goodN_neg {f : A.B} {w t B : ℝ} {g : A.B} (h1 : GoodN A f w t B g) :
    GoodN A f w t B (-g) := by
  obtain ⟨h, a, ε, ha, hh, he, rfl⟩ := h1
  exact ⟨-h, -a, -ε, (A0 A).neg_mem ha, by rwa [norm_neg], by rwa [norm_neg], by ring⟩

theorem goodN_zero {f : A.B} {w t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) : GoodN A f w t B 0 :=
  ⟨0, 0, 0, (A0 A).zero_mem, by simpa using hB, by simpa using ht, by ring⟩

theorem goodN_sum {f : A.B} {w t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (s : Finset ℤ) (g : ℤ → A.B) (h : ∀ i ∈ s, GoodN A f w t B (g i)) :
    GoodN A f w t B (∑ i ∈ s, g i) :=
  Finset.sum_induction _ _ (fun _ _ h1 h2 => goodN_add h1 h2 hw) (goodN_zero ht hB) h

theorem decomp_lo (f : A.B) (x : ℤ →₀ F) (hx0 : x 0 ≠ 0) (c : F) (k : ℤ) :
    A.trm c k = A.trm (c / x 0) k * f - A.trm (c / x 0) k * (f - A.ds x) -
      ∑ i ∈ x.support.erase 0, A.trm (c / x 0 * x i) (k + i) := by
  have h : A.trm (c / x 0) k * A.ds x =
      A.trm c k + ∑ i ∈ x.support.erase 0, A.trm (c / x 0 * x i) (k + i) := by
    rw [digitSum_eq_sum_digitTerm, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.2 hx0)]
    simp_rw [digitTerm_mul]
    rw [div_mul_cancel₀ c hx0, add_zero]
  linear_combination -h

theorem goodN_term (hp : 1 ≤ p) {f : A.B} {x : ℤ →₀ F} {γ lam t B : ℝ} (hx0 : x 0 ≠ 0)
    (hle : ∀ i, ‖x i‖ * (A.ρ ^ p) ^ i ≤ ‖x 0‖)
    (hlt : ∀ i < 0, ‖x i‖ * (A.ρ ^ p) ^ i ≤ γ * ‖x 0‖) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (herr : ‖f - A.ds x‖ ≤ lam * ‖x 0‖) (hlam : 0 ≤ lam) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hlB : lam * B ≤ t) :
    ∀ m N : ℕ, ∀ c k, -(N : ℤ) ≤ k → ‖A.trm c k‖ ≤ B → ‖A.trm c k‖ * γ ^ m ≤ t →
      GoodN A f ‖x 0‖ t B (A.trm c k) := by
  have hx0p : 0 < ‖x 0‖ := norm_pos_iff.2 hx0
  have hx0n : ‖x 0‖ ≠ 0 := hx0p.ne'
  have hρp : (A.ρ ^ p) ≠ 0 := (pow_pos A.ρ0 p).ne'
  have hnew : ∀ c k i, k + i ≤ 0 → k ≤ 0 → ‖A.trm (c / x 0 * x i) (k + i)‖ * ‖x 0‖ =
      ‖A.trm c k‖ * (‖x i‖ * (A.ρ ^ p) ^ i) := by
    intro c k i h1 h2
    rw [norm_term_of_nonpos A hp _ _ h1, norm_term_of_nonpos A hp _ _ h2, norm_mul, norm_div,
      zpow_add₀ hρp]
    field_simp
  have triv : ∀ c k, 0 ≤ k → GoodN A f ‖x 0‖ t B (A.trm c k) := fun c k hk =>
    ⟨0, A.trm c k, 0, term_mem_A0_of_nonneg A c k hk, by simpa using hB, by simpa using ht, by ring⟩
  intro m
  induction m with
  | zero =>
    intro N c k _ _ h3
    rw [pow_zero, mul_one] at h3
    exact ⟨0, 0, A.trm c k, (A0 A).zero_mem, by simpa using hB, h3, by ring⟩
  | succ m ihm =>
    intro N
    induction N with
    | zero =>
      intro c k hk _ _
      exact triv c k (by omega)
    | succ N ihN =>
      intro c k hk h2 h3
      by_cases hk0 : 0 ≤ k
      · exact triv c k hk0
      replace hk0 := lt_of_not_ge hk0
      rw [decomp_lo f x hx0 c k, sub_eq_add_neg, sub_eq_add_neg]
      have hh0 : ‖A.trm (c / x 0) k‖ * ‖x 0‖ = ‖A.trm c k‖ := by
        rw [norm_term_of_nonpos A hp _ _ hk0.le, norm_term_of_nonpos A hp _ _ hk0.le, norm_div]
        field_simp
      refine goodN_add (goodN_add ?_ ?_ hx0p.le) (goodN_neg (goodN_sum ht hB hx0p.le
        (x.support.erase 0) (fun i => A.trm (c / x 0 * x i) (k + i)) ?_)) hx0p.le
      · exact ⟨A.trm (c / x 0) k, 0, 0, (A0 A).zero_mem, hh0.le.trans h2,
          by simpa using ht, by ring⟩
      · refine ⟨0, 0, -(A.trm (c / x 0) k * (f - A.ds x)), (A0 A).zero_mem,
          by simpa using hB, ?_, by ring⟩
        rw [norm_neg]
        calc _ ≤ ‖A.trm (c / x 0) k‖ * ‖f - A.ds x‖ := norm_mul_le _ _
          _ ≤ ‖A.trm (c / x 0) k‖ * (lam * ‖x 0‖) :=
            mul_le_mul_of_nonneg_left herr (norm_nonneg _)
          _ = lam * ‖A.trm c k‖ := by rw [← hh0]; ring
          _ ≤ lam * B := mul_le_mul_of_nonneg_left h2 hlam
          _ ≤ t := hlB
      · intro i hi
        have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
        by_cases hki : 0 ≤ k + i
        · exact triv _ _ hki
        replace hki := lt_of_not_ge hki
        have e := hnew c k i hki.le hk0.le
        rcases lt_or_gt_of_ne hi0 with hneg | hpos
        · have hn : ‖A.trm (c / x 0 * x i) (k + i)‖ ≤ γ * ‖A.trm c k‖ := by
            have h5 : ‖A.trm (c / x 0 * x i) (k + i)‖ * ‖x 0‖ ≤ (γ * ‖A.trm c k‖) * ‖x 0‖ := by
              rw [e]
              calc _ ≤ ‖A.trm c k‖ * (γ * ‖x 0‖) :=
                    mul_le_mul_of_nonneg_left (hlt i hneg) (norm_nonneg _)
                _ = _ := by ring
            exact le_of_mul_le_mul_right h5 hx0p
          refine ihm (-(k + i)).toNat _ _ (by omega)
            (hn.trans ((mul_le_of_le_one_left (norm_nonneg _) hγ1).trans h2)) ?_
          calc _ ≤ γ * ‖A.trm c k‖ * γ ^ m := mul_le_mul_of_nonneg_right hn (pow_nonneg hγ0 m)
            _ = ‖A.trm c k‖ * γ ^ (m + 1) := by ring
            _ ≤ t := h3
        · have hn : ‖A.trm (c / x 0 * x i) (k + i)‖ ≤ ‖A.trm c k‖ := by
            have h5 : ‖A.trm (c / x 0 * x i) (k + i)‖ * ‖x 0‖ ≤ ‖A.trm c k‖ * ‖x 0‖ := by
              rw [e]; exact mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)
            exact le_of_mul_le_mul_right h5 hx0p
          exact ihN _ _ (by omega) (hn.trans h2)
            ((mul_le_mul_of_nonneg_right hn (pow_nonneg hγ0 _)).trans h3)

end LowIndexDecomposition
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace LowIndexDivisionStep
open DigitSumSubring DigitSumTruncation LowIndexDecomposition

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem norm_a1_le (y : A.B) : ‖A.a1 y‖ ≤ ‖y‖ := by rw [A.nm y]; exact le_max_left _ _

theorem norm_a2_le (y : A.B) : ‖A.a2 y‖ ≤ ‖y‖ := by rw [A.nm y]; exact le_max_right _ _

theorem norm_term_le_norm_digitSum (z : ℤ →₀ F) (i : ℤ) : ‖A.trm (z i) i‖ ≤ ‖A.ds z‖ := by
  rw [norm_term_eq_max₂, A.nm (A.ds z)]; exact max_le_max (A.orth1 z i) (A.orth2 z i)

theorem fin_gap (s : Finset ℤ) (r : ℤ → ℝ) (h : ∀ i ∈ s, r i < 1) :
    ∃ γ, 0 ≤ γ ∧ γ < 1 ∧ ∀ i ∈ s, r i ≤ γ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨γ, h0, h1, h2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨max γ (r a), le_max_of_le_left h0, max_lt h1 (h a (Finset.mem_insert_self a s)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_max_right _ _
    · exact (h2 i hi).trans (le_max_left _ _)

theorem exists_approx_division_step (hp : 1 ≤ p) {f : A.B} {x : ℤ →₀ F} {γ lam κ : ℝ} (hx0 : x 0 ≠ 0)
    (hle : ∀ i, ‖x i‖ * (A.ρ ^ p) ^ i ≤ ‖x 0‖)
    (hlt : ∀ i < 0, ‖x i‖ * (A.ρ ^ p) ^ i ≤ γ * ‖x 0‖) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (herr : ‖f - A.ds x‖ ≤ lam * ‖x 0‖) (hlam : 0 ≤ lam) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hlk : lam ≤ κ) (r : A.B) :
    ∃ h a, a ∈ A0 A ∧ ‖h‖ * ‖x 0‖ ≤ ‖r‖ ∧ ‖r - h * f - a‖ ≤ κ * ‖r‖ := by
  by_cases hr : r = 0
  · exact ⟨0, 0, (A0 A).zero_mem, by simp [hr], by simp [hr]⟩
  have hrp : 0 < ‖r‖ := norm_pos_iff.2 hr
  have ht : 0 < κ * ‖r‖ := mul_pos hκ0 hrp
  obtain ⟨z, hz⟩ := A.dense r _ ht
  have hds : ‖A.ds z‖ ≤ ‖r‖ := by
    have e : A.ds z = r + -(r - A.ds z) := by abel
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg]
    exact hz.le.trans (mul_le_of_le_one_left hrp.le hκ1)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hκ0 hγ1
  have hg : GoodN A f ‖x 0‖ (κ * ‖r‖) ‖r‖ (A.ds z) := by
    rw [digitSum_eq_sum_digitTerm]
    refine goodN_sum ht.le hrp.le (norm_nonneg _) _ _ fun i _ => ?_
    have h1 : ‖A.trm (z i) i‖ ≤ ‖r‖ := (norm_term_le_norm_digitSum z i).trans hds
    refine goodN_term hp hx0 hle hlt hγ0 hγ1.le herr hlam hrp.le ht.le
      (mul_le_mul_of_nonneg_right hlk hrp.le) m (-i).toNat (z i) i (by omega) h1 ?_
    calc ‖A.trm (z i) i‖ * γ ^ m ≤ ‖r‖ * κ :=
          mul_le_mul h1 hm.le (pow_nonneg hγ0 m) hrp.le
      _ = κ * ‖r‖ := by ring
  obtain ⟨h, a, ε, ha, hh, he, hzq⟩ := hg
  refine ⟨h, a, ha, hh, ?_⟩
  have e : r - h * f - a = ε + (r - A.ds z) := by rw [hzq]; abel
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he hz.le)

end LowIndexDivisionStep
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace UnitMultipleInSubring
open DigitSumSubring DigitSumTruncation LowIndexDecomposition LowIndexDivisionStep

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem exists_unit_mul_mem_of_lowIndex_eq_zero (hp : 1 ≤ p) (hI : A.HasIndexTheory) {f : A.B} (hf : f ≠ 0)
    (h0 : A.lo1 (A.a1 f) = 0) : ∃ u : A.Bˣ, (u : A.B) * f ∈ A0 A := by
  have ha1 : A.a1 f ≠ 0 := fun h => hf (hI.s1.inj (h.trans (map_zero _).symm))
  have hpos : 0 < ‖A.a1 f‖ := norm_pos_iff.2 ha1
  obtain ⟨x, hx⟩ := A.dense f (‖A.a1 f‖ / 2) (by positivity)
  have hx1 : ‖A.a1 f - A.a1 (A.ds x)‖ < ‖A.a1 f‖ := by
    rw [← map_sub]; exact (norm_a1_le _).trans_lt (hx.trans (half_lt_self hpos))
  obtain ⟨hlo, -, hdom⟩ := hI.s1.spec (A.a1 f) x hx1
  have h0' : A.lo A.a1 (A.ρ ^ p) (A.a1 f) = 0 := h0
  rw [h0', zpow_zero, mul_one] at hlo
  have hx0 : x 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hlo; exact hpos.ne hlo
  have hx0p : 0 < ‖x 0‖ := norm_pos_iff.2 hx0
  have hle : ∀ i, ‖x i‖ * (A.ρ ^ p) ^ i ≤ ‖x 0‖ := fun i => by
    rw [hlo]; exact hI.s1.le _ x hx1 i
  have hlt1 : ∀ i < 0, ‖x i‖ * (A.ρ ^ p) ^ i < ‖x 0‖ := by
    intro i hi
    refine lt_of_le_of_ne (hle i) fun h => ?_
    have h2 := (hdom i (h.trans hlo)).1
    rw [h0'] at h2; omega
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := fin_gap (x.support.filter (· < 0))
    (fun i => ‖x i‖ * (A.ρ ^ p) ^ i / ‖x 0‖)
    (fun i hi => (div_lt_one hx0p).2 (hlt1 i (Finset.mem_filter.1 hi).2))
  have hlt : ∀ i < 0, ‖x i‖ * (A.ρ ^ p) ^ i ≤ γ * ‖x 0‖ := by
    intro i hi
    by_cases hs : x i = 0
    · rw [hs, norm_zero, zero_mul]; exact mul_nonneg hγ0 hx0p.le
    · have h3 := hγ i (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hs, hi⟩)
      rwa [div_le_iff₀ hx0p] at h3
  have herr : ‖f - A.ds x‖ ≤ (1 / 2) * ‖x 0‖ := by
    have hx' : ‖f - A.ds x‖ < ‖A.a1 f‖ / 2 := hx
    rw [hlo]; linarith
  have hPm : A.ds x - A.ds (cut x.support x (· < 0)) ∈ A0 A := by
    rw [digitSum_eq_sum_digitTerm, digitSum_cut, ← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    by_cases hi : i < 0
    · rw [if_pos hi, sub_self]; exact (A0 A).zero_mem
    · rw [if_neg hi, sub_zero]; exact term_mem_A0_of_nonneg A _ _ (by omega)
  have hneg : ‖A.ds (cut x.support x (· < 0))‖ ≤ γ * ‖x 0‖ := by
    rw [digitSum_cut]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hγ0 hx0p.le)
      fun i _ => ?_
    by_cases hi : i < 0
    · rw [if_pos hi, norm_term_of_nonpos A hp _ _ hi.le]; exact hlt i hi
    · rw [if_neg hi, norm_zero]; exact mul_nonneg hγ0 hx0p.le
  have hμ : max γ (1 / 2) < 1 := max_lt hγ1 (by norm_num)
  have hN : ‖f - (A.ds x - A.ds (cut x.support x (· < 0)))‖ ≤ max γ (1 / 2) * ‖x 0‖ := by
    have e : f - (A.ds x - A.ds (cut x.support x (· < 0))) =
        (f - A.ds x) + A.ds (cut x.support x (· < 0)) := by abel
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact herr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0p.le)
    · exact hneg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0p.le)
  obtain ⟨h, a, -, ha, hh, hNe⟩ := UltrametricIteration.iter ⊤ (A0 A) (by simp) (A0_closed A) f
    (f - (A.ds x - A.ds (cut x.support x (· < 0)))) (1 / ‖x 0‖) (1 / 2) (by positivity)
    (by norm_num) (by norm_num) (fun q a _ _ => by
      obtain ⟨h', a', ha', hh', hr'⟩ := exists_approx_division_step hp hx0 hle hlt hγ0 hγ1 herr (by norm_num)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) le_rfl
        (f - (A.ds x - A.ds (cut x.support x (· < 0))) - q * f - a)
      refine ⟨h', a', AddSubgroup.mem_top _, ha', ?_, hr'⟩
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hx0p]; exact hh')
  have hh1 : ‖h‖ < 1 := by
    calc ‖h‖ ≤ 1 / ‖x 0‖ * ‖f - (A.ds x - A.ds (cut x.support x (· < 0)))‖ := hh
      _ ≤ 1 / ‖x 0‖ * (max γ (1 / 2) * ‖x 0‖) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ = max γ (1 / 2) := by field_simp
      _ < 1 := hμ
  refine ⟨Units.oneSub h hh1, ?_⟩
  show (1 - h) * f ∈ A0 A
  have e : (1 - h) * f = (A.ds x - A.ds (cut x.support x (· < 0))) + a := by
    linear_combination hNe
  rw [e]; exact (A0 A).add_mem hPm ha

theorem unit_A0 (hp : 1 ≤ p) (hI : A.HasIndexTheory) {f : A.B} (hf : f ≠ 0) :
    ∃ u : A.Bˣ, (u : A.B) * f ∈ A0 A := by
  have := hI.dom
  set k := A.lo1 (A.a1 f)
  have ht : A.trm 1 (-k) = ((A.π ^ (-k) : A.Bˣ) : A.B) := by unfold AnnulusRings.trm; simp
  have hf' : ((A.π ^ (-k) : A.Bˣ) : A.B) * f ≠ 0 := mul_ne_zero (Units.ne_zero _) hf
  have hne : ∀ y : A.B, y ≠ 0 → A.a1 y ≠ 0 := fun y hy h =>
    hy (hI.s1.inj (h.trans (map_zero _).symm))
  have h0 : A.lo1 (A.a1 (((A.π ^ (-k) : A.Bˣ) : A.B) * f)) = 0 := by
    have e1 := hI.s1.lo_mul _ _ (hne _ (Units.ne_zero (A.π ^ (-k)))) (hne _ hf)
    have e2 := (hI.s1.trm 1 (-k) one_ne_zero).1
    rw [ht] at e2
    show A.lo A.a1 (A.ρ ^ p) (A.a1 _) = 0
    rw [map_mul, e1, e2]
    exact neg_add_cancel k
  obtain ⟨u, hu⟩ := exists_unit_mul_mem_of_lowIndex_eq_zero hp hI hf' h0
  exact ⟨u * A.π ^ (-k), by rw [Units.val_mul, mul_assoc]; exact hu⟩

end UnitMultipleInSubring
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace HighIndexDecomposition
open DigitSumSubring DigitSumTruncation

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

def GoodT (f : A.B) (j : ℤ) (w t B : ℝ) (g : A.B) : Prop :=
  ∃ Q W ε, Q ∈ A0 A ∧ ‖Q‖ * w ≤ B ∧
    Rep A (fun c k => 0 ≤ k ∧ k < j ∧ ‖c‖ * A.ρ ^ k ≤ B) W ∧ ‖ε‖ ≤ t ∧ g = Q * f + W + ε

variable {A}

theorem goodT_add {f : A.B} {j : ℤ} {w t B : ℝ} {g g' : A.B} (h1 : GoodT A f j w t B g)
    (h2 : GoodT A f j w t B g') (hw : 0 ≤ w) : GoodT A f j w t B (g + g') := by
  obtain ⟨Q, W, ε, hQ, hq, hW, he, rfl⟩ := h1
  obtain ⟨Q', W', ε', hQ', hq', hW', he', rfl⟩ := h2
  refine ⟨Q + Q', W + W', ε + ε', (A0 A).add_mem hQ hQ', ?_, rep_add hW hW', ?_, by ring⟩
  · calc ‖Q + Q'‖ * w ≤ max ‖Q‖ ‖Q'‖ * w :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hw
      _ = max (‖Q‖ * w) (‖Q'‖ * w) := max_mul_of_nonneg _ _ hw
      _ ≤ B := max_le hq hq'
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he he')

theorem goodT_neg {f : A.B} {j : ℤ} {w t B : ℝ} {g : A.B} (h1 : GoodT A f j w t B g) :
    GoodT A f j w t B (-g) := by
  obtain ⟨Q, W, ε, hQ, hq, hW, he, rfl⟩ := h1
  exact ⟨-Q, -W, -ε, (A0 A).neg_mem hQ, by rwa [norm_neg], rep_neg hW, by rwa [norm_neg],
    by ring⟩

theorem goodT_zero {f : A.B} {j : ℤ} {w t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) :
    GoodT A f j w t B 0 :=
  ⟨0, 0, 0, (A0 A).zero_mem, by simpa using hB, rep_zero _, by simpa using ht, by ring⟩

theorem goodT_sum {f : A.B} {j : ℤ} {w t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (s : Finset ℤ) (g : ℤ → A.B) (h : ∀ i ∈ s, GoodT A f j w t B (g i)) :
    GoodT A f j w t B (∑ i ∈ s, g i) :=
  Finset.sum_induction _ _ (fun _ _ h1 h2 => goodT_add h1 h2 hw) (goodT_zero ht hB) h

theorem decomp_hi (f : A.B) (x : ℤ →₀ F) (j : ℤ) (hxj : x j ≠ 0) (c : F) (k : ℤ) :
    A.trm c k = A.trm (c / x j) (k - j) * f - A.trm (c / x j) (k - j) * (f - A.ds x) -
      ∑ i ∈ x.support.erase j, A.trm (c / x j * x i) (k - j + i) := by
  have h : A.trm (c / x j) (k - j) * A.ds x =
      A.trm c k + ∑ i ∈ x.support.erase j, A.trm (c / x j * x i) (k - j + i) := by
    rw [digitSum_eq_sum_digitTerm, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.2 hxj)]
    simp_rw [digitTerm_mul]
    rw [div_mul_cancel₀ c hxj, sub_add_cancel]
  linear_combination -h

theorem goodT_term (hp : 1 ≤ p) {f : A.B} {x : ℤ →₀ F} {j : ℤ} {γ lam t B : ℝ} (hxj : x j ≠ 0)
    (hsupp : ∀ i ∈ x.support, 0 ≤ i)
    (hle : ∀ i, ‖x i‖ * A.ρ ^ i ≤ ‖x j‖ * A.ρ ^ j)
    (hgt : ∀ i, j < i → ‖x i‖ * A.ρ ^ i ≤ γ * (‖x j‖ * A.ρ ^ j)) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (herr : ‖f - A.ds x‖ ≤ lam * (‖x j‖ * A.ρ ^ j)) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hlB : lam * B ≤ t) :
    ∀ m N : ℕ, ∀ (c : F) (k : ℤ), 0 ≤ k → k < (N : ℤ) → ‖A.trm c k‖ ≤ B → ‖A.trm c k‖ * γ ^ m ≤ t →
      GoodT A f j (‖x j‖ * A.ρ ^ j) t B (A.trm c k) := by
  have hw : 0 < ‖x j‖ * A.ρ ^ j := mul_pos (norm_pos_iff.2 hxj) (zpow_pos A.ρ0 j)
  have hρ : A.ρ ≠ 0 := A.ρ0.ne'
  have hxjn : ‖x j‖ ≠ 0 := (norm_pos_iff.2 hxj).ne'
  have hnew : ∀ c k i, 0 ≤ k - j + i → 0 ≤ k →
      ‖A.trm (c / x j * x i) (k - j + i)‖ * (‖x j‖ * A.ρ ^ j) =
      ‖A.trm c k‖ * (‖x i‖ * A.ρ ^ i) := by
    intro c k i h1 h2
    rw [norm_term_of_nonneg A hp _ _ h1, norm_term_of_nonneg A hp _ _ h2, norm_mul, norm_div,
      zpow_add₀ hρ, zpow_sub₀ hρ]
    field_simp
  have hq0 : ∀ c k, j ≤ k → 0 ≤ j →
      ‖A.trm (c / x j) (k - j)‖ * (‖x j‖ * A.ρ ^ j) = ‖A.trm c k‖ := by
    intro c k h h'
    rw [norm_term_of_nonneg A hp _ _ (by omega), norm_term_of_nonneg A hp _ _ (by omega), norm_div,
      zpow_sub₀ hρ]
    field_simp
  have hzero : ∀ c k, ‖A.trm c k‖ ≤ t → GoodT A f j (‖x j‖ * A.ρ ^ j) t B (A.trm c k) :=
    fun c k h => ⟨0, 0, A.trm c k, (A0 A).zero_mem, by simpa using hB, rep_zero _, h, by ring⟩
  intro m
  induction m with
  | zero =>
    intro N c k _ _ _ h3
    rw [pow_zero, mul_one] at h3
    exact hzero c k h3
  | succ m ihm =>
    intro N
    induction N with
    | zero => intro c k h0 h1; exact absurd h1 (by omega)
    | succ N ihN =>
      intro c k hk0 hkN h2 h3
      by_cases hkj : k < j
      · refine ⟨0, A.trm c k, 0, (A0 A).zero_mem, by simpa using hB, ?_, by simpa using ht,
          by ring⟩
        have hc : ‖c‖ * A.ρ ^ k ≤ B := by rwa [← norm_term_of_nonneg A hp c k hk0]
        simpa using rep_intCast_mul_term (A := A) (P := fun c k => 0 ≤ k ∧ k < j ∧ ‖c‖ * A.ρ ^ k ≤ B)
          ⟨hk0, hkj, hc⟩ 1
      replace hkj := le_of_not_gt hkj
      have hj0 : 0 ≤ j := by
        by_contra hj
        have := hsupp j (Finsupp.mem_support_iff.2 hxj); omega
      rw [decomp_hi f x j hxj c k, sub_eq_add_neg, sub_eq_add_neg]
      refine goodT_add (goodT_add ?_ ?_ hw.le) (goodT_neg (goodT_sum ht hB hw.le
        (x.support.erase j) (fun i => A.trm (c / x j * x i) (k - j + i)) ?_)) hw.le
      · exact ⟨A.trm (c / x j) (k - j), 0, 0, term_mem_A0_of_nonneg A _ _ (by omega),
          (hq0 c k hkj hj0).le.trans h2, rep_zero _, by simpa using ht, by ring⟩
      · refine ⟨0, 0, -(A.trm (c / x j) (k - j) * (f - A.ds x)), (A0 A).zero_mem,
          by simpa using hB, rep_zero _, ?_, by ring⟩
        rw [norm_neg]
        calc _ ≤ ‖A.trm (c / x j) (k - j)‖ * ‖f - A.ds x‖ := norm_mul_le _ _
          _ ≤ ‖A.trm (c / x j) (k - j)‖ * (lam * (‖x j‖ * A.ρ ^ j)) :=
            mul_le_mul_of_nonneg_left herr (norm_nonneg _)
          _ = lam * ‖A.trm c k‖ := by rw [← hq0 c k hkj hj0]; ring
          _ ≤ lam * B := mul_le_mul_of_nonneg_left h2 hlam
          _ ≤ t := hlB
      · intro i hi
        have hij : i ≠ j := (Finset.mem_erase.1 hi).1
        have hi0 : 0 ≤ i := hsupp i (Finset.mem_erase.1 hi).2
        have e := hnew c k i (by omega) hk0
        rcases lt_or_gt_of_ne hij with hlt | hgt'
        · have hn : ‖A.trm (c / x j * x i) (k - j + i)‖ ≤ ‖A.trm c k‖ := by
            have h5 : ‖A.trm (c / x j * x i) (k - j + i)‖ * (‖x j‖ * A.ρ ^ j) ≤
                ‖A.trm c k‖ * (‖x j‖ * A.ρ ^ j) := by
              rw [e]; exact mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)
            exact le_of_mul_le_mul_right h5 hw
          exact ihN _ _ (by omega) (by omega) (hn.trans h2)
            ((mul_le_mul_of_nonneg_right hn (pow_nonneg hγ0 _)).trans h3)
        · have hn : ‖A.trm (c / x j * x i) (k - j + i)‖ ≤ γ * ‖A.trm c k‖ := by
            have h5 : ‖A.trm (c / x j * x i) (k - j + i)‖ * (‖x j‖ * A.ρ ^ j) ≤
                (γ * ‖A.trm c k‖) * (‖x j‖ * A.ρ ^ j) := by
              rw [e]
              calc _ ≤ ‖A.trm c k‖ * (γ * (‖x j‖ * A.ρ ^ j)) :=
                    mul_le_mul_of_nonneg_left (hgt i hgt') (norm_nonneg _)
                _ = _ := by ring
            exact le_of_mul_le_mul_right h5 hw
          refine ihm ((k - j + i).toNat + 1) _ _ (by omega) (by omega)
            (hn.trans ((mul_le_of_le_one_left (norm_nonneg _) hγ1).trans h2)) ?_
          calc _ ≤ γ * ‖A.trm c k‖ * γ ^ m := mul_le_mul_of_nonneg_right hn (pow_nonneg hγ0 m)
            _ = ‖A.trm c k‖ * γ ^ (m + 1) := by ring
            _ ≤ t := h3

end HighIndexDecomposition
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace DivisionWindow
open DigitSumSubring DigitSumTruncation

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem mul_mem {a b : A.B} (ha : a ∈ A0 A) (hb : b ∈ A0 A) : a * b ∈ A0 A := by
  let S : AddSubgroup A.B := (A0 A).comap (AddMonoidHom.mulRight b)
  have hS : IsClosed (S : Set A.B) :=
    (A0_closed A).preimage (continuous_id.mul continuous_const)
  have h1 : AddSubgroup.closure (nonnegIndexTerms A) ≤ S := by
    rw [AddSubgroup.closure_le]
    rintro y ⟨c, k, hk, rfl⟩
    exact term_mul_mem_A0 A c k hk hb
  exact AddSubgroup.topologicalClosure_minimal _ h1 hS ha

theorem norm_inner_digitSum_le_norm_outer (hp : 1 ≤ p) (y : ℤ →₀ F) (hy : ∀ i ∈ y.support, 0 ≤ i) :
    ‖A.a1 (A.ds y)‖ ≤ ‖A.a2 (A.ds y)‖ := by
  rw [digitSum_eq_sum_digitTerm, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i hi => ?_
  have e : ‖A.a1 (A.trm (y i) i)‖ = ‖y i‖ * (A.ρ ^ p) ^ i := A.term1 (y i) i
  rw [e]
  exact (mul_le_mul_of_nonneg_left (rad_le A hp i (hy i hi)) (norm_nonneg _)).trans
    (A.orth2 y i)

theorem window (hp : 1 ≤ p) (hM : A.Merge) {j : ℤ} {B : ℝ} (hB : 0 ≤ B) {W : A.B}
    (hW : Rep A (fun c k => 0 ≤ k ∧ k < j ∧ ‖c‖ * A.ρ ^ k ≤ B) W) :
    ∃ y : ℤ →₀ F, (∀ i ∈ y.support, 0 ≤ i ∧ i < j) ∧
      ‖W - A.ds y‖ ≤ A.ρ ^ (A.e : ℤ) * B := by
  obtain ⟨n, c, s, k, hk, rfl⟩ := hW
  obtain ⟨z, hz, hb⟩ := hM n c s k
  have he : (0 : ℤ) < A.e := by exact_mod_cast A.he
  have hρ : A.ρ ≠ 0 := A.ρ0.ne'
  have hfil : ∀ i, (j ≤ i ∨ i < 0) →
      ∑ l with k l = i, (s l : F) * c l = 0 := fun i hi =>
    Finset.sum_eq_zero (fun l hl => absurd (Finset.mem_filter.1 hl).2
      (by have := hk l; omega))
  have z0 : ∀ i < 0, z i = 0 := by
    intro i hi
    have h1 := hb i 0 le_rfl (fun l hl => absurd hl (by have := (hk l).1; omega))
    rw [hfil i (Or.inr hi), sub_zero, norm_le_zero_iff] at h1
    exact h1
  have zbig : ∀ i, j ≤ i → ‖A.trm (z i) i‖ ≤ A.ρ ^ (A.e : ℤ) * B := by
    intro i hi
    have hC : 0 ≤ B / A.ρ ^ (i - A.e) := div_nonneg hB (zpow_pos A.ρ0 _).le
    have h1 := hb i (B / A.ρ ^ (i - A.e)) hC (fun l hl => by
      obtain ⟨h0, -, h3⟩ := hk l
      rw [le_div_iff₀ (zpow_pos A.ρ0 _)]
      refine le_trans ?_ h3
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact zpow_le_zpow_right_of_le_one₀ A.ρ0 A.ρ1.le (by omega))
    rw [hfil i (Or.inl hi), sub_zero] at h1
    rcases lt_or_ge i 0 with h | h
    · rw [z0 i h, digitTerm_zero, norm_zero]; exact mul_nonneg (zpow_pos A.ρ0 _).le hB
    rw [norm_term_of_nonneg A hp _ _ h]
    calc ‖z i‖ * A.ρ ^ i ≤ B / A.ρ ^ (i - A.e) * A.ρ ^ i :=
          mul_le_mul_of_nonneg_right h1 (zpow_pos A.ρ0 _).le
      _ = A.ρ ^ (A.e : ℤ) * B := by rw [zpow_sub₀ hρ]; field_simp
  let S0 := Finset.Ico 0 j
  refine ⟨cut S0 z (fun i => 0 ≤ i ∧ i < j), fun i hi => cut_supp hi, ?_⟩
  have hds : A.ds (cut S0 z (fun i => 0 ≤ i ∧ i < j)) =
      ∑ i ∈ S0, (if i ∈ S0 then A.trm (z i) i else 0) := by
    rw [digitSum_cut]; refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos (Finset.mem_Ico.1 hi), if_pos hi]
  have hs := hz.sub (hasSum_sum_of_ne_finset_zero
    (f := fun i => if i ∈ S0 then A.trm (z i) i else 0) (fun i hi => if_neg hi))
  rw [hds, ← hs.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg (zpow_pos A.ρ0 _).le hB) fun i => ?_
  by_cases hi : i ∈ S0
  · simp only [if_pos hi, sub_self, norm_zero]; exact mul_nonneg (zpow_pos A.ρ0 _).le hB
  · simp only [if_neg hi, sub_zero]
    rcases lt_or_ge i 0 with h | h
    · rw [z0 i h, digitTerm_zero, norm_zero]; exact mul_nonneg (zpow_pos A.ρ0 _).le hB
    · have h' : ¬ i < j := fun h' => hi (Finset.mem_Ico.2 ⟨h, h'⟩)
      exact zbig i (le_of_not_gt h')

end DivisionWindow
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace DivisionRound
open DigitSumSubring DigitSumTruncation LowIndexDivisionStep

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem round (hp : 1 ≤ p) (hI : A.HasIndexTheory) (hM : A.Merge) {f : A.B} {x : ℤ →₀ F} {j : ℤ}
    {γ : ℝ} (hxj : x j ≠ 0) (hsupp : ∀ i ∈ x.support, 0 ≤ i)
    (hle : ∀ i, ‖x i‖ * A.ρ ^ i ≤ ‖x j‖ * A.ρ ^ j)
    (hgt : ∀ i, j < i → ‖x i‖ * A.ρ ^ i ≤ γ * (‖x j‖ * A.ρ ^ j)) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (herr : ‖f - A.ds x‖ ≤ A.ρ ^ (A.e : ℤ) * (‖x j‖ * A.ρ ^ j))
    {g : A.B} (hg : g ∈ A0 A) :
    ∃ Q ∈ A0 A, ‖Q‖ * (‖x j‖ * A.ρ ^ j) ≤ ‖g‖ ∧ (‖g - Q * f‖ ≤ A.ρ ^ (A.e : ℤ) * ‖g‖ ∨
      (g - Q * f ≠ 0 ∧ A.hi2 (A.a2 (g - Q * f)) < j)) := by
  have hκ0 : 0 < A.ρ ^ (A.e : ℤ) := zpow_pos A.ρ0 _
  have hκ1 : A.ρ ^ (A.e : ℤ) < 1 := by
    rw [zpow_natCast]; exact pow_lt_one₀ A.ρ0.le A.ρ1 (by have := A.he; omega)
  by_cases hg0 : g = 0
  · exact ⟨0, (A0 A).zero_mem, by simp [hg0], Or.inl (by simp [hg0])⟩
  have hgp : 0 < ‖g‖ := norm_pos_iff.2 hg0
  have ht : 0 < A.ρ ^ (A.e : ℤ) * ‖g‖ := mul_pos hκ0 hgp
  obtain ⟨z, hzs, hz⟩ := A0approx hM hg ht
  have hds : ‖A.ds z‖ ≤ ‖g‖ := by
    have e : A.ds z = g + -(g - A.ds z) := by abel
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg]
    exact hz.le.trans (mul_le_of_le_one_left hgp.le hκ1.le)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hκ0 hγ1
  have hw : 0 < ‖x j‖ * A.ρ ^ j := mul_pos (norm_pos_iff.2 hxj) (zpow_pos A.ρ0 j)
  have hG : HighIndexDecomposition.GoodT A f j (‖x j‖ * A.ρ ^ j) (A.ρ ^ (A.e : ℤ) * ‖g‖) ‖g‖ (A.ds z) := by
    rw [digitSum_eq_sum_digitTerm]
    refine HighIndexDecomposition.goodT_sum ht.le hgp.le hw.le _ _ fun i hi => ?_
    have h1 : ‖A.trm (z i) i‖ ≤ ‖g‖ := (norm_term_le_norm_digitSum z i).trans hds
    refine HighIndexDecomposition.goodT_term hp hxj hsupp hle hgt hγ0 hγ1.le herr hκ0.le hgp.le ht.le le_rfl m
      (i.toNat + 1) (z i) i (hzs i hi) (by omega) h1 ?_
    calc ‖A.trm (z i) i‖ * γ ^ m ≤ ‖g‖ * A.ρ ^ (A.e : ℤ) :=
          mul_le_mul h1 hm.le (pow_nonneg hγ0 m) hgp.le
      _ = A.ρ ^ (A.e : ℤ) * ‖g‖ := by ring
  obtain ⟨Q, W, ε, hQ, hq, hW, he, hzq⟩ := hG
  obtain ⟨y, hy, hWy⟩ := DivisionWindow.window hp hM hgp.le hW
  refine ⟨Q, hQ, hq, ?_⟩
  have e : g - Q * f = A.ds y + ((W - A.ds y) + ε + (g - A.ds z)) := by rw [hzq]; ring
  have hr : ‖(W - A.ds y) + ε + (g - A.ds z)‖ ≤ A.ρ ^ (A.e : ℤ) * ‖g‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hWy he)) hz.le)
  have hys : ∀ i ∈ y.support, 0 ≤ i := fun i hi => (hy i hi).1
  by_cases hsmall : ‖A.a2 (A.ds y)‖ ≤ A.ρ ^ (A.e : ℤ) * ‖g‖
  · left
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hr)
    rw [A.nm]; exact max_le ((DivisionWindow.norm_inner_digitSum_le_norm_outer hp y hys).trans hsmall) hsmall
  · right
    replace hsmall := lt_of_not_ge hsmall
    have hlt : ‖A.a2 ((W - A.ds y) + ε + (g - A.ds z))‖ < ‖A.a2 (A.ds y)‖ :=
      (norm_a2_le _).trans_lt (hr.trans_lt hsmall)
    have hne : A.a2 (A.ds y) ≠ 0 := fun h => by
      rw [h, norm_zero] at hsmall; linarith
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [e] at h0
      have h2 : ‖A.a2 (A.ds y)‖ = ‖A.a2 ((W - A.ds y) + ε + (g - A.ds z))‖ := by
        rw [congrArg A.a2 (eq_neg_of_add_eq_zero_left h0), map_neg, norm_neg]
      rw [h2] at hlt
      exact lt_irrefl _ hlt
    · rw [e, map_add]
      show A.hi A.a2 A.ρ (A.a2 (A.ds y) + A.a2 ((W - A.ds y) + ε + (g - A.ds z))) < j
      rw [(hI.s2.pert _ _ hlt).2]
      obtain ⟨-, hhi, -⟩ := hI.s2.spec (A.a2 (A.ds y)) y
        (by rw [sub_self, norm_zero]; exact norm_pos_iff.2 hne)
      have hyn : y (A.hi A.a2 A.ρ (A.a2 (A.ds y))) ≠ 0 := fun h => by
        rw [h, norm_zero, zero_mul] at hhi; exact hne (norm_eq_zero.1 hhi.symm)
      exact (hy _ (Finsupp.mem_support_iff.2 hyn)).2

end DivisionRound
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace AnnulusWeierstrassDivision
open DigitSumSubring DigitSumTruncation LowIndexDivisionStep

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem hi2_nonneg (hI : A.HasIndexTheory) (hM : A.Merge) {a : A.B} (ha : a ∈ A0 A) (ha0 : a ≠ 0) :
    0 ≤ A.hi2 (A.a2 a) := by
  have ha2 : A.a2 a ≠ 0 := fun h => ha0 (hI.s2.inj (h.trans (map_zero _).symm))
  have hpos : 0 < ‖A.a2 a‖ := norm_pos_iff.2 ha2
  obtain ⟨z, hzs, hz⟩ := A0approx hM ha hpos
  have hz1 : ‖A.a2 a - A.a2 (A.ds z)‖ < ‖A.a2 a‖ := by
    rw [← map_sub]; exact (norm_a2_le _).trans_lt hz
  obtain ⟨-, hhi, -⟩ := hI.s2.spec (A.a2 a) z hz1
  have hzn : z (A.hi A.a2 A.ρ (A.a2 a)) ≠ 0 := fun h => by
    rw [h, norm_zero, zero_mul] at hhi; exact hpos.ne hhi
  exact hzs _ (Finsupp.mem_support_iff.2 hzn)

theorem exists_euclidean_division_highIndex (hp : 1 ≤ p) (hI : A.HasIndexTheory) (hM : A.Merge) {f : A.B} (hf0 : f ∈ A0 A)
    (hf : f ≠ 0) {g : A.B} (hg : g ∈ A0 A) :
    ∃ q ∈ A0 A, g - q * f = 0 ∨
      (g - q * f ≠ 0 ∧ A.hi2 (A.a2 (g - q * f)) < A.hi2 (A.a2 f)) := by
  have ha2 : A.a2 f ≠ 0 := fun h => hf (hI.s2.inj (h.trans (map_zero _).symm))
  have hpos : 0 < ‖A.a2 f‖ := norm_pos_iff.2 ha2
  have hκ0 : 0 < A.ρ ^ (A.e : ℤ) := zpow_pos A.ρ0 _
  have hκ1 : A.ρ ^ (A.e : ℤ) < 1 := by
    rw [zpow_natCast]; exact pow_lt_one₀ A.ρ0.le A.ρ1 (by have := A.he; omega)
  obtain ⟨x, hxs, hx⟩ := A0approx hM hf0 (mul_pos hκ0 hpos)
  have hx1 : ‖A.a2 f - A.a2 (A.ds x)‖ < ‖A.a2 f‖ := by
    rw [← map_sub]; exact (norm_a2_le _).trans_lt (hx.trans (mul_lt_of_lt_one_left hpos hκ1))
  obtain ⟨-, hhi, hdom⟩ := hI.s2.spec (A.a2 f) x hx1
  have hjd : A.hi A.a2 A.ρ (A.a2 f) = A.hi2 (A.a2 f) := rfl
  rw [hjd] at hhi hdom
  have hxj : x (A.hi2 (A.a2 f)) ≠ 0 := by
    intro h; rw [h, norm_zero, zero_mul] at hhi; exact hpos.ne hhi
  have hw : 0 < ‖x (A.hi2 (A.a2 f))‖ * A.ρ ^ (A.hi2 (A.a2 f)) := by rw [hhi]; exact hpos
  have hle : ∀ i, ‖x i‖ * A.ρ ^ i ≤ ‖x (A.hi2 (A.a2 f))‖ * A.ρ ^ (A.hi2 (A.a2 f)) :=
    fun i => by rw [hhi]; exact hI.s2.le _ x hx1 i
  have hgt1 : ∀ i, A.hi2 (A.a2 f) < i →
      ‖x i‖ * A.ρ ^ i < ‖x (A.hi2 (A.a2 f))‖ * A.ρ ^ (A.hi2 (A.a2 f)) := by
    intro i hi; refine lt_of_le_of_ne (hle i) fun h => ?_
    have h2 := (hdom i (h.trans hhi)).2
    omega
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := fin_gap (x.support.filter (A.hi2 (A.a2 f) < ·))
    (fun i => ‖x i‖ * A.ρ ^ i / (‖x (A.hi2 (A.a2 f))‖ * A.ρ ^ (A.hi2 (A.a2 f))))
    (fun i hi => (div_lt_one hw).2 (hgt1 i (Finset.mem_filter.1 hi).2))
  have hgt : ∀ i, A.hi2 (A.a2 f) < i →
      ‖x i‖ * A.ρ ^ i ≤ γ * (‖x (A.hi2 (A.a2 f))‖ * A.ρ ^ (A.hi2 (A.a2 f))) := by
    intro i hi
    by_cases hs : x i = 0
    · rw [hs, norm_zero, zero_mul]; exact mul_nonneg hγ0 hw.le
    · have h3 := hγ i (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hs, hi⟩)
      rwa [div_le_iff₀ hw] at h3
  have herr : ‖f - A.ds x‖ ≤
      A.ρ ^ (A.e : ℤ) * (‖x (A.hi2 (A.a2 f))‖ * A.ρ ^ (A.hi2 (A.a2 f))) := by
    rw [hhi]; exact hx.le
  by_contra H
  obtain ⟨q, a, hq, ha, -, hga⟩ := UltrametricIteration.iter (A0 A) ⊥ (A0_closed A) (by simp) f g
    (1 / (‖x (A.hi2 (A.a2 f))‖ * A.ρ ^ (A.hi2 (A.a2 f)))) (A.ρ ^ (A.e : ℤ))
    (one_div_pos.2 hw).le hκ0.le hκ1 (fun q a hq ha => by
      rw [AddSubgroup.mem_bot] at ha
      subst ha
      obtain ⟨Q, hQ, hQn, hor⟩ := DivisionRound.round hp hI hM hxj hxs hle hgt hγ0 hγ1 herr
        (g := g - q * f - 0) ((A0 A).sub_mem ((A0 A).sub_mem hg (DivisionWindow.mul_mem hq hf0))
          (A0 A).zero_mem)
      rcases hor with h | h
      · refine ⟨Q, 0, hQ, (⊥ : AddSubgroup A.B).zero_mem, ?_, by simpa using h⟩
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hw]; exact hQn
      · have e : g - q * f - 0 - Q * f = g - (q + Q) * f := by ring
        rw [e] at h
        exact absurd ⟨q + Q, (A0 A).add_mem hq hQ, Or.inr h⟩ H)
  rw [AddSubgroup.mem_bot] at ha
  exact H ⟨q, hq, Or.inl (by rw [hga, ha]; ring)⟩

end AnnulusWeierstrassDivision
end

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem annulusPrincipalIdeal_of_indexTheory (h1 : T.AnnulusIndexTheory p F) (h2 : T.TMerge p F) : T.AnnulusPrincipalIdeal p F := by
  intro A
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hI := h1 A
  have hM := h2 A
  have := hI.dom
  refine ⟨fun J => ?_⟩
  by_cases hJ : ∃ g ∈ J, g ≠ 0
  · have hex : ∃ n : ℕ, ∃ a ∈ J, a ∈ DigitSumSubring.A0 A ∧ a ≠ 0 ∧ A.hi2 (A.a2 a) = n := by
      obtain ⟨g, hgJ, hg0⟩ := hJ
      obtain ⟨u, hu⟩ := UnitMultipleInSubring.unit_A0 hp hI hg0
      have hug : (u : A.B) * g ≠ 0 := mul_ne_zero u.ne_zero hg0
      exact ⟨(A.hi2 (A.a2 (u * g))).toNat, u * g, J.mul_mem_left _ hgJ, hu, hug,
        (Int.toNat_of_nonneg (AnnulusWeierstrassDivision.hi2_nonneg hI hM hu hug)).symm⟩
    classical
    obtain ⟨f, hfJ, hf0, hf, hfn⟩ := Nat.find_spec hex
    refine ⟨⟨f, le_antisymm (fun g hgJ => ?_) ((Ideal.span_singleton_le_iff_mem J).2 hfJ)⟩⟩
    show g ∈ Ideal.span {f}
    by_cases hg0 : g = 0
    · rw [hg0]; exact Ideal.zero_mem _
    obtain ⟨u, hu⟩ := UnitMultipleInSubring.unit_A0 hp hI hg0
    obtain ⟨q, hq, hor⟩ := AnnulusWeierstrassDivision.exists_euclidean_division_highIndex hp hI hM hf0 hf hu
    rcases hor with h | ⟨hne, hlt⟩
    · refine Ideal.mem_span_singleton'.2 ⟨(↑u⁻¹ : A.B) * q, ?_⟩
      have e : (u : A.B) * g = q * f := sub_eq_zero.1 h
      calc (↑u⁻¹ : A.B) * q * f = ↑u⁻¹ * (q * f) := mul_assoc _ _ _
        _ = ↑u⁻¹ * (↑u * g) := by rw [e]
        _ = g := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · exfalso
      have hm := Nat.find_min' hex ⟨_, J.sub_mem (J.mul_mem_left _ hgJ) (J.mul_mem_left _ hfJ),
        (DigitSumSubring.A0 A).sub_mem hu (DivisionWindow.mul_mem hq hf0), hne,
        (Int.toNat_of_nonneg (AnnulusWeierstrassDivision.hi2_nonneg hI hM
          ((DigitSumSubring.A0 A).sub_mem hu (DivisionWindow.mul_mem hq hf0)) hne)).symm⟩
      have h0 := AnnulusWeierstrassDivision.hi2_nonneg hI hM ((DigitSumSubring.A0 A).sub_mem hu (DivisionWindow.mul_mem hq hf0)) hne
      rw [hfn] at hlt
      omega
  · simp only [not_exists, not_and, not_not] at hJ
    have hb : J = ⊥ := (Submodule.eq_bot_iff J).2 hJ
    rw [hb]; exact ⟨⟨0, by simp⟩⟩

end PhiModuleTheory.C
end
