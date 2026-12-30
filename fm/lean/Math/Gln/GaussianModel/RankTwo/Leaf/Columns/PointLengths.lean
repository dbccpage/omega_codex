import Gln.GaussianModel.RankTwo.Congruence.Rows.ExponentIncrease
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Independence
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.AuxiliaryLattice

noncomputable section
namespace RankTwoForms.Leaf.Column
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {S : Set Site} {B L M M' N N' Y Z Λ : K.Mod Unit} {a c : K.Sub Unit} {s t : ℝ}

theorem spans_mono (M Z : K.Mod Unit) (p : 0 < s) (l : s ≤ t) : len M (Z ⊔ twist t M) ≤ t / s * len M (Z ⊔ twist s M) := by
  have := len_sup_twist_div_anti M Z p l
  rw [div_le_iff₀ (p.trans_le l)] at this
  exact this.trans_eq (by ring)

theorem len_twist_values (M : K.Mod Unit) (a) (p : 0 ≤ s) (b : M ≲ ball 0 := by within) : len M (twist s M ⊔ sub a) = s * exc (span M) a := by
  rw [← fibreRank_sup_sub M a, ← len_twist_eq_fibreRank _ p, Hom.map_sup, twist_sub, len_sup_of_le le_sup_right]

theorem spans_add_vanishes (y : Y ≤ M) (a) (p : 0 ≤ s) (b : M ≲ ball 0 := by within) :
    len M (Y ⊔ twist s M ⊔ sub a) + len Y (twist s M ⊔ sub a) = s * exc (span M) a := by
  rw [← len_twist_values M a p, len_eq_of_le_left y (twist s M ⊔ sub a), sup_assoc]

theorem vanishes_mono (y : Y ≤ M) (a) (p : 0 < s) (l : s ≤ t) (b : M ≲ ball 0 := by within) :
    len Y (twist s M ⊔ sub a) ≤ s / t * len Y (twist t M ⊔ sub a) := by
  have q := p.trans_le l
  have h := len_sup_twist_div_anti M (Y ⊔ sub a) p l
  rw [sup_right_comm, sup_right_comm _ (sub a), eq_sub_of_add_eq (spans_add_vanishes y a p.le), eq_sub_of_add_eq (spans_add_vanishes y a q.le),
    div_le_div_iff₀ q p] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ q]; linarith

theorem integral_sq_le {g : ℝ → ℝ} {x : ℝ} (m : Antitone g) (b : ∀ u, g u ∈ Set.Icc 0 x) (p : 0 ≤ s) (l : s ≤ t) :
    ∫ u in 0..t, g u * g u ≤ x * ((∫ u in 0..s, g u) + |(∫ u in 0..t, g u) - s * x|) := by
  have i (a b) : IntervalIntegrable g volume a b := m.intervalIntegrable
  have j (a b') : IntervalIntegrable (fun u => g u * g u) volume a b' :=
    Antitone.intervalIntegrable fun u v h => mul_self_le_mul_self (b v).1 (m h)
  have h₁ : ∫ u in 0..s, g u * g u ≤ ∫ u in 0..s, (x + g s) * g u - x * g s :=
    intervalIntegral.integral_mono_on p (j ..) (((i ..).const_mul _).sub (by simp)) fun u h => by nlinarith [m h.2, (b u).2]
  have h₂ : ∫ u in s..t, g u * g u ≤ ∫ u in s..t, g s * g u :=
    intervalIntegral.integral_mono_on l (j ..) ((i ..).const_mul _) fun u h => by nlinarith [m h.1, (b u).1]
  rw [intervalIntegral.integral_sub ((i ..).const_mul _) (by simp)] at h₁
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  have h := (mul_le_mul_of_nonneg_left (le_abs_self ((∫ u in 0..t, g u) - s * x)) (b s).1).trans (mul_le_mul_of_nonneg_right (b s).2 (abs_nonneg _))
  rw [← intervalIntegral.integral_add_adjacent_intervals (j 0 s) (j s t)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 s) (i s t)] at h ⊢
  linarith

theorem values_mul (m : Lies S M) (ha : On S a) (n : Lies Sᶜ N) (hc : On Sᶜ c) (w : ball 0 ≲ M) (w' : ball 0 ≲ N) :
    (M ⊔ sub a) * (N ⊔ sub c) = M * N ⊔ sub (a ⊔ c) := by
  have e {M : K.Mod Unit} (w : ball 0 ≲ M) : span M = ⊤ := by simpa using w.span_le
  rw [sup_sub_mul_sup_sub, e w, e w']; simp

theorem len_twice {σ : Equiv.Perm Site} (d : Disjoint S (σ '' S)) (m : Lies S M) (n : Lies S N) (o : On S a) (w : M ≋ ball 0) (w' : N ≋ ball 0) (p : 0 ≤ s) :
    len (M * move σ M) (N * move σ M ⊔ M * move σ N ⊔ sub (a ⊔ perm σ a)) ≤
      exc ⊤ a * (len M (N ⊔ twist s M ⊔ sub a) + |len M (N ⊔ sub a) - s * exc ⊤ a|) := by
  have m' := Lies.image m σ
  have n' := Lies.image n σ
  have o' := On.image o σ
  obtain ⟨t, l, h⟩ : ∃ t, s ≤ t ∧ twist t M ≤ N := by
    obtain ⟨t, h⟩ : M ≲ N := by within
    exact ⟨max s t, le_max_left .., (twist_le_twist (le_max_right ..) le_rfl).trans h⟩
  have e : span M = ⊤ := by simpa using w.2.span_le
  have k : twist t (M * move σ M) ≤ N * move σ M := by rw [← twist_mul]; exact mul_le_mul_of_apart h le_rfl
  rw [sup_right_comm N, len_sup_twist_eq_integral _ _ p, len_eq_integral_gens (p.trans l) (h.trans le_sup_left),
    len_eq_integral_gens (p.trans l) (k.trans (le_sup_left.trans le_sup_left))]
  refine le_trans (le_of_eq ?_) (integral_sq_le (antitone_gens _ _) (fun u => ⟨gens_nonneg _ _, ?_⟩) p l)
  · congr 1; ext u
    have := gens_smul_sup_smul (N := twist u M ⊔ sub a) (I := N ⊔ sub a) (M := twist u (move σ M) ⊔ sub (perm σ a)) (Y := move σ N ⊔ sub (perm σ a))
      (by within) (by within [(w'.1.trans w.2).move σ])
    have v : ball 0 ≲ move σ M := by simpa using w.2.move σ
    have v' : ball 0 ≲ move σ N := by simpa using w'.2.move σ
    simp only [← mul_eq_smul] at this
    rw [values_mul (S := S), values_mul (S := S), values_mul (S := S), gens_sup_sub, gens_sup_sub, gens_sup_sub] at this
    · nth_rw 2 [← gens_move σ (twist u M)]
      rw [← gens_twist u]
      convert this using 2 <;> simp [move_twist] <;> order
    all_goals first | sites | within
  · rw [← gens_sup_sub, ← e]; exact (gens_le_fibreRank _ _).trans (by rw [fibreRank_sup_sub (twist u M) a]; simp)

theorem len_le_of_section {R : K.Mod Unit} (l : Lies S Λ) (o : On S c) (z : Lies Sᶜ Z) (n : Lies Sᶜ N) (o' : On Sᶜ a) (b : Λ ≲ ball 0) (b' : Z ≲ ball 0)
    (y : Y ≤ Λ * Z) (y' : Y ≤ Λ * N ⊔ R) (r : R ≤ Λ * (Z ⊔ N)) (p : 0 ≤ s) :
    len Y (twist s (Λ * Z) ⊔ sub c) ≤ len R (twist s (Λ * (Z ⊔ N)) ⊔ sub (c ⊔ a)) +
      exc (span Λ) c * (s * rk (span Z) - len (Z ⊔ N) (N ⊔ twist s (Z ⊔ N) ⊔ sub a)) := by
  have e : N ⊔ twist s (Z ⊔ N) = N ⊔ twist s Z := by have := twist_le N p; rw [Hom.map_sup]; order
  have h₁ := len_mul_values (T := Sᶜ) (Z := Λ) (X := Z) (Y := twist s Z) (a := c) (κ := ⊥) (by simpa) (by simpa) z (by sites) (by sites) b (by within)
  have h₂ := len_mul_values (T := Sᶜ) (Z := Λ) (X := Z) (Y := N ⊔ twist s Z) (a := c) (by simpa) (by simpa) z (by sites) o' b (by within)
  simp [len_twist_self Z p] at h₁
  rw [mul_sup_eq, mul_twist] at h₂
  rw [mul_sup_eq] at r ⊢
  rw [e, len_sup_of_le (W := N) (le_sup_left.trans le_sup_left), mul_sub, ← h₁, ← h₂]
  clear h₁ h₂ e
  generalize Λ * Z = U at *
  generalize Λ * N = V at *
  have k : twist s U ⊔ sub c ≤ V ⊔ twist s U ⊔ sub (c ⊔ a) := sup_le_sup le_sup_right (sub.mono le_sup_left)
  rw [len_eq_of_le_right Y k, len_eq_of_le_right U k, add_sub_cancel_left]
  refine add_le_add ?_ (len_mono_left (inf_le_inf_right _ y) _)
  refine (len_mono_left y' _ (by within)).trans ?_
  rw [sup_comm V R, len_sup_of_le (le_sup_left.trans le_sup_left)]
  refine len_mono_right _ ?_
  have := twist_le V p; rw [Hom.map_sup]; order

theorem exists_cancel (k : S.Countable) (l : Lies S Λ) (z : Lies Sᶜ Z) (n : Z ≠ ⊥) (b : Λ ≲ ball 0) (b' : Z ≲ ball 0) (y : Y ≤ Λ * Z) :
    ∃ Y' ≤ Λ, ∀ s c, 0 ≤ s → On S c → rk (span Z) * len Y' (twist s Λ ⊔ sub c) = len Y (twist s (Λ * Z) ⊔ sub c) ∧
      rk (span Z) * len Λ (Y' ⊔ twist s Λ ⊔ sub c) = len (Λ * Z) (Y ⊔ twist s (Λ * Z) ⊔ sub c) := by
  obtain ⟨U, u, h⟩ := exists_lies_family ![Y, Z]
  have hy : Lies U Y := h 0
  have hz : Lies U Z := h 1
  obtain ⟨D⟩ := nonempty_spectator n k (k.union u)
  have y' : D.down Y ≤ Λ := (D.mono y).trans (by rw [mul_comm, mul_eq_smul, D.cancel l])
  refine ⟨_, y', fun s c p o => ?_⟩
  have e {X} (x : X ≤ Λ * Z) (h : Lies (S ∪ U) X) : rk (span Z) * len (D.down X) (twist s Λ ⊔ sub c) = len X (twist s (Λ * Z) ⊔ sub c) := by
    have i : Λ * Z ≤ sub (span Z) := smul_le_span Λ Z
    have e : Z • (twist s Λ ⊔ sub c) = (twist s (Λ * Z) ⊔ sub c) ⊓ sub (span Z) := by
      rw [← mul_eq_smul, mul_sup_eq, mul_twist, mul_comm Z, mul_sub_eq, sup_inf_assoc_of_le _ ((twist_le _ p).trans i), Hom.map_inf, inf_comm]
    rw [← D.cancel (Y := twist s Λ ⊔ sub c) (by sites), D.len_down h (by sites) (by simpa using x.trans i), e, len_inf_of_le (x.trans i)]
    rw [e]; within
  refine ⟨e y (by sites), ?_⟩
  have := e le_rfl (by sites)
  rw [len_eq_of_le_left y _, mul_comm Λ, mul_eq_smul, D.cancel l, len_eq_of_le_left y' (twist s Λ ⊔ sub c), mul_add, e y (by sites), ← mul_eq_smul, mul_comm Z] at this
  simpa [sup_assoc] using this

theorem len_le_of_negligible (m : M ≤ Z) (h : twist s Y ≤ Z) (p : 0 ≤ s) (b : B ≲ ball 0 := by within) :
    len Y Z ≤ len Y (Z ⊔ B) + len B (M ⊔ twist s B) := by
  have w : Y ≲ Z := ⟨s, h⟩
  rw [len_eq_of_le_right Y (le_sup_left : Z ≤ Z ⊔ B)]
  gcongr _ + ?_
  have e : len (Y ⊓ (Z ⊔ B)) Z = len (B ⊓ (Y ⊔ Z)) Z := len_congr_left <| by
    rw [inf_comm Y, inf_sup_assoc_of_le _ le_sup_left, inf_comm B, inf_sup_assoc_of_le _ le_sup_right, inf_comm, sup_comm Z]
  have k : twist s (B ⊓ (Y ⊔ Z)) ≤ Z := ((twist s).mono inf_le_right).trans (by rw [Hom.map_sup]; exact sup_le h (twist_le _ p))
  have := len_sup_twist_mono (inf_le_left : B ⊓ (Y ⊔ Z) ≤ B) m p
  rwa [sup_of_le_left k, ← e] at this

end RankTwoForms.Leaf.Column
