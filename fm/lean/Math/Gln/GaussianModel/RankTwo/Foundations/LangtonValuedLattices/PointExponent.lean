import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

theorem convexOn_of_monotone_midpoint {f : ℝ → ℝ} {s : Set ℝ} (c : Convex ℝ s) (m : MonotoneOn f s)
    (h : ∀ x ∈ s, ∀ t, 0 ≤ t → 2 * f (x + t) ≤ f x + f (x + t + t)) : ConvexOn ℝ s f := by
  refine LinearOrder.convexOn_of_lt c fun x p y q l a b _ _ e => ?_
  have d := sub_pos.2 l
  have key (n : ℕ) : ∀ b, 0 ≤ b → b ≤ 1 → f (x + b * (y - x)) - f x - b * (f y - f x) ≤ (f y - f x) * (1 / 2) ^ n := by
    induction n with
    | zero =>
      intro b i j
      linarith [m (show x + b * (y - x) ∈ s from c.add_smul_sub_mem p q ⟨i, j⟩) q (by nlinarith), mul_nonneg i (sub_nonneg.2 (m p q l.le))]
    | succ n ih =>
      intro b i j
      obtain k | k := le_total (2 * b) 1
      · have := h x p (b * (y - x)) (by positivity); have := ih (2 * b) (by positivity) k
        ring_nf at *; linarith
      · have := h (x + (2 * b - 1) * (y - x)) (c.add_smul_sub_mem p q ⟨by linarith, by linarith⟩) ((1 - b) * (y - x)) (by nlinarith)
        have := ih (2 * b - 1) (by linarith) (by linarith)
        ring_nf at *; linarith
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (f y - f x))
    fun n => key n b (by positivity) (by linarith)
  obtain rfl := eq_sub_of_add_eq e
  simp only [smul_eq_mul]; ring_nf at this ⊢; linarith

namespace ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {M M' Y Z : K.Mod ι} {N C : K.Sub ι} {A A' : P → K.Sub ι} {m m' : P → ℝ}
  {s t : ℝ} {z : P} {S : Set Site}

theorem vanish_apply (M : K.Mod ι) (A : P → K.Sub ι) (m z) : vanish M A m z = twist (m z) M ⊔ sub (A z) := rfl

theorem vanish_def (M : K.Mod ι) (A : P → K.Sub ι) (m) : vanish M A m = fun z => twist (m z) M ⊔ sub (A z) := rfl

@[gcongr] theorem vanish_mono (i : M ≤ M') (a : ∀ z, A z ≤ A' z) (h : ∀ z, m' z ≤ m z) : vanish M A m z ≤ vanish M' A' m' z :=
  sup_le_sup (twist_le_twist (h z) i) (sub.mono (a z))

theorem vanish_le_vanish (h : m' z ≤ m z) : vanish M A m z ≤ vanish M A m' z := sup_le_sup_right (twist_le_twist h le_rfl) _

theorem twist_le_vanish (h : m z ≤ t) : twist t M ≤ vanish M A m z := le_sup_of_le_left (twist_le_twist h le_rfl)

@[simp] theorem twist_le_vanish_const (M : K.Mod ι) (A : P → K.Sub ι) (t z) : twist t M ≤ vanish M A (fun _ => t) z := le_sup_left

@[simp] theorem sub_le_vanish : sub (A z) ≤ vanish M A m z := le_sup_right

theorem le_vanish (h : m z ≤ 0) : M ≤ vanish M A m z := le_sup_of_le_left (le_twist M h)

@[simp] theorem twist_vanish : twist t (vanish M A m z) = vanish M A (fun z => m z + t) z := by simp [vanish, add_comm]

@[simp] theorem vanish_twist : vanish (twist t M) A m = vanish M A fun z => m z + t := by simp [vanish_def]

@[simp] theorem move_vanish (g) : move g (vanish M A m z) = vanish (move g M) (fun z => perm g (A z)) m z := by simp [vanish]

theorem vanish_ball : vanish (ball 0) A m z = ball (m z) ⊔ sub (A z) := by simp [vanish]

theorem vanish_max : vanish M A (fun z => max (m z) (m' z)) = fun z => vanish M A m z ⊓ vanish M A m' z :=
  funext fun z => Antitone.map_sup (f := fun t => twist t M ⊔ sub (A z)) ((antitone_twist M).sup antitone_const) _ _

theorem vanish_min : vanish M A (fun z => min (m z) (m' z)) = fun z => vanish M A m z ⊔ vanish M A m' z :=
  funext fun z => Antitone.map_inf (f := fun t => twist t M ⊔ sub (A z)) ((antitone_twist M).sup antitone_const) _ _

theorem vanish_sup_sub (h : ∀ z, C ≤ A z) : vanish (M ⊔ sub C) A m = vanish M A m := by simp [vanish_def, sup_assoc, h]

theorem Lies.vanish (l : Lies S M) (a : On S (A z)) : Lies S (vanish M A m z) := Class.sup _ (lies_twist.2 l) (lies_sub.2 a)

theorem inf_vanish (y : Y ≤ sub N) (i : M ≤ sub N) : Y ⊓ vanish M (fun z => N ⊓ A z) m z = Y ⊓ vanish M A m z := by
  rw [vanish, Hom.map_inf, inf_comm (sub N), ← sup_inf_assoc_of_le _ (twist_le_sub.2 i), inf_left_comm, inf_of_le_left y, inf_comm, vanish]

theorem inf_vanish_lat (y : Y ≤ sub N) (a : A z ≤ N) : Y ⊓ vanish (lat N) A m z = Y ⊓ vanish (ball 0) A m z := by
  rw [vanish, twist_lat, inf_sup_assoc_of_le _ (sub.mono a), ← inf_assoc, inf_of_le_left y, vanish_ball]

theorem len_target (M : K.Mod ι) (C : K.Sub ι) (h : 0 ≤ t) (b : M ≲ ball 0 := by within) : len M (twist t M ⊔ sub C) = t * exc (span M) C := by
  have e : len (M ⊓ sub C) (twist t M) = len (M ⊓ sub C) (twist t (M ⊓ sub C)) := by rw [Hom.map_inf, twist_sub, len_inf_of_le inf_le_right]
  have := len_split (sub C) (twist_le M h)
  rw [e, len_twist_self _ h, len_twist_self _ h, Hom.map_inf, span_sub] at this
  rw [excess_eq_rank_sub_rank_inf₂]; linarith

theorem len_le_of_sub_le (h : 0 ≤ t) (l : twist t Y ≤ Z) (c : sub C ≤ Z) (b : Y ≲ ball 0 := by within) : len Y Z ≤ t * exc (span Y) C :=
  (len_mono_right Y (sup_le l c)).trans_eq (len_target Y C h)

theorem len_twist_add_slice (Y M : K.Mod ι) (t) (h : 0 ≤ s) (v : Y ≲ M := by within) :
    len Y (twist (t + s) M) = len Y (twist t M) + len (twist (-t) Y ⊓ M) (twist s M) := by
  rw [len_eq_of_le_right Y (twist_le_twist (le_add_of_nonneg_right h) (le_refl M)), ← len_twist t (_ ⊓ M) _]; simp

theorem convexOn_len_modulo (Y M : K.Mod ι) (v : Y ≲ M := by within) : ConvexOn ℝ .univ fun t => len Y (twist t M) :=
  convexOn_of_monotone_midpoint convex_univ (fun _ _ _ _ h => len_mono_right Y (twist_le_twist h le_rfl)) fun x _ t h => by
    linarith [len_twist_add_slice Y M x h, len_twist_add_slice Y M (x + t) h,
      len_mono_left (inf_le_inf_right M (twist_le_twist (show -(x + t) ≤ -x by linarith) (le_refl Y))) (twist t M)]

theorem convexOn_len_target (Y M : K.Mod ι) (C : K.Sub ι) (v : Y ≲ M := by within) : ConvexOn ℝ .univ fun t => len Y (twist t M ⊔ sub C) := by
  simpa using convexOn_len_modulo Y (M ⊔ sub C)

theorem len_target_le_add (Y M : K.Mod ι) (C : K.Sub ι) (s t : ℝ) (v : Y ≲ M := by within) (b : Y ≲ ball 0 := by within) :
    len Y (twist t M ⊔ sub C) ≤ len Y (twist s M ⊔ sub C) + max (t - s) 0 * exc (span Y) C := by
  grw [len_triangle Y (Y ⊓ (twist s M ⊔ sub C)) (twist t M ⊔ sub C), len_inf, add_le_add_iff_left]
  refine (len_le_of_sub_le (le_max_right (t - s) 0) ((twist_le_twist (le_max_left ..) inf_le_right).trans (by simp)) le_sup_right).trans ?_
  gcongr; exact inf_le_left

end ValuedField
end RankTwoForms
