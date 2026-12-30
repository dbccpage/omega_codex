import Mathlib

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Filter Finset fwdDiff
variable {ι : Type} {p p' f : Multiset ι → ℝ} {n j : ℕ}

def poly : ℕ → Submodule ℝ (Multiset ι → ℝ)
  | 0 => ⊥
  | n + 1 => ⨅ x : Multiset ι, (poly n).comap (LinearMap.funLeft ℝ ℝ (· + x) - .id)

@[simp] theorem mem_poly_zero : p ∈ poly 0 ↔ p = 0 := .rfl
theorem mem_poly_succ : p ∈ poly (n + 1) ↔ ∀ x, Δ_[x] p ∈ poly n := Submodule.mem_iInf _

theorem diff_comm (x y) (p : Multiset ι → ℝ) : Δ_[x] (Δ_[y] p) = Δ_[y] (Δ_[x] p) := by
  ext a; simp only [fwdDiff, add_right_comm a x]; ring

theorem poly_shift (h : p ∈ poly n) (x) : (fun a => p (a + x)) ∈ poly n := by
  induction n generalizing p with
  | zero => subst h; rfl
  | succ n k => exact mem_poly_succ.2 fun y => by convert k (mem_poly_succ.1 h y) using 1; ext a; simp [fwdDiff, add_right_comm a x]

theorem poly_of_cons (h : ∀ i, (fun a => p (i ::ₘ a) - p a) ∈ poly n) : p ∈ poly (n + 1) := by
  refine mem_poly_succ.2 fun x => ?_
  induction x using Multiset.induction with
  | empty => convert (poly n).zero_mem; ext; simp [fwdDiff]
  | cons i x k => convert add_mem k (poly_shift (h i) x); ext; simp [fwdDiff]

def fourth (p : Multiset ι → ℝ) (w x y z : Multiset ι) : ℝ := Δ_[w] (Δ_[x] (Δ_[y] (Δ_[z] p))) 0

def third (p : Multiset ι → ℝ) (x y z : Multiset ι) : ℝ := Δ_[x] (Δ_[y] (Δ_[z] p)) 0 - fourth p (x + y + z) x y z / 2

section
variable (a w x y z : Multiset ι)

theorem fourth_swap : fourth p w x y z = fourth p x w y z := by rw [fourth, diff_comm, fourth]
theorem fourth_swap₂ : fourth p w x y z = fourth p w y x z := by rw [fourth, diff_comm x, fourth]
theorem fourth_swap₃ : fourth p w x y z = fourth p w x z y := by rw [fourth, diff_comm y, fourth]
theorem third_swap : third p x y z = third p y x z := by rw [third, diff_comm, fourth_swap₂, add_comm x, third]
theorem third_swap₂ : third p x y z = third p x z y := by rw [third, diff_comm y, fourth_swap₃, add_right_comm x, third]

theorem diff_three : Δ_[x] (Δ_[y] (Δ_[z] p)) a = third p x y z + fourth p a x y z + fourth p (x + y + z) x y z / 2 := by
  rw [third, fourth.eq_1 p a, fwdDiff.eq_1 a, zero_add]; ring

variable (h : p ∈ poly 5)
include h

theorem diff_four : Δ_[w] (Δ_[x] (Δ_[y] (Δ_[z] p))) a = fourth p w x y z := by
  simp only [mem_poly_succ, mem_poly_zero] at h
  have := congrFun (h z y x w a) 0
  rwa [fwdDiff.eq_1 a, zero_add, Pi.zero_apply, sub_eq_zero] at this

theorem fourth_add : fourth p (a + w) x y z = fourth p a x y z + fourth p w x y z := by
  rw [← diff_four a w x y z h, fourth, fourth]; generalize Δ_[x] (Δ_[y] (Δ_[z] p)) = q; simp [fwdDiff]

theorem fourth_add₂ : fourth p w (a + x) y z = fourth p w a y z + fourth p w x y z := by simp only [fourth_swap w, fourth_add _ _ _ _ _ h]

theorem third_add : third p (a + x) y z = third p a y z + third p x y z := by
  have : Δ_[a + x] (Δ_[y] (Δ_[z] p)) 0 = Δ_[a] (Δ_[y] (Δ_[z] p)) 0 + Δ_[x] (Δ_[y] (Δ_[z] p)) 0 + fourth p a x y z := by
    rw [fourth]; generalize Δ_[y] (Δ_[z] p) = q; simp only [fwdDiff, zero_add]; ring
  simp only [third, fourth_add _ _ _ _ _ h, fourth_add₂ _ _ _ _ _ h, this, fourth_swap x a]; ring

theorem fourth_smul (k : ℕ) : fourth p (k • w) x y z = k * fourth p w x y z := by
  simpa using (AddMonoidHom.mk' (fourth p · x y z) fun _ _ => fourth_add _ _ _ _ _ h).map_nsmul k w

theorem third_smul (k : ℕ) : third p (k • x) y z = k * third p x y z := by
  simpa using (AddMonoidHom.mk' (third p · y z) fun _ _ => third_add _ _ _ _ h).map_nsmul k x

theorem fourth_smul₃ (k : ℕ) : fourth p w (k • x) (k • y) (k • z) = k ^ 3 * fourth p w x y z := by
  have e (x y z) : fourth p w (k • x) y z = k * fourth p w y z x := by
    rw [fourth_swap, fourth_smul _ _ _ _ h, fourth_swap, fourth_swap₂, fourth_swap₃]
  rw [e, e, e]; ring

theorem third_smul₃ (k : ℕ) : third p (k • x) (k • y) (k • z) = k ^ 3 * third p x y z := by
  have e (x y z) : third p (k • x) y z = k * third p y z x := by rw [third_smul _ _ _ h, third_swap, third_swap₂]
  rw [e, e, e]; ring

end

instance instIsDirectedOrderMultiset : IsDirectedOrder (Multiset ι) := ⟨fun a b => ⟨a + b, le_self_add, le_add_self⟩⟩

def Negligible (j : ℕ) (F : ℕ → Multiset ι → ℝ) : Prop :=
  ∀ H : Multiset ι, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ k : ℕ in atTop, ∀ q ≤ k • H, |F k (a + q)| ≤ ε * k ^ j

namespace Negligible
variable {F G : ℕ → Multiset ι → ℝ}

theorem zero : Negligible j fun _ (_ : Multiset ι) => 0 := fun _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ => by rw [abs_zero]; positivity

theorem mono (h : Negligible j F) (l : ∀ k a, |G k a| ≤ |F k a|) : Negligible j G :=
  fun H ε p => (h H ε p).mono fun _ h => h.mono fun _ h q m => (l ..).trans (h q m)

theorem congr (h : Negligible j F) (e : ∀ k a, F k a = G k a) : Negligible j G := h.mono (by simp [e])

theorem add (h : Negligible j F) (h' : Negligible j G) : Negligible j fun k a => F k a + G k a := fun H ε p => by
  filter_upwards [h H _ (half_pos p), h' H _ (half_pos p)] with a h h'
  filter_upwards [h, h'] with k h h' q m
  grw [abs_add_le, h q m, h' q m]; linarith

theorem const_mul (h : Negligible j F) (c : ℝ) : Negligible j fun k a => c * F k a := fun H ε p => by
  obtain ⟨η, o, l⟩ := exists_pos_mul_lt p |c|
  exact (h H η o).mono fun _ h => h.mono fun _ h q m => by grw [abs_mul, h q m, ← l, mul_assoc]

theorem sub (h : Negligible j F) (h' : Negligible j G) : Negligible j fun k a => F k a - G k a :=
  (h.add (h'.const_mul (-1))).congr fun _ _ => by ring

theorem shift (h : Negligible j F) (x) : Negligible j fun k a => F k (a + x) := fun H ε p =>
  ((tendsto_atTop_mono (fun a => le_self_add (b := x)) tendsto_id).eventually (h H ε p)).mono fun a h => by simpa [add_right_comm a x] using h

theorem move (h : Negligible j F) (x : Multiset ι) : Negligible j fun k a => F k (a + k • x) := fun H ε p =>
  (h (H + x) ε p).mono fun _ h => h.mono fun k h q m => by simpa only [add_assoc] using h (q + k • x) (by grw [m, smul_add])

theorem diff (h : Negligible j F) (x : Multiset ι) : Negligible j fun k => Δ_[k • x] (F k) := (h.move x).sub h

theorem sum (h : Negligible j F) (x y : Multiset ι) : Negligible (j + 1) fun k a => ∑ i ∈ range k, F k (a + (i • x + (k - 1 - i) • y)) :=
  fun H ε p => (h (H + (x + y)) ε p).mono fun a h => h.mono fun k h q m => by
    grw [abs_sum_le_sum_abs, sum_le_card_nsmul _ _ (ε * k ^ j) fun i l => ?_]
    · simp only [card_range, nsmul_eq_mul]; exact le_of_eq (by ring)
    · rw [add_assoc]; refine h _ ?_
      rw [smul_add, smul_add]; rw [mem_range] at l
      exact add_le_add m (add_le_add (nsmul_le_nsmul_left (by simp) (by omega)) (nsmul_le_nsmul_left (by simp) (by omega)))

theorem eq_zero (h : Negligible j F) {c : ℝ} (l : j ≤ n) (e : ∀ k a, F k a = c * k ^ n) : c = 0 := by
  refine abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
  obtain ⟨a, h⟩ := (h 0 ε p).exists
  obtain ⟨k, h, o⟩ := (h.and (eventually_ge_atTop 1)).exists
  specialize h 0 (by simp)
  rw [e, abs_mul, abs_pow, Nat.abs_cast] at h
  exact le_of_mul_le_mul_right (le_trans (by gcongr; simpa) h) (by positivity)

end Negligible

def small : Submodule ℝ (Multiset ι → ℝ) where
  carrier := {f | Negligible 3 fun _ => f}
  zero_mem' := Negligible.zero
  add_mem' := Negligible.add
  smul_mem' c _ h := Negligible.const_mul h c

def Thin (f : Multiset ι → ℝ) : Prop := ∀ᶠ H : Multiset ι in atTop, Negligible 3 fun k a => ∑ i ∈ range k, f (a + i • H)

theorem Thin.zero : Thin fun _ : Multiset ι => 0 := .of_forall fun _ => by simpa using .zero

theorem Thin.add (h : Thin f) (k : Thin p) : Thin fun a => f a + p a := (h.and k).mono fun _ h => by simpa [sum_add_distrib] using h.1.add h.2

theorem Thin.shift (h : Thin f) (x) : Thin fun a => f (a + x) := h.mono fun _ h => (h.shift x).congr fun _ a => by simp [add_right_comm a x]

theorem Thin.agree {D : Multiset ι → ℝ} (t : Thin D) (h : p ∈ poly 5) (s : f - p ∈ small) {x x'} (l : ∀ a, |f (a + x) - f (a + x')| ≤ D a) :
    (∀ w y z, fourth p w x y z = fourth p w x' y z) ∧ ∀ y z, third p x y z = third p x' y z := by
  obtain ⟨H, t⟩ := t.exists
  have s : Negligible 4 fun k a => ∑ i ∈ range k, (f - p) (a + i • H) := by simpa using Negligible.sum s H 0
  have t : Negligible 4 fun k a => ∑ i ∈ range k, (f (a + k • x + i • H) - f (a + k • x' + i • H)) := (t.sum x x').mono fun k a => by
    refine le_trans ?_ (le_abs_self _)
    grw [sum_comm, abs_sum_le_sum_abs]; gcongr with i
    have := sum_range_sub (fun r => f (a + (r • x + (k - r) • x') + i • H)) k
    simp only [Nat.sub_self, zero_smul, add_zero, zero_add, Nat.sub_zero] at this
    grw [← this, abs_sum_le_sum_abs]; gcongr with r m
    rw [mem_range] at m
    rw [show k - r = k - 1 - r + 1 by omega, show k - (r + 1) = k - 1 - r by omega]
    convert l _ using 4 <;> module
  have n (y z) : Negligible 4 fun k a => ∑ i ∈ range k, (k : ℝ) ^ 3 * (third p x y z - third p x' y z +
      (fourth p (a + i • H) x y z - fourth p (a + i • H) x' y z) + k / 2 * (fourth p (x + y + z) x y z - fourth p (x' + y + z) x' y z)) := by
    refine (((t.sub ((s.move x).sub (s.move x'))).diff y).diff z).congr fun k a => ?_
    simp only [fwdDiff, ← sum_sub_distrib]; congr! 1 with i
    have c (x y z : Multiset ι) : Δ_[z] (Δ_[y] (Δ_[x] p)) = Δ_[x] (Δ_[y] (Δ_[z] p)) := by rw [diff_comm y, diff_comm z, diff_comm z]
    have e (x : Multiset ι) := (congrFun (c ..) _).trans (diff_three (a + i • H) (k • x) (k • y) (k • z))
    simp only [← smul_add, fourth_smul _ _ _ _ h, fourth_smul₃ _ _ _ _ h, third_smul₃ _ _ _ h, fwdDiff] at e
    linear_combination (norm := skip) e x - e x'
    simp only [Pi.sub_apply, add_comm _ (i • H), ← add_assoc]; ring
  have e (w y z) : fourth p w x y z = fourth p w x' y z := sub_eq_zero.1 <| ((n y z).diff w).eq_zero (n := 5) (by omega) fun k a => by
    simp only [fwdDiff, ← sum_sub_distrib, fourth_add _ _ _ _ _ h, fourth_smul _ _ _ _ h]
    rw [sum_eq_card_nsmul (b := k ^ 4 * (fourth p w x y z - fourth p w x' y z)) fun _ _ => by ring]; simp; ring
  refine ⟨e, fun y z => sub_eq_zero.1 <| (n y z).eq_zero le_rfl fun k a => ?_⟩
  simp [e, fourth_add _ _ _ _ _ h, fourth_swap x x']; ring

end SteinbergRankThree.Bundles.Curves.Forms
