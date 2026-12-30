import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.QuarticFunctions

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Filter Topology Multiset
variable {ι A : Type} [AddCommMonoid A] (deg : ι → A) (g g' : Multiset ι → A → ℝ)

def total : Multiset ι →+ A := sumAddMonoidHom.comp (mapAddMonoidHom deg)

@[simp] theorem total_cons (x q) : total deg (x ::ₘ q) = deg x + total deg q := by simp [total]
@[simp] theorem total_singleton (x) : total deg {x} = deg x := by simp [total]

def defect (x : ι) (xs : Multiset ι) (a : A) : ℝ := g xs a + g (x ::ₘ xs) a - g xs (a + deg x)

@[simp] def along (xs : Multiset ι) : A → List ι → ℝ
  | _, [] => 0
  | a, x :: p => defect deg g x xs a + along xs (a + deg x) p

@[simp] def cuts (xs : Multiset ι) : A → List ι → ℝ
  | _, [] => 0
  | a, x :: p => along deg g (x ::ₘ xs) a p + cuts xs (a + deg x) p

theorem along_append (xs a) (p q : List ι) : along deg g xs a (p ++ q) = along deg g xs a p + along deg g xs (a + total deg p) q := by
  induction p generalizing a <;> simp [*, ← cons_coe, add_assoc]

structure IsCuts : Prop where
  nonneg (x xs a) : 0 ≤ defect deg g x xs a
  four {xs} : xs.card = 4 → ∀ a, g xs a = g xs 0
  five {xs} : xs.card = 5 → ∀ a, g xs a = 0
  bonferroni_le (xs a p) : along deg g xs a p ≤ g xs a + cuts deg g xs a p

def rest (xs q : Multiset ι) : ℝ := g xs (total deg q) - (q.map fun x => g (x ::ₘ xs) 0).sum

def coefficient (xs : Multiset ι) : ℝ := if xs.card = 3 then ⨅ q, rest deg g xs q else if xs.card = 4 then g xs 0 else 0

def leading (xs q : Multiset ι) : ℝ := (q.powerset.map fun t => coefficient deg g (xs + t)).sum

variable {deg g g'} {xs : Multiset ι} {j : ℕ}

@[simp] theorem leading_zero : leading deg g xs 0 = coefficient deg g xs := by simp [leading]
theorem leading_cons (x q) : leading deg g xs (x ::ₘ q) = leading deg g xs q + leading deg g (x ::ₘ xs) q := by simp [leading]

theorem leading_of_le (h : 4 ≤ xs.card) (q) : leading deg g xs q = coefficient deg g xs := by
  induction q using Multiset.induction generalizing xs with
  | empty => simp
  | cons x q k => rw [leading_cons, k h, k (by simp; omega), add_eq_left, coefficient, ite_eq_right, ite_eq_right] <;> simp <;> omega

theorem leading_three (h : xs.card = 3) (q) : leading deg g xs q = (⨅ q, rest deg g xs q) + (q.map fun x => g (x ::ₘ xs) 0).sum := by
  induction q using Multiset.induction with
  | empty => simp [coefficient, h]
  | cons x q k => rw [leading_cons, k, leading_of_le (by simp [h])]; simp [coefficient, h]; ring

theorem leading_poly (h : 5 ≤ xs.card + j) : leading deg g xs ∈ poly j := by
  induction j generalizing xs with
  | zero => exact funext fun q => by rw [leading_of_le (by omega), coefficient, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  | succ j k => exact poly_of_cons fun i => by simpa [leading_cons] using k (xs := i ::ₘ xs) (by simp; omega)

theorem diff_leading (x : ι) : fwdDiff {x} (leading deg g xs) = leading deg g (x ::ₘ xs) := by
  ext q; simp [fwdDiff, add_comm q, leading_cons]

namespace IsCuts
variable (h : IsCuts deg g)
include h

theorem along_nonneg (xs a p) : 0 ≤ along deg g xs a p := by induction p generalizing a <;> simp [*, add_nonneg, h.nonneg]

theorem cuts_three (e : xs.card = 3) (a p) : cuts deg g xs a p = 0 := by
  have z (x a p) : along deg g (x ::ₘ xs) a p = 0 := by
    induction p generalizing a with
    | nil => rfl
    | cons y p k => rw [along, k, defect, h.four (by simpa) a, h.five (by simpa) a, h.four (by simpa) (a + _)]; simp
  induction p generalizing a <;> simp [*]

theorem along_three (e : xs.card = 3) (q) (p : List ι) : along deg g xs (total deg q) p = rest deg g xs q - rest deg g xs (q + p) := by
  induction p generalizing q with
  | nil => simp
  | cons x p k =>
    rw [along, add_comm _ (deg x), ← total_cons, k, ← cons_coe, add_cons, cons_add, defect, h.four (xs := x ::ₘ xs) (by simpa)]
    simp [rest, add_comm]; ring

theorem rest_anti (e : xs.card = 3) : Antitone (rest deg g xs) := fun q r l => by
  obtain ⟨⟨p⟩, rfl⟩ := exists_add_of_le l
  exact sub_nonneg.1 ((h.along_nonneg ..).trans_eq (h.along_three e q p))

theorem rest_nonneg (e : xs.card = 3) (q) : 0 ≤ rest deg g xs q := by
  have := h.bonferroni_le xs (total deg 0) q.toList
  rw [h.along_three e, h.cuts_three e] at this; simpa [rest.eq_1 _ _ _ 0] using this

theorem tendsto_rest (e : xs.card = 3) : Tendsto (rest deg g xs) atTop (𝓝 (⨅ q, rest deg g xs q)) :=
  tendsto_atTop_ciInf (h.rest_anti e) ⟨0, Set.forall_mem_range.2 (h.rest_nonneg e)⟩

theorem tendsto (e : xs.card = 3) : Tendsto (fun q => g xs (total deg q) - leading deg g xs q) atTop (𝓝 0) :=
  (tendsto_sub_nhds_zero_iff.2 (h.tendsto_rest e)).congr fun q => by rw [leading_three e, rest]; ring

theorem along_le (e : xs.card + j = 3) (H : Multiset ι) {ε : ℝ} (o : 0 < ε) : ∀ᶠ a in atTop, ∀ᶠ k : ℕ in atTop,
    ∀ (q) (p : List ι), q + p ≤ k • H → along deg g xs (total deg (a + q)) p ≤ ε * k ^ j := by
  suffices ∀ᶠ a in atTop, ∀ᶠ k : ℕ in atTop, ∀ p : List ι, p ≤ k • H → along deg g xs (total deg a) p ≤ ε * k ^ j from
    this.mono fun a s => s.mono fun k s q p l => by
      have := s (q.toList ++ p) (by simpa [← coe_add])
      rw [along_append, coe_toList, ← _root_.map_add] at this; linarith [h.along_nonneg xs (total deg a) q.toList]
  induction j generalizing xs ε with
  | zero =>
    refine ((h.tendsto_rest e).eventually_lt_const (lt_add_of_pos_right _ o)).mono fun a l => .of_forall fun k p _ => ?_
    rw [h.along_three e]; linarith [(h.rest_anti e).le_of_tendsto (h.tendsto_rest e) (a + p)]
  | succ j s =>
    obtain ⟨η, t, b⟩ := exists_pos_mul_lt (half_pos o) H.card
    filter_upwards [H.finite_toSet.eventually_all.2 fun x _ => s (xs := x ::ₘ xs) (by simp; omega) t] with a s
    filter_upwards [H.finite_toSet.eventually_all.2 s, (((tendsto_pow_atTop j.succ_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (half_pos o)).eventually_ge_atTop (g xs (total deg a))] with k s c p l
    have n (p : List ι) (q) (l : q + p ≤ k • H) : cuts deg g xs (total deg a + total deg q) p ≤ p.length * (η * k ^ j) := by
      induction p generalizing q with
      | nil => simp
      | cons x p r =>
        rw [← cons_coe, add_cons] at l
        have := s x (mem_of_mem_nsmul (mem_of_le l (mem_cons_self ..))) (q.toList ++ p) (by simpa [← coe_add] using (le_cons_self ..).trans l)
        specialize r (x ::ₘ q) (by simpa)
        rw [along_append, coe_toList] at this
        rw [total_cons, add_comm (deg x), ← add_assoc] at r
        simp only [cuts, List.length_cons, Nat.cast_succ]; linarith [h.along_nonneg (x ::ₘ xs) (total deg a) q.toList]
    specialize n p 0 (by simpa)
    rw [_root_.map_zero, add_zero] at n
    grw [h.bonferroni_le, n, c, show p.length ≤ k * H.card by simpa using card_le_card l]
    have : 0 ≤ (k : ℝ) ^ j * k := by positivity
    simp only [Function.comp, pow_succ, Nat.cast_mul]; nlinarith

theorem negligible (e : xs.card + j = 3) : Negligible j fun _ q => g xs (total deg q) - leading deg g xs q := by
  induction j generalizing xs with
  | zero =>
    exact fun H ε o => ((h.tendsto e).abs.eventually_le_const (u := ε) (by simpa) |> eventually_forall_ge_atTop.2).mono
      fun a s => .of_forall fun k q _ => by simpa using s (a + q) le_self_add
  | succ j s =>
    intro H ε o
    obtain ⟨η, t, b⟩ := exists_pos_mul_lt o (H.card + 2)
    filter_upwards [H.finite_toSet.eventually_all.2 fun x _ => s (xs := x ::ₘ xs) (by simp; omega) H η t, h.along_le e H t] with a s d
    filter_upwards [H.finite_toSet.eventually_all.2 s, d, (((tendsto_pow_atTop j.succ_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop t).eventually_ge_atTop |g xs (total deg a) - leading deg g xs a|] with k s d c p l
    set E := fun q => g xs (total deg q) - leading deg g xs q
    have n (p : List ι) (q) (l : q + p ≤ k • H) : |E (a + (q + p)) - E (a + q) + along deg g xs (total deg (a + q)) p| ≤ p.length * (η * k ^ j) := by
      induction p generalizing q with
      | nil => simp
      | cons x p r =>
        rw [← cons_coe, add_cons] at l ⊢
        have := s x (mem_of_mem_nsmul (mem_of_le l (mem_cons_self ..))) q (le_self_add.trans ((le_cons_self ..).trans l))
        specialize r (x ::ₘ q) (by simpa)
        have u : E (x ::ₘ (a + q)) = g xs (total deg (a + q) + deg x) - leading deg g xs (a + q) - leading deg g (x ::ₘ xs) (a + q) := by
          simp only [E, leading_cons, total_cons, add_comm (deg x)]; ring
        rw [cons_add, add_cons x a q, u, total_cons, add_comm (deg x)] at r
        simp only [along, defect, List.length_cons, Nat.cast_succ, abs_le, show E (a + q) = _ - _ from rfl] at r this ⊢
        constructor <;> linarith [r.1, r.2, this.1, this.2]
    specialize n p.toList 0 (by simpa)
    specialize d 0 p.toList (by simpa)
    have z := h.along_nonneg xs (total deg a) p.toList
    grw [length_toList, card_le_card l] at n
    have : 0 ≤ (k : ℝ) ^ j * k := by positivity
    simp only [zero_add, add_zero, coe_toList, card_nsmul, Function.comp, pow_succ, Nat.cast_mul, abs_le, E] at n d c ⊢
    constructor <;> nlinarith [n.1, n.2, c.1, c.2]

theorem thin (x) : Thin fun q => defect deg g x 0 (total deg q) := (eventually_ge_atTop {x}).mono fun X l H ε o => by
  obtain ⟨r, rfl⟩ := exists_add_of_le l
  have n (k : ℕ) (a) : ∃ p : List ι, p = k • ({x} + r) ∧
      ∑ i ∈ .range k, defect deg g x 0 (total deg (a + i • ({x} + r))) ≤ along deg g 0 (total deg a) p := by
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k s =>
      obtain ⟨p, e, l⟩ := s
      refine ⟨p ++ x :: r.toList, by simp [← coe_add, e, ← cons_coe, succ_nsmul], ?_⟩
      rw [along_append, e, Finset.sum_range_succ, ← _root_.map_add, along]
      exact add_le_add l (le_add_of_nonneg_right (h.along_nonneg ..))
  refine (h.along_le (xs := 0) (j := 3) rfl (H + ({x} + r)) o).mono fun a s => s.mono fun k s q m => ?_
  obtain ⟨p, e, l⟩ := n k (a + q)
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => h.nonneg ..)]
  exact l.trans (s q p (by grw [e, m, smul_add k H]))

theorem leading_le (h' : IsCuts deg g') (e : xs.card = 3) (l : ∀ xs, g' xs 0 ≤ g xs 0)
    (b : ∀ p, along deg g xs 0 p - g xs 0 - cuts deg g xs 0 p ≤ along deg g' xs 0 p - g' xs 0) (q) : leading deg g' xs q ≤ leading deg g xs q := by
  rw [leading_three e, leading_three e]
  refine add_le_add (le_of_tendsto_of_tendsto' (h'.tendsto_rest e) (h.tendsto_rest e) fun q => ?_) (sum_map_le_sum_map _ _ fun _ _ => l _)
  have u := h.along_three e 0 q.toList
  have v := h'.along_three e 0 q.toList
  simp [rest.eq_1 _ _ _ 0] at u v
  linarith [b q.toList, h.cuts_three e 0 q.toList]

end IsCuts
end SteinbergRankThree.Bundles.Curves.Forms
