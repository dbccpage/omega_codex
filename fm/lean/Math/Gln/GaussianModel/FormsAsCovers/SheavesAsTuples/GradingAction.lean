import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {L : Lin} {A B : Set (Op L)} {P : L.Sub Unit} {a b : Op L} {i l : ℕ}

namespace Grading
variable (G : Grading A P)

def part (l : ℕ) : Op L := ∑ i ∈ range l, G.e i

@[simp] theorem range_part : (G.part l).range = G.step l := rfl
@[simp] theorem range_total : G.total.range = P := G.range_eq
@[simp] theorem step_zero : G.step 0 = ⊥ := by simp [step]
@[simp] theorem e_idem : G.e i * G.e i = G.e i := G.orth.idem i
theorem part_succ : G.part (l + 1) = G.part l + G.e l := sum_range_succ ..
@[simp] theorem part_idem : G.part l * G.part l = G.part l := G.orth.isIdempotentElem_sum
@[simp] theorem total_idem : G.total * G.total = G.total := G.part_idem
theorem e_mul_part : G.e i * G.part l = if i < l then G.e i else 0 := by simp [part, mul_sum, G.orth.mul_eq]
theorem part_mul_e : G.part l * G.e i = if i < l then G.e i else 0 := by simp [part, sum_mul, G.orth.mul_eq]

theorem part_of_le (h : G.n ≤ l) : G.part l = G.total := (sum_subset (range_mono h) fun _ _ n => G.zero (by simpa using n)).symm
theorem step_of_le (h : G.n ≤ l) : G.step l = P := by rw [← range_part, G.part_of_le h, range_total]
@[simp] theorem e_mul_total : G.e i * G.total = G.e i := by rw [← G.part_of_le (l := G.n + i + 1) (by omega), e_mul_part, if_pos (by omega)]
@[simp] theorem total_mul_e : G.total * G.e i = G.e i := by rw [← G.part_of_le (l := G.n + i + 1) (by omega), part_mul_e, if_pos (by omega)]

theorem step_mono : Monotone G.step := monotone_nat_of_le_succ fun l =>
  (range_le_idem (a := G.part l) (G.part_idem (l := l + 1))).2 (by simp [part_succ, add_mul, e_mul_part])

theorem step_le : G.step l ≤ P := (G.step_mono (le_max_left l G.n)).trans (G.step_of_le (le_max_right ..)).le
theorem keeps_step (m : a ∈ A) : Keeps a (G.step l) := G.keeps l a m
theorem part_mul (m : a ∈ A) : G.part l * (a * G.part l) = a * G.part l := (keeps_range G.part_idem).1 (G.keeps l a m)

theorem e_mul_mul_part (m : a ∈ A) : G.e i * (a * G.part i) = 0 := by rw [← G.part_mul m, ← mul_assoc]; simp [e_mul_part]

theorem part_mul_mul_e (m : a ∈ A) : G.part (i + 1) * (a * G.e i) = a * G.e i := by
  simpa [mul_assoc, part_mul_e] using congrArg (· * G.e i) (G.part_mul (l := i + 1) m)

@[simp] theorem e_mul_gr : G.e i * G.gr a = G.e i * a * G.e i := by
  simp +contextual [gr, mul_sum, ← mul_assoc, G.orth.mul_eq, G.zero]

@[simp] theorem gr_mul_e : G.gr a * G.e i = G.e i * a * G.e i := by
  simp +contextual [gr, sum_mul, mul_assoc, G.orth.mul_eq, G.zero]

@[simp] theorem gr_zero : G.gr 0 = 0 := by simp [gr]
@[simp] theorem gr_one : G.gr 1 = G.total := by simp [gr, total]
theorem gr_add : G.gr (a + b) = G.gr a + G.gr b := by simp [gr, mul_add, add_mul, sum_add_distrib]
theorem gr_sub : G.gr (a - b) = G.gr a - G.gr b := by simp [gr, mul_sub, sub_mul]
@[simp] theorem total_mul_gr : G.total * G.gr a = G.gr a := by simp [gr, mul_sum, ← mul_assoc]
@[simp] theorem gr_mul_total : G.gr a * G.total = G.gr a := by simp [gr, sum_mul, mul_assoc]

theorem gr_sum {α : Type*} (s : Finset α) (a : α → Op L) : G.gr (∑ x ∈ s, a x) = ∑ x ∈ s, G.gr (a x) :=
  map_sum (AddMonoidHom.mk' G.gr fun _ _ => G.gr_add) ..

theorem gr_mul (m : a ∈ A) (n : b ∈ A) : G.gr (a * b) = G.gr a * G.gr b := by
  rw [gr, gr, sum_mul]; refine sum_congr rfl fun i _ => ?_
  calc _ = G.e i * a * (G.part (i + 1) * (b * G.e i)) := by simp only [G.part_mul_mul_e n, mul_assoc]
    _ = G.e i * (a * G.part i) * (b * G.e i) + G.e i * a * (G.e i * G.gr b) := by rw [part_succ, e_mul_gr]; noncomm_ring
    _ = _ := by rw [G.e_mul_mul_part m, zero_mul, zero_add, ← mul_assoc]

theorem block_eq (m : a ∈ A) : G.e i * a * G.e i = (1 - G.part i) * (a * G.part (i + 1)) := by
  have := G.part_mul_mul_e (i := i) m
  rw [part_succ, add_mul, ← eq_sub_iff_add_eq'] at this
  simp [part_succ, mul_add, sub_mul, G.part_mul m, mul_assoc, this]

theorem norm_block [Ranked L] (m : a ∈ A) : ‖G.e i * a * G.e i‖ = exc (img a (G.step (i + 1))) (G.step i) := by
  rw [G.block_eq m, ← Op.rk_range, ← img_range, ← img_range, rk_img, ← Op.range_one_sub (IsIdempotentElem.one_sub G.part_idem)]; simp

@[simp] theorem norm_total [Ranked L] : ‖G.total‖ = rk P := by rw [← Op.rk_range, range_total]

@[simps n e] def mono (h : B ⊆ A) : Grading B P := { G with keeps l a m := G.keeps l a (h m) }

variable [Tensor L] [Complete L] [Products L]

theorem norm_gr_eq_sum : ‖G.gr a‖ = ∑ i ∈ range G.n, ‖G.e i * a * G.e i‖ := by
  rw [gr]; induction G.n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ_comm, sum_range_succ_comm, ← h]
    exact rank_add_of_blocks (e := G.e n) (f := G.e n) (by simp [← mul_assoc]) (by simp [mul_sum, ← mul_assoc, G.orth.mul_eq])
      (by simp [mul_assoc]) (by simp [sum_mul, mul_assoc, G.orth.mul_eq])

theorem norm_gr (m : a ∈ A) : ‖G.gr a‖ = ∑ i ∈ range G.n, exc (img a (G.step (i + 1))) (G.step i) := by
  simp only [norm_gr_eq_sum, G.norm_block m]

end Grading

variable [Tensor L] [Complete L] [Products L]

theorem exists_idem (X : L.Sub Unit) : ∃ p : Op L, p * p = p ∧ p.range = X :=
  (Op.exists_proj (exists_isCompl X).choose_spec).imp fun _ h => ⟨h.1, h.2.1⟩

theorem exists_grading {X : ℕ → L.Sub Unit} {n : ℕ} (mono : Monotone X) (zero : X 0 = ⊥) (last : ∀ l, n ≤ l → X l = P)
    (keeps : ∀ l, ∀ a ∈ A, Keeps a (X l)) : ∃ G : Grading A P, G.n = n ∧ G.step = X := by
  choose q qi qr using fun l => exists_idem (X l)
  let p (l : ℕ) : Op L := l.rec 0 fun l p => p + (1 - p) * q (l + 1)
  let e (l : ℕ) := (1 - p l) * q (l + 1)
  have s l : p (l + 1) = p l + (1 - p l) * q (l + 1) := rfl
  have sum l : ∑ i ∈ range l, e i = p l := by
    induction l with
    | zero => rfl
    | succ l h => rw [sum_range_succ, h]
  have qq {l m} (h : l ≤ m) : q m * q l = q l := (range_le_idem (qi m)).1 (by simpa only [qr] using mono h)
  have pq l : p l * q l = q l ∧ q l * p l = p l := by
    induction l with
    | zero => exact ⟨(range_le_idem (mul_zero 0)).1 (by simp [qr, zero]), mul_zero _⟩
    | succ l h =>
      have : q (l + 1) * p l = p l := by rw [← h.2, ← mul_assoc, qq l.le_succ]
      rw [s]; exact ⟨by simp [add_mul, sub_mul, mul_assoc, qi], by simp [mul_add, sub_mul, mul_sub, ← mul_assoc, qi, this]⟩
  have r l : (p l).range = X l := qr l ▸ le_antisymm ((pq l).2 ▸ Op.range_mul_le) ((pq l).1 ▸ Op.range_mul_le)
  have idem l : p l * p l = p l := by nth_rw 2 [← (pq l).2]; rw [← mul_assoc, (pq l).1, (pq l).2]
  have pp {l m} (h : l ≤ m) : p m * p l = p l := (range_le_idem (idem m)).1 (by simpa only [r] using mono h)
  have pp' {l m} (h : l ≤ m) : p l * p m = p l := by
    induction m, h using Nat.le_induction with
    | base => exact idem l
    | succ m _ h => rw [s]; simp [mul_add, ← mul_assoc, mul_sub, h]
  have d l : e l = p (l + 1) - p l := by rw [s, add_sub_cancel_left]
  refine ⟨⟨n, e, ⟨fun l => ?_, fun l m ne => ?_⟩, fun {l} h => ?_, by rw [sum, r, last n le_rfl], by simpa only [sum, r] using keeps⟩, rfl,
    funext fun l => by simp only [Grading.step, sum, r]⟩
  · simp only [IsIdempotentElem, d, mul_sub, sub_mul, idem, pp l.le_succ, pp' l.le_succ, sub_self, sub_zero]
  · obtain h | h := ne.lt_or_gt
    · simp (disch := omega) only [d, mul_sub, sub_mul, pp', sub_self]
    · simp (disch := omega) only [d, mul_sub, sub_mul, pp, sub_self]
  · simp only [e, sub_mul, one_mul, (range_le_idem (a := q (l + 1)) (idem l)).1 (by rw [qr, r, last l h, last _ (by omega)]), sub_self]

end FormsAsCovers.Tuples
