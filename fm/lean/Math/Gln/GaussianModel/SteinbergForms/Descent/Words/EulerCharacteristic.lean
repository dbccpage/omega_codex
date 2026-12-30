import Gln.GaussianModel.SteinbergForms.Descent.Words.PairingSides
import Gln.GaussianModel.SteinbergForms.Descent.Words.WordGap
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Finset
variable {Ω : Lin} [Tensor Ω] {I Θ : Type} [Fintype I] [DecidableEq I] [Fintype Θ] {ι κ : Type*} {q : I → Ω.Map Unit Unit} {U : Finset I → Obj Ω}
  {F G : Set (List I)} {a : ℕ}
set_option linter.unusedSectionVars false

@[simp] theorem rank_empty : rank q U F ∅ = 0 := excess_eq_zero₂.2 (image_src_le (by simp))
@[simp] theorem empty_rank : rank q U ∅ F = 0 := excess_eq_zero₂.2 (image_src_le (by simp))

theorem rank_deg : rank q U (deg F (a + 1)) (deg F a) = rank q U (deg F (a + 1)) F :=
  (rank_mono .rfl fun _ => And.left).antisymm (rank_le (fun _ m _ _ _ => m) fun _ p _ m _ e => ⟨m, by have := p.2; omega⟩)

@[simp] theorem rank_zero : rank q U (deg F 0) F = 0 :=
  (exc_nonneg ..).antisymm' ((rank_le (fun _ m _ _ _ => m) fun _ p _ _ _ e => by have := p.2; omega).trans rank_empty.le)

theorem sum_homol (n) : ∑ a ∈ range (n + 1), (-1) ^ a * homol q U F a = ∑ a ∈ range (n + 1), (-1) ^ a * size U (deg F a) - (-1) ^ n * rank q U (deg F (n + 1)) F := by
  induction n with
  | zero => simp [homol]
  | succ n i => rw [sum_range_succ, i, sum_range_succ _ (n + 1), homol]; ring

theorem sum_rank_le (f : List I → List I) (m : ∀ u w, w.Sublist u → (f w).Sublist (f u)) (s : Finset (List I)) :
    ∑ t ∈ s, rank q U (deg {w ∈ F | f w = t} a) {w ∈ F | f w = t} ≤ rank q U (deg {w ∈ F | f w ∈ s} a) {w ∈ F | f w ∈ s} := by
  induction s using Finset.induction_on_max_value (List.length (α := I)) with
  | empty => exact exc_nonneg ..
  | insert t s n max i =>
    have := rank_union (q := q) (U := U) (a := a) (B := {w ∈ F | f w ∈ s}) (D := {w ∈ F | f w = t}) (le_of_eq_of_le (excess_eq_zero₂.2 (image_src_le (by
      rintro u x w ⟨-, rfl⟩ r; exact n ((m u w r).eq_of_length_le (max _ x.1.2) ▸ x.1.2)))) (exc_nonneg ..))
    rw [Set.eq_empty_of_forall_notMem (s := {w ∈ F | f w ∈ s} ∩ {w ∈ F | f w = t}) fun w x => n (x.2.2 ▸ x.1.2), rank_empty, ← Set.sep_or] at this
    simp only [sum_insert n, mem_insert, or_comm (a := _ = t)]; linarith

theorem words_tail {S : Set I} {j : I} {t l : List I} (n : (j :: l).Nodup) (r : t.Sublist l) (o : ∀ k ∈ l, k ∉ S) :
    words S (j :: t) [] = {w ∈ words S [j] l | w.filter (· ∈ l) = t} := by
  have e {m t : List I} (p : ∀ k ∈ m, k ∈ S) (r : t.Sublist l) : (m ++ j :: t).filter (· ∈ l) = t := by
    rw [List.append_cons, List.filter_append, List.filter_eq_nil_iff.2 (by clear * - p o n; grind), List.filter_eq_self.2 fun k m => by simp [r.subset m]]; rfl
  simp only [words, List.append_nil]; ext w; constructor
  · rintro ⟨⟨d, w, ⟨m, p, s⟩, rfl⟩, c⟩
    exact ⟨⟨⟨d, w, ⟨m, p, s.trans ((r.cons_cons j).append_left m)⟩, rfl⟩, by simpa using c List.mem_cons_self⟩, (e p r ▸ s.filter _).eq_of_length_le
      ((n.of_cons.sublist r).subperm fun k m => List.mem_filter.2 ⟨c (.tail _ m), by simp [r.subset m]⟩).length_le⟩
  rintro ⟨⟨⟨d, w, ⟨m, p, s⟩, rfl⟩, c⟩, rfl⟩
  refine ⟨⟨d, w, ⟨m, p, ?_⟩, rfl⟩, List.cons_subset.2 ⟨c List.mem_cons_self, List.filter_sublist.subset⟩⟩
  rw [← List.append_assoc] at s
  obtain ⟨x, y, rfl, a, b⟩ := List.sublist_append_iff.1 s
  rw [List.append_cons, List.filter_append, (List.filter_eq_self (l := y)).2 fun k m => by simp [b.subset m]]; exact a.append (by simp)

theorem sum_tails {S : Set I} {j : I} {l : List I} {t : Θ → List I} (n : (j :: l).Nodup) (o : ∀ k ∈ l, k ∉ S) (i : t.Injective)
    (r : Set.range t = {t | t.Sublist l}) (q) (U : Finset I → Obj Ω) (a) :
    ∑ θ, size U (deg (words S (j :: t θ) []) a) = size U (deg (words S [j] l) a) ∧
      ∑ θ, rank q U (deg (words S (j :: t θ) []) a) (words S (j :: t θ) []) ≤ rank q U (deg (words S [j] l) a) (words S [j] l) := by
  simp only [fun θ => words_tail n (r.le ⟨θ, rfl⟩) o]
  refine ⟨?_, ((sum_map _ ⟨t, i⟩ _).ge.trans (sum_rank_le _ (fun _ _ r => r.filter _) _)).trans (rank_mono (fun _ => And.imp_left And.left) fun _ => And.left)⟩
  simp only [size_eq, sum_filter]; rw [sum_comm]; refine sum_congr rfl fun w _ => ?_
  by_cases m : w.1 ∈ words S [j] l; swap
  · simp [deg, m]
  obtain ⟨θ, e⟩ := (Set.ext_iff.1 r (w.1.filter (· ∈ l))).2 (by
    obtain ⟨-, v, ⟨m, p, s⟩, e⟩ := m.1
    have := s.filter (· ∈ l)
    rw [← List.append_assoc, List.filter_append, (List.filter_eq_nil_iff (l := m ++ _)).2 (by clear * - p o n; grind)] at this
    exact e ▸ this.trans List.filter_sublist)
  rw [sum_eq_single θ] <;> simp +contextual [deg, m, ← e, i.eq_iff, eq_comm (a := θ)]

theorem Bounded.mul {f g : ι → ℝ} (a : Bounded f) (b : Bounded g) : Bounded fun i => f i * g i := by simpa [Bounded] using Small.mul a b fun _ => abs_nonneg _
theorem Bounded.add {f g : ι → ℝ} (a : Bounded f) (b : Bounded g) : Bounded fun i => f i + g i := (Small.add a b).mono fun _ => abs_add_le ..
theorem bounded_const (c : ℝ) : Bounded fun _ : ι => c := ⟨|c|, by simp⟩

theorem Bounded.pow {f : ι → ℝ} (a : Bounded f) (n) : Bounded fun i => f i ^ (n : ℕ) := by
  induction n with
  | zero => simpa using bounded_const 1
  | succ n i => exact i.mul a

theorem exists_inverse {d : ℕ} {P : ℕ → ι → ℝ} {u : κ → ι → ℝ} {f g : κ → ι → ℕ → ℝ} (b : ∀ o, Bounded (P o))
    (h : ∀ r, ∀ a ≤ d, Near (u r) (g r · a) fun i => ∑ o ∈ range (d + 1), P o i * (fwdDiff 1)^[o] (f r i) a)
    (z : ∀ r o, d < o → o ≤ 2 * d → Near (u r) (fun i => (fwdDiff 1)^[o] (f r i) 0) fun _ => 0) :
    ∃ c : Fin (d + 1) → ι → ℝ, (∀ a, Bounded (c a)) ∧ ∀ r, Near (u r) (fun i => P 0 i ^ (d + 1) * f r i 0) fun i => ∑ a, c a i * g r i a := by
  let R (k : κ → ι → ℝ) := ∃ c : Fin (d + 1) → ι → ℝ, (∀ a, Bounded (c a)) ∧ ∀ r, Near (u r) (k r) fun i => ∑ a, c a i * g r i a
  have zero {k : κ → ι → ℝ} (h : ∀ r, Near (u r) (k r) fun _ => 0) : R k := ⟨fun _ _ => 0, fun _ => bounded_const 0, by simpa using h⟩
  have sub {k l m : κ → ι → ℝ} {p : ι → ℝ} : R k → R l → Bounded p → (∀ r i, m r i = k r i - p i * l r i) → R m := fun ⟨c, a, x⟩ ⟨c', a', y⟩ b e =>
    ⟨fun a i => c a i + -1 * (p i * c' a i), fun n => (a n).add ((bounded_const _).mul (b.mul (a' n))), fun r => ((x r).sub ((y r).bounded_mul b)).congr fun i => by
      simp [e, add_mul, sum_add_distrib, mul_sum, mul_assoc, sub_eq_add_neg]⟩
  have one (k) : ∀ a, a + k ≤ d → R fun r i => ∑ o ∈ range (d + 1), P o i * (fwdDiff 1)^[o + k] (f r i) a := by
    induction k with
    | zero => exact fun a l => ⟨fun b _ => if b = ⟨a, by omega⟩ then 1 else 0, fun _ => bounded_const _, fun r => by simpa using (h r a l).symm⟩
    | succ k ih =>
      exact fun a l => sub (ih (a + 1) (by omega)) (ih a (by omega)) (bounded_const 1) fun r i => by
        simp only [← add_assoc, Function.iterate_succ_apply', fwdDiff, mul_sub, sum_sub_distrib, one_mul]
  have two (n) : ∀ k, d < k + n → k ≤ 2 * d → R fun r i => P 0 i ^ n * (fwdDiff 1)^[k] (f r i) 0 := by
    induction n with
    | zero => exact fun k x y => zero fun r => by simpa using z r k x y
    | succ n ih =>
      intro k x y
      obtain l | l := lt_or_ge d k
      · exact zero fun r => by simpa using (z r k l y).bounded_mul ((b 0).pow _)
      have (m) (le : m ≤ d) : R fun r i => -∑ o ∈ range m, P (o + 1) i * (P 0 i ^ n * (fwdDiff 1)^[o + 1 + k] (f r i) 0) := by
        induction m with
        | zero => exact zero fun _ => .of_eq (by simp)
        | succ m i => exact sub (i (by omega)) (ih (m + 1 + k) (by omega) (by omega)) (b (m + 1)) fun _ _ => by rw [sum_range_succ]; ring
      refine sub (this d le_rfl) (one k 0 (by omega)) ((bounded_const (-1)).mul ((b 0).pow n)) fun r i => ?_
      simp only [mul_left_comm _ (P 0 i ^ n), ← mul_sum, sum_range_succ', zero_add]; ring
  exact two (d + 1) 0 (by omega) (by omega)

end SteinbergForms.ModuleWords
