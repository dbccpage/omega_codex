import Gln.GaussianModel.Ramanujan.Gaussian.Entropy.Probability

noncomputable section
namespace RamanujanBound.Entropy
open Function Real
open scoped BigOperators

variable {Ω Ω' α β κ μ ι : Type*} [Fintype Ω] [Fintype Ω'] {A : ι → Type*} (k : Ω → α) (k' : Ω → β) (c : Ω → κ) (c' : Ω → μ)

theorem ent_nonneg : 0 ≤ ent k := Finset.expect_nonneg fun _ _ => neg_nonneg.2 (logb_nonpos one_lt_two (probability_nonneg _) (probability_le_one _))
@[simp] theorem ent_const (a : α) : ent (fun _ : Ω => a) = 0 := by cases isEmpty_or_nonempty Ω <;> simp [ent]
theorem ent_comm : ent (fun x => (k x, k' x)) = ent fun x => (k' x, k x) := ent_congr (by simp [and_comm])
theorem ent_pair : ent (fun x => (k x, k' x)) = given k k' + ent k' := by simp [given]
@[simp] theorem given_self : given k k = 0 := sub_eq_zero.2 (ent_congr (by simp))
@[simp] theorem given_const (b : β) : given k (fun _ => b) = ent k := by rw [given, ent_const, sub_zero]; exact ent_congr (by simp)

theorem given_swap : given k k' = given k' k + ent k - ent k' := by simp [given, ent_comm k]

theorem given_pair : given (fun x => (k x, k' x)) c = given k (fun x => (k' x, c x)) + given k' c := by
  simp only [given, sub_add_sub_cancel, sub_left_inj]; exact ent_congr (by simp [and_assoc])

theorem given_eq_expect : given k k' = 𝔼 x, logb 2 (pr (k' · = k' x) / pr fun y => k y = k x ∧ k' y = k' x) := by
  rw [given, ent, ent, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [logb_div (probability_pos x (by rfl)).ne' (probability_pos x (by simp)).ne']; simp [neg_add_eq_sub]

section
variable {k k' c c'} {N : ℝ}

theorem expect_ratio_le [Nonempty Ω] {w : α → β → ℝ} (p : ∀ a b, 0 ≤ w a b)
    (h : ∀ x, ∃ s : Finset α, ∑ a ∈ s, w a (k' x) ≤ N ∧ ∀ y, k' y = k' x → k y ∈ s) :
    𝔼 x, w (k x) (k' x) * (pr (k' · = k' x) / pr fun y => k y = k x ∧ k' y = k' x) ≤ N := by
  classical
  simp only [mul_div_left_comm (w _ _), probability_mul_eq_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  obtain ⟨s, l, m⟩ := h x
  refine le_trans ?_ ((sum_probability_mul_eq_expect m fun a => w a (k' x) / pr fun y => k y = a ∧ k' y = k' x).ge.trans (.trans (Finset.sum_le_sum fun a _ => ?_) l))
  · exact Finset.expect_le_expect fun y _ => by by_cases e : k' y = k' x <;> simp [e, eq_comm (a := k' x)]
  · rw [mul_div_left_comm]; exact mul_le_of_le_one_right (p ..) (div_self_le_one _)

theorem given_le_of_weights [Nonempty Ω] (w : α → β → ℝ) (p : ∀ a b, 0 ≤ w a b) (q : ∀ x, 0 < w (k x) (k' x))
    (h : ∀ x, ∃ s : Finset α, ∑ a ∈ s, w a (k' x) ≤ N ∧ ∀ y, k' y = k' x → k y ∈ s) : given k k' + 𝔼 x, logb 2 (w (k x) (k' x)) ≤ logb 2 N := by
  have r x : 0 < pr (k' · = k' x) / pr fun y => k y = k x ∧ k' y = k' x := div_pos (probability_pos x rfl) (probability_pos x ⟨rfl, rfl⟩)
  have jensen {f : Ω → ℝ} (p : ∀ x, 0 < f x) (l : 𝔼 x, f x ≤ N) : 𝔼 x, logb 2 (f x) ≤ logb 2 N := by
    have n := (Finset.expect_pos (fun x _ => p x) Finset.univ_nonempty).trans_le l
    have := Finset.expect_le_expect (s := .univ) fun x _ => log_le_sub_one_of_pos (div_pos (p x) n)
    simp only [log_div (p _).ne' n.ne', Finset.expect_sub_distrib, ← Finset.expect_div, Fintype.expect_const, logb] at this ⊢
    gcongr ?_ / _; linarith [(div_le_one n).2 l]
  simpa only [logb_mul (q _).ne' (r _).ne', Finset.expect_add_distrib, given_eq_expect, add_comm] using
    jensen (fun x => mul_pos (q x) (r x)) (expect_ratio_le p h)

theorem ent_mono (h : k.FactorsThrough k') : ent k ≤ ent k' :=
  Finset.expect_le_expect fun x _ => neg_le_neg (logb_le_logb_of_le one_lt_two (probability_pos x rfl) (probability_mono fun _ e => h e))

theorem ent_of_injective (h : Injective k) : ent k = logb 2 (Fintype.card Ω) := (ent_congr fun _ _ => h.eq_iff).trans ent_id

theorem given_eq_zero : given k k' = 0 ↔ k.FactorsThrough k' := by
  rw [given, sub_eq_zero]
  refine ⟨fun h x y e => by_contra fun n => h.not_gt ?_, fun h => ent_congr fun x y => by simpa using @h x y⟩
  exact Finset.expect_lt_expect (fun x _ => neg_le_neg (logb_le_logb_of_le one_lt_two (probability_pos x rfl) (probability_mono (by simp))))
    ⟨y, by simp, neg_lt_neg (logb_lt_logb one_lt_two (probability_pos y rfl) (probability_lt_probability (by simp) x (by simp [n]) e))⟩

theorem given_of_factors (h : k'.FactorsThrough k) : given k k' = ent k - ent k' := sub_left_inj.2 (ent_congr fun x y => by simpa using @h x y)

theorem given_congr (e : ∀ x y, c x = c y → (k x = k y ↔ k' x = k' y)) (f : ∀ x y, c x = c y ↔ c' x = c' y) : given k c = given k' c' := by
  rw [given, given, ent_congr f, sub_left_inj]; exact ent_congr fun x y => by simpa [f] using e x y

theorem given_mono (e : ∀ x y, c x = c y → k' x = k' y → k x = k y) (f : c'.FactorsThrough c) : given k c ≤ given k' c' := by
  classical
  cases isEmpty_or_nonempty Ω; · simp [given, ent]
  have a : given k c ≤ given k' c := sub_le_sub_right (ent_mono fun x y h => by simp_all [e x y]) _
  have b : given k' c = given k' fun x => (c x, c' x) := given_congr (by simp) fun x y => by simpa using @f x y
  have g := given_le_of_weights (k := k') (k' := fun x => (c x, c' x)) (N := 1) (fun a b => pr (fun y => k' y = a ∧ c' y = b.2) / pr (c' · = b.2))
    (fun _ _ => div_nonneg (probability_nonneg _) (probability_nonneg _)) (fun x => div_pos (probability_pos x ⟨rfl, rfl⟩) (probability_pos x rfl))
    fun x => ⟨Finset.univ.image k', by rw [← Finset.sum_div, sum_probability_fibre (by simp)]; exact div_self_le_one _, by simp⟩
  simp only [← inv_div (pr (c' · = _)), logb_inv, Finset.expect_neg_distrib, ← given_eq_expect, logb_one] at g
  linarith
end

theorem given_nonneg : 0 ≤ given k k' := sub_nonneg.2 (ent_mono fun _ _ => congrArg Prod.snd)
theorem given_le_ent : given k k' ≤ ent k := (given_mono (by simp) fun _ _ _ => rfl).trans (given_const k ()).le
theorem ent_pair_le : ent (fun x => (k x, k' x)) ≤ ent k + ent k' := by grw [ent_pair, given_le_ent]
theorem ent_le_add : ent k ≤ given k k' + ent k' := ent_pair k k' ▸ ent_mono fun _ _ => congrArg Prod.fst
theorem given_id : given id k = logb 2 (Fintype.card Ω) - ent k := by rw [given_of_factors (injective_id.factorsThrough k), ent_id]

theorem given_pair_le : given (fun x => (k x, k' x)) c ≤ given k c + given k' c := by
  rw [given_pair]; gcongr; exact given_mono (by simp) fun _ _ => congrArg Prod.snd

theorem given_pair_pair_le : given (fun x => (k x, k' x)) (fun x => (c x, c' x)) ≤ given k c + given k' c' :=
  (given_pair_le ..).trans (add_le_add (given_mono (by simp) fun _ _ => congrArg Prod.fst) (given_mono (by simp) fun _ _ => congrArg Prod.snd))

theorem given_triangle : given k c ≤ given k k' + given k' c := by
  refine (given_mono (k' := fun x => (k x, k' x)) (c' := c) (by simp +contextual) fun _ _ => id).trans ?_
  rw [given_pair]; gcongr; exact given_mono (by simp) fun _ _ => congrArg Prod.fst

theorem given_pi_le [Fintype ι] (k : Ω → ∀ i, A i) (c : Ω → κ) : given k c ≤ ∑ i, given (k · i) c := by
  classical
  suffices ∀ s : Finset ι, given (fun x => s.restrict (k x)) c ≤ ∑ i ∈ s, given (k · i) c from
    (given_mono (by simp [funext_iff]) fun _ _ => id).trans (this _)
  intro s
  induction s using Finset.induction with
  | empty => exact (given_eq_zero.2 fun _ _ _ => Subsingleton.elim ..).le
  | insert i s n ih => grw [Finset.sum_insert n, ← ih, ← given_pair_le]; exact given_mono (by simp +contextual [funext_iff]) fun _ _ => id

theorem ent_pi_le [Fintype ι] (k : Ω → ∀ i, A i) : ent k ≤ ∑ i, ent (k · i) := by simpa using given_pi_le k fun _ => ()

theorem info_eq : info k k' = ent k + ent k' - ent fun x => (k x, k' x) := by rw [info, given]; ring
theorem info_comm : info k k' = info k' k := by rw [info_eq, info_eq, ent_comm, add_comm]
theorem info_nonneg : 0 ≤ info k k' := sub_nonneg.2 (given_le_ent ..)
theorem info_le_add : info k c ≤ info k' c + given k k' := by rw [info_comm, info_comm k', info, info]; linarith [given_triangle c k k']

theorem gap_comm : gap k k' = gap k' k := add_comm ..
theorem given_le_gap : given k k' ≤ gap k k' := le_add_of_nonneg_right (given_nonneg ..)
theorem gap_nonneg : 0 ≤ gap k k' := (given_nonneg ..).trans (given_le_gap ..)
theorem gap_triangle : gap k c ≤ gap k k' + gap k' c := by unfold gap; linarith [given_triangle k k' c, given_triangle c k' k]

theorem gap_pair_le : gap (fun x => (k x, k' x)) (fun x => (c x, c' x)) ≤ gap k c + gap k' c' := by
  unfold gap; linarith [given_pair_pair_le k k' c c', given_pair_pair_le c c' k k']

theorem gap_pi_le [Fintype ι] {B : ι → Type*} (k : Ω → ∀ i, A i) (k' : Ω → ∀ i, B i) : gap k k' ≤ ∑ i, gap (k · i) (k' · i) := by
  unfold gap
  grw [given_pi_le k, given_pi_le k', Finset.sum_add_distrib]
  gcongr with i _ i <;> exact given_mono (by simp) fun _ _ e => congrFun e i

theorem abs_ent_sub_le : |ent k - ent k'| ≤ gap k k' := by
  rw [abs_le, gap]; constructor <;> linarith [given_swap k k', given_nonneg k k', given_nonneg k' k]

theorem abs_given_sub_le : |given k c - given k' c'| ≤ gap k k' + gap c c' := by
  rw [abs_le, gap, gap]; constructor
  · linarith [given_triangle k' k c', given_triangle k c c', given_nonneg k k', given_nonneg c' c]
  · linarith [given_triangle k k' c, given_triangle k' c' c, given_nonneg k' k, given_nonneg c c']

variable {k k' c c'}

theorem info_mono (e : k.FactorsThrough k') (f : c.FactorsThrough c') : info k c ≤ info k' c' := by
  linarith [info_le_add k k' c, info_le_add c c' k', given_eq_zero.2 e, given_eq_zero.2 f, info_comm c k', info_comm c' k']

theorem ent_le_info (h : c.FactorsThrough k) (h' : c.FactorsThrough k') : ent c ≤ info k k' := le_trans (by simp [info]) (info_mono h h')

theorem info_eq_zero : info k k' = 0 ↔ ∀ a b, pr (fun x => k x = a ∧ k' x = b) = pr (k · = a) * pr (k' · = b) := by
  classical
  cases isEmpty_or_nonempty Ω; · simp [info_eq, ent, pr]
  have p x : 0 < pr (k · = k x) := probability_pos x rfl
  have q x : 0 < pr fun y => k y = k x ∧ k' y = k' x := probability_pos x ⟨rfl, rfl⟩
  have r x := div_pos (probability_pos (E := (k' · = k' x)) x rfl) (q x)
  let f x := pr (k · = k x) * (pr (k' · = k' x) / pr fun y => k y = k x ∧ k' y = k' x)
  have one x : f x = 1 ↔ pr (fun y => k y = k x ∧ k' y = k' x) = pr (k · = k x) * pr (k' · = k' x) := by
    simp only [f]; rw [← mul_div_assoc, div_eq_one_iff_eq (q x).ne', eq_comm]
  have e : info k k' = -𝔼 x, logb 2 (f x) := by
    simp only [f, logb_mul (p _).ne' (r _).ne', Finset.expect_add_distrib, info, given_eq_expect, ent, Finset.expect_neg_distrib]; ring
  refine ⟨fun h a b => ?_, fun h => by simp [e, fun x => (one x).2 (h ..)]⟩
  have z : 𝔼 x, log (f x) = 0 := by
    simpa only [e, logb, ← Finset.expect_div, neg_eq_zero, div_eq_zero_iff, (log_pos one_lt_two).ne', or_false] using h
  have l : 𝔼 x, f x ≤ 1 := expect_ratio_le (w := fun a _ => pr (k · = a)) (fun _ _ => probability_nonneg _) fun _ =>
    ⟨Finset.univ.image k, by simpa using (sum_probability_fibre (E := fun _ => True) (k := k) (s := Finset.univ.image k) (by simp)).le, by simp⟩
  have o x : f x = 1 := by_contra fun n => by
    have : 𝔼 x, log (f x) < 𝔼 x, (f x - 1) := Finset.expect_lt_expect (fun x _ => log_le_sub_one_of_pos (mul_pos (p x) (r x)))
      ⟨x, by simp, log_lt_sub_one_of_pos (mul_pos (p x) (r x)) n⟩
    rw [Finset.expect_sub_distrib, Fintype.expect_const] at this; linarith
  have le a : pr (fun x => k x = a ∧ k' x = b) ≤ pr (fun x => k x = a ∧ True) * pr (k' · = b) := by
    by_cases m : ∃ x, k x = a ∧ k' x = b
    · obtain ⟨x, rfl, rfl⟩ := m; simp [(one x).1 (o x)]
    · simp only [not_exists.1 m, probability_false]; exact mul_nonneg (probability_nonneg _) (probability_nonneg _)
  simpa using (Finset.sum_eq_sum_iff_of_le (s := insert a (Finset.univ.image k)) fun a _ => le a).1
    (by rw [← Finset.sum_mul, sum_probability_fibre (by simp), sum_probability_fibre (by simp)]; simp) a (by simp)

theorem Lens.given_rest [Nonempty Ω'] (l : Lens Ω Ω') (k : Ω → α) : given k l.rest = 𝔼 x, ent fun a => k (l.set a x) := by
  classical
  have e x : pr (fun y => k y = k x ∧ l.rest y = l.rest x) = pr (l.rest · = l.rest x) * pr fun a => k (l.set a x) = k x := by
    rw [l.probability_eq_expect_lens, probability_mul_eq_expect]
    refine Finset.expect_congr rfl fun y _ => ?_
    by_cases h : l.rest y = l.rest x
    · simp [h, show ∀ a, l.set a y = l.set a x from congrFun h]
    · simp [h]
  simp only [given_eq_expect, e, fun x => div_mul_cancel_left₀ (probability_pos (E := (l.rest · = l.rest x)) x rfl).ne', logb_inv]
  rw [l.expect_eq]; simp only [ent, set_set]

theorem Lens.info_rest (l : Lens Ω Ω') : info l.get l.rest = 0 := by
  cases isEmpty_or_nonempty Ω; · simp [info_eq, ent]
  have := Nonempty.map l.get ‹_›
  simp [info, l.given_rest, ← l.uniform.ent_eq fun a => a]

theorem info_fst_snd (k : Ω → α) (k' : Ω' → β) : info (fun x : Ω × Ω' => k x.1) (fun x => k' x.2) = 0 :=
  (info_nonneg ..).antisymm' <| .trans (info_mono (fun _ _ => congrArg k) fun _ _ e => congrArg k' (Lens.rest_fst_eq_iff.1 e)) Lens.fst.info_rest.le

theorem ent_pi [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (k : ∀ i, Ω i → A i) :
    ent (fun (x : ∀ i, Ω i) i => k i (x i)) = ∑ i, ent (k i) := by
  refine .trans ?_ (Finset.sum_congr rfl fun i _ => (Lens.apply (A := Ω) i).uniform _)
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.sum_neg_distrib, ← logb_prod _ _ fun i _ => (probability_pos (x i) (by rfl)).ne', ← probability_pi_eq_prod]; simp [funext_iff]

end RamanujanBound.Entropy
