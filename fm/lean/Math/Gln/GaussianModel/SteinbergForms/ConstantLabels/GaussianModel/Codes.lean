import Gln.GaussianModel.Ramanujan.Gaussian.Complement

noncomputable section

namespace SteinbergForms.Labels

open RamanujanBound RamanujanBound.Entropy Real Finset Filter Topology Function
open scoped BigOperators

variable {X α β κ : Type} [Fintype X] [Nonempty X]

theorem tendsto_prob_sum_nonneg {f : X → ℝ} (h : 𝔼 x, f x < 0) : Tendsto (fun c => pr fun x : Fin c → X => 0 ≤ ∑ i, f (x i)) atTop (𝓝 0) := by
  have d : HasDerivAt (fun t => 𝔼 x, exp (t * f x)) (𝔼 x, f x) 0 := by
    simp only [expect_eq_sum_div_card]
    exact (HasDerivAt.fun_sum fun x _ => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f x)).exp).div_const _
  obtain ⟨t, l, pos : 0 < t⟩ := ((d.tendsto_slope_zero_right.eventually_lt_const h).and self_mem_nhdsWithin).exists
  have l : 𝔼 x, exp (t * f x) < 1 := by simpa using neg_of_mul_neg_right l (inv_pos.2 pos).le
  refine squeeze_zero (fun _ => probability_nonneg _) (fun c => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (expect_nonneg fun _ _ => (exp_pos _).le) l)
  rw [expect_pow, Fintype.piFinset_univ, probability_eq_expect]
  refine expect_le_expect fun x _ => ?_
  rw [← exp_sum, ← mul_sum]; split_ifs with k
  exacts [one_le_exp (mul_nonneg pos.le k), (exp_pos _).le]

def Unlikely (k : X → α) (k' : X → β) (N : ℝ) (x : X) : Prop := N * pr (fun y => k y = k x ∧ k' y = k' x) < pr (k · = k x)

theorem tendsto_unlikely (k : X → α) (k' : X → β) {r : ℝ} (h : given k' k < r) {N : ℕ → ℝ} (large : ∀ c : ℕ, 2 ^ (c * r) ≤ N c) :
    Tendsto (fun c => pr (Unlikely (fun (x : Fin c → X) i => k (x i)) (fun x i => k' (x i)) (N c))) atTop (𝓝 0) := by
  rw [given_eq_expect, ← sub_neg, ← Fintype.expect_const (ι := X) r, ← expect_sub_distrib] at h
  refine squeeze_zero (fun _ => probability_nonneg _) (fun c => probability_mono fun x u => ?_) (tendsto_prob_sum_nonneg h)
  have p (i) : 0 < pr fun y => k' y = k' (x i) ∧ k y = k (x i) := probability_pos (x i) ⟨rfl, rfl⟩
  have q (i) : 0 < pr (k · = k (x i)) := probability_pos (x i) rfl
  simp only [Unlikely, funext_iff, ← forall_and, and_comm (a := k _ = _)] at u
  rw [probability_pi_eq_prod fun i y => k' y = k' (x i) ∧ k y = k (x i), probability_pi_eq_prod fun i y => k y = k (x i)] at u
  rw [sum_sub_distrib, sub_nonneg, ← logb_prod _ _ fun i _ => (div_pos (q i) (p i)).ne',
    le_logb_iff_rpow_le one_lt_two (prod_pos fun i _ => div_pos (q i) (p i)), prod_div_distrib]
  simpa using (large c).trans ((le_div_iff₀ (prod_pos fun i _ => p i)).2 u.le)

omit [Nonempty X] in
theorem exists_code (k : X → α) (k' : X → β) (B : Type) [Fintype B] [Nonempty B] : ∃ d : X → B, ∀ x y,
    ¬Unlikely k k' (Fintype.card B) x → ¬Unlikely k k' (Fintype.card B) y → k x = k y → (d x = d y ↔ k' x = k' y) := by
  classical
  let T (v) := image k' {x | k x = v ∧ ¬Unlikely k k' (Fintype.card B) x}
  have few (x) : #(T (k x)) ≤ Fintype.card B := by
    refine Nat.cast_le.1 (le_of_mul_le_mul_right ?_ (probability_pos (E := (k · = k x)) x rfl))
    conv_rhs => rw [← sum_probability_fibre (k := k') (s := univ.image k') (by simp), mul_sum]
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ ?_).trans (sum_le_sum_of_subset_of_nonneg (image_subset_image (subset_univ _))
      fun _ _ _ => mul_nonneg (by simp) (probability_nonneg _))
    simp only [T, forall_mem_image, mem_filter_univ, Unlikely, not_lt]
    exact fun y h => by simpa only [h.1, and_comm] using h.2
  have this (v : α) : ∃ f : β → B, ∀ x, k x = v → Set.InjOn f (T v) := by
    by_cases h : ∃ x, k x = v; swap; · exact ⟨Classical.arbitrary _, fun x e => (h ⟨x, e⟩).elim⟩
    obtain ⟨x, rfl⟩ := h
    obtain ⟨f, -, i⟩ := (T (k x)).finite_toSet.exists_injOn_of_encard_le (t := (.univ : Set B)) (by simpa using few x)
    exact ⟨f, fun _ _ => i⟩
  choose f inj using this
  refine ⟨fun x => f (k x) (k' x), fun x y a b e => ?_⟩
  simp only [e]
  exact (inj _ y rfl).eq_iff (mem_image_of_mem _ (by simp [e, a])) (mem_image_of_mem _ (by simp [b]))

variable {G : Type} [Fintype G] [AddCommGroup G] [Fintype κ] (card : Fintype.card X = Fintype.card G) {D : X → G} {extra : X → κ} {bad : X → Prop}
  (inj : ∀ x y, ¬bad x → ¬bad y → D x = D y → extra x = extra y → x = y) {ε : ℝ} (pos : 0 < ε)

theorem exists_shift [DecidableEq G] (U V : Finset G) : ∃ t, #U * #V ≤ Fintype.card G * #{a ∈ U | a + t ∈ V} := by
  have : ∑ t, #{a ∈ U | a + t ∈ V} = #U * #V := by
    simp only [card_filter]; rw [sum_comm]
    exact sum_const_nat fun a _ => (Equiv.sum_comp (.addLeft a) fun t => if t ∈ V then 1 else 0).trans (by simp)
  simpa using exists_le_of_sum_le (s := univ) (f := fun _ => #U * #V) (g := fun t => Fintype.card G * #{a ∈ U | a + t ∈ V}) univ_nonempty
    (by simp [← mul_sum, this])

include card inj pos

theorem exists_shifts {n : ℕ} (many : Fintype.card κ < n * ε ^ 2) :
    ∃ (γ : X ≃ G) (s : Finset G), #s ≤ n ∧ pr (fun x => ¬bad x ∧ γ x - D x ∉ s) ≤ ε := by
  classical
  have N : (0 : ℝ) < Fintype.card X := by simpa using Fintype.card_pos
  have (j : ℕ) : ∃ (W : Finset X) (s : Finset G) (φ : X → G), Set.InjOn φ W ∧ (∀ x ∈ W, φ x - D x ∈ s) ∧ #s ≤ j ∧
      (ε * Fintype.card X < #{x | ¬bad x ∧ x ∉ W} → j * ε ^ 2 * Fintype.card X ≤ Fintype.card κ * #W) := by
    induction j with
    | zero => exact ⟨∅, ∅, D, by simp⟩
    | succ j ih =>
      obtain ⟨W, s, φ, i, shift, few, big⟩ := ih
      set U : Finset X := {x | ¬bad x ∧ x ∉ W}
      by_cases l : ε * Fintype.card X < #U; swap; · exact ⟨W, s, φ, i, shift, by omega, fun h => (l h).elim⟩
      obtain ⟨t, ht⟩ := exists_shift (U.image D) (W.image φ)ᶜ
      obtain ⟨Y, sub, i', e⟩ := exists_subset_injOn_image_eq_of_surjOn (f := D) U {a ∈ U.image D | a + t ∈ (W.image φ)ᶜ}
        fun a m => by simpa only [mem_image, Set.mem_image, mem_coe] using (mem_filter.1 m).1
      have out {x} (m : x ∈ Y) : x ∉ W := (mem_filter.1 (sub m)).2.2
      have new {x} (m : x ∈ Y) : D x + t ∉ W.image φ := by have := mem_image_of_mem D m; rw [e, mem_filter, mem_compl] at this; exact this.2
      refine ⟨W ∪ Y, insert t s, fun x => if x ∈ W then φ x else D x + t, fun x a y b => ?_, fun x m => ?_, (card_insert_le ..).trans (by omega), fun _ => ?_⟩
      · have := @i x; have := @i' x; have := @new x; have := @new y
        simp only [coe_union, Set.mem_union, mem_coe, mem_image] at *; grind
      · dsimp only; split_ifs with w <;> simp [shift, w]
      have a : #U ≤ #(U.image D) * Fintype.card κ := (card_le_card_of_injOn (t := U.image D ×ˢ univ) (fun x => (D x, extra x))
        (fun x m => mk_mem_product (mem_image_of_mem _ m) (mem_univ _))
        fun x a y b e => inj x y (mem_filter.1 a).2.1 (mem_filter.1 b).2.1 congr(($e).1) congr(($e).2)).trans_eq (card_product ..)
      have b : #U ≤ #(W.image φ)ᶜ := by
        rw [card_compl, card_image_of_injOn i, ← card, ← card_compl]; exact card_le_card fun x m => mem_compl.2 (mem_filter.1 m).2.2
      rw [← e, card_image_of_injOn i', ← card] at ht
      have : (#U * #U : ℝ) ≤ Fintype.card κ * (Fintype.card X * #Y) := by norm_cast; grw [← ht]; nlinarith [Nat.mul_le_mul a b]
      have : ε ^ 2 * Fintype.card X ≤ Fintype.card κ * #Y := le_of_mul_le_mul_left (by nlinarith [mul_self_le_mul_self (by positivity) l.le]) N
      rw [card_union_of_disjoint (disjoint_right.2 @out)]; push_cast; linarith [big l]
  obtain ⟨W, s, φ, i, shift, few, big⟩ := this n
  obtain ⟨γ, e⟩ := exists_equiv_extend_of_card_eq (t := univ) card (subset_univ _) i
  refine ⟨γ.trans (.subtypeUnivEquiv mem_univ), s, few, (probability_mono (F := fun x => ¬bad x ∧ x ∉ W) fun x h => ⟨h.1, fun m => h.2 (by simpa [e x m] using shift x m)⟩).trans ?_⟩
  rw [probability_eq_card_div, div_le_iff₀ N, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact not_lt.1 fun h => (mul_lt_mul_of_pos_right many N).not_ge ((big h).trans (by gcongr; exact card_le_univ W))

theorem exists_repair {m : ℕ} (many : 1 < m * ε ^ 2) (rare : pr bad ≤ ε) : ∃ γ : X ≃ G, ∀ {α β : Type} [AddCommGroup α] (r : G →+ α) (k : X → β),
    (∀ x y, ¬bad x → ¬bad y → extra x = extra y → (r (D x) = r (D y) ↔ k x = k y)) →
      gap (fun x => r (γ x)) k ≤ 2 * (2 * logb 2 (Fintype.card κ) + logb 2 (m + 1) + 3 * √(ε + ε) + (ε + ε) * logb 2 (Fintype.card X)) := by
  classical
  have := ‹Nonempty X›.map extra
  have K : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨γ, s, few, small⟩ := exists_shifts card inj pos (n := Fintype.card κ * m) (by push_cast; nlinarith)
  let c (x) := (extra x, if γ x - D x ∈ s then γ x - D x else 0)
  have carry : ent c ≤ 2 * logb 2 (Fintype.card κ) + logb 2 (m + 1) := by
    refine (ent_le_of_mem (s := univ ×ˢ insert 0 s) fun x => by simp only [c]; split_ifs <;> simp [*]).trans ?_
    rw [two_mul, ← logb_mul, ← logb_mul, card_product, card_univ] <;> try positivity
    refine logb_le_logb_of_le one_lt_two (by have := (insert_nonempty 0 s).card_pos; positivity) ?_
    grw [card_insert_le, few]; push_cast; nlinarith
  have key {α β : Type} (k : X → α) (k' : X → β) (h : ∀ x y, ¬bad x → ¬bad y → extra x = extra y → γ x - D x = γ y - D y → k' x = k' y → k x = k y) :
      given k k' ≤ 3 * √(ε + ε) + (ε + ε) * logb 2 (Fintype.card X) + ent c := by
    refine (given_le_add_given k k' c).trans (add_le_add (given_le_of_rare _ (Nat.one_le_cast.2 Fintype.card_pos)
      ((probability_or_le ..).trans (add_le_add rare small)) (fun x y a b e => ?_) fun _ => ⟨univ.image k, Nat.cast_le.2 card_image_le, by simp⟩) (given_le_ent ..))
    push Not at a b
    simp only [c, a.2 a.1, b.2 b.1, ↓reduceIte, Prod.mk.injEq] at e
    exact h x y a.1 b.1 e.1.1 e.1.2 e.2
  refine ⟨γ, fun r k h => ?_⟩
  have e {x y} (e : γ x - D x = γ y - D y) : r (γ x) = r (γ y) ↔ r (D x) = r (D y) := by
    rw [← sub_eq_zero, ← map_sub, sub_eq_sub_iff_sub_eq_sub.1 e, map_sub, sub_eq_zero]
  unfold gap
  linarith [key (fun x => r (γ x)) k fun x y a b c d => ((e d).trans (h x y a b c)).2, key k (fun x => r (γ x)) fun x y a b c d => ((e d).trans (h x y a b c)).1]

end SteinbergForms.Labels
