import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

noncomputable section
namespace SteinbergRankThree.Gauss.ShearerInequality
open GaussianFoundations Maass Finset Filter

theorem le_sum {α σ G : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Fintype G] (X : σ → α) (R : α) (Q : G → σ → Prop) [DecidableRel Q]
    {s : Finset σ} {c : ℝ} (h : ∀ p ∈ s, c ≤ #{γ | Q γ p}) : c * exc (s.sup X) R ≤ ∑ γ, exc ({p ∈ s | Q γ p}.sup X) R := by
  classical
  induction s using Finset.induction with
  | empty => simp [exc]
  | insert p s n ih =>
    rw [forall_mem_insert] at h
    have := exc_nonneg (X p) (R ⊔ s.sup X)
    grw [sup_insert, Hulls.excess_sup_eq_add₅, mul_add, ih h.2, h.1, natCast_card_filter, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun γ _ => ?_
    rw [filter_insert]; split_ifs
    · rw [sup_insert, Hulls.excess_sup_eq_add₅, one_mul]; gcongr; exact filter_subset ..
    · simp

abbrev Good {n : ℕ} (q : ℕ) (k : Bool) (f : Fin n → Option Bool) : Prop := (∀ r, f r ≠ none) ∧ q ≤ #{r | f r = some k}

theorem card_bad_le {n m : ℕ} [NeZero m] (q k) (p : Fin m → Fin n → Option Bool) : #{v : Fin n → Fin m | ¬Good q k fun r => p (v r) r} ≤
    2 ^ q * (m ^ n * Real.exp (((2 ^ n * ∑ r, (#{b | p b r = none} : ℝ)) - (∑ r, (#{b | p b r = some k} : ℝ)) / 2) / m)) := by
  let w (x : Option Bool) : ℝ := (if x = some k then 2⁻¹ else 1) * if x = none then 2 ^ n else 1
  have := NeZero.pos m
  calc (_ : ℝ) ≤ ∑ v : Fin n → Fin m, 2 ^ q * ∏ r, w (p (v r) r) := by
        rw [natCast_card_filter]; gcongr with v
        simp only [w, prod_mul_distrib, ← prod_filter, prod_const]
        split_ifs with h
        · positivity
        rw [inv_pow, mul_left_comm, one_le_inv_mul₀ (by positivity), ← pow_mul, ← pow_add]
        refine pow_le_pow_right₀ one_le_two ?_
        obtain h | h := not_and_or.1 h
        · exact (card_le_univ _).trans (le_add_left (by simpa using Nat.le_mul_of_pos_right n (card_pos.2 (by simpa [Finset.Nonempty] using h))))
        · beta_reduce at h; omega
    _ ≤ 2 ^ q * ∏ r, m * Real.exp ((2 ^ n * #{b | p b r = none} - #{b | p b r = some k} / 2) / m) := by
        rw [← mul_sum, ← Fintype.prod_sum fun r b => w (p b r)]
        gcongr _ * ∏ r, ?_ with r
        grw [← Real.add_one_le_exp, mul_add, mul_div_cancel₀ _ (by positivity)]
        refine (sum_le_sum (g := fun b => 2 ^ n * (if p b r = none then 1 else 0) - (if p b r = some k then 1 else 0) / 2 + 1) fun b _ => by
          unfold w; split_ifs <;> simp_all; norm_num).trans ?_
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]; simp
    _ = _ := by simp [prod_mul_distrib, ← Real.exp_sum, ← sum_div, ← mul_sum]

theorem exists_shift {ε δ : ℝ} (e : 0 < ε) (d : 0 < δ) : ∃ q > 0, ∃ ε' > (0 : ℝ), ∀ (m) [NeZero m] (p : Fin m → Fin (6 * q) → Option Bool),
    (∀ r, #{b | p b r = none} ≤ ε' * m) →
      (1 - δ) * m ^ (6 * q) ≤ #{c : Fin (6 * q) → Fin m | ∃ k, #{b | ¬Good q k fun r => p (b + c r) r} ≤ ε * m} := by
  obtain ⟨q, q0, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 / Real.exp 1) (by positivity)
    ((div_lt_one (by positivity)).2 Real.exp_one_gt_two)).mul_const (Real.exp 1)).eventually_le_const (u := δ * ε) (by simp [e, d]))).exists
  refine ⟨q, q0, min 3⁻¹ (2 ^ (6 * q) * (6 * q))⁻¹, by positivity, fun m _ p h => ?_⟩
  have := NeZero.pos m
  replace h := sum_le_card_nsmul univ _ _ fun r _ => h r
  simp only [card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h
  obtain ⟨k, many⟩ : ∃ k, 2 * q * m ≤ ∑ r, (#{b | p b r = some k} : ℝ) := by
    have : ∑ x, ∑ r, (#{b | p b r = x} : ℝ) = 6 * q * m := by rw [sum_comm]; simp only [natCast_card_filter]; simp only [sum_comm (γ := Option Bool)]; simp
    grw [min_le_left] at h
    simp only [Fintype.sum_option, Fintype.sum_bool] at this
    by_contra! n; linarith [n true, n false]
  have bad : #{v : Fin (6 * q) → Fin m | ¬Good q k fun r => p (v r) r} ≤ δ * ε * m ^ (6 * q) := by
    grw [card_bad_le, h, min_le_right, ← many, ← small, show _ / (m : ℝ) = 1 - q by field_simp]
    simp [Real.exp_sub, div_pow]; exact le_of_eq (by ring)
  have : ε * m * (m ^ (6 * q) - #{c : Fin (6 * q) → Fin m | ∃ k, #{b | ¬Good q k fun r => p (b + c r) r} ≤ ε * m}) ≤ ε * m * (δ * m ^ (6 * q)) := calc
    _ = ∑ c : Fin (6 * q) → Fin m, ε * m * (1 - if ∃ k, #{b | ¬Good q k fun r => p (b + c r) r} ≤ ε * m then 1 else 0) := by
      rw [← mul_sum, sum_sub_distrib, ← natCast_card_filter]; simp
    _ ≤ ∑ c : Fin (6 * q) → Fin m, (#{b | ¬Good q k fun r => p (b + c r) r} : ℝ) := sum_le_sum fun c _ => by
      split_ifs with h; exacts [by simp, by linarith [not_le.1 (not_exists.1 h k)]]
    _ = ∑ b : Fin m, (#{v : Fin (6 * q) → Fin m | ¬Good q k fun r => p (v r) r} : ℝ) := by
      simp only [natCast_card_filter]; rw [sum_comm]
      exact sum_congr rfl fun b _ => Fintype.sum_equiv (.addLeft fun _ => b) _ _ fun _ => rfl
    _ ≤ _ := by grw [bad]; simp; linarith
  linarith [le_of_mul_le_mul_left this (by positivity)]

variable {L : Lin} [Tensor L] {α β : Type} [DecidableEq α] {T : α → Set Site} (d : Pairwise fun a b => Disjoint (T a) (T b)) {s : Finset α} {Q Z : L.Sub Unit}

theorem inf_words {X Y N K : L.Sub Unit} (q : Indep Q K) (y : Indep Y K) (l : Y ≤ X) (k : K ≤ N) : Q ⊓ N ⊓ (Y ⊔ X ⊓ K) = Q ⊓ Y ⊓ N ⊔ Q ⊓ X ⊓ K := by
  have e : Q ⊓ Y ⊔ K = (Q ⊔ K) ⊓ (Y ⊔ K) := by simpa using inf_sup_pow q y
  replace e : Q ⊓ (Y ⊔ X ⊓ K) = Q ⊓ Y ⊔ Q ⊓ X ⊓ K := by
    rw [inf_comm X, inf_comm (Q ⊓ X), ← sup_inf_assoc_of_le _ l, ← sup_inf_assoc_of_le _ (inf_le_inf_left Q l), e]; order
  rw [inf_right_comm, e, sup_comm, sup_inf_assoc_of_le _ (inf_le_of_right_le k), sup_comm]

include d

theorem inf_sup_le [Nonempty β] {X : α → β → L.Sub Unit} {D : α → Finset β} (x : ∀ a b, On (T a) (X a b)) (q : ∀ a ∈ s, On (T a)ᶜ Q)
    (h : ∀ f : α → β, (∀ a ∈ s, f a ∈ D a) → Q ⊓ s.inf (fun a => X a (f a)) ≤ Z) : Q ⊓ s.inf (fun a => (D a).sup (X a)) ≤ Z := by
  induction s using Finset.induction generalizing Q with
  | empty => simpa using h
  | insert a s n ih =>
    rw [forall_mem_insert] at q
    have : On (T a)ᶜ (Q ⊓ s.inf fun a => (D a).sup (X a)) :=
      Class.inf _ q.1 (Class.finsetInf _ fun a' _ => Class.finsetSup _ fun b _ => On.compl (x a' b) (d (by grind)))
    rw [inf_insert, inf_left_comm]
    refine (sup_induction (p := fun Y => On (T a) Y ∧ Y ⊓ _ ≤ Z) ⟨Class.bot _, by simp⟩
      (fun _ ⟨o, l⟩ _ ⟨o', l'⟩ => ⟨Class.sup _ o o', (Indep.sup_inf (by sites) (by sites)).trans_le (sup_le l l')⟩) fun b m => ⟨x a b, ?_⟩).2
    rw [← inf_assoc]
    refine ih (fun a' m => Class.inf _ (On.compl (x a b) (d (by grind))) (q.2 a' m)) fun f o => le_of_eq_of_le ?_ (h (Function.update f a b) (by grind))
    rw [inf_insert, inf_left_comm, inf_assoc, Function.update_self]; congr 2; exact inf_congr rfl (by grind)

theorem words_le {N K : α → L.Sub Unit} {r : ℕ} (n : ∀ a, On (T a) (N a)) (k : ∀ a, On (T a) (K a)) (l : K ≤ N) (q : ∀ a ∈ s, On (T a)ᶜ Q)
    (h : ∀ t ⊆ s, r ≤ #t → Q ⊓ s.inf N ⊓ t.inf K ≤ Z) : Q ⊓ s.inf N ⊓ atLeast s K r ≤ Z := by
  induction s using Finset.induction generalizing Q r with (rcases r with _ | r; · simpa using h ∅)
  | empty => simp
  | insert a s m ih =>
    rw [forall_mem_insert] at q
    have off {X : L.Sub Unit} (o : On (T a) X) (b) (i : b ∈ s) : On (T b)ᶜ (Q ⊓ X) := Class.inf _ (q.2 b i) (On.compl o (d (by grind)))
    have h₁ := ih (r := r + 1) (off (n a)) fun t u c => le_trans (by rw [inf_insert]; order) (h t (by grind) c)
    have h₂ := ih (r := r) (off (k a)) fun t u c => le_trans (by have := l a; simp only [inf_insert]; order) (h (insert a t) (by grind) (by grind))
    have : On (T a)ᶜ (Q ⊓ s.inf N) := Class.inf _ q.1 (Class.finsetInf _ fun b _ => On.compl (n b) (d (by grind)))
    have : On (T a)ᶜ (atLeast s K (r + 1)) := Class.atLeast _ fun b _ => On.compl (k b) (d (by grind))
    have := k a
    rw [atLeast_insert_indep m fun b _ => On.indep (k b) (k a) (d (by grind)), inf_insert, inf_comm (N a), ← inf_assoc,
      inf_words (by sites) (by sites) (atLeast_antitone s K r.le_succ) (l a)]
    exact sup_le (le_trans (by order) h₁) (le_trans (by order) h₂)

end SteinbergRankThree.Gauss.ShearerInequality
