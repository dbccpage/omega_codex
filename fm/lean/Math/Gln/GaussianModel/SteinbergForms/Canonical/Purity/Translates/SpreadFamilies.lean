import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Operators

namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Finset Filling.FilledFibreForms

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α β τ : Type} [Finite ι] [Finite κ] [Fintype α] [Fintype β] {Λ : K.Mod ι} {θ Θ γ γ' e e' : ℝ} {S S' : α → K.Mod ι}

theorem len_push (f : K.Map ι κ) {M N N'} (l : f.act N ≤ N') (w : M ≲ N) : len (f.act M) N' ≤ len M N :=
  (len_mono_right _ l (w.act f)).trans (len_act_le _ _ _ w)

def Spread (Λ : K.Mod ι) (θ γ e : ℝ) (S : α → K.Mod ι) : Prop := ∀ J, twist θ Λ ≤ J → ∑ i, len Λ (S i ⊔ J) ≤ Fintype.card α * (γ * len Λ J + e)

namespace Spread

theorem mono (h : Spread Λ θ γ e S) (l : ∀ i, S i ≤ S' i ⊔ twist θ Λ) (a : γ ≤ γ') (b : e ≤ e') : Spread Λ θ γ' e' S' := fun J w => by
  have := len_nonneg Λ J
  grw [← a, ← b, ← h J w]
  exact sum_le_sum fun i _ => len_mono_right _ (sup_le ((l i).trans (sup_le_sup_left w _)) le_sup_right) ⟨θ, le_sup_of_le_right w⟩

theorem vote_spread_of_nearly_spanning_parts {P : τ → K.Mod ι} {Z : τ → Finset α} {s : Finset τ} (p : 0 ≤ γ) (le : ∀ a ∈ s, P a ≤ Λ ∧ #(Z a) ≤ Fintype.card α * γ ∧ ∀ i ∉ Z a, P a ≤ S i)
    (span : len Λ (s.sup P ⊔ twist θ Λ) ≤ e) : Spread Λ θ γ e S := fun J w => by
  have sub := Finset.sup_le (le · · |>.1)
  have key : ∑ i, len (s.sup P) (S i ⊔ J) ≤ Fintype.card α * γ * len (s.sup P) J := by
    clear span
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s m ih =>
      rw [sup_cons] at sub ⊢
      rw [forall_mem_cons] at le
      have b {N} (l : J ≤ N) : P a ⊔ s.sup P ≲ N := sub.trans_within ⟨θ, w.trans l⟩
      simp only [len_sup_eq _ _ _ (b le_sup_right), len_sup_eq _ _ _ (b le_rfl), sum_add_distrib, mul_add]
      refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_right le.1.2.1 (len_nonneg ..))) (ih le.2 (le_sup_right.trans sub))
      rw [← sum_subset (subset_univ (Z a)) fun i _ k => len_of_le (le_sup_of_le_right (le_sup_of_le_left (le.1.2.2 i k))), ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun i _ => len_mono_right _ (sup_le_sup_left le_sup_right _) (le_sup_left.trans_within (b le_sup_right))
  have each (i) : len Λ (S i ⊔ J) ≤ e + len (s.sup P) (S i ⊔ J) := by
    rw [len_eq_of_le_left sub _ ⟨θ, le_sup_of_le_right w⟩]
    exact add_le_add_left ((len_mono_right _ (sup_le_sup_left (le_sup_of_le_right w) _) ⟨θ, le_sup_right⟩).trans span) _
  grw [sum_le_sum fun i _ => each i, sum_add_distrib, key, len_mono_left sub J ⟨θ, w⟩]
  simp; linarith

theorem add (h : Spread Λ θ γ e S) (k : Spread Λ Θ γ e' S) (p : 0 ≤ θ) : Spread Λ (θ + Θ) γ (e + e') S := fun J w => by
  have w' : twist Θ Λ ≤ twist (-θ) J := twist_le_iff.1 (by rwa [twist_twist])
  have split {N} (l : J ≤ N) : len Λ N = len Λ (twist θ Λ ⊔ N) + len Λ (twist (-θ) N) := by
    rw [len_eq_of_le_left (twist_le Λ p) N ⟨_, w.trans l⟩, len_twist_left _ _ _ ⟨_, w.trans l⟩]
  have : ∑ i, len Λ (S i ⊔ J) ≤ ∑ i, (len Λ (S i ⊔ (twist θ Λ ⊔ J)) + len Λ (S i ⊔ twist (-θ) J)) := sum_le_sum fun i _ => by
    rw [split le_sup_right, sup_left_comm, Hom.map_sup]
    exact add_le_add_right (len_mono_right _ (sup_le_sup_right (le_twist _ (by simpa)) _) ⟨Θ, le_sup_of_le_right w'⟩) _
  rw [sum_add_distrib] at this
  rw [split le_rfl]; linarith [h (twist θ Λ ⊔ J) le_sup_left, k _ w']

theorem deep (h : Spread Λ θ γ (e * θ) S) (p : 0 < θ) (q : 0 ≤ e) (l : θ ≤ Θ) : Spread Λ Θ γ (2 * e * Θ) S := fun J w => by
  have key (k : ℕ) : Spread Λ (θ + k * θ) γ (e * (θ + k * θ)) S := by
    induction k with
    | zero => simpa
    | succ k ih => convert h.add ih p.le using 1 <;> push_cast <;> ring
  have a := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg (p.le.trans l) p.le))
  have b := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (Θ / θ))
  exact (key ⌊Θ / θ⌋₊).mono (fun _ => le_sup_left) le_rfl (by nlinarith) J ((twist_le_twist (by linarith) le_rfl).trans w)

theorem comp {κ : α → Type} [∀ i, Finite (κ i)] {f : ∀ i, K.Map (κ i) ι} {M} {S : ∀ i, β → K.Mod (κ i)} (h : Spread Λ θ γ e fun i => (f i).act ((M : ∀ i, K.Mod (κ i)) i))
    (k : ∀ i, Spread (M i) θ γ' e' (S i)) (l : ∀ i, (f i).act (M i) ≤ Λ) (p : 0 ≤ γ') :
    Spread Λ θ (γ + γ') (e + e') fun j : α × β => (f j.1).act (S j.1 j.2) := fun J w => by
  have each (i) : ∑ j, len Λ ((f i).act (S i j) ⊔ J) ≤ Fintype.card β * (len Λ ((f i).act (M i) ⊔ J) + (γ' * len Λ J + e')) := by
    have w' : twist θ (M i) ≤ (f i).submodulePreimage J := act_le_iff.1 (by grw [act_twist, l, w])
    grw [← len_mono_left (l i) J ⟨θ, w⟩, len_act_eq _ _ _ ((l i).trans_within ⟨θ, w⟩), mul_add, ← k i _ w', ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun j _ => (len_eq_of_le_left (l i) _ ⟨θ, le_sup_of_le_right w⟩).trans_le (add_le_add
      (len_mono_right _ (sup_le_sup_left le_sup_right _) ⟨θ, le_sup_of_le_right w⟩) (len_push _ ?_ ⟨θ, le_sup_of_le_right w'⟩))
    rw [act_sup]; exact sup_le_sup_left (act_le_iff.2 le_rfl) _
  grw [Fintype.sum_prod_type, sum_le_sum fun i _ => each i, ← mul_sum, sum_add_distrib, h J w]
  simp; linarith

theorem pull {f : K.Map ι κ} {S' : α → _} (h : Spread (f.act Λ) θ γ e S') (inj : Disjoint (span Λ) f.ker) (l : ∀ i, S i ≤ Λ) (p : 0 ≤ θ)
    (near : ∀ i, S' i ≤ f.act Λ ∧ len (S' i) (f.act (S i ⊔ twist θ Λ)) ≤ e') : Spread Λ θ γ (e + e') S := fun J w => by
  have w' := le_inf w (twist_le Λ p)
  have same {N} (a : N ≤ Λ) (b : twist θ Λ ≤ N) := len_act' (a := f) (M := Λ) (N := N) (by rwa [sup_eq_left.2 a]) ⟨θ, b⟩
  have b {N} (l : twist θ Λ ≤ N) : twist θ (f.act Λ) ≤ f.act N := act_twist f .. ▸ act_mono _ l
  have each (i) : len Λ (S i ⊔ J) ≤ len (f.act Λ) (S' i ⊔ f.act (J ⊓ Λ)) + e' := by
    refine (len_mono_right _ (sup_le_sup_left (inf_le_left (b := Λ)) _) ⟨θ, le_sup_of_le_right w'⟩).trans ?_
    rw [← same (sup_le (l i) inf_le_right) (le_sup_of_le_right w'), len_eq_of_le_left (near i).1 _ ⟨θ, b (le_sup_of_le_right w')⟩]
    exact add_le_add (len_mono_right _ (sup_le_sup_left (act_mono _ le_sup_right) _) ⟨θ, le_sup_of_le_right (b w')⟩)
      ((len_mono_right _ (act_mono _ (sup_le_sup_left w' _)) ((near i).1.trans_within ⟨θ, b le_sup_right⟩)).trans (near i).2)
  grw [sum_le_sum fun i _ => each i, sum_add_distrib, h _ (b w'), same inf_le_right w', len_inf']
  simp; linarith

end Spread

omit [Fintype α]
variable [DecidableEq α] {h : Finset α → ℕ → ℝ}

def kernel (h : Finset α → ℕ → ℝ) (i : α) (s : Finset α) (j : ℕ) : ℝ := h (insert i s) (j + 1) - h s (j + 1) + h s j

structure Hilbert (h : Finset α → ℕ → ℝ) : Prop where
  nonneg (s j) : 0 ≤ h s j
  zero (s) : h s 0 = 0
  ker (i s j) : 0 ≤ kernel h i s j
  descend (i x s j) : kernel h i s j ≤ kernel h i s (j + 1) + kernel h x s j

theorem Hilbert.kernel_le (k : Hilbert h) {A : Finset α} {i} {n J J' : ℕ} (many : n ≤ #A) (le : J ≤ J') (p : 0 ≤ e) (q : 0 ≤ e')
    (old : ∀ s ⊆ A, #s < n → ∀ x ∈ A, x ∉ s → ∀ j ≤ J', kernel h x s j ≤ e') (new : ∀ s ⊆ A, #s + 1 = n → h (insert i s) (J' + 1) ≤ e) (d : ℕ) :
    ∀ s ⊆ A, #s + 1 + d = n → ∀ j ≤ J, kernel h i s j ≤ (J + 2) ^ d * (e + (J' + 1) * e') := by
  induction d with
  | zero =>
    intro s sub c j l
    obtain ⟨x, m, out⟩ := exists_mem_notMem_of_card_lt_card (s := s) (t := A) (by omega)
    replace old := old s sub (by omega) x m out
    have : kernel h i s j ≤ e + (J' + 1 - j) * e' := Nat.decreasingInduction (motive := fun j _ => kernel h i s j ≤ e + (J' + 1 - j) * e')
      (fun j l ih => by push_cast at ih; linarith [k.descend i x s j, old j l.le])
      (by have := old J' le_rfl; unfold kernel at *; linarith [new s sub c, k.nonneg (insert x s) (J' + 1)]) (l.trans le)
    nlinarith [j.cast_nonneg (α := ℝ)]
  | succ d ih =>
    intro s sub c j l
    obtain ⟨x, m, out⟩ := exists_mem_notMem_of_card_lt_card (s := s) (t := A) (by omega)
    replace ih := ih (insert x s) (insert_subset m sub) (by rw [card_insert_of_notMem out]; omega)
    have big : e' ≤ (J + 2) ^ d * (e + (J' + 1) * e') :=
      le_trans (by nlinarith [J'.cast_nonneg (α := ℝ)]) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [J.cast_nonneg (α := ℝ)])))
    rw [pow_succ', mul_assoc]
    generalize (J + 2 : ℝ) ^ d * (e + (J' + 1) * e') = b at *
    have : kernel h i s j ≤ kernel h x s j + (j + 1) * b := by
      have swap := k.ker x (insert i s)
      simp only [kernel, insert_comm x i] at ih swap ⊢
      induction j with
      | zero => have a := ih 0 l; have b := swap 0; simp only [k.zero] at a b ⊢; push_cast; linarith
      | succ j h => have := h (by omega); push_cast; linarith [ih _ l, swap (j + 1)]
    nlinarith [old s sub (by omega) x m out j (l.trans le), Nat.cast_le (α := ℝ).2 l]

end SteinbergForms.Canonical.Folding.Based
