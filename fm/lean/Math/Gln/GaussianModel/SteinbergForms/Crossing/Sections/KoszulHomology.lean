import Gln.GaussianModel.SteinbergForms.Crossing.Depth.ModuleNumbers
noncomputable section
namespace SteinbergForms.Lifting
open GaussianFoundations CategoryTheory Limits RamanujanBound Finset

theorem sum_rank_triangular {C α β : Type*} [Category* C] [Abelian C] [SemiLength C] [LinearOrder β] (s : Finset α) (t : α → β) {X Y : C} {U V : α → C} (f : X ⟶ Y)
    (u : ∀ a, U a ⟶ X) (v : ∀ a, Y ⟶ V a) (z : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → t a ≤ t b → u a ≫ f ≫ v b = 0) : ∑ a ∈ s, rank (u a ≫ f ≫ v a) ≤ rank f := by
  classical
  induction s using Finset.induction_on_max_value t generalizing X with
  | empty => simp
  | insert b s new max ih =>
    have k (a) : ∃ w : U a ⟶ kernel (f ≫ v b), a ∈ s → w ≫ kernel.ι _ = u a := if m : a ∈ s then
      ⟨kernel.lift _ _ (z a (by simp [m]) b (by simp) (by grind) (max a m)), by simp⟩ else ⟨0, by simp [m]⟩
    choose w e using k
    have e' (a) (m : a ∈ s) {Z} (g : Y ⟶ Z) : w a ≫ (kernel.ι (f ≫ v b) ≫ f) ≫ g = u a ≫ f ≫ g := by simp [← e a m]
    have := ih (kernel.ι (f ≫ v b) ≫ f) w fun a m c k ne le => (e' a m _).trans (z a (by simp [m]) c (by simp [k]) ne le)
    rw [sum_congr rfl fun a m => congrArg rank (e' a m _)] at this
    linarith [sum_insert new (f := fun a => rank (u a ≫ f ≫ v a)), rank_comp_eq f (v b), rank_comp_le_right (u b) (f ≫ v b)]

variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {n : ℕ}

def Koszul.firsts (n : ℕ) : Finset (Fin n × Finset (Fin n)) := {p | p.1 ∉ p.2 ∧ ∀ i < p.1, i ∈ p.2}

theorem Degrees.Mod.sum_le_rank_koszul {C : Type*} [Category* C] [Abelian C] [SemiLength C] (N : A.Mod C) (a : ℕ → J) (x : Fin n → B) {Q : Fin n → ℕ → C}
    (q : ∀ t j, N.obj (a j) ⟶ Q t j) (z : ∀ i t j, i < t → N.act (a j) (a (j + 1)) (x i) ≫ q t (j + 1) = 0) :
    ∑ p ∈ Koszul.firsts n, rank (N.act (a #p.2) (a (#p.2 + 1)) (x p.1) ≫ q p.1 _) ≤ rank (N.koszul a x) := by
  refine le_of_eq_of_le (sum_congr rfl fun ⟨t, I⟩ m => ?_) (sum_rank_triangular (Koszul.firsts n) (·.1) _ (fun p => biproduct.ι _ p.2)
    (fun p => biproduct.π _ (insert p.1 p.2) ≫ q p.1 _) fun ⟨s, I⟩ m ⟨t, K⟩ k ne le => ?_)
  all_goals simp only [Koszul.firsts, mem_filter_univ] at *
  all_goals simp only [koszul, biproduct.ι_matrix_assoc, biproduct.lift_π_assoc]
  · rw [sum_eq_single_of_mem t (by simp) fun i _ ne => ite_eq_right (by grind), ite_eq_left (erase_insert m.1), ← card_insert_of_notMem m.1]
    obtain e | e := neg_one_pow_eq_or ℤ #{i ∈ insert t I | i < t} <;> simp [e]
  · refine (Preadditive.sum_comp ..).trans (sum_eq_zero fun i mem => ?_)
    split_ifs with e
    · have lt : i < t := by
        subst e
        by_contra! le'
        obtain rfl : s = i := by have := k.2 s; have := m.1; grind
        obtain rfl := le.antisymm le'
        exact ne (by rw [erase_insert k.1])
      have this (j) (h : j = #I + 1) : N.act (a #I) (a j) (x i) ≫ q t j = 0 := h ▸ z i t _ lt
      rw [Preadditive.zsmul_comp, this _ (e ▸ (card_erase_add_one mem).symm), smul_zero]
    · simp

theorem Koszul.sum_le {h : ℕ → ℝ} {s : ℕ → ℕ → ℝ} {e : ℝ} (zero : ∀ j, s 0 j = 0) (top : h n ≤ s n n + e)
    (reg : ∀ (i : Fin n) (j : ℕ), i ≤ j → j < n → h j ≤ s i j + (s (i + 1) (j + 1) - s i (j + 1)) + e) :
    ∑ I : Finset (Fin n), h #I ≤ 2 * ∑ p ∈ firsts n, (s (p.1 + 1) (#p.2 + 1) - s p.1 (#p.2 + 1)) + 2 ^ n * e := by
  have shift : ∑ p ∈ firsts n, (s (p.1 + 1) (#p.2 + 1) - s p.1 (#p.2 + 1)) = ∑ p : Fin n × Finset (Fin n) with ∀ i ≤ p.1, i ∈ p.2, (s (p.1 + 1) #p.2 - s p.1 #p.2) := by
    refine sum_nbij' (fun p => (p.1, insert p.1 p.2)) (fun p => (p.1, p.2.erase p.1)) ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [firsts] <;> grind
  rw [two_mul, show 2 ^ n * e = ∑ I : Finset (Fin n), e by simp]
  nth_rw 1 [shift]
  simp only [firsts, sum_filter, Fintype.sum_prod_type_right, ← sum_add_distrib (s := (univ : Finset (Finset (Fin n))))]
  refine sum_le_sum fun I _ => ?_
  have tele {t} (le : t ≤ n) (k : ∀ x : Fin n, (∀ i ≤ x, i ∈ I) ↔ x.1 < t) : (∑ x : Fin n, if ∀ i ≤ x, i ∈ I then s (x + 1) #I - s x #I else 0) = s t #I := by
    simp only [k]
    rw [Fin.sum_univ_eq_sum_range (fun x => if x < t then s (x + 1) #I - s x #I else 0), ← sum_filter, show {x ∈ range n | x < t} = range t by grind,
      sum_range_sub (s · #I), zero, sub_zero]
  obtain rfl | ne := eq_or_ne I univ
  · rw [tele le_rfl (by simp)]; simpa
  obtain ⟨t, m, min⟩ := exists_min_image Iᶜ id (by simpa [nonempty_iff_ne_empty])
  simp only [mem_compl, id] at m min
  rw [tele t.2.le fun x => by grind, Fintype.sum_eq_single t fun x _ => ite_eq_right (by grind), ite_eq_left (by grind)]
  exact reg t #I (Fin.card_Iio t ▸ card_le_card fun i => by grind) (by simpa using (card_lt_iff_ne_univ I).2 ne)

namespace Rep
variable {K : Lin} [Tensor K] [RankTwoForms.ValuedField K] {σ : J → Type} [∀ a, Finite (σ a)] {R : Rep K A σ} {V : ∀ a, K.Sub (σ a)} {a : ℕ → J} {x : Fin n → B}

variable (R V a x) in
def multiples (t j : ℕ) : K.Sub (σ (a j)) := ({i | i.1 < t} : Finset (Fin n)).sup fun i => (R.act (a (j - 1)) (a j) (x i)).image (V (a (j - 1)))

open Subquot in
theorem Stable.homology_le (h : R.Stable V) (c : ∀ j i, x i ∈ A.hom (a j) (a (j + 1))) {e : ℝ} (top : rk (V (a n)) ≤ rk (R.multiples V a x n n) + e)
    (reg : ∀ (i : Fin n) (j : ℕ), i ≤ j → j < n →
      rk (V (a j)) ≤ rk (R.multiples V a x i j) + (rk (R.multiples V a x (i + 1) (j + 1)) - rk (R.multiples V a x i (j + 1))) + e) :
    h.mod.homology a x ≤ 2 ^ n * e := by
  let Q (t : Fin n) (j : ℕ) : Obj K := ⟨⟨σ (a j)⟩, R.multiples V a x t j, ⊤, le_top, trivial⟩
  have q (t j) : Maps (h.pair.piece (a j)) (Q t j) 1 := ⟨fun _ _ => by simp [Q], fun _ m => bot_le (a := R.multiples V a x t j) m⟩
  have eq (i t j) : rank (h.mod.act (a j) (a (j + 1)) (x i) ≫ ofMap (h.pair.piece (a (j + 1))) (Q t (j + 1)) 1) = exc ((R.act (a j) (a (j + 1)) (x i)).image (V (a j))) (R.multiples V a x t (j + 1)) := by
    have m : Maps (h.pair.piece (a j)) (Q t (j + 1)) (R.act (a j) (a (j + 1)) (x i)) :=
      ⟨fun _ _ => by simp [Q], fun z m => (q t _).2 _ ((h.pair.maps (c j i)).2 z m)⟩
    exact (congrArg rank (Subquot.Arrow.ext fun z l => ⟨_, comp_rel ((h.pair.maps (c j i)).rel l) ((q t _).rel (h.mem (c j i) l)), m.rel l⟩)).trans m.rank
  have le := h.mod.sum_le_rank_koszul a x (fun t j => ofMap (h.pair.piece (a j)) (Q t j) 1) fun i t j lt =>
    rank_eq_zero_iff.1 ((eq i t j).trans (excess_eq_zero₂.2 (le_sup_of_le (b := i) (by simpa) le_rfl)))
  have sum := Koszul.sum_le (h := fun j => rk (V (a j))) (s := fun t j => rk (R.multiples V a x t j)) (by simp [multiples]) top reg
  have succ (t : Fin n) (j) : R.multiples V a x (t + 1) (j + 1) = (R.act (a j) (a (j + 1)) (x t)).image (V (a j)) ⊔ R.multiples V a x t (j + 1) := by
    rw [multiples, show ({i | i.1 < t + 1} : Finset (Fin n)) = insert t ({i | i.1 < t.1} : Finset (Fin n)) by grind, sup_insert]; rfl
  simp only [succ] at sum
  simp only [eq, exc] at le
  simp only [Degrees.Mod.homology, Pair.len_mod, gap_eq_excess, Pi.bot_apply, excess_bot₂]
  linarith

end Rep
end SteinbergForms.Lifting
