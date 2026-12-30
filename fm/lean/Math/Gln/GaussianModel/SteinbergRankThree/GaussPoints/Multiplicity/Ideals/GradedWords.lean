import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.RankSpecialisation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Words

noncomputable section
namespace SteinbergRankThree.Gauss.Cell.Letter
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology

variable {F : Lin} [Tensor F] {X : Sys F} {R T : Set Site} (l : Layout X T) {N A N' A' D : F.Sub Unit} (m : ℕ)

theorem excess_product₃ (n : On R N) (a : On R A) (n' : On Rᶜ N') (a' : On Rᶜ A') : exc (N ⊓ N') (A ⊔ A') = exc N A * exc N' A' := by
  simpa using (congrArg Sys.rank (sys_mul n a n' a')).symm

theorem excess_product_inside (n : On R N) (a : On R A) (n' : On Rᶜ N') (a' : On Rᶜ A') : exc (N ⊓ N') (N ⊓ A ⊓ N' ⊔ N ⊓ (N' ⊓ A')) = exc N A * exc N' A' := by
  have r {U V : F.Sub Unit} (u : On R U) (v : On Rᶜ V) : rk (U ⊓ V) = rk U * rk V := by simpa using excess_product₃ u (Class.bot _) v (Class.bot _)
  have e := GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (N ⊓ A ⊓ N') (N ⊓ (N' ⊓ A'))
  rw [show N ⊓ A ⊓ N' ⊓ (N ⊓ (N' ⊓ A')) = N ⊓ A ⊓ (N' ⊓ A') by order, exc, r (Class.inf _ n a) n', r n (Class.inf _ n' a'),
    r (Class.inf _ n a) (Class.inf _ n' a')] at e
  rw [excess_of_ge₂ (by order), r n n', GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]; linarith

abbrev used : Set Site := l.S ∪ ⋃ i < m, l.g i '' T

theorem countable_used : (used l m).Countable := l.countable.union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => l.countable'.image _)

theorem on_new {L : Lin} [Sited L] {N : L.Sub Unit} (o : On T N) : On (used l m)ᶜ (perm (l.g m) N) := On.mono (On.image o _) <| Set.subset_compl_iff_disjoint_left.2 <|
  Set.disjoint_union_left.2 ⟨l.copies.shared m, Set.disjoint_iUnion₂_left.2 fun _ h => l.copies.pairwise h.ne⟩

theorem on_used_perm (o : On T N) (i) (h : i ∈ Finset.range m) : On (used l m) (perm (l.g i) N) :=
  On.mono (On.image o _) fun _ x => .inr (Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.1 h, x⟩)

theorem on_source (o : On T N) : On (used l m) (l.source m N) :=
  Class.inf _ (On.inl l.on_N) (Finset.inf_induction (p := fun X : F.Sub Unit => On _ X) (Class.top _) (fun _ a _ b => Class.inf _ a b) (on_used_perm l m o))

theorem on_kernel (o : On T A) : On (used l m) (l.kernel m A) :=
  Class.sup _ (On.inl l.on_A) (Finset.sup_induction (p := fun X : F.Sub Unit => On _ X) (Class.bot _) (fun _ a _ b => Class.sup _ a b) (on_used_perm l m o))

theorem source_succ : l.source (m + 1) N = l.source m N ⊓ perm (l.g m) N := by
  simp only [Layout.source, Finset.range_add_one, Finset.inf_insert]; ac_rfl

theorem kernel_succ : l.kernel (m + 1) A = l.kernel m A ⊔ perm (l.g m) A := by
  simp only [Layout.kernel, Finset.range_add_one, Finset.sup_insert]; ac_rfl

theorem sys_layout (n : On T N) (a : On T A) : sys (l.source m N) (l.kernel m A) = X * sys N A ^ m := by
  induction m with
  | zero => simpa [Layout.source, Layout.kernel] using l.sys_eq
  | succ m ih => rw [source_succ, kernel_succ, ← sys_mul (on_source l m n) (on_kernel l m a) (on_new l m n) (on_new l m a), ih, sys_perm, pow_succ, mul_assoc]

def graded (N D : F.Sub Unit) : ℕ → ℝ → F.Sub Unit
  | 0, j => if j ≤ 0 then l.N else ⊥
  | m + 1, j => l.source m N ⊓ perm (l.g m) N ⊓ (graded N D m j ⊔ graded N D m (j - 1) ⊓ perm (l.g m) D)

theorem source_le_graded {j : ℝ} (h : j ≤ 0) : l.source m N ≤ graded l N D m j := by
  induction m with
  | zero => simp [graded, h, Layout.source]
  | succ m ih => rw [graded, source_succ]; order

theorem on_graded (n : On T N) (d : On T D) {m'} (h : m ≤ m') (j) : On (used l m') (graded l N D m j) := by
  induction m generalizing j with
  | zero => rw [graded]; split; exacts [On.inl l.on_N, Class.bot _]
  | succ m ih =>
    have := On.mono (on_source l m n) (show _ ⊆ used l m' from Set.union_subset_union_right _ (Set.iUnion₂_mono' fun i c => ⟨i, by omega, le_rfl⟩))
    exact Class.inf _ (Class.inf _ this (on_used_perm l _ n _ (by simpa))) (Class.sup _ (ih (by omega) _) (Class.inf _ (ih (by omega) _) (on_used_perm l _ d _ (by simpa))))

variable [Complete F] [IsRich F]

theorem excess_graded_words_le {k : SubField F} [Fibre.HasGeneric k] {Q : Type} {S : Q → Set Site} {I : FibrewiseSubspaceMap k Q} {C : Q → F.Sub Unit} {η : ℝ} (poly : Poly S T I) (o : ∀ p, On (S p) (C p))
    (c : k l.N) (n : k N) (oN : On T N) (oD : On T D) (le : I (.generic k) C ≤ N) (near : exc (I (.generic k) C) D ≤ η) (j t : ℕ) :
    exc (l.parametrisedWords N I m j (.generic k) C) (graded l N D m (j - t + 1)) ≤ rk l.N * 3 ^ m * η ^ t := by
  have η0 := (exc_nonneg ..).trans near
  have r0 := rk_nonneg l.N
  have oI : On T (I (.generic k) C) := poly.on o
  have sub (m j) : l.parametrisedWords N I m j (.generic k) C ≤ l.source m N := (l.specialised_ideal_words_eq_words c n oN oI le m j).trans_le inf_le_left
  have zero (m j W) : exc (l.parametrisedWords N I m j (.generic k) C) W ≤ rk l.N * 3 ^ m * η ^ 0 := by
    grw [excess_le_rk₂, (sub m j).trans inf_le_left, ← one_le_pow₀ (show (1 : ℝ) ≤ 3 by simp)]; simp
  have base (m t : ℕ) : exc (l.parametrisedWords N I m 0 (.generic k) C) (graded l N D m ((0 : ℕ) - (t + 1 : ℕ) + 1)) ≤ rk l.N * 3 ^ m * η ^ (t + 1) := by
    rw [excess_eq_zero₂.2 ((sub ..).trans (source_le_graded l m (by simp)))]; positivity
  induction m generalizing j t with
  | zero => match j, t with
    | _, 0 => exact zero ..
    | 0, t + 1 => exact base ..
    | j + 1, t + 1 => rw [excess_eq_zero₂.2 (by simp [Layout.parametrisedWords])]; positivity
  | succ m ih => match j, t with
    | _, 0 => exact zero ..
    | 0, t + 1 => exact base ..
    | j + 1, t + 1 =>
      have h₁ := ih (j + 1) (t + 1)
      have h₂ := ih j (t + 1)
      have h₃ := (excess_product_inside ((poly.poly_parametrisedWords l c n oN m j).on (B := .generic k) o) (on_graded l m oN oD le_rfl (j - t + 1)) (on_new l m oI) (on_new l m oD)).trans_le
        (mul_le_mul (ih j t) (show _ ≤ η by simpa) (exc_nonneg ..) (by positivity))
      have e : ((j + 1 : ℕ) - (t + 1 : ℕ) + 1 : ℝ) = j - t + 1 := by simp
      rw [e] at h₁ ⊢
      rw [show (j - (t + 1 : ℕ) + 1 : ℝ) = j - t + 1 - 1 by push_cast; ring] at h₂
      have key {U V W W' M N I D : F.Sub Unit} (u : U ≤ M) (v : V ≤ M) (i : I ≤ N) :
          exc (U ⊓ N ⊔ V ⊓ I) (M ⊓ N ⊓ (W ⊔ W' ⊓ D)) ≤ exc U W + (exc (V ⊓ I) (V ⊓ W ⊓ I ⊔ V ⊓ (I ⊓ D)) + exc V W') := by
        refine (excess_sup_le₂ ..).trans (add_le_add (le_trans (excess_mono₃ (by order) (by order)) (excess_inf_right_le U W (U ⊓ N)))
          ((excess_triangle₄ ..).trans (add_le_add le_rfl ((excess_sup_le₂ ..).trans ?_))))
        rw [excess_eq_zero₂.2 (by order), zero_add]
        exact le_trans (excess_mono₃ (by order) (le_inf (by order) (le_sup_of_le_right (by order)))) (excess_inf_right_le V W' (V ⊓ I ⊓ D))
      exact (key (sub m (j + 1)) (sub m j) ((perm (l.g m)).mono le)).trans ((add_le_add h₁ (add_le_add h₃ h₂)).trans_eq (by ring))

theorem graded_layout {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} {v : S.Var} {E : Profile G} {g : ℝ} (h : Nearly v E g N A D) (g0 : 0 ≤ g)
    (c : v.const l.N) (n : v.const N) (oN : On T N) (oA : On T A) (oD : On T D) : Graded v E (3 * g * m) (l.source m N) (l.kernel m A) (graded l N D m) := by
  have const (m) : v.const (l.source m N) := Class.inf _ c
    (Finset.inf_induction (p := fun X : F.Sub Unit => v.const X) (Class.top _) (fun _ a _ b => Class.inf _ a b) fun _ _ => v.const.perm_mem _ n)
  induction m with
  | zero =>
    have := (Graded.nil (v := v) (E := E) (W := fun j => if j ≤ 0 then ⊤ else ⊥) fun j p => by simp [not_le.2 p]).cons (R := ∅) (g := 0) (N' := l.N) (A' := l.A) (C := ⊥)
      ⟨⊥, v.vanishes_of_le (Class.bot _) (Class.bot _) le_rfl, by simp [excess_eq_zero₂.2 bot_le]⟩ le_rfl (by simpa) (by simp) (Class.top _) (Class.bot _)
      (fun j => by split; exacts [Class.top _, Class.bot _]) (On.mono l.on_N (by simp)) (On.mono l.on_A (by simp)) (Class.bot _)
    simpa [Layout.source, Layout.kernel] using this.mono le_rfl (W' := graded l N D 0) fun j => by by_cases p : j ≤ 0 <;> simp [graded, p]
  | succ m ih =>
    rw [source_succ, kernel_succ, Nat.cast_succ, mul_add_one]
    exact ih.cons (h.copy (l.g m)) g0 (source_succ l m ▸ const _) (countable_used l m)
      (on_source l m oN) (on_kernel l m oA) (on_graded l m oN oD le_rfl) (on_new l m oN) (on_new l m oA) (on_new l m oD)

end SteinbergRankThree.Gauss.Cell.Letter
