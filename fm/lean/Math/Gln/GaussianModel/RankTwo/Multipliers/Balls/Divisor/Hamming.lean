import Gln.GaussianModel.RankTwo.Multipliers.Balls.Algebra
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions

namespace RankTwoForms.SubsystemClass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y : SubsystemClass Ω} {C Z N A : Ω.Sub Unit} {α : Type*} {g : α → Perm Site} {S T : Set Site} {u : Finset α} {q s : ℕ}

namespace Blocks

theorem sub_source (x : X.Over k F) : k X.sub.source := by simpa [sub] using x.part

theorem rank_sub (x : X.Over k F) : X.sub.rank = X.share * X.whole.rank := (div_mul_cancel₀ _ x.whole.pos.ne').symm

theorem over_sub (x : X.Over k F) (p : 0 < X.share) : X.sub.Over k F :=
  ⟨sub_source x, by simpa [sub, SubsystemClass.whole] using x.whole.kernel, rank_sub x ▸ mul_pos p x.whole.pos⟩

theorem covers_of_le (x : X.Over k F) (y : Y.Over k F) (l : X ≤ Y) : Sys.Covers k (1 - X.share) Y.sub X.sub := fun M m Λ z => by
  have a : (X.sub * M).raw k Λ ≤ (Y.sub * M).raw k Λ := by obtain ⟨C, C', N, A, l, rfl, rfl⟩ := l; simpa using Sys.unnormalizedHull_mul_mono z l le_rfl M
  rw [← Sys.rank_mul_hull (Sys.source_mem_mul (sub_source x) m.1) z, ← Sys.rank_mul_hull (Sys.source_mem_mul (sub_source y) m.1) z] at a
  simp only [Sys.rank_mul, rank_sub x, rank_sub y, whole_eq_of_le l] at a
  have a : X.share * (X.sub * M).hull k Λ ≤ Y.share * (Y.sub * M).hull k Λ := le_of_mul_le_mul_left (by linarith) (mul_pos y.whole.pos m.pos)
  nlinarith [(Y.sub * M).hull_nonneg (k := k) z, Sys.hull_le (Sys.source_mem_mul (sub_source x) m.1) z, y.share_le_one, x.share_le_one]

def words (g : α → Perm Site) (C N : Ω.Sub Unit) (u : Finset α) (r : ℕ) : Ω.Sub Unit := u.inf (fun i => perm (g i) N) ⊓ atLeast u (fun i => perm (g i) C) r

theorem off (p : Copies S T g) {i} (h : i ∉ u) (c : On T C) : ∀ j ∈ u, On (g i '' T)ᶜ (perm (g j) C) :=
  fun _ m => On.compl (On.image c _) (p.pairwise fun e => h (e ▸ m))

theorem words_off (p : Copies S T g) {i} (h : i ∉ u) (c : On T C) (n : On T N) (r) : On (g i '' T)ᶜ (words g C N u r) :=
  Class.inf _ (Class.finsetInf _ (off p h n)) (Class.atLeast _ (off p h c))

variable [DecidableEq α]

theorem words_insert (p : Copies S T g) {i} (h : i ∉ u) (c : On T C) (n : On T N) (l : C ≤ N) (r) :
    words g C N (insert i u) (r + 1) = perm (g i) C ⊓ words g C N u r ⊔ perm (g i) N ⊓ words g C N u (r + 1) := by
  have m := atLeast_antitone u (fun i => perm (g i) C) r.le_succ
  have := kernel_inf_sup (On.image n (g i)) (On.image c _) (words_off p h c n r) (Class.atLeast (k := r + 1) _ (off p h c))
  rw [inf_of_le_right (a := perm (g i) N) (b := perm (g i) C) (by simpa), words, inf_assoc (u.inf _), inf_of_le_right m] at this
  rw [words, atLeast_insert_indep h fun j m => (On.indep_compl (On.image c _) (off p h c j m)).symm, inf_insert, inf_comm (atLeast ..), ← sup_inf_assoc_of_le _ m]
  exact .trans (by ac_rfl) this

theorem le_words_sup (p : Copies S T g) (c : On T C) (z : On T Z) (n : On T N) (l : C ≤ N) (l' : Z ≤ N) {a b} (h : a + b ≤ #u + 1) :
    u.inf (fun i => perm (g i) (C ⊔ Z)) ≤ words g C N u a ⊔ words g Z N u b := by
  have base (u : Finset α) (D) : u.inf (fun i => perm (g i) (C ⊔ Z)) ≤ words g D N u 0 := by
    rw [words, atLeast_zero, inf_top_eq]; exact inf_mono_fun (by simp [l, l'])
  induction u using Finset.induction generalizing a b with
  | empty => obtain rfl | rfl : a = 0 ∨ b = 0 := (by simp at h; omega) <;> simp [words]
  | insert i u m ih =>
    rcases a with - | a; · exact le_sup_of_le_left (base ..)
    rcases b with - | b; · exact le_sup_of_le_right (base ..)
    rw [card_insert_of_notMem m] at h
    have d {D W : Ω.Sub Unit} (o : On T D) (w : On (g i '' T)ᶜ W) := On.indep_compl (On.image o _) w
    have o := Class.finsetInf _ (off p m (Class.sup _ c z))
    have e {D} (o : On T D) (a b) := (d o (words_off p m c n a)).inf_sup (d o (words_off p m z n b))
    rw [inf_insert, Hom.map_sup, (d c o).sup_inf (d z o), words_insert p m c n l, words_insert p m z n l']
    refine sup_le ((inf_le_inf_left _ (@ih a (b + 1) (by omega))).trans ?_) ((inf_le_inf_left _ (@ih (a + 1) b (by omega))).trans ?_)
    · exact (e c ..).trans_le (sup_le_sup le_sup_left (le_sup_of_le_right (inf_le_inf_right _ (by simpa))))
    · exact (e z ..).trans_le (sup_le_sup (le_sup_of_le_right (inf_le_inf_right _ (by simpa))) le_sup_left)

omit [DecidableEq α] in
theorem atLeast_inf_le {B : α → Ω.Sub Unit} {r} (i : ∀ i ∈ u, Indep (B i) Z) (h : ∀ t ⊆ u, #t = r → Z ⊓ t.inf B ≤ N) : atLeast u B r ⊓ Z ≤ N := by
  have e : Z.pow Unit = Z := by ext; simp
  rw [atLeast, ← e, finsetSup_inf_pow fun t m => .finsetInf fun j h => i j ((mem_powersetCard.1 m).1 h), e]
  simpa [inf_comm] using h

theorem inf_atLeast_le {B : ℕ × ℕ → Ω.Sub Unit} (p : Pairwise fun a b => Indep (B a) (B b)) (u v : Finset ℕ) (r) :
    v.inf (fun j => atLeast u (fun i => B (j, i)) r) ≤ atLeast (v ×ˢ u) B (#v * r) := by
  induction v using Finset.induction with
  | empty => simp
  | insert j v e ih =>
    have d (i) (b) (f : b ∈ v ×ˢ u) : Indep (B (j, i)) (B b) := p (by rintro rfl; simp [e] at f)
    grw [inf_insert, ih]
    refine atLeast_inf_le (fun i _ => .symm (.atLeast fun b f => (d i b f).symm)) fun t l f => ?_
    refine atLeast_inf_le (fun b f => .symm (.finsetInf fun i _ => d i b f)) fun t' l' f' => ?_
    refine le_trans ?_ (inf_le_atLeast (t := {j} ×ˢ t ∪ t') ?_ ?_)
    · simp [inf_union, Function.comp_def]
    · rw [insert_eq, union_product]; gcongr
    · rw [card_union_of_disjoint (.mono_right l' (disjoint_product.2 (by simp [e])))]; simp [e, f, f']; linarith

theorem exists_pieces (x : X.Over k F) (q r : ℕ) : ∃ Q : Sys Ω, k Q.source ∧ Q.rank = X.whole.rank - X.sub.rank ∧
    (X.hamming (q + 1) (r + 1)).sub.rank = (X.sub * (X.hamming q r).sub).rank + (Q * (X.hamming q (r + 1)).sub).rank ∧ ∀ M Λ, 0 ≤ Λ →
      (X.sub * (X.hamming q r).sub * M).raw k Λ + (Q * (X.hamming q (r + 1)).sub * M).raw k Λ ≤ ((X.hamming (q + 1) (r + 1)).sub * M).raw k Λ := by
  have h := sub_source (x.hamming q r)
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, T, p, -, c, n, a⟩ := exists_copies_three C N A
  obtain ⟨kc, l, kn, -⟩ := over_subsystemClassMk.1 x
  have m := notMem_range_self (n := q)
  have w := words_off p m c n; have b := Class.finsetSup _ (off p m a)
  have le : words g C N (range q) (r + 1) ≤ words g C N (range q) r := inf_le_inf_left _ (atLeast_antitone _ _ r.le_succ)
  simp only [hamming_eq p c n a, ← words.eq_1, sub_subsystemClassMk, whole_subsystemClassMk, range_add_one, words_insert p m c n l, sup_insert, Sys.source_mem_sys] at h ⊢
  rw [← sys_perm (g q) C A, ← sys_perm (g q) N A]
  replace c := On.image c (g q); replace n := On.image n (g q); replace a := On.image a (g q)
  replace l : perm (g q) C ≤ perm (g q) N := by simpa
  refine ⟨sys (perm (g q) N) (perm (g q) A ⊔ perm (g q) C), by simpa, by simp only [Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le l], ?_⟩
  rw [sys_mul c a (w _) b, sys_mul n (Class.sup _ a c) (w _) b]
  have i {A B C D : Ω.Sub Unit} : A ⊔ B ⊔ C ⊓ D ≤ A ⊔ C ⊔ B := by order
  refine ⟨?_, fun M Λ z => (add_le_add le_rfl (Sys.unnormalizedHull_mul_mono z le_sup_right i M)).trans (Sys.mul_add_quot (k.inf (k.perm_mem _ kc) h) z le_sup_left _ M)⟩
  rw [Sys.rank_sys, Sys.rank_sys, Sys.rank_sys, sup_comm (_ ⊓ _), Hulls.excess_sup_eq_add₅, add_right_inj]
  refine le_antisymm ?_ (by gcongr 1; exact i)
  grw [← le, Hulls.exc_sup_eq_sub_of_le (inf_le_inf_right _ l), excess_inf_sup_of_on_compl₂ n a (w _) b, excess_inf_sup_of_on_compl₂ c a (w _) b, excess_inf_sup_of_on_compl₂ n (Class.sup _ a c) (w _) b, Hulls.exc_sup_eq_sub_of_le l,
    _root_.sub_mul]

end Blocks
open Blocks

theorem sub_hamming_zero (X : SubsystemClass Ω) (n) : (X.hamming n 0).sub = X.whole ^ n := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  simp [sub_hamming]

theorem Over.share_hamming (x : X.Over k F) (q s) : (X.hamming q s).share = binTail X.share q s := by
  rw [share, div_eq_iff (x.hamming ..).whole.pos.ne', whole_hamming, Sys.rank_pow]
  induction q, s using binTail.induct with
  | case1 q => simp [sub_hamming_zero]
  | case2 s => simp [SubsystemClass.hamming]
  | case3 q s a b =>
    obtain ⟨Q, -, e, h, -⟩ := exists_pieces x q s
    simp only [Nat.succ_eq_add_one, h, Sys.rank_mul, e, a, b, rank_sub x, binTail_succ]; ring

theorem hamming_hamming_le (X : SubsystemClass Ω) (m r q s) : (X.hamming m r).hamming q s ≤ X.hamming (q * m) (s * r) := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, T, p, t, c, n, a⟩ := exists_copies_three C N A
  have u := Set.countable_iUnion fun i => t.image (g i)
  obtain ⟨h, p', -⟩ := exists_copies ℕ Set.countable_empty u u (Set.empty_disjoint _)
  have o {Z : Ω.Sub Unit} (z : On T Z) (i) : On (⋃ i, g i '' T) (perm (g i) Z) := On.mono (On.image z _) (Set.subset_iUnion (fun i => g i '' T) i)
  have P : Copies ∅ T fun i : ℕ × ℕ => h i.1 * g i.2 := ⟨by simp, by simp, fun i j e => by
    simp only [Perm.coe_mul, Set.image_comp]
    by_cases f : i.1 = j.1
    · exact f ▸ (Set.disjoint_image_iff (h _).injective).2 (p.pairwise fun f' => e (Prod.ext f f'))
    · exact (p'.pairwise f).mono (Set.image_mono (Set.subset_iUnion (fun i => g i '' T) _)) (Set.image_mono (Set.subset_iUnion (fun i => g i '' T) _))⟩
  have n' := Class.finsetInf (s := range m) _ fun i _ => o n i
  have c' : On _ (words g C N (range m) r) := Class.inf _ n' (Class.atLeast _ fun i _ => o c i)
  have a' := Class.finsetSup (s := range m) _ fun i _ => o a i
  rw [show q * m = #(range q ×ˢ range m) by simp, hamming_card P c n a, hamming_eq p c n a, ← words, hamming_eq p' c' n' a']
  simp only [inf_product_left, sup_product_left, Hom.map_finsetInf, Hom.map_finsetSup, ← perm_mul]
  refine subsystemClassMk_le (inf_le_inf_left _ (atLeast_le_iff.2 fun v l e => ?_))
  grw [← e, ← atLeast_mono (product_subset_product_left l) fun _ _ => le_rfl, ← inf_atLeast_le (P.indep c c)]
  exact inf_mono_fun fun _ _ => by simp [words, perm_mul]

theorem covers_sup_pow (x : (subsystemClassMk C N A).Over k F) (y : (subsystemClassMk Z N A).Over k F) (h : exc (C ⊔ Z) A = exc N A) {b} (l : s + b ≤ q + 1) :
    Sys.Covers k (binTail (subsystemClassMk Z N A).share q b) ((subsystemClassMk C N A).hamming q s).sub (sys (C ⊔ Z) A ^ q) := fun M m Λ z => by
  have j := (over_sub (x.sup y) (by simp [h, (over_subsystemClassMk.1 x).2.2.2.2])).pow q
  have v := Sys.source_mem_mul (sub_source (x.hamming q s)) m.1
  have a : (sys (C ⊔ Z) A ^ q * M).raw k Λ ≤ (((subsystemClassMk C N A).hamming q s).sub * M).raw k Λ + (((subsystemClassMk Z N A).hamming q b).sub * M).raw k Λ := by
    obtain ⟨T, t, c, o, n, a⟩ := Site.exists_large ((eventually_on C).and ((eventually_on Z).and ((eventually_on N).and (eventually_on A))))
    obtain ⟨g, p, -⟩ := exists_copies ℕ Set.countable_empty t t (Set.empty_disjoint _)
    have e := sys_pow_card p (Class.sup _ c o) a (range q)
    rw [card_range] at e
    simp only [e, hamming_eq p c n a, hamming_eq p o n a, sub_subsystemClassMk, ← words.eq_1]
    refine (Sys.unnormalizedHull_mul_mono z (le_words_sup p c o n (over_subsystemClassMk.1 x).2.1 (over_subsystemClassMk.1 y).2.1 (by simpa using l)) le_rfl M).trans ?_
    generalize words g C N _ _ = D, words g Z N _ _ = E, (range q).sup (fun i => perm (g i) A) = B
    obtain ⟨P, Q, S, d, e, b, -, p, q, rfl⟩ := M.exists_apart₄ D E B B
    simpa [sys_mul d b p q, sys_mul e b p q, sys_mul (Class.sup _ d e) b p q, (On.indep_compl d p).sup_inf (On.indep_compl e p)] using unnormalisedHull_sup_le z ..
  rw [sub_subsystemClassMk] at j
  grw [Sys.raw_le_mul_rank (Sys.source_mem_mul (sub_source (y.hamming q b)) m.1) z, ← Sys.rank_mul_hull v z, (j.top.mul m).raw_eq_rank_mul_hull] at a
  simp only [Sys.rank_mul, rank_sub (x.hamming ..), rank_sub (y.hamming ..), y.share_hamming, whole_hamming, whole_subsystemClassMk, Sys.rank_pow, Sys.rank_sys, h] at a
  have p := mul_pos (pow_pos (over_subsystemClassMk.1 x).2.2.2.2 q) m.pos
  grw [← mul_le_of_le_one_left (Sys.hull_nonneg (X := ((subsystemClassMk C N A).hamming q s).sub * M) z) (x.hamming q s).share_le_one]
  exact le_of_mul_le_mul_left (by linarith) p

theorem Over.covers_hamming [Complete Ω] (x : X.Over k F) (r : k.Rich) (p : 0 < X.share) (p' : 0 < (X.hamming q s).share) :
    Sys.Covers k 0 (X.hamming q s).sub (X.sub ^ s) := fun M m Λ z => by
  have o := (over_sub (x.hamming q s) p').top.mul m
  suffices ((X.hamming q s).sub * M).rank * (X.sub ^ s * M).hull k Λ ≤ ((X.hamming q s).sub * M).raw k Λ by
    rw [o.raw_eq_rank_mul_hull] at this; simpa using le_of_mul_le_mul_left this o.pos
  clear o p'
  induction q, s using binTail.induct generalizing M with
  | case1 q =>
    grw [mul_comm _ M, ← Sys.unnormalizedHull_le_mul r m.1 (sub_source (x.hamming ..)) z, m.raw_eq_rank_mul_hull]
    simp; linarith
  | case2 s => simpa [rank_sub (x.hamming ..), x.share_hamming] using Sys.unnormalised_nonneg z
  | case3 q s a b =>
    obtain ⟨Q, c, -, e, h⟩ := exists_pieces x q s
    have := Q.rank_nonneg
    grw [← h M Λ z, mul_rotate Q, ← Sys.unnormalizedHull_le_mul r (Sys.source_mem_mul (sub_source (x.hamming ..)) m.1) c z, ← a M m, mul_comm X.sub, mul_assoc (sub _),
      ← b _ ((over_sub x p).top.mul m)]
    simp only [Nat.succ_eq_add_one, Sys.rank_mul, e, pow_succ, mul_assoc]
    linarith

end RankTwoForms.SubsystemClass
