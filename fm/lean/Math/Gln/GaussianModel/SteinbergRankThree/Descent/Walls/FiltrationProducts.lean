import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Wall
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.Height
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Product.Main

namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {A A' B B' Z : (Fun K.k).Sub Unit} {l l' m m' n : Multiset (Piece K)} {R : Set Site} {p p' : Piece K}
  {Y Y' : (Fun F.k).Sub Unit} {f g : ℝ → ℝ}

theorem Piece.part_eq (p : Piece K) (Y) : p.part e Y = exc (Y ⊓ Fun.map e.emb p.upper) (Fun.map e.emb p.lower) := by
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 ((Fun.map e.emb).mono p.le), part]

theorem Piece.part_nonneg (p : Piece K) (Y) : 0 ≤ p.part e Y := p.part_eq Y ▸ exc_nonneg ..

theorem Piece.part_mono (p : Piece K) (h : Y ≤ Y') : p.part e Y ≤ p.part e Y' := by rw [part_eq, part_eq]; gcongr

@[simp] theorem total_single : total e Y {p} f = p.part e Y * f p.slope := by simp [total]

@[simp] theorem total_append : total e Y (l + m) f = total e Y l f + total e Y m f := by simp [total]

theorem total_add : (total e Y l fun x => f x + g x) = total e Y l f + total e Y l g := by simp [total, mul_add]

theorem total_mul (c : ℝ) (f) : (total e Y l fun x => c * f x) = c * total e Y l f := by simp [total, mul_left_comm _ c, Multiset.sum_map_mul_left]

theorem total_le (h : ∀ p ∈ l, f p.slope ≤ g p.slope) : total e Y l f ≤ total e Y l g :=
  Multiset.sum_map_le_sum_map _ _ fun p m => mul_le_mul_of_nonneg_left (h p m) (p.part_nonneg Y)

theorem total_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ total e Y l f := le_of_eq_of_le (by simp [total]) (total_le (f := 0) fun _ _ => h _)

theorem total_mono (h : Y ≤ Y') (z : ∀ x, 0 ≤ f x) : total e Y l f ≤ total e Y' l f :=
  Multiset.sum_map_le_sum_map _ _ fun p _ => mul_le_mul_of_nonneg_right (p.part_mono h) (z _)

theorem Filters.subsheaf (h : Filters A B l) : K.S.V.Subsheaf A ∧ K.S.V.Subsheaf B ∧ A ≤ B := by
  induction h with
  | single p => exact ⟨p.lower_mem, p.upper_mem, p.le⟩
  | add _ _ a b => exact ⟨a.1, b.2.1, a.2.2.trans b.2.2⟩

theorem Filters.total_one (h : Filters A B l) (Y) : total e Y l (fun _ => 1) = rk (Y ⊓ Fun.map e.emb B) - rk (Y ⊓ Fun.map e.emb A) := by
  induction h with
  | single p => simp [Piece.part]
  | add _ _ a b => rw [total_append, a, b]; ring

theorem Filters.total_sup (h : Filters A B l) (le : Y' ≤ Fun.map e.emb A) : total e (Y' ⊔ Y) l f = total e Y l f := by
  induction h with
  | single p =>
    simp only [total_single, p.part_eq, exc]
    rw [sup_inf_assoc_of_le _ (le.trans ((Fun.map e.emb).mono p.le)), sup_right_comm, sup_eq_right.2 le, sup_comm]
  | add h _ a b => rw [total_append, total_append, a le, b (le.trans ((Fun.map e.emb).mono h.subsheaf.2.2))]

def Lie (R : Set Site) (l : Multiset (Piece K)) : Prop := ∀ p ∈ l, On R p.lower ∧ On R p.upper

@[simp] theorem lie_single : Lie R {p} ↔ On R p.lower ∧ On R p.upper := by simp [Lie]

@[simp] theorem lie_add : Lie R (l + m) ↔ Lie R l ∧ Lie R m := by simp only [Lie, Multiset.mem_add, or_imp]; exact forall_and

theorem Filters.on (h : Filters A B l) (o : Lie R l) : On R A ∧ On R B := by
  induction h with
  | single p => exact lie_single.1 o
  | add _ _ a b => exact ⟨(a (lie_add.1 o).1).1, (b (lie_add.1 o).2).2⟩

structure IsMul (R : Set Site) (Z : (Fun K.k).Sub Unit) (l l' m : Multiset (Piece K)) : Prop where
  slope : ∀ q ∈ m, ∃ p ∈ l, ∃ p' ∈ l', q.slope = p.slope + p'.slope
  lie (S) : On S Z → Lie S l → Lie S l' → Lie S m
  total {F : RankTwoForms.Ground} (e : K.Hom F) {Y Y'} (f) : On R Y → On Rᶜ Y' → total e (Y ⊓ Y') m f = total e Y l fun x => total e Y' l' fun y => f (x + y)

theorem IsMul.add_left (h : IsMul R Z l n m) (h' : IsMul R Z l' n m') : IsMul R Z (l + l') n (m + m') where
  slope := by have := h.slope; have := h'.slope; simp only [Multiset.mem_add]; grind
  lie S z a b := lie_add.2 ⟨h.lie S z (lie_add.1 a).1 b, h'.lie S z (lie_add.1 a).2 b⟩
  total e _ _ f a b := by simp only [total_append, h.total e f a b, h'.total e f a b]

theorem IsMul.add_right (h : IsMul R Z n l m) (h' : IsMul R Z n l' m') : IsMul R Z n (l + l') (m + m') where
  slope := by have := h.slope; have := h'.slope; simp only [Multiset.mem_add]; grind
  lie S z a b := lie_add.2 ⟨h.lie S z a (lie_add.1 b).1, h'.lie S z a (lie_add.1 b).2⟩
  total e _ _ f a b := by simp only [total_append, h.total e f a b, h'.total e f a b, total_add]

theorem rk_corner {Ω : Lin} [Tensor Ω] {Y A B Y' Z C : Ω.Sub Unit} (y : On R Y) (a : On R A) (b : On R B) (y' : On Rᶜ Y') (z : On Rᶜ Z) (c : On Rᶜ C)
    (ab : A ≤ B) (zc : Z ≤ C) : rk (Y ⊓ Y' ⊓ ((B ⊔ Z) ⊓ (A ⊔ C))) = rk (Y ⊓ Y') - exc Y B * exc Y' Z - (exc Y A - exc Y B) * exc Y' C := by
  have s : Y ⊓ Y' ⊓ (B ⊔ Z) ⊔ Y ⊓ Y' ⊓ (A ⊔ C) = Y ⊓ Y' ⊓ (B ⊔ C) := by
    refine le_antisymm (sup_le (by gcongr) (by gcongr)) ?_
    rw [kernel_inf_sup y b y' c]; apply sup_le_sup <;> order
  have r := rk_sup_add_inf (Y ⊓ Y' ⊓ (B ⊔ Z)) (Y ⊓ Y' ⊓ (A ⊔ C))
  rw [s, ← inf_inf_distrib_left] at r
  have u := excess_inf_sup_of_on_compl₂ y b y' z; have v := excess_inf_sup_of_on_compl₂ y a y' c; have w := excess_inf_sup_of_on_compl₂ y b y' c
  rw [excess_eq_rank_sub_rank_inf₂] at u v w
  linarith

theorem Piece.mul (p p' : Piece K) (o : Lie R {p}) (o' : Lie Rᶜ {p'}) (z : K.S.V.Subsheaf Z) (oz : On Rᶜ Z) (le : Z ≤ p'.lower) :
    ∃ m, Filters ((p.upper ⊔ Z) ⊓ (p.lower ⊔ p'.lower)) ((p.upper ⊔ Z) ⊓ (p.lower ⊔ p'.upper)) m ∧ IsMul R Z {p} {p'} m := by
  rw [lie_single] at o o'
  have a := p.lower_mem; have b := p.upper_mem; have a' := p'.lower_mem; have b' := p'.upper_mem
  refine ⟨_, .single ⟨_, _, p.slope + p'.slope, by in_class, by in_class, by grw [p'.le], fun Y y lo hi => ?_⟩, by simp, fun S z s t => ?_, fun e Y Y' f y y' => ?_⟩
  · have i : Y ⊓ (p.lower ⊔ p'.lower) = _ := le_antisymm (inf_le_inf_right _ (hi.trans inf_le_left)) (le_inf lo inf_le_right)
    have top : (p.upper ⊔ p'.lower) ⊓ (p.lower ⊔ p'.upper) = p.lower ⊔ p'.lower ⊔ p.upper ⊓ p'.upper := by
      rw [inf_comm, sup_inf_assoc_of_le _ (le_sup_of_le_left p.le), inf_comm, sup_comm p.upper, sup_inf_assoc_of_le _ p'.le, sup_assoc]
    have h := p.bound.mul p'.bound a b a' b' p.le p'.le o o' (Y := Y ⊔ (p.lower ⊔ p'.lower)) (by in_class) le_sup_right
      (sup_le (by grw [hi, le, top]) le_sup_left)
    have s := Slopes.submodular Slopes.nef_one y (Class.sup _ a a'); have r := rk_sup_add_inf Y (p.lower ⊔ p'.lower)
    rw [i] at s r
    linear_combination h + s + (p.slope + p'.slope) * r
  · obtain ⟨_, _⟩ := lie_single.1 s; obtain ⟨_, _⟩ := lie_single.1 t
    exact lie_single.2 ⟨by dsimp only; in_class, by dsimp only; in_class⟩
  · have r {C} (c : On Rᶜ C) (l : Z ≤ C) := rk_corner y ((Fun.map e.emb).on o.1) ((Fun.map e.emb).on o.2) y' ((Fun.map e.emb).on oz) ((Fun.map e.emb).on c)
      ((Fun.map e.emb).mono p.le) ((Fun.map e.emb).mono l)
    simp only [total_single, part, Hom.map_inf, Hom.map_sup, r o'.1 le, r o'.2 (le.trans p'.le), excess_eq_rank_sub_rank_inf₂]
    ring

theorem Filters.piece_mul (h : Filters A' B' l') (p : Piece K) (o : Lie R {p}) (o' : Lie Rᶜ l') (z : K.S.V.Subsheaf Z) (oz : On Rᶜ Z) (le : Z ≤ A') :
    ∃ m, Filters ((p.upper ⊔ Z) ⊓ (p.lower ⊔ A')) ((p.upper ⊔ Z) ⊓ (p.lower ⊔ B')) m ∧ IsMul R Z {p} l' m := by
  induction h with
  | single q => exact p.mul q o o' z oz le
  | add h _ a b =>
    obtain ⟨_, f, a⟩ := a (lie_add.1 o').1 le
    obtain ⟨_, g, b⟩ := b (lie_add.1 o').2 (le.trans h.subsheaf.2.2)
    exact ⟨_, f.add g, a.add_right b⟩

theorem Filters.mul (h : Filters A ⊤ l) (h' : Filters A' ⊤ l') (o : Lie R l) (o' : Lie Rᶜ l') : ∃ m, Filters (A ⊔ A') ⊤ m ∧
    (∀ q ∈ m, ∃ p ∈ l, ∃ p' ∈ l', q.slope = p.slope + p'.slope) ∧ (∀ S, Lie S l → Lie S l' → Lie S m) ∧
    ∀ {F : RankTwoForms.Ground} (e : K.Hom F) {Y Y'} (f), On R Y → On Rᶜ Y' → total e (Y ⊓ Y') m f = total e Y l fun x => total e Y' l' fun y => f (x + y) := by
  have all {A B l} (h : Filters A B l) (o : Lie R l) : ∃ m, Filters (A ⊔ A') (B ⊔ A') m ∧ IsMul R A' l l' m := by
    induction h with
    | single p => simpa [inf_eq_right.2 (sup_le_sup_right p.le A')] using h'.piece_mul p o o' h'.subsheaf.1 (h'.on o').1 le_rfl
    | add _ _ a b =>
      obtain ⟨_, f, a⟩ := a (lie_add.1 o).1
      obtain ⟨_, g, b⟩ := b (lie_add.1 o).2
      exact ⟨_, f.add g, a.add_left b⟩
  obtain ⟨m, f, i⟩ := all h o
  exact ⟨m, by simpa using f, i.slope, fun S a b => i.lie S (h'.on b).1 a b, i.total⟩

theorem subsheaf_change (e : K.Hom F) (a : K.S.V.Subsheaf A) : F.S.V.Subsheaf (Fun.map e.emb A) :=
  e.change.toChange_apply A ▸ ⟨e.change.toChange.field a.1, fun i => (e.change.toChange.bdl i a.1).2 (a.2 i)⟩

theorem Filters.degree_le (h : Filters A B l) (y : F.S.V.Subsheaf Y) :
    dot (1, 0) (F.S.chern (Y ⊓ Fun.map e.emb A)) - dot (1, 0) (F.S.chern (Y ⊓ Fun.map e.emb B)) ≤ total e Y l id := by
  induction h with
  | single p =>
    have a := subsheaf_change e p.lower_mem; have b := Class.inf _ y (subsheaf_change e p.upper_mem); have le := (Fun.map e.emb).mono p.le
    have s := Slopes.submodular Slopes.nef_one b a
    rw [inf_assoc, inf_eq_right.2 le] at s
    rw [total_single, p.part_eq, exc, id]
    linarith [safe_one e p.lower_mem p.upper_mem p.le p.bound (Class.sup _ b a) le_sup_right (sup_le inf_le_right le)]
  | add _ _ a b => rw [total_append]; linarith

theorem MeanWall.degree_le {μ X} (h : MeanWall e μ X) : F.S.Fixed X ∧ dot (1, 0) (F.S.cls X) ≤ μ := by
  obtain ⟨N, A, l, n, f, t, p, rfl⟩ := h
  have a := subsheaf_change e f.subsheaf.1
  have d := f.degree_le (e := e) (subsheaf_const n)
  rw [show Fun.map e.emb (⊤ : (Fun K.k).Sub Unit) = ⊤ by simp, inf_top_eq, Chern.const n, Chern.kernel n a.1, dot_smul_right, dot_zero_right] at d
  exact ⟨fixed_sys.2 ⟨n, a.1, p, Class.inf _ (subsheaf_const n) a⟩, le_of_mul_le_mul_left (by linarith) p⟩

end SteinbergRankThree.Descent.Walls
