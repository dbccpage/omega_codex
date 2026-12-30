import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Homology.ApproximateExactSequence

noncomputable section

namespace SteinbergRankThree.Picard.Homology
open GaussianFoundations Finset

variable {L : Lin} {α σ : Type} [Finite α] [Fintype σ] [LinearOrder σ]

def term (a : α) : L.Map (α × Unit) Unit := (Lin.Map.ofMat (.pull (a, ·))).copy (fun x i => x (a, i)) (by simp)

def chain (x : α → Unit → L.M) (p : α × Unit) : L.M := x p.1 p.2

@[simp] theorem term_chain (x : α → Unit → L.M) (a) : term a (chain x) = x a := rfl

theorem term_tuple {ι : Type} [Finite ι] (f : α → L.Map ι Unit) (a x) : term a (Lin.Map.tuple f x) = f a x := rfl

theorem chain_ext {x y : α × Unit → L.M} (h : ∀ a, term a x = term a y) : x = y := funext fun p => congrFun (h p.1) p.2

theorem mem_terms {X : α → L.Sub Unit} {x} : x ∈ Lin.Sub.pi X ↔ ∀ a, term a x ∈ X a := Lin.Sub.mem_pi

structure Cube (L : Lin) (σ : Type) where
  (top bot : Finset σ → L.Sub Unit)
  edge : Finset σ → σ → L.Map Unit Unit

def sign (I : Finset σ) (c : σ) : ℤ := (-1) ^ #(I.filter (· < c))

omit [Fintype σ] in
@[simp] theorem sign_sign {G : Type*} [AddCommGroup G] (I : Finset σ) (c) (x : G) : sign I c • sign I c • x = x := by
  simp [sign, smul_smul, ← mul_pow]

namespace Cube

variable (K : Cube L σ) {I J : Finset σ} {c : σ} {x : Finset σ × Unit → L.M} {r : ℕ}

structure Good : Prop where
  top {I c x : _} : c ∈ I → x ∈ K.top (I.erase c) → K.edge I c x ∈ K.top I
  bot {I c x : _} : c ∈ I → x ∈ K.bot (I.erase c) → K.edge I c x ∈ K.bot I
  comm {I : Finset σ} {a b x : _} : a ∈ I → b ∈ I → a ≠ b → x ∈ K.top ((I.erase a).erase b) →
    K.edge I a (K.edge (I.erase a) b x) = K.edge I b (K.edge (I.erase b) a x)

def step (c : σ) : L.Map (Finset σ × Unit) (Finset σ × Unit) :=
  .tuple fun I => if c ∈ I then sign I c • (K.edge I c).comp (term (I.erase c)) else 0

theorem term_step : term I (K.step c x) = if c ∈ I then sign I c • K.edge I c (term (I.erase c) x) else 0 := by
  rw [step, term_tuple]; split_ifs <;> rfl

def D (J : Finset σ) := ∑ c ∈ J, K.step c

theorem D_insert (n : c ∉ J) : K.D (insert c J) x = K.step c x + K.D J x := by rw [D, sum_insert n]; rfl

theorem term_D : term I (K.D J x) = ∑ c ∈ J ∩ I, sign I c • K.edge I c (term (I.erase c) x) := by simp [D, term_step]

def cx : Cx L (Finset σ × Unit) := ⟨.pi K.top, .pi K.bot, K.D univ⟩

def span (J I : Finset σ) := J.sup (fun c => (K.edge I c).image (K.top (I.erase c))) ⊔ K.bot I

def below (r : ℕ) : L.Sub (Finset σ × Unit) := .pi fun I => if #I < r then K.top I else ⊥

variable {K}

theorem mem_top : x ∈ K.cx.top ↔ ∀ I, term I x ∈ K.top I := mem_terms

theorem mem_bot : x ∈ K.cx.bot ↔ ∀ I, term I x ∈ K.bot I := mem_terms

theorem mem_below : x ∈ K.below r ↔ x ∈ K.cx.top ∧ ∀ I, r ≤ #I → term I x = 0 := by
  rw [below, mem_terms, mem_top, ← forall_and]
  refine forall_congr' fun I => ?_
  rw [← not_lt]; split_ifs with h <;> simp +contextual [h]

theorem D_mem {A : L.Sub Unit} (h : ∀ c ∈ J, c ∈ I → K.edge I c (term (I.erase c) x) ∈ A) : term I (K.D J x) ∈ A :=
  K.term_D ▸ sum_mem fun c m => zsmul_mem (h c (mem_inter.1 m).1 (mem_inter.1 m).2) _

theorem D_congr {y} (h : ∀ c ∈ J, c ∈ I → term (I.erase c) x = term (I.erase c) y) : term I (K.D J x) = term I (K.D J y) := by
  simp only [term_D]; exact sum_congr rfl fun c m => by rw [h c (mem_inter.1 m).1 (mem_inter.1 m).2]

theorem bot_le_span : K.bot I ≤ K.span J I := le_sup_right

theorem D_mem_span (m : x ∈ K.cx.top) : term I (K.D J x) ∈ K.span J I := D_mem fun _ k _ =>
  (le_sup_of_le_left (le_sup (f := fun c => (K.edge I c).image (K.top (I.erase c))) k) : _ ≤ K.span J I) (Lin.Map.mem_image.2 ⟨_, mem_top.1 m _, rfl⟩)

theorem bounds_below (b : x ∈ K.cx.bounds) (m : x ∈ K.below (r + 1)) : ∃ y ∈ K.below r, x - K.cx.D y ∈ K.cx.bot := by
  obtain ⟨y, t, e⟩ := Cx.mem_bounds.1 b
  refine ⟨chain fun I => if #I < r then term I y else 0, mem_terms.2 fun I => ?_, mem_bot.2 fun I => ?_⟩
  · rw [term_chain]; split_ifs; exacts [mem_top.1 t I, zero_mem _]
  rw [map_sub, cx]
  obtain l | l := lt_or_ge #I (r + 1)
  · rw [D_congr (y := y) fun c _ k => by simp [show #(I.erase c) < r by have := card_erase_add_one k; omega]]
    exact mem_bot.1 e I
  · rw [D_congr (y := 0) fun c _ k => by simp [show ¬#(I.erase c) < r by have := card_erase_add_one k; omega]]
    simp [(mem_below.1 m).2 I l]

namespace Good

variable (h : K.Good)
include h

theorem D_top (m : x ∈ K.cx.top) : K.D J x ∈ K.cx.top := mem_top.2 fun _ => D_mem fun _ _ k => h.top k (mem_top.1 m _)

theorem step_step (m : x ∈ K.cx.top) {a b} (l : a < b) : K.step a (K.step b x) + K.step b (K.step a x) = 0 := chain_ext fun I => by
  by_cases p : a ∈ I <;> by_cases q : b ∈ I <;> simp [term_step, p, q, l.ne, l.ne']
  rw [h.comm p q l.ne (mem_top.1 m _), erase_right_comm (a := b), smul_smul, smul_smul, ← add_smul]
  simp only [sign, filter_erase]
  rw [erase_eq_of_notMem (a := b) (s := I.filter _) (by simp [l.le]), ← card_erase_add_one (s := I.filter (· < b)) (mem_filter.2 ⟨p, l⟩)]
  simp [pow_succ, mul_comm]

theorem D_D (m : x ∈ K.cx.top) : K.D J (K.D J x) = 0 := by
  simp only [D, Lin.Map.sum_apply, map_sum, ← sum_product']
  have z c : K.step c (K.step c x) = 0 := chain_ext fun I => by simp [term_step]
  refine sum_involution (fun p _ => p.swap) (fun ⟨a, b⟩ _ => ?_) (by grind) (by grind) (by simp)
  obtain l | rfl | l := lt_trichotomy a b
  · simpa [add_comm] using h.step_step m l
  · simp [z]
  · simpa [add_comm] using h.step_step m l

theorem cx : K.cx.Good := ⟨h.D_top, fun m => mem_bot.2 fun _ => D_mem fun _ _ k => h.bot k (mem_bot.1 m _), h.D_D⟩

theorem exact_face (r : ∀ I, ∀ c ∈ I, ∀ J ⊆ I.erase c, ∀ x ∈ K.top (I.erase c), K.edge I c x ∈ K.span J I → x ∈ K.span J (I.erase c)) {T}
    (l : J ⊆ T) (m : x ∈ K.cx.top) (z : ∀ I, I ∪ J = T → term I (K.D J x) ∈ K.bot I) (t : term T x ∈ K.span J T) :
    ∃ y ∈ K.cx.top, ∀ I, I ∪ J = T → term I (x - K.D J y) ∈ K.bot I := by
  induction J using Finset.induction generalizing T x with
  | empty => exact ⟨0, zero_mem _, by simpa [span] using t⟩
  | insert c J n ih =>
  obtain ⟨k, l⟩ := insert_subset_iff.1 l
  have l' : J ⊆ T.erase c := subset_erase.2 ⟨l, n⟩
  have out {I} (o : c ∉ I) (x) : term I (K.D (insert c J) x) = term I (K.D J x) := by simp [D_insert _ n, term_step, o]
  rw [span, sup_insert, sup_assoc, mem_image_sup] at t
  obtain ⟨u, p, t⟩ := t
  obtain ⟨y₀, m₀, e₀⟩ := ih l' m (fun I e => out (I := I) (by grind) x ▸ z I (by rw [union_insert, e, insert_erase k])) <|
    r T c k J l' _ (mem_top.1 m _) <| by
      simpa [D_insert _ n, term_step, k] using
        zsmul_mem (sub_mem (bot_le_span (J := J) (z T (union_eq_left.2 (insert_subset k l)))) (D_mem_span m)) (sign T c)
  obtain ⟨y, my, ey, e⟩ : ∃ y ∈ K.cx.top, term (T.erase c) y = sign T c • u ∧ ∀ I, I ∪ J = T.erase c → term I (x - K.D (insert c J) y) ∈ K.bot I := by
    refine ⟨chain fun I => if I = T.erase c then sign T c • u else term I y₀, mem_top.2 fun I => ?_, by simp, fun I e => ?_⟩
    · rw [term_chain]; split_ifs with e; exacts [e ▸ zsmul_mem p _, mem_top.1 m₀ I]
    · rw [map_sub, out (by grind), D_congr (y := y₀) fun a j _ => by simp [show I.erase a ≠ T.erase c from fun e => by simpa [← e] using l' j]]
      exact e₀ I e
  obtain ⟨y₁, m₁, e₁⟩ := ih (x := x - K.D (insert c J) y) l (sub_mem m (h.D_top my)) (fun I q => by
    have i : c ∈ I := by grind
    have z : term I (K.D (insert c J) (x - K.D (insert c J) y)) ∈ K.bot I := by simpa [h.D_D my] using z I (by grind)
    rw [D_insert _ n, map_add, term_step] at z; simp only [i, ite_true] at z
    exact (add_mem_cancel_left (zsmul_mem (h.bot i (e _ (by grind))) _)).1 z) (by
    simpa [D_insert _ n, term_step, k, ey, sub_sub] using sub_mem (H := K.span J T) t (D_mem_span my))
  refine ⟨y + chain fun I => if c ∈ I then term I y₁ else 0, add_mem my (mem_top.2 fun I => ?_), fun I q => ?_⟩
  · rw [term_chain]; split_ifs; exacts [mem_top.1 m₁ I, zero_mem _]
  rw [map_add, ← sub_sub, map_sub]
  generalize x - K.D (insert c J) y = x at e e₁
  by_cases i : c ∈ I
  · rw [D_insert _ n, map_add, D_congr (y := y₁) fun a j _ => by simp [show c ∈ I.erase a by grind]]
    simpa [term_step] using e₁ I (by grind)
  · rw [D_congr (y := 0) (by simp [i])]
    simpa using e I (by rw [← q, union_insert, erase_insert (by simp [i, n])])

theorem exact_below (r : ∀ I, ∀ c ∈ I, ∀ J ⊆ I.erase c, ∀ x ∈ K.top (I.erase c), K.edge I c x ∈ K.span J I → x ∈ K.span J (I.erase c)) {n}
    (l : n ≤ Fintype.card σ) : K.below n ⊓ K.cx.cycles ≤ K.cx.bounds := fun x m => by
  obtain ⟨t, z⟩ := mem_below.1 m.1
  obtain ⟨y, t, e⟩ := h.exact_face r (subset_refl univ) t (fun I _ => mem_bot.1 (Cx.mem_cycles.1 m.2).2 I) (by simp [z univ l])
  exact Cx.mem_bounds.2 ⟨y, t, mem_bot.2 fun I => e I (by simp)⟩

end Good

def last : L.Map Unit (Finset σ × Unit) := .tuple fun I => if I = univ then 1 else 0

@[simp] theorem term_last (y : Unit → L.M) : term I (last y) = if I = univ then y else 0 := by rw [last, term_tuple]; split_ifs <;> rfl

theorem last_mem {X : Finset σ → L.Sub Unit} {y} (m : y ∈ X univ) : last y ∈ Lin.Sub.pi X := mem_terms.2 fun I => by
  by_cases e : I = univ <;> simp [e, m]

theorem D_last (y) : K.D J (last y) = 0 := chain_ext fun I => by
  rw [D_congr (y := 0) fun c _ _ => by simp [show I.erase c ≠ univ from fun e => by simpa [e] using notMem_erase c I], map_zero]

theorem term_bounds (m : x ∈ K.cx.bounds) : term univ x ∈ K.span univ univ := by
  obtain ⟨y, t, e⟩ := Cx.mem_bounds.1 m
  simpa [cx] using add_mem (bot_le_span (J := univ) (mem_bot.1 e univ)) (D_mem_span t)

theorem preimage_last : last.preimage K.cx.bounds = K.span univ univ := by
  refine le_antisymm (fun y m => by simpa using term_bounds (Lin.Map.mem_preimage.1 m)) (sup_le (Finset.sup_le fun c _ => ?_) fun y m => ?_)
  · refine Lin.Map.image_le_iff.2 fun y m => ?_
    simp only [Lin.Map.mem_preimage, Cx.mem_bounds]
    refine ⟨chain fun I => if I = univ.erase c then sign univ c • y else 0, mem_top.2 fun I => ?_, mem_bot.2 fun I => ?_⟩
    · rw [term_chain]; split_ifs with e; exacts [e ▸ zsmul_mem m _, zero_mem _]
    rw [map_sub, cx]
    by_cases e : I = univ
    · simp [e, term_D, erase_inj, apply_ite]
    · rw [D_congr (y := 0) fun a _ i => ?_]; · simp [e]
      suffices I.erase a ≠ univ.erase c by simp [this]
      intro q
      obtain rfl : a = c := by simpa [q] using notMem_erase a I
      exact e (erase_injOn' a i (mem_univ a) q)
  · exact Lin.Map.mem_preimage.2 ((le_sup_right : _ ≤ K.cx.bounds) (last_mem m))

end Cube

end SteinbergRankThree.Picard.Homology
