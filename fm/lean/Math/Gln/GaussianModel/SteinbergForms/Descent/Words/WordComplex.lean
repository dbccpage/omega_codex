import Gln.GaussianModel.SteinbergForms.Descent.Words.UniformBounds
import Gln.GaussianModel.SteinbergForms.Descent.Words.InjectiveWords

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Lin.Sub List
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} {I n M N : Type} [Fintype I] [DecidableEq I] [Finite n] [AddCommGroup M] [AddCommGroup N] {F G B D : Set (List I)} {w : List I}
set_option linter.unusedSectionVars false

variable (Ω) in
@[ext] structure Obj where
  (top rel : Ω.Sub Unit)
  le : rel ≤ top

def Obj.dim [Ranked Ω] (X : Obj Ω) : ℝ := exc X.top X.rel

def els (X : Ω.Sub Unit) : AddSubgroup Ω.M := X.group.comap (Pi.constAddMonoidHom ..)
theorem mem_elements₄ {X : Ω.Sub Unit} {m} : m ∈ els X ↔ (fun _ => m) ∈ X := .rfl
@[simp] theorem elements_bot₂ : els (⊥ : Ω.Sub Unit) = ⊥ := by ext; simp [mem_elements₄, funext_iff]
@[simp] theorem elements_top : els (⊤ : Ω.Sub Unit) = ⊤ := rfl

def ap (f : Ω.Map Unit Unit) : Ω.M →+ Ω.M := .mk' (fun m => f (fun _ => m) ()) fun a b => congrFun (map_add f (fun _ => a) fun _ => b) ()
theorem ap_mem {f : Ω.Map Unit Unit} {X m} (h : m ∈ els X) : ap f m ∈ els (f.image X) := mem_image.2 ⟨_, h, rfl⟩
@[simp] theorem ap_zero : ap (0 : Ω.Map Unit Unit) = 0 := rfl

variable (n) in
def each (f : Ω.Map Unit Unit) : Ω.Map n n := (Lin.Map.ofMat (.pull (·, ()))).comp ((f.right n).comp (.ofMat (.pull Prod.fst)))
@[simp] theorem each_apply (f : Ω.Map Unit Unit) (x i) : each n f x i = ap f (x i) := by simp [each, ap]

variable (I) in
abbrev Word := {w : List I // w.Nodup}

def fill : (Word I → M) →+ List I → M := .mk' (fun x w => if h : w.Nodup then x ⟨w, h⟩ else 0) fun _ _ => by ext; dsimp; split <;> simp
@[simp] theorem fill_val (x : Word I → M) (w : Word I) : fill x w = x w := dif_pos w.2
theorem fill_of_nodup (x : Word I → M) (h : w.Nodup) : fill x w = x ⟨w, h⟩ := dif_pos h
theorem fill_eq_zero (x : Word I → M) (h : ¬w.Nodup) : fill x w = 0 := dif_neg h
theorem fill_natural (g : M →+ N) (x : Word I → M) : fill (fun w => g (x w)) = fun w => g (fill x w) := by
  ext w; by_cases h : w.Nodup; exacts [by simp [fill_of_nodup _ h], by simp [fill_eq_zero _ h]]

def del (x : List I → M) : List I → M
  | [] => ∑ a, x [a]
  | b :: w => ∑ a, x (a :: b :: w) - del (fun u => x (b :: u)) w

theorem del_natural (g : M →+ N) (x : List I → M) : del (fun w => g (x w)) w = g (del x w) := by induction w generalizing x <;> simp [del, *]

theorem del_sub (x y : List I → M) : del (fun w => x w - y w) w = del x w - del y w := by
  induction w generalizing x y <;> simp [del, *]; abel

theorem del_sum (x : I → List I → M) : del (fun w => ∑ a, x a w) w = ∑ a, del (x a) w := by
  simpa [Finset.sum_fn] using map_sum (AddMonoidHom.ofMapSub (del · w) (del_sub (M := M))) x .univ

theorem del_add (x y : List I → M) : del (fun w => x w + y w) w = del x w + del y w := map_add (AddMonoidHom.ofMapSub (del · w) del_sub) x y

theorem del_del (x : List I → M) : del (del x) w = 0 := by
  induction w generalizing x with
  | nil => simp only [del, Finset.sum_sub_distrib]; rw [Finset.sum_comm, sub_self]
  | cons b w i => simp only [del, Finset.sum_sub_distrib, del_sub, del_sum, i]; rw [Finset.sum_comm]; abel

theorem del_mem {x : List I → M} {H : AddSubgroup M} (h : ∀ u, w <+ u → u.length = w.length + 1 → x u ∈ H) : del x w ∈ H := by
  induction w generalizing x with
  | nil => exact sum_mem fun _ _ => h _ (by simp) rfl
  | cons b w i => exact sub_mem (sum_mem fun _ _ => h _ (by simp) rfl) (i fun u s e => h _ (by simpa) (by simpa))

variable (I) in
def bdry : Mat (Word I) (Word I) := .of (fun x w => del (fill x) w.1) fun g x w => by rw [fill_natural, del_natural]

theorem fill_bdry (x : Word I → M) : fill ((bdry I).app x) = del (fill x) := funext fun w => by
  by_cases h : w.Nodup
  · simp [fill_of_nodup _ h, bdry]
  exact (fill_eq_zero _ h).trans (del_mem (H := ⊥) fun u s _ => fill_eq_zero x fun n => h (n.sublist s)).symm

variable (q : I → Ω.Map Unit Unit) {x : Word I → Ω.M}

def diff : Ω.Map (Word I) (Word I) :=
  .ofMat (bdry I) + ∑ a, (each _ (q a)).comp (.ofMat (.of (fun x w => fill x (a :: w.1)) fun g x w => by rw [fill_natural]))

@[simp] theorem diff_zero : diff (0 : I → Ω.Map Unit Unit) = .ofMat (bdry I) := by ext; simp [diff]

variable {q} in
theorem hasMap_diff {C : Class Ω} (h : ∀ a, C.HasMap (q a)) : C.HasMap (diff q) :=
  .add (.ofMat _) (.sum fun a _ => .comp (.comp (.ofMat _) (.comp (h a).right (.ofMat _))) (.ofMat _))

theorem fill_diff : fill (diff q x) = fun w => del (fill x) w + ∑ a, ap (q a) (fill x (a :: w)) := funext fun w => by
  rw [← fill_bdry]
  by_cases h : w.Nodup
  · simp [fill_of_nodup _ h, diff]
  · simp [fill_eq_zero, h]

theorem fill_diff_diff : fill (diff q (diff q x)) w = ∑ b, ∑ a, ap (q b * (1 + q a)) (fill x (a :: b :: w)) := by
  have e (a b m) : ap (q b * (1 + q a)) m = ap (q b) m + ap (q b) (ap (q a) m) := map_add (ap (q b)) m (ap (q a) m)
  simp [fill_diff, del_add, del_del, del_sum, del_natural, del, e, Finset.sum_add_distrib]; abel

variable {q} in
theorem fill_diff_zero (h : ∀ u, w <+ u → u.length = w.length + 1 → fill x u = 0) : fill (diff q x) w = 0 := by
  simpa [fill_diff, fun a => h (a :: w)] using del_mem (H := ⊥) h

structure Stable (A : Finset I → Ω.Sub Unit) : Prop where
  anti : Antitone A
  image {a t} : a ∉ t → (q a).image (A (insert a t)) ≤ A t

variable {q} in
theorem Stable.mem {A} (s : Stable q A) (h : ∀ u, w <+ u → fill x u ∈ els (A u.toFinset)) : fill (diff q x) w ∈ els (A w.toFinset) := by
  rw [fill_diff]
  refine add_mem (del_mem fun u r _ => s.anti (fun _ m => mem_toFinset.2 (r.subset (mem_toFinset.1 m))) (h u r)) (sum_mem fun a _ => ?_)
  by_cases m : a ∈ w
  · simp [fill_eq_zero, m]
  exact s.image (mt mem_toFinset.1 m) (ap_mem (by simpa using h (a :: w)))

def total (A : List I → Ω.Sub Unit) : Ω.Sub (Word I) := (pi fun w : Word I => A w).reindex (Equiv.prodPUnit _)

theorem mem_total' {A} : x ∈ total A ↔ ∀ w : Word I, x w ∈ els (A w) := by simp [total, mem_elements₄]

theorem mem_total {A} : x ∈ total A ↔ ∀ w, fill x w ∈ els (A w) := mem_total'.trans
  ⟨fun h w => by by_cases n : w.Nodup; exacts [fill_of_nodup x n ▸ h ⟨w, n⟩, by simp [fill_eq_zero, n]], fun h w => by simpa using h w⟩

theorem total_inf (A B : List I → Ω.Sub Unit) : total A ⊓ total B = total fun w => A w ⊓ B w := by ext; simp [mem_total, mem_elements₄, forall_and]
theorem total_const (A : Ω.Sub Unit) : (total fun _ : List I => A) = A.pow _ := by ext; simp only [mem_total', mem_pow, mem_elements₄]
theorem total_mono {A B : List I → Ω.Sub Unit} (h : ∀ w, A w ≤ B w) : total A ≤ total B := fun _ m => mem_total.2 fun w => h w (mem_total.1 m w)
theorem total_mem (C : Class Ω) {A : List I → Ω.Sub Unit} (h : ∀ w, C (A w)) : C (total A) := C.reindex (C.pi fun _ => h _)

theorem total_sup (A B : List I → Ω.Sub Unit) : total A ⊔ total B = total fun w => A w ⊔ B w :=
  le_antisymm (sup_le (total_mono fun _ => le_sup_left) (total_mono fun _ => le_sup_right)) fun x m => by
    choose a p b r e using fun w => mem_sup.1 (mem_elements₄.1 (mem_total'.1 m w))
    exact mem_sup.2 ⟨(a · ()), mem_total'.2 p, (b · ()), mem_total'.2 r, funext fun w => congrFun (e w) ()⟩

variable (U : Finset I → Obj Ω)

structure Acts : Prop where
  top : Stable q fun t => (U t).top
  rel : Stable q fun t => (U t).rel

open Classical in
def src (F : Set (List I)) : Ω.Sub (Word I) := total fun w => if w ∈ F then (U w.toFinset).top else ⊥

open Classical in
def nullSubspace (F : Set (List I)) : Ω.Sub (Word I) := total fun w => if w ∈ F then (U w.toFinset).rel else ⊤

def deg (F : Set (List I)) (a : ℕ) : Set (List I) := {w ∈ F | w.length = a}

variable {U q}

theorem mem_src : x ∈ src U F ↔ (∀ w, fill x w ∈ els (U w.toFinset).top) ∧ ∀ w ∉ F, fill x w = 0 := by
  rw [src, mem_total, ← forall_and]; exact forall_congr' fun w => by split <;> simp +contextual [*]

theorem mem_nullSubspace : x ∈ nullSubspace U F ↔ ∀ w ∈ F, fill x w ∈ els (U w.toFinset).rel := by rw [nullSubspace, mem_total]; exact forall_congr' fun w => by split <;> simp [*]
theorem src_mono (l : F ⊆ G) : src U F ≤ src U G := fun _ m => mem_src.2 ((mem_src.1 m).imp_right fun h w n => h w (mt (l ·) n))
theorem nullSubspace_anti (l : F ⊆ G) : nullSubspace U G ≤ nullSubspace U F := fun _ m => mem_nullSubspace.2 fun w h => mem_nullSubspace.1 m w (l h)

theorem src_union : src U (F ∪ G) = src U F ⊔ src U G := by
  simp only [src, total_sup]; congr 1; funext w; by_cases a : w ∈ F <;> by_cases b : w ∈ G <;> simp [a, b]

theorem Acts.src (h : Acts q U) (s : ∀ u ∈ F, ∀ w, w <+ u → u.length = w.length + 1 → w ∈ G) : (diff q).image (src U F) ≤ src U G :=
  image_le_iff.2 fun _ m => have ⟨a, b⟩ := mem_src.1 m
    mem_preimage.2 (mem_src.2 ⟨fun _ => h.top.mem fun u _ => a u, fun w n => fill_diff_zero fun u r e => b u fun m => n (s u m w r e)⟩)

theorem image_src_le (s : ∀ u ∈ F, ∀ w ∈ G, ¬w <+ u) : (diff q).image (src U F) ≤ nullSubspace U G := image_le_iff.2 fun _ m =>
  mem_preimage.2 (mem_nullSubspace.2 fun w k => by simp [fill_diff_zero fun u r _ => (mem_src.1 m).2 u (s u · w k r)])

variable [Ranked Ω] (U q)

theorem excess_total (A B : List I → Ω.Sub Unit) : exc (total A) (total B) = ∑ w : Word I, exc (A w) (B w) := by
  simp only [excess_eq_rank_sub_rank_inf₂, total_inf]; simp [total]

def size (F : Set (List I)) : ℝ := exc (src U F) (nullSubspace U F)
def rank (F G : Set (List I)) : ℝ := exc ((diff q).image (src U F)) (nullSubspace U G)
def homol (F : Set (List I)) (a : ℕ) : ℝ := size U (deg F a) - rank q U (deg F a) F - rank q U (deg F (a + 1)) F

open Classical in
theorem size_eq : size U F = ∑ w : Word I with w.1 ∈ F, (U w.1.toFinset).dim := by
  rw [size, src, nullSubspace, excess_total, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split <;> simp [Obj.dim]

variable {U q}

theorem rank_mono (a : F ⊆ B) (b : G ⊆ D) : rank q U F G ≤ rank q U B D := excess_mono₃ (Lin.Map.image_mono _ (src_mono a)) (nullSubspace_anti b)

theorem rank_le (h : ∀ u ∈ F, ∀ w ∈ G, w <+ u → u ∈ B) (k : ∀ u ∈ B, ∀ w ∈ G, w <+ u → u.length = w.length + 1 → w ∈ D) : rank q U F G ≤ rank q U B D := by
  refine (rank_mono (B := B ∪ F \ B) (by simp) .rfl).trans ?_
  grw [rank, src_union, Lin.Map.image_sup, excess_sup_le₂, excess_eq_zero₂.2 (image_src_le (F := F \ B) fun u m w n r => m.2 (h u m.1 w n r)), add_zero, rank, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  refine sub_le_sub_left (rk_mono fun y m => ⟨m.1, mem_nullSubspace.2 fun w g => ?_⟩) _
  obtain ⟨x, s, rfl⟩ := mem_image.1 m.1
  by_cases d : w ∈ D
  exacts [mem_nullSubspace.1 m.2 w d, by simp [fill_diff_zero fun u r e => (mem_src.1 s).2 u fun b => d (k u b w g r e)]]

theorem frobenius {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c d : α} (l : a ≤ b) (k : c ≤ d) : exc a c + exc b d ≤ exc b c + exc a d := by
  have := excess_mono₃ (le_refl d) (sup_le_sup_right l c)
  simp only [exc, sup_left_comm d, sup_eq_left.2 k] at *; linarith

theorem rank_union {a} (m : rank q U (deg B a) D ≤ rank q U (deg (B ∩ D) a) (B ∩ D)) :
    rank q U (deg B a) B + rank q U (deg D a) D ≤ rank q U (deg (B ∪ D) a) (B ∪ D) + rank q U (deg (B ∩ D) a) (B ∩ D) :=
  have b : deg B a ⊆ deg (B ∪ D) a := fun _ => And.imp_left .inl
  ((add_le_add (rank_mono .rfl Set.subset_union_left) (rank_mono (B := deg (B ∪ D) a) (fun _ => And.imp_left .inr) .rfl)).trans
    (frobenius (Lin.Map.image_mono _ (src_mono b)) (nullSubspace_anti Set.subset_union_right))).trans (add_le_add le_rfl m)

theorem homol_union (m : ∀ a, rank q U (deg B a) D ≤ rank q U (deg (B ∩ D) a) (B ∩ D)) (a) :
    homol q U (B ∪ D) a + homol q U (B ∩ D) a ≤ homol q U B a + homol q U D a := by
  have k (a) := rank_union (m a)
  have e : size U (deg (B ∪ D) a) + size U (deg (B ∩ D) a) = size U (deg B a) + size U (deg D a) := by
    simp only [size_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by by_cases w.1 ∈ B <;> by_cases w.1 ∈ D <;> simp [deg, *]
  unfold homol; linarith [k a, k (a + 1)]

theorem Meets.homol_le (m : Meets B D) (a) : homol q U (B ∪ D) a + homol q U (B ∩ D) a ≤ homol q U B a + homol q U D a :=
  homol_union (fun _ => rank_le (fun _ x _ y r => ⟨⟨x.1, (m x.1 y r).1⟩, x.2⟩) fun _ x _ y r _ => ⟨(m x.1.1 y r).2, y⟩) a

theorem Convex.le_homol (c : Convex F) (h : Acts q U) (a) : -exc ((diff q).image ((diff q).image (src U (deg F (a + 1))))) (nullSubspace U F) ≤ homol q U F a := by
  set Y := (diff q).image (src U (deg F (a + 1)))
  let O : Set (List I) := {w | w ∉ F ∧ ∃ u ∈ F, w <+ u}
  have y : Y ≤ src U (deg F a) ⊔ src U O := src_union (U := U) ▸ h.src fun u m w r e => (em (w ∈ F)).imp (⟨·, by have := m.2; omega⟩) (⟨·, u, m.1, r⟩)
  have o : src U O ≤ nullSubspace U F := fun x m => mem_nullSubspace.2 fun w k => by simp [(mem_src.1 m).2 w (·.1 k)]
  have r : (diff q).image (src U (deg F a) ⊓ (Y ⊔ nullSubspace U F)) ≤ (diff q).image Y ⊔ nullSubspace U F := image_le_iff.2 fun x ⟨m, l⟩ => by
    obtain ⟨v, p, z, n, rfl⟩ := mem_sup.1 l
    obtain ⟨s, i, t, j, rfl⟩ := mem_sup.1 (y p)
    have k : t + z ∈ src U (deg F a) := by simpa [add_assoc] using sub_mem (show _ ∈ src U _ from m) i
    have : diff q (t + z) ∈ nullSubspace U F := mem_nullSubspace.2 fun w _ => h.rel.mem fun u _ => by
      by_cases f : u ∈ F
      exacts [mem_nullSubspace.1 (add_mem (o j) n) u f, (mem_src.1 k).2 u (f ·.1) ▸ zero_mem _]
    refine mem_preimage.2 (mem_sup.2 ⟨_, mem_image.2 ⟨_, p, rfl⟩, diff q z, ?_, (map_add ..).symm⟩)
    simpa using sub_mem this (image_src_le (q := q) (F := O) (fun v ⟨n, u, m, r⟩ w k s => n (c m k s r)) (mem_image.2 ⟨_, j, rfl⟩))
  have e := (excess_mono₃ le_rfl r).trans (Lin.Map.excess_image_le₄ _ (src U (deg F a)) _)
  have t := excess_triangle₄ ((diff q).image (src U (deg F a))) ((diff q).image Y ⊔ nullSubspace U F) (nullSubspace U F)
  have s : size U (deg F a) = exc (src U (deg F a)) (nullSubspace U F) := by
    simp only [size, src, nullSubspace, excess_total]; exact Finset.sum_congr rfl fun w _ => by by_cases m : w.1 ∈ deg F a; exacts [by simp [m, m.1], by simp [m, exc]]
  rw [excess_eq_rank_sub_rank_inf₂ (src ..), inf_left_idem, ← excess_eq_rank_sub_rank_inf₂] at e
  have f := rk_mono (sup_le (le_sup_left (b := nullSubspace U F)) (sup_le (y.trans (sup_le_sup_left o _)) le_sup_right))
  rw [homol, s, rank, rank]; simp only [exc, sup_right_idem] at e t ⊢; linarith

variable {ι : Type*} {u : ι → ℝ} {U : ι → Finset I → Obj Ω} {q : ι → I → Ω.Map Unit Unit}

theorem Under.total {A B : ι → List I → Ω.Sub Unit} (h : ∀ w : List I, w.Nodup → Under u (A · w) (B · w)) :
    Under u (fun i => total (A i)) fun i => total (B i) := by
  simp only [Under, excess_total]; exact .sum fun w _ => h w w.2

variable (u U q) in
def Obeys (a b : I) (t : Finset I) : Prop := Under u (fun i => (q i b * (1 + q i a)).image (U i (insert a (insert b t))).top) fun i => (U i t).rel

theorem Convex.small (c : Convex F) (h : ∀ i, Acts (q i) (U i))
    (e : ∀ a b w, (a :: b :: w).Nodup → a :: b :: w ∈ F → w ∈ F → Obeys u U q a b w.toFinset) (a) : Small u fun i => -homol (q i) (U i) F a := by
  classical
  refine Small.mono (show Under .. from ?_) fun i => neg_le.1 (c.le_homol (h i) a)
  let s (w : List I) : Finset (I × I) := {p | (p.1 :: p.2 :: w).Nodup ∧ p.1 :: p.2 :: w ∈ F}
  refine .left (.total (A := fun i w => (s w).sup fun p => (q i p.2 * (1 + q i p.1)).image (U i (insert p.1 (insert p.2 w.toFinset))).top) fun w _ => ?_)
    fun i => image_le_iff.2 <| image_le_iff.2 fun x m => ?_
  · by_cases f : w ∈ F
    · simp only [f, ite_true]
      exact .finsetSup fun p m => e _ _ _ (Finset.mem_filter.1 m).2.1 (Finset.mem_filter.1 m).2.2 f
    · exact .of_le (by simp [f])
  simp only [mem_preimage, mem_total, fill_diff_diff]
  refine fun w => sum_mem fun b _ => sum_mem fun a _ => ?_
  by_cases k : (a, b) ∈ s w
  · exact Finset.le_sup (α := Ω.Sub Unit) k (ap_mem (by simpa using (mem_src.1 m).1 (a :: b :: w)))
  obtain k | k := not_and_or.1 fun h => k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  exacts [by simp [fill_eq_zero x k], by simp [(mem_src.1 m).2 _ (k ·.1)]]

theorem homol_le_size (q) (U : Finset I → Obj Ω) (a) : homol q U F a ≤ size U (deg F a) :=
  (sub_le_self _ (exc_nonneg ..)).trans (sub_le_self _ (exc_nonneg ..))

theorem small_homol {a} (h : ∀ w ∈ F, w.length ≠ a) : Small u fun i => homol (q i) (U i) F a := .of_nonpos fun _ =>
  (homol_le_size ..).trans_eq ((size_eq _).trans (Finset.sum_eq_zero fun w m => by simp only [Finset.mem_filter] at m; exact (h _ m.2.1 m.2.2).elim))

theorem glues (h : ∀ i, Acts (q i) (U i)) (e : ∀ a b w, (a :: b :: w).Nodup → a :: b :: w ∈ G → w ∈ G → Obeys u U q a b w.toFinset) (a) :
    Glues fun F => F ⊆ G → Small u fun i => homol (q i) (U i) F a where
  empty _ := small_homol nofun
  union b d m c s := by
    rw [Set.union_subset_iff] at s
    exact (((b s.1).add (d s.2)).add (c.small h (fun a b w n x y => e a b w n (s.1 x.1) (s.1 y.1)) a)).mono fun i => by
      linarith [m.homol_le (q := q i) (U := U i) a]

end SteinbergForms.ModuleWords
