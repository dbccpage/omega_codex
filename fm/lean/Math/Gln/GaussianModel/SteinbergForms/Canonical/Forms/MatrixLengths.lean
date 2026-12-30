import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.PermutationAction
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Independence

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology

abbrev Width := Fin 2 → ℝ

def dg : ℝ →+ Width := Pi.constAddMonoidHom _ _

@[simp] theorem diagonalEmbedding_apply₃ (t k) : dg t k = t := rfl
@[fun_prop] theorem continuous_diagonalEmbedding : Continuous dg := continuous_pi fun _ => continuous_id

macro "widths" : tactic => `(tactic| first | exact le_rfl | (refine Pi.le_def.2 fun k => ?_; (try dsimp); linarith))

def vol (m : ℕ) (v : Width) : ℝ := (∏ k, max (v k) 0) ^ m

variable {m : ℕ} {w w' : Width} {ε : ℝ}

theorem vol_nonneg (m v) : 0 ≤ vol m v := by unfold vol; positivity
@[gcongr] theorem vol_mono (h : w ≤ w') : vol m w ≤ vol m w' := by unfold vol; gcongr; apply h
@[fun_prop] theorem continuous_vol : Continuous (vol m) := by unfold vol; fun_prop
theorem vol_pos (h : ∀ k, 0 < w k) : 0 < vol m w := pow_pos (prod_pos fun k _ => lt_max_of_lt_left (h k)) _
theorem vol_eq (h : 0 ≤ w) : vol m w = (∏ k, w k) ^ m := by simp [vol, show ∀ k, 0 ≤ w k from h]
theorem vol_zero [NeZero m] {k} (h : w k ≤ 0) : vol m w = 0 := by rw [vol, prod_eq_zero (mem_univ k) (by simpa), zero_pow (NeZero.ne m)]

theorem small {f g : ℝ → ℝ} (h : f 0 < g 0) (a : ContinuousAt f 0 := by fun_prop) (b : ContinuousAt g 0 := by fun_prop) : ∀ᶠ t in 𝓝[>] 0, f t < g t :=
  nhdsWithin_le_nhds (a.eventually_lt b h)

theorem _root_.Filter.Eventually.pos {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] 0, P t) : ∃ t > 0, P t := (eventually_mem_nhdsWithin.and h).exists

class Filtered (A : Type) [Ring A] where
  form : Width → AddSubgroup A
  form_mono : Monotone form
  one_mem : 1 ∈ form 0
  mul_mem {v w x y} : x ∈ form v → y ∈ form w → x * y ∈ form (v + w)
  exists_form (x) : ∃ w, x ∈ form w

export Filtered (form)

variable {A : Type} [Ring A] [Filtered A] {x y : A} {a b c d a' b' T : Type}

theorem widen (h : x ∈ form w) (l : w ≤ w' := by widths) : x ∈ form w' := Filtered.form_mono l h
theorem one_form (l : 0 ≤ w := by widths) : (1 : A) ∈ form w := widen Filtered.one_mem l
theorem mul_form {u} (h : x ∈ form w) (k : y ∈ form w') (l : w + w' ≤ u := by widths) : x * y ∈ form u := widen (Filtered.mul_mem h k) l

theorem eventually_form (x : A) : ∀ᶠ t in atTop, x ∈ form (dg t) :=
  have ⟨w, h⟩ := Filtered.exists_form x; (eventually_all.2 fun k => eventually_ge_atTop (w k)).mono fun _ l => widen h l

theorem exists_width [Finite a] [Finite b] (f : Matrix a b A) : ∃ t ≥ 0, ∀ i j, f i j ∈ form (dg t) :=
  ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_form (f i j))).exists

def Maps (v : b → Width) (u : a → Width) (f : Matrix a b A) : Prop := ∀ i j, f i j ∈ form (u i - v j)

namespace Maps
variable {v : b → Width} {u : a → Width} {s : c → Width} {t : d → Width} {f : Matrix a b A}

theorem zero : Maps v u (0 : Matrix a b A) := fun _ _ => zero_mem _

theorem sub [DecidableEq a] {e : b → a} (l : ∀ j, v j ≤ u (e j)) : Maps v u (submatrix (1 : Matrix a a A) id e) := fun i j => by
  rw [submatrix_apply, one_apply]; split_ifs with h; exacts [one_form (sub_nonneg.2 (by simpa [← h] using l j)), zero_mem _]

theorem one [DecidableEq a] {v : a → Width} (l : v ≤ u := by rfl) : Maps v u (1 : Matrix a a A) := sub (e := id) l

theorem mul [Fintype b] {g : Matrix b c A} (h : Maps v u f) (k : Maps s v g) : Maps s u (f * g) := fun i j => sum_mem fun l _ => mul_form (h i l) (k l j)

theorem blocks {g h k} (p : Maps v u f) (q : Maps t u g) (r : Maps v s h) (o : Maps t s k) : Maps (Sum.elim v t) (Sum.elim u s) (fromBlocks f g h k) :=
  Sum.rec (fun i => Sum.rec (p i) (q i)) fun i => Sum.rec (r i) (o i)

end Maps

variable (A m) in
structure Len where
  len {a b : Type} [Fintype a] [Fintype b] : (b → Width) → Matrix a b A → ℝ
  left {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (v) (g : Matrix a b A) (f : Matrix b c A) : len v (g * f) ≤ len v f
  right {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {v u} (g : Matrix a b A) {f : Matrix b c A} : Maps v u f → len v (g * f) ≤ len u g
  blocks {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d] (v u) (f : Matrix a b A) (g : Matrix c d A) (h) :
    len (Sum.elim v u) (fromBlocks f 0 0 g) ≤ len v f + len u g ∧ len v f + len u g ≤ len (Sum.elim v u) (fromBlocks f h 0 g)
  unit (v) : len (fun _ => v) (1 : Matrix Unit Unit A) = vol m v

variable [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype a'] [Fintype b']

def size (m : ℕ) (v : b → Width) : ℝ := ∑ j, vol m (v j)

@[simp] theorem size_const : size m (fun _ : b => w) = Fintype.card b * vol m w := by simp [size]

namespace Len
variable (ℓ : Len m A) {v v' : b → Width} {u : b' → Width} {f f' : Matrix a b A} {g : Matrix a' b' A}

theorem le (X : Matrix a' a A) (C : Matrix b b' A) (h : Maps u v C) (e : X * (f * C) = g) : ℓ.len u g ≤ ℓ.len v f := e ▸ (ℓ.left ..).trans (ℓ.right _ h)

theorem le_left {g : Matrix a' b A} (X : Matrix a' a A) (e : X * f = g) : ℓ.len v g ≤ ℓ.len v f := e ▸ ℓ.left ..

theorem sub (r : a' → a) (k : b' → b) (e : ∀ i j, f (r i) (k j) = g i j) (l : ∀ j, u j ≤ v (k j) := by exact fun _ => le_rfl) : ℓ.len u g ≤ ℓ.len v f := by
  classical exact ℓ.le (submatrix 1 r id) _ (.sub l) (by ext; simp [mul_apply, one_apply, e])

theorem mono (f : Matrix a b A) (l : v ≤ v') : ℓ.len v f ≤ ℓ.len v' f := ℓ.sub id id (fun _ _ => rfl) l

theorem reindex (r : a' ≃ a) (k : b' ≃ b) (e : ∀ i j, f (r i) (k j) = g i j) (l : ∀ j, u j = v (k j) := by exact fun _ => rfl) : ℓ.len u g = ℓ.len v f :=
  (ℓ.sub r k e fun j => (l j).le).antisymm (ℓ.sub r.symm k.symm (by simp [← e]) (by simp [l]))

@[simp] theorem zero : ℓ.len v (0 : Matrix a b A) = 0 := by
  have e : ℓ.len (Sum.elim v v) (0 : Matrix (a ⊕ a) _ A) = ℓ.len v (0 : Matrix a b A) := (ℓ.le 0 0 .zero (by simp)).antisymm (ℓ.le 0 0 .zero (by simp))
  have := ℓ.blocks v v (0 : Matrix a b A) (0 : Matrix a b A) 0
  rw [fromBlocks_zero, e] at this; linarith

theorem nonneg (v) (f : Matrix a b A) : 0 ≤ ℓ.len v f := by simpa using ℓ.left v (0 : Matrix a a A) f

open Classical in
theorem add (f f' : Matrix a b A) : ℓ.len v (f + f') ≤ ℓ.len v f + ℓ.len v f' :=
  (ℓ.le (fromCols 1 1) (fromRows 1 1) (Sum.rec (Maps.one (u := v)) (Maps.one (u := v))) (by simp [fromBlocks_mul_fromRows, fromCols_mul_fromRows])).trans
    (ℓ.blocks v v f f' 0).1

theorem sum (s : Finset T) (f : T → Matrix a b A) : ℓ.len v (∑ t ∈ s, f t) ≤ ∑ t ∈ s, ℓ.len v (f t) := le_sum_of_subadditive _ ℓ.zero.le ℓ.add s f

theorem frobenius (X : Matrix c a A) (f : Matrix a b A) {C : Matrix b b' A} (h : Maps u v C) :
    ℓ.len u (f * C) + ℓ.len v (X * f) ≤ ℓ.len v f + ℓ.len u (X * (f * C)) := by
  classical
  exact (ℓ.blocks _ _ _ _ f).2.trans ((ℓ.le (fromBlocks 1 0 X (-1)) (fromBlocks C 1 1 0) (h.blocks .one .one .zero) (by simp [fromBlocks_multiply])).trans
    (ℓ.blocks _ _ _ _ 0).1)

theorem two {s : d → Width} {h : Matrix c d A} (r : a' → a) (C : Matrix b b' A) (r' : c → a) (k : d → b) (p : Maps u v C) (e : ∀ i j, (f * C) (r i) j = g i j)
    (z : ∀ i j, (f * C) (r' i) j = 0) (e' : ∀ i j, f (r' i) (k j) = h i j) (l : ∀ j, s j ≤ v (k j) := by exact fun _ => le_rfl) :
    ℓ.len u g + ℓ.len s h ≤ ℓ.len v f := by
  classical
  have := ℓ.frobenius (submatrix (1 : Matrix a a A) r' id) f p
  rw [show submatrix (1 : Matrix a a A) r' id * (f * C) = 0 by ext; rw [mul_apply]; simp [one_apply, z], zero, add_zero] at this
  exact (add_le_add (ℓ.sub r id e) (ℓ.sub id k (by simpa [mul_apply, one_apply]) l)).trans this

theorem triangle [Fintype T] [DecidableEq T] (r : T → a' → a) (k : T → b' → b) {u : T → b' → Width} {g : T → Matrix a' b' A}
    (e : ∀ t s i j, f (r t i) (k s j) = if t = s then g t i j else 0) (l : ∀ t j, u t j ≤ v (k t j) := by exact fun _ _ => le_rfl) :
    ∑ t, ℓ.len (u t) (g t) ≤ ℓ.len v f := by
  classical
  suffices ∀ S : Finset T, ∑ t ∈ S, ℓ.len (u t) (g t) ≤ ℓ.len v (of fun (i : S × a') => f (r i.1 i.2)) from (this _).trans (ℓ.sub _ id fun _ _ => rfl)
  intro S
  induction S using Finset.induction with
  | empty => exact ℓ.nonneg ..
  | insert t S n h =>
    grw [sum_insert n, h]
    refine ℓ.two (⟨t, by simp⟩, ·) _ (fun i => (⟨i.1, by simp⟩, i.2)) id (.sub (l t)) ?_ ?_ fun _ _ => rfl <;> simp [mul_apply, one_apply, e]
    grind

theorem diagonal [Fintype T] [DecidableEq T] (v : T → b → Width) (g : T → Matrix a b A) :
    ℓ.len (fun j : T × b => v j.1 j.2) (of fun (i : T × a) j => if i.1 = j.1 then g i.1 i.2 j.2 else 0) = ∑ t, ℓ.len (v t) (g t) := by
  classical
  refine le_antisymm (le_trans (le_of_eq ?_) <| (ℓ.sum (v := fun j : T × b => v j.1 j.2) univ fun t => of fun (i : T × a) (j : T × b) => if i.1 = t ∧ j.1 = t then g t i.2 j.2 else 0).trans <|
    sum_le_sum fun t _ => ℓ.le (of fun i k => if i.2 = k ∧ i.1 = t then 1 else 0) (of fun k j => if j.2 = k ∧ j.1 = t then 1 else 0) (fun k j => ?_) ?_)
    (ℓ.triangle .mk .mk fun _ _ _ _ => rfl)
  · congr; ext; simp [Matrix.sum_apply, ite_and, eq_comm]
  · rw [of_apply]; split; exacts [one_form (by simp [*]), zero_mem _]
  · ext; simp [mul_apply, ite_and]; grind

theorem copies [Fintype T] [DecidableEq T] (v : b → Width) (g : Matrix a b A) :
    ℓ.len (fun j : T × b => v j.2) (of fun (i : T × a) j => if i.1 = j.1 then g i.2 j.2 else 0) = Fintype.card T * ℓ.len v g := by
  simpa using ℓ.diagonal (fun _ : T => v) fun _ => g

@[simp] theorem one [DecidableEq b] : ℓ.len v (1 : Matrix b b A) = size m v := by
  simp only [size, ← ℓ.unit, ← diagonal]
  exact (ℓ.reindex (.prodPUnit _) (.prodPUnit _) (by simp [one_apply])).symm

theorem le_source (v) (f : Matrix a b A) : ℓ.len v f ≤ size m v := by classical simpa using ℓ.left v f 1
theorem le_target {u} (h : Maps v u f) : ℓ.len v f ≤ size m u := by classical simpa using ℓ.right (1 : Matrix a a A) h

theorem sylvester (f : Matrix a b A) {C : Matrix b b' A} (h : Maps u v C) : ℓ.len u C + ℓ.len v f ≤ size m v + ℓ.len u (f * C) := by
  classical simpa using ℓ.frobenius f 1 h

theorem len_le_len_add_size_sub (f : Matrix a b A) (l : v ≤ v') : ℓ.len v' f ≤ ℓ.len v f + (size m v' - size m v) := by
  classical
  have := ℓ.sylvester f (.one l); rw [one, Matrix.mul_one] at this; linarith

@[fun_prop] theorem _root_.SteinbergForms.Canonical.Forms.continuous_size : Continuous (size (b := b) m) := by unfold size; fun_prop

@[fun_prop] theorem continuous (f : Matrix a b A) : Continuous (ℓ.len · f) := continuous_iff_continuousAt.2 fun v => by
  have : Continuous (· ⊔ v) := continuous_pi fun j => continuous_pi fun k => by dsimp; fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun u => ℓ.len v f - (size m (u ⊔ v) - size m u)) (h := fun u => ℓ.len v f + (size m (u ⊔ v) - size m v))
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)) (Continuous.tendsto' (by fun_prop) _ _ (by simp)) (fun u => ?_) fun u => ?_
  · exact sub_le_iff_le_add.2 ((ℓ.mono f le_sup_right).trans (ℓ.len_le_len_add_size_sub f le_sup_left))
  · exact (ℓ.mono f le_sup_left).trans (ℓ.len_le_len_add_size_sub f le_sup_right)

def null (v : b → Width) (g : Matrix a b A) : ℝ := size m v - ℓ.len v g

theorem null_mono (f : Matrix a b A) (l : v ≤ v') : ℓ.null v f ≤ ℓ.null v' f := by unfold null; linarith [ℓ.len_le_len_add_size_sub f l]

def rel (v : b → Width) (f : Matrix a b A) (g : Matrix c b A) : ℝ := ℓ.len v (fromRows f g) - ℓ.len v g

theorem rel_nonneg (v) (f : Matrix a b A) (g : Matrix c b A) : 0 ≤ ℓ.rel v f g := sub_nonneg.2 (ℓ.sub .inr id fun _ _ => rfl)

theorem rel_le {h : Matrix c b A} {k : Matrix d b' A} (X : Matrix a' a A) (C : Matrix b b' A) (B : Matrix c d A) (p : Maps u v C) (e : X * (f * C) = g)
    (z : h * C = B * k) : ℓ.rel u g k ≤ ℓ.rel v f h := by
  classical
  have i := ℓ.frobenius (fromCols 0 (1 : Matrix c c A)) (fromRows f h) p
  have j : ℓ.len u (fromRows g k) + ℓ.len u (B * k) ≤ ℓ.len u k + ℓ.len u (fromRows (f * C) (B * k)) :=
    (ℓ.blocks _ _ _ _ (fromRows 0 k)).2.trans ((ℓ.le (fromBlocks (fromRows 0 1) (fromBlocks X 0 0 0) B (fromCols 0 (-1))) (fromBlocks 1 1 1 0)
      (.blocks .one .one .one .zero) (by
        ext ((i | i) | i) (j | j) <;> simp [fromBlocks_multiply, fromBlocks_mul_fromRows, fromCols_mul_fromRows, e])).trans (ℓ.blocks _ _ _ _ 0).1)
  simp only [fromRows_mul, fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add, z] at i
  unfold rel; linarith

@[simp] theorem rel_zero : ℓ.rel v f (0 : Matrix c b A) = ℓ.len v f := by
  classical
  rw [rel, zero, sub_zero]; exact (ℓ.le_left (fromRows 1 0) (by simp)).antisymm (ℓ.sub .inl id fun _ _ => rfl)

theorem rel_le_len (f : Matrix a b A) (g : Matrix c b A) : ℓ.rel v f g ≤ ℓ.len v f := by
  classical simpa using ℓ.rel_le (v := v) (f := f) (g := f) (h := (0 : Matrix c b A)) (k := g) 1 1 0 .one (by simp) (by simp)

theorem le_rel {h : Matrix c b A} (f : Matrix a b A) {C : Matrix b b' A} (p : Maps u v C) (z : h * C = 0) : ℓ.len u (f * C) ≤ ℓ.rel v f h := by
  classical simpa using ℓ.rel_le (f := f) (h := h) (k := (0 : Matrix c b' A)) (1 : Matrix a a A) C 0 p rfl (by simpa)

@[simp] theorem rel_one [DecidableEq b] (g : Matrix c b A) : ℓ.rel v (1 : Matrix b b A) g = ℓ.null v g :=
  congrArg (· - _) ((ℓ.le_source ..).antisymm (ℓ.one.ge.trans (ℓ.sub .inl id fun _ _ => rfl)))

theorem le_null {h : Matrix c b A} {C : Matrix b b' A} (p : Maps u v C) (z : h * C = 0) : ℓ.len u C ≤ ℓ.null v h := by
  classical simpa using ℓ.le_rel (1 : Matrix b b A) p z

theorem rel_le_span {h : Matrix c b A} (f : Matrix a b A) {C : Matrix b b' A} (p : Maps u v C) (z : h * C = 0) :
    ℓ.rel v f h ≤ ℓ.len u (f * C) + (ℓ.null v h - ℓ.len u C) := by
  have i := ℓ.sylvester (fromRows f h) p
  have j := ℓ.rel_zero (v := u) (f := f * C) (c := c)
  rw [fromRows_mul, z] at i; simp only [rel, null, zero] at *; linarith

theorem rel_mul {s : a → Width} (X : Matrix d a A) (p : Maps v s f) (h : Matrix c b A) : ℓ.rel v f h + ℓ.len s X ≤ size m s + ℓ.rel v (X * f) h := by
  classical
  obtain ⟨t, -, k⟩ := exists_width h
  obtain ⟨w, l⟩ := Finite.exists_le v
  have i := ℓ.sylvester (v := Sum.elim s fun _ => dg t + w) (u := v) (fromBlocks X 0 0 (1 : Matrix c c A)) (C := fromRows f h)
    (Sum.rec p fun i j => widen (k i j) (by simpa [add_sub_assoc] using l j))
  have j := (ℓ.blocks s (fun _ => dg t + w) X (1 : Matrix c c A) 0).2
  simp [fromBlocks_mul_fromRows, size] at i j; simp only [rel, size]; linarith

abbrev row (v : Width) (x : b → A) : ℝ := ℓ.len (fun _ => v) (of fun _ : Unit => x)

theorem row_le {x : b → A} {y : c → A} {s} (z : A) (C : b → c → A) (h : ∀ i j, C i j ∈ form s) (e : ∀ j, z * ∑ i, x i * C i j = y j)
    (l : s + w ≤ w' := by widths) : ℓ.row w y ≤ ℓ.row w' x :=
  ℓ.le (of fun _ _ => z) (of C) (fun i j => widen (h i j) (le_sub_iff_add_le.2 l)) (by ext; simpa [mul_apply] using e _)

theorem row_le_vol {x : b → A} (h : ∀ i, x i ∈ form w') : ℓ.row w x ≤ vol m (w + w') := by
  simpa using ℓ.le_target (v := fun _ => w) (f := of fun _ : Unit => x) (u := fun _ => w + w') fun _ j => by simpa using h j

theorem row_mono (x : b → A) (l : w ≤ w' := by widths) : ℓ.row w x ≤ ℓ.row w' x := ℓ.mono _ fun _ => l

theorem row_mul (v) (x : a → A) {y : a → b → A} (h : ∀ i j, y i j ∈ form w) :
    ∑ i, ℓ.row v (y i) + ℓ.row (v + w) x ≤ Fintype.card a * vol m (v + w) + ℓ.row v fun p : a × b => x p.1 * y p.1 p.2 := by
  classical
  have := ℓ.sylvester (u := fun _ : a × b => v) (v := fun _ => v + w) (of fun _ : Unit => x) (C := of fun i j => if i = j.1 then y i j.2 else 0) fun i j => by
    dsimp; split; exacts [widen (h ..), zero_mem _]
  grw [← ℓ.triangle (fun i (_ : Unit) => i) Prod.mk (u := fun _ _ => v) (g := fun i => of fun _ => y i) fun _ _ _ _ => rfl, size_const] at this
  convert this; ext; simp [mul_apply]

end Len
end SteinbergForms.Canonical.Forms
