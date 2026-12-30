import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.PolynomialTerms

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open Finset
open scoped Polynomial

section
variable {E : Type} [Field E] {I α β : Type*} [Lattice α] [OrderBot α] [Lattice β] [OrderBot β] (X Y : Option E → ℕ → α)

def stair (o o' : Option E) (w : ℕ) : α := (range (w + 1)).sup fun k => X o k ⊓ Y o' (w - k)

def pencil (n : ℕ) (p q : E) : α :=
  (range (n - 3)).sup fun w => stair X Y none none (w + 4) ⊓ stair X Y (some p) (some q) w ⊓ stair X Y (some 0) (some 0) w

def expr (n : ℕ) (a s p q : E) (c : ℕ) : α := pencil X Y n p q ⊓ stair X Y (some a) (some s) (c + 10) ⊔ Y (some 0) 1

def used (a p : E) : Set (Option E) := {none, some 0, some a, some p}

theorem expr_rel (P : (I → α) → β → Prop) {X Y : I → Option E → ℕ → α} {X' Y' : Option E → ℕ → β} {n a s p q c} (l : c + 12 ≤ n) (bot : P (fun _ => ⊥) ⊥)
    (sup : ∀ {x y x' y'}, P x x' → P y y' → P (fun i => x i ⊔ y i) (x' ⊔ y')) (inf : ∀ {x y x' y'}, P x x' → P y y' → P (fun i => x i ⊓ y i) (x' ⊓ y'))
    (h : ∀ o ∈ used a p, ∀ k ≤ n, P (X · o k) (X' o k)) (h' : ∀ o ∈ used s q, ∀ k ≤ n, P (Y · o k) (Y' o k)) :
    P (fun i => expr (X i) (Y i) n a s p q c) (expr X' Y' n a s p q c) := by
  have big {x : I → ℕ → α} {x' : ℕ → β} {w} (h : ∀ k < w, P (x · k) (x' k)) : P (fun i => (range w).sup (x i)) ((range w).sup x') := by
    induction w with
    | zero => exact bot
    | succ w t => simpa [range_add_one] using sup (h w (by omega)) (t fun k _ => h k (by omega))
  have s {o o' w} (m : o ∈ used a p ∧ o' ∈ used s q) (l : w ≤ n) : P (fun i => stair (X i) (Y i) o o' w) (stair X' Y' o o' w) :=
    big fun k _ => inf (h o m.1 _ (by omega)) (h' o' m.2 _ (by omega))
  refine sup (inf (big fun w _ => inf (inf (s ?_ ?_) (s ?_ ?_)) (s ?_ ?_)) (s ?_ ?_)) (h' _ ?_ _ ?_) <;> first | omega | simp [used]

end

variable {E K : Type} [Field E] [Field K] {φ : E →+* K} {B : Submodule K K[X][X]} {d n w : ℕ} {r m b : K} {a s p q : E}

@[simp] def Has : Option E → ℕ → ℕ → Prop
  | none, k, i => i < k
  | some _, k, i => k ≤ i

variable (φ B d) in
def fst (o : Option E) (k : ℕ) : Submodule K K[X][X] := B ⊓ blocks d 0 (φ (o.getD 0)) 0 fun i _ => Has o k i

variable (φ B d) in
def snd (o : Option E) (k : ℕ) : Submodule K K[X][X] := B ⊓ blocks d 0 0 (φ (o.getD 0)) fun _ j => Has o k j

local macro "change_blocks" : term => `(blocks_le (by (try simp only [Has, Option.getD, map_zero]); grind))

theorem fst_inf_snd (o o' k l) : fst φ B d o k ⊓ snd φ B d o' l ≤ blocks d 0 (φ (o.getD 0)) (φ (o'.getD 0)) fun i j => Has o k i ∧ Has o' l j := by
  rw [← blocks_inf]
  refine inf_le_inf (inf_le_right.trans ?_) (inf_le_right.trans ?_)
  · cases o <;> exact change_blocks
  · cases o' <;> exact change_blocks

theorem total_le : stair (fst φ B d) (snd φ B d) none none w ≤ blocks d r m b (· + · < w) := Finset.sup_le fun _ _ => (fst_inf_snd ..).trans change_blocks

theorem order_le (e : r * φ q + m = φ p) : stair (fst φ B d) (snd φ B d) (some p) (some q) w ≤ blocks d r m (φ q) (w ≤ · + · + 1) :=
  Finset.sup_le fun _ _ => (fst_inf_snd ..).trans change_blocks

variable (box : blocks d 0 0 0 (· < n ∧ · < n) ≤ B)
include box

theorem le_total (l : w ≤ n) : blocks d r m b (· + · + 3 ≤ w) ≤ stair (fst φ B d) (snd φ B d) none none w :=
  le_trans (b := blocks d 0 0 0 (· + · + 2 ≤ w)) change_blocks <| blocks_cover fun i j _ => le_sup_of_le (b := i + 1) (by grind) <|
    le_inf (le_inf (le_trans change_blocks box) change_blocks) (le_inf (le_trans change_blocks box) change_blocks)

theorem le_order (e : r * φ q + m = φ p) : (blocks d r m (φ q) fun i j => w ≤ i + j - 1 ∧ i + j + 2 ≤ n) ≤ stair (fst φ B d) (snd φ B d) (some p) (some q) w :=
  le_trans (b := blocks d (0 : K) (φ p) (φ q) fun i j => w ≤ i + j ∧ i + j < n) change_blocks <| blocks_cover fun i j _ => le_sup_of_le (b := min i w) (by grind) <|
    le_inf (le_inf (le_trans change_blocks box) change_blocks) (le_inf (le_trans change_blocks box) change_blocks)

theorem le_pencil (e : r * φ q = φ p) : blocks d r m b (· + 4 ≤ n ∧ · = 0) ≤ pencil (fst φ B d) (snd φ B d) n p q :=
  le_trans (b := blocks d r 0 0 (· + 4 ≤ n ∧ · = 0)) change_blocks <| blocks_cover fun i j _ => le_sup_of_le (b := i - 1) (by grind) <|
    le_inf (le_inf ((le_total (r := r) (m := 0) (b := 0) box (by omega)).trans' change_blocks) ((le_order (r := r) (m := 0) box (by simpa)).trans' change_blocks))
      ((le_order (r := r) (m := 0) box (by simp)).trans' change_blocks)

variable {x : E} (slope : r * φ q = φ p) (point : r * φ s + φ x = φ a)
include slope point

theorem expr_le (z : φ q ≠ 0) (c) : expr (fst φ B d) (snd φ B d) n a s p q c ≤ fst φ B d (some x) c ⊔ snd φ B d (some 0) 1 := by
  have w : pencil (fst φ B d) (snd φ B d) n p q ≤ blocks d r (φ x) (φ s) fun _ j => j ≤ 8 := Finset.sup_le fun w _ =>
    ((inf_le_inf (inf_le_inf total_le (order_le (by simpa))) (order_le (by simp))).trans
      (blocks_two (r := r) (m := 0) (b := φ q) (b' := φ 0) (by rwa [map_zero]) w)).trans change_blocks
  have t : pencil (fst φ B d) (snd φ B d) n p q ≤ blocks d (0 : K) (φ x) 0 (· + · < n) := Finset.sup_le fun w _ =>
    inf_le_of_left_le (inf_le_of_left_le ((total_le (r := 0) (m := φ x) (b := 0)).trans change_blocks))
  have u := (((inf_le_inf w (order_le (B := B) (p := a) (w := c + 10) (by simpa))).trans blocks_inf.le).trans
    (c := blocks d r (φ x) 0 fun i _ => c < i) change_blocks).trans (c := blocks d (0 : K) (φ x) 0 (c ≤ · + ·)) change_blocks
  refine sup_le (((le_inf u (inf_le_left.trans t)).trans blocks_inf.le).trans (blocks_cover fun i j _ => ?_)) le_sup_right
  by_cases j = 0
  · exact le_sup_of_le_left (le_inf (le_trans change_blocks box) change_blocks)
  · exact le_sup_of_le_right (le_inf (le_trans change_blocks box) change_blocks)

theorem le_expr (c) : fst φ B d (some x) (c + 12) ⊓ (fst φ B d none (n - 4) ⊓ snd φ B d none n) ≤ expr (fst φ B d) (snd φ B d) n a s p q c := by
  refine ((inf_le_inf inf_le_right ((fst_inf_snd ..).trans change_blocks)).trans (blocks_inf (Γ' := (· + 4 < n ∧ · < n))).le).trans (blocks_cover fun i j h => ?_)
  simp only [Has, Option.getD] at h ⊢
  by_cases j ≠ 0
  · exact le_sup_of_le_right (le_inf (le_trans change_blocks box) change_blocks)
  refine le_trans (b := blocks d r (φ x) 0 fun i j => c + 11 ≤ i + j ∧ i + j + 4 ≤ n) change_blocks (blocks_cover fun i j _ => ?_)
  by_cases j = 0
  · exact le_sup_of_le_left (le_inf ((le_pencil (m := φ x) (b := 0) box slope).trans' change_blocks) ((le_order (r := r) (m := φ x) box (by simpa)).trans' change_blocks))
  · exact le_sup_of_le_right (le_inf (le_trans change_blocks box) change_blocks)

end RankTwoForms.Integers.Pascal.Intrinsic
