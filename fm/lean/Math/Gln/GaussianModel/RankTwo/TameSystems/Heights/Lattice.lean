import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas

namespace Maass.Varieties.TwoHeights
open Finset

variable {L : Type*} [Lattice L] {r f g : L → ℝ} {X Y Z P Q : L} {u v τ η C C' : ℝ} {Link : L → L → ℝ → Prop}

structure IsRank (r : L → ℝ) : Prop where
  mono : Monotone r
  modular (X Y : L) : r (X ⊓ Y) + r (X ⊔ Y) = r X + r Y

def dis (r : L → ℝ) (X Y : L) : ℝ := r (X ⊔ Y) - r (X ⊓ Y)

theorem dis_symm (r : L → ℝ) (X Y) : dis r X Y = dis r Y X := by rw [dis, dis, sup_comm, inf_comm]
theorem dis_eq_sub_of_ge (h : X ≤ Y) : dis r Y X = r Y - r X := by simp [dis, h]
theorem dis_eq_sub_of_le (h : X ≤ Y) : dis r X Y = r Y - r X := by simp [dis, h]
theorem IsRank.inducedDist_nonneg (h : IsRank r) (X Y) : 0 ≤ dis r X Y := sub_nonneg.2 (h.mono inf_le_sup)

theorem IsRank.triangle (h : IsRank r) (X Y Z) : dis r X Z ≤ dis r X Y + dis r Y Z := by
  have a : r (X ⊔ Z) ≤ r (X ⊔ Y ⊔ (Y ⊔ Z)) := h.mono (sup_le_sup le_sup_left le_sup_right)
  have b : r Y ≤ r ((X ⊔ Y) ⊓ (Y ⊔ Z)) := h.mono (by simp)
  unfold dis
  linarith [h.modular (X ⊔ Y) (Y ⊔ Z), h.modular X Y, h.modular Y Z, h.modular X Z]

structure Step (r f : L → ℝ) (u : ℝ) (X P : L) : Prop where
  le : X ≤ P
  min {Z : L} : X ≤ Z → f P + u * r P ≤ f Z + u * r Z

def Allowed (r f : L → ℝ) (τ : ℝ) (X : L) : Prop := ∀ Z, f X ≤ f Z + τ * dis r Z X

def Lower (r f : L → ℝ) (Y : L) : Prop := ∀ δ > 0, ∃ K, ∀ X, f Y ≤ f X + δ + K * dis r X Y

variable [BoundedOrder L]

structure Rules (r f g : L → ℝ) (η C : ℝ) (Link : L → L → ℝ → Prop) : Prop extends IsRank r where
  pos : 0 < η
  submodular (X Y : L) : f (X ⊓ Y) + f (X ⊔ Y) ≤ f X + f Y
  top (X : L) : f ⊤ ≤ f X
  bot (X : L) : f ⊥ ≤ f X
  min {Z Z' : L} (u : ℝ) : Z ≤ Z' → ∃ P, Z ≤ P ∧ P ≤ Z' ∧ ∀ X, Z ≤ X → X ≤ Z' → f P + u * r P ≤ f X + u * r X
  trans {X Y Z : L} {a b c} : Link X Y a → Link Y Z b → a + b ≤ c → Link X Z c
  piece {Z Z' : L} (u : ℝ) : Z ≤ Z' → (∀ X, Z ≤ X → X ≤ Z' → f Z - f X ≤ (u + η) * (r X - r Z) ∧ (u - η) * (r Z' - r X) ≤ f X - f Z') →
    Link Z Z' (u * (g Z - g Z') + C * (r Z' - r Z))
  total {c} : Link ⊥ ⊤ c → 0 ≤ c

namespace Rules
variable (h : Rules r f g η C Link)
include h

open OrderDual in
theorem dual : Rules (fun X : Lᵒᵈ => -r (ofDual X)) (f <| ofDual ·) (g <| ofDual ·) η C fun X Y => Link (ofDual Y) (ofDual X) where
  mono _ _ l := neg_le_neg (h.mono l)
  modular X Y := by have := h.modular (ofDual X) (ofDual Y); simp only [_root_.ofDual_inf, _root_.ofDual_sup]; linarith
  pos := h.pos
  submodular X Y := (add_comm ..).trans_le (h.submodular (ofDual X) (ofDual Y))
  top X := h.bot (ofDual X)
  bot X := h.top (ofDual X)
  min {Z Z'} u l := by
    obtain ⟨P, a, b, m⟩ := h.min (Z := ofDual Z') (Z' := ofDual Z) (-u) l
    exact ⟨toDual P, b, a, fun X p q => by simpa using m (ofDual X) q p⟩
  trans a b l := h.trans b a (by linarith)
  piece {Z Z'} u l s := by
    convert h.piece (Z := ofDual Z') (Z' := ofDual Z) (-u) l fun X p q => ?_ using 1
    · ring
    have := s (toDual X) q p
    simp only [ofDual_toDual] at this
    constructor <;> linarith [this.1, this.2]
  total := h.total

theorem exists_step (u X) : ∃ P, Step r f u X P := (h.min u le_top).imp fun _ m => ⟨m.1, fun l => m.2.2 _ l le_top⟩

theorem step_inf (p : Step r f u X P) (q : Step r f v X Q) (l : u ≤ v) : Step r f v X (P ⊓ Q) :=
  ⟨le_inf p.le q.le, fun z => by
    have a := p.min (p.le.trans (le_sup_left (b := Q)))
    have b := mul_le_mul_of_nonneg_left (h.mono (inf_le_right (a := P) (b := Q))) (sub_nonneg.2 l)
    linear_combination q.min z + a + b + h.submodular P Q + u * h.modular P Q⟩

theorem allowed (p : Step r f u X P) (low : ∀ Z ≤ X, f X ≤ f Z + τ * (r X - r Z)) (u0 : 0 ≤ u) (l : u ≤ τ) : Allowed r f τ P := fun Z => by
  have a := mul_le_mul_of_nonneg_left (h.mono (sup_le_sup_left p.le Z)) (show 0 ≤ τ + u by linarith)
  have b := mul_le_mul_of_nonneg_left (h.mono (le_sup_right (a := Z) (b := P))) (sub_nonneg.2 l)
  unfold dis
  linear_combination p.min (le_sup_right (a := Z)) + low (Z ⊓ X) inf_le_right + h.submodular Z X + a + b + τ * (h.modular Z P - h.modular Z X)

theorem link_top {m : ℕ} {e : ℕ → ℝ} (x : Allowed r f (m * η) X) (m0 : m ≠ 0)
    (b : ∀ (j : ℕ) P, Step r f (j * η) X P → Allowed r f (m * η) P → g X - g P ≤ e j) : Link X ⊤ (η * ∑ j ∈ range m, e j + C * (r ⊤ - r X)) := by
  have e0 := h.pos
  let A (k : ℕ) P := Link P ⊤ (k * η * (g P - g X) + η * ∑ j ∈ range k, e j + C * (r ⊤ - r P))
  have next {k : ℕ} {P Q} (l : k ≤ m) (p : Step r f (k * η) X P) (q : Step r f ((k + 1 : ℕ) * η) X Q) (le : Q ≤ P) (a : A k P) : A (k + 1) Q := by
    refine h.trans (h.piece ((k + 1) * η) le fun Z lo _ => ?_) a ?_
    · have := q.min (q.le.trans lo)
      push_cast at this
      constructor <;> linarith [p.min (q.le.trans lo), mul_le_mul_of_nonneg_left (h.mono lo) e0.le]
    have := b k P p (h.allowed p (fun Z l => dis_eq_sub_of_le (r := r) l ▸ x Z) (by positivity) (by gcongr))
    push_cast [sum_range_succ]
    linear_combination η * this
  have all (k : ℕ) (l : k ≤ m) : ∃ P, Step r f (k * η) X P ∧ A k P := by
    induction k with
    | zero => exact ⟨⊤, ⟨le_top, by simp [h.top]⟩, by simpa [A] using h.piece (Z := ⊤) 0 le_rfl (by simp)⟩
    | succ k i =>
      obtain ⟨P, p, a⟩ := i (by omega)
      obtain ⟨Q, q⟩ := h.exists_step ((k + 1 : ℕ) * η) X
      have s := h.step_inf p q (by gcongr; omega)
      exact ⟨_, s, next (by omega) p s inf_le_left a⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0
  obtain ⟨P, p, a⟩ := all k (by omega)
  simpa [A] using next (by omega) p ⟨le_rfl, fun {Z} l => by linarith [dis_eq_sub_of_ge (r := r) l ▸ x Z]⟩ p.le a

theorem sum_le_of_allowed {m : ℕ} {s : ℕ → ℝ} (x : Allowed r f (m * η) X) (m0 : m ≠ 0)
    (b : ∀ (j : ℕ) P, Allowed r f (m * η) P → f X + g X ≤ f P + g P + j * η * dis r P X + s j) (Z : ℕ → L) :
    η * ∑ j ∈ range m, (f X - f (Z j) - j * η * dis r (Z j) X) ≤ 2 * η * ∑ j ∈ range m, s j + C * (r ⊤ - r ⊥) := by
  have flip {P : Lᵒᵈ} : Allowed (fun X : Lᵒᵈ => -r X.ofDual) (f ·.ofDual) (m * η) P ↔ Allowed r f (m * η) P.ofDual := by
    simp [Allowed, dis, neg_add_eq_sub]
  have up := h.link_top (e := fun j => s j - (f X - f (Z j ⊔ X) - j * η * (r (Z j ⊔ X) - r X))) x m0 fun j P p a => by
    linarith [dis_eq_sub_of_ge (r := r) p.le ▸ b j P a, p.min (le_sup_right (a := Z j))]
  have down := h.dual.link_top (X := .toDual X) (e := fun j => s j - (f X - f (Z j ⊓ X) - j * η * (r X - r (Z j ⊓ X)))) (flip.2 x) m0 fun j P p a => by
    have := p.min (Z := .toDual (Z j ⊓ X)) (inf_le_right (a := Z j))
    simp only [OrderDual.ofDual_toDual] at this ⊢
    linarith [dis_eq_sub_of_le (r := r) (X := P.ofDual) (Y := X) p.le ▸ b j _ (flip.1 a)]
  have t := h.total (h.trans down up le_rfl)
  have c := sum_le_sum (s := range m) fun j _ => h.submodular (Z j) X
  simp only [dis, mul_sub, sum_sub_distrib, sum_add_distrib, OrderDual.ofDual_toDual, OrderDual.ofDual_top] at t c ⊢
  have := h.pos
  linear_combination t + η * c

theorem exists_allowed (Y) (t : 0 ≤ τ) : ∃ X, Allowed r f τ X ∧ f X + τ * dis r X Y ≤ f Y := by
  obtain ⟨B, -, l, m⟩ := h.min (Z' := Y) (-τ) bot_le
  obtain ⟨X, x⟩ := h.exists_step τ B
  refine ⟨X, h.allowed x (fun Z z => by linarith [m Z bot_le (z.trans l)]) t le_rfl, ?_⟩
  have := h.triangle X B Y
  rw [dis_eq_sub_of_ge x.le, dis_eq_sub_of_le l] at this
  linear_combination x.min le_rfl + m Y bot_le le_rfl + τ * this

open Filter Topology in
theorem exists_best {s : ℕ → ℝ} {δ : ℝ} (lg : Lower r (fun X => f X - C' * g X) Y) (c0 : 0 < C') (s0 : ∀ j, 0 ≤ s j) (small : ∃ j, s j < δ) (δ0 : 0 < δ)
    (b : ∀ (j : ℕ) Z, f Y + g Y + η * dis r Z Y ≤ f Z + g Z + j * η * dis r Z Y + s j) : ∀ᶠ m : ℕ in atTop, ∃ X, Allowed r f (m * η) X ∧ η * dis r X Y ≤ 4 * δ ∧
      ∀ (j : ℕ) P, Allowed r f (m * η) P → f X + g X ≤ f P + g P + j * η * dis r P X + (s j + δ / m) := by
  have e0 := h.pos
  obtain ⟨k, small⟩ := small
  obtain ⟨K, lg⟩ := lg (C' * δ) (by positivity)
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop.atTop_mul_const e0).eventually_ge_atTop (K + C' * (k * η))] with m m1 large
  let Φ (X) (i : ℕ) := f X + g X + i * η * dis r X Y + s i
  let S := {y | ∃ X i, Allowed r f (m * η) X ∧ Φ X i = y}
  have bdd : BddBelow S := ⟨f Y + g Y, by rintro _ ⟨X, i, -, rfl⟩; exact (le_add_of_nonneg_right (mul_nonneg e0.le (h.inducedDist_nonneg ..))).trans (b i X)⟩
  obtain ⟨A, a, near⟩ := h.exists_allowed Y (τ := m * η) (by positivity)
  obtain ⟨_, ⟨X, i, x, rfl⟩, lt⟩ := Real.lt_sInf_add_pos (s := S) ⟨_, A, k, a, rfl⟩ (ε := δ / m) (by positivity)
  have best (P j) (p : Allowed r f (m * η) P) : Φ X i ≤ Φ P j + δ / m := by linarith [csInf_le bdd ⟨P, j, p, rfl⟩]
  refine ⟨X, x, ?_, fun j P p => ?_⟩
  · have d := h.inducedDist_nonneg A Y
    have : g A + k * η * dis r A Y ≤ g Y + δ := le_of_mul_le_mul_left (by linear_combination lg A + near + dis r A Y * large) c0
    linarith [b i X, best A k a, div_le_self δ0.le (Nat.one_le_cast.2 m1), show 0 ≤ m * η * dis r A Y by positivity]
  have t := h.triangle P X Y
  have d := h.inducedDist_nonneg P X
  have d' := h.inducedDist_nonneg X Y
  obtain l | l := le_total (i : ℝ) j
  · linear_combination best P i p + i * η * t + η * dis r P X * l + s0 j
  · linear_combination best P j p + j * η * t + η * dis r X Y * l + s0 i

open Filter Topology in
theorem sum_le {s : ℕ → ℝ} {B : ℝ} (lf : Lower r f Y) (lg : Lower r (fun X => f X - C' * g X) Y) (c0 : 0 < C') (s0 : ∀ j, 0 ≤ s j)
    (sum : ∀ m, ∑ j ∈ range m, s j ≤ B) (b : ∀ (j : ℕ) Z, f Y + g Y + η * dis r Z Y ≤ f Z + g Z + j * η * dis r Z Y + s j) (Z : ℕ → L) (k : ℕ) :
    η * ∑ j ∈ range k, (f Y - f (Z j) - j * η * dis r (Z j) Y) ≤ 2 * η * B + C * (r ⊤ - r ⊥) := by
  have e0 := h.pos
  have small {a b : ℝ} (c : ℝ) (l : ∀ δ > 0, a ≤ b + c * δ) : a ≤ b := ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ => b + c * δ)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall l)
  refine small (η * k) fun ε e => ?_
  obtain ⟨K, lf⟩ := lf ε e
  refine small (2 * η + 4 * k * (|K| + k * η)) fun δ d => ?_
  have low : ∃ j, s j < δ := by
    obtain ⟨m, l⟩ := exists_lt_nsmul d B
    exact (exists_lt_of_sum_lt (s := range m) (g := fun _ => δ) ((sum m).trans_lt (by simpa using l))).imp fun _ => And.right
  obtain ⟨m, ⟨X, x, near, best⟩, lt⟩ := ((h.exists_best lg c0 s0 low d b).and (eventually_gt_atTop k)).exists
  have main := h.sum_le_of_allowed x (by omega) best fun j => if j < k then Z j else X
  rw [← sum_subset (range_subset_range.2 lt.le) (fun j _ n => by simp [dis, mt mem_range.2 n]), sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)), sum_congr rfl fun j l => by rw [ite_eq_left (mem_range.1 l)]] at main
  have each : ∀ j ∈ range k, f Y - f (Z j) - j * η * dis r (Z j) Y ≤ f X - f (Z j) - j * η * dis r (Z j) X + (ε + (|K| + k * η) * dis r X Y) := fun j l => by
    have := h.inducedDist_nonneg X Y
    linear_combination lf X + j * η * (h.triangle (Z j) Y X + dis_symm r Y X) + dis r X Y * (le_abs_self K + η * (Nat.cast_le (α := ℝ)).2 (mem_range.1 l).le)
  have all := sum_le_sum each
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at all
  linear_combination η * all + main + 2 * η * sum m + k * (|K| + k * η) * near

end Rules
end Maass.Varieties.TwoHeights
