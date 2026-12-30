import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks

noncomputable section

namespace FormsAsCovers.Tuples.Stable
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {L : Lin} [Ranked L] {A : Set (Op L)} {Q : L.Sub Unit → Prop} {X Y Z : L.Sub Unit} {D : ℕ → L.Sub Unit} {n m : ℕ} {f γ : Op L}
  {c c' : Op L → ℝ}

def cost (f : Op L) (D : ℕ → L.Sub Unit) (n : ℕ) : ℝ := ∑ i ∈ range n, exc (img f (D (i + 1))) (D i)

theorem exc_img_pow_le (g : ∀ i, Keeps γ (D i)) (k : Keeps f (D n)) (l : n ≤ m) : exc (img ((γ * f) ^ m) (D n)) (D 0) ≤ cost f D n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, img_mul]; refine (excess_mono₃ (img_mono ((stabiliser (D n)).pow_mem ((g n).mul k) d)) le_rfl).trans ?_
  clear k l
  induction n with
  | zero => simp [cost]
  | succ n h =>
    rw [cost, sum_range_succ, pow_succ, img_mul, img_mul, add_comm (∑ _ ∈ _, _)]
    exact (excess_triangle₄ ..).trans (add_le_add ((exc_img_img_le ..).trans ((excess_mono₃ le_rfl (g n)).trans (exc_img_img_le ..))) h)

theorem exc_img_inf_add_exc_img_sup_le (k : Keeps f Z) (X Y : L.Sub Unit) : exc (img f (Z ⊓ Y)) (Z ⊓ X) + exc (img f (Z ⊔ Y)) (Z ⊔ X) ≤ exc (img f Y) X := by
  have a : img f (Z ⊓ Y) ⊔ Z ⊓ X ≤ Z ⊓ (img f Y ⊔ X) :=
    sup_le (le_inf ((img_mono inf_le_left).trans k) ((img_mono inf_le_right).trans le_sup_left)) (inf_le_inf_left _ le_sup_right)
  have b : img f (Z ⊔ Y) ⊔ (Z ⊔ X) ≤ Z ⊔ (img f Y ⊔ X) := sup_le (img_sup.trans_le (sup_le_sup k le_sup_left)) (sup_le_sup_left le_sup_right _)
  unfold exc; linarith [rk_mono a, rk_mono b, rk_sup_add_inf Z X, rk_sup_add_inf Z (img f Y ⊔ X)]

theorem cost_chainFunctional_inf_add_sup_le (k : Keeps f Z) (D : ℕ → L.Sub Unit) (n) : cost f (Z ⊓ D ·) n + cost f (Z ⊔ D ·) n ≤ cost f D n :=
  sum_add_distrib.ge.trans (sum_le_sum fun _ _ => exc_img_inf_add_exc_img_sup_le k ..)

inductive Chain (A : Set (Op L)) (Q : L.Sub Unit → Prop) (X : L.Sub Unit) : L.Sub Unit → (Op L → ℝ) → Prop
  | nil {c : Op L → ℝ} : Q X → (∀ f ∈ A, 0 ≤ c f) → Chain A Q X X c
  | snoc {Y Z : L.Sub Unit} {c c' : Op L → ℝ} : Chain A Q X Y c → Y ≤ Z → Q Z → (∀ f ∈ A, c f + exc (img f Z) Y ≤ c' f) → Chain A Q X Z c'

namespace Chain

theorem le (h : Chain A Q X Y c) : X ≤ Y := h.rec (fun _ _ => le_rfl) fun _ l _ _ h => h.trans l
theorem mem (h : Chain A Q X Y c) : Q Y := by cases h <;> assumption

theorem mono (h : Chain A Q X Y c) (l : ∀ f ∈ A, c f ≤ c' f) : Chain A Q X Y c' := by
  cases h with
  | nil q b => exact nil q fun f m => (b f m).trans (l f m)
  | snoc h k q b => exact h.snoc k q fun f m => (b f m).trans (l f m)

theorem single (x : Q X) (y : Q Y) (l : X ≤ Y) : Chain A Q X Y fun f => exc (img f Y) X := (nil (c := 0) x (by simp)).snoc l y (by simp)

theorem trans (h : Chain A Q X Y c) (k : Chain A Q Y Z c') : Chain A Q X Z fun f => c f + c' f := by
  induction k with
  | nil _ b => exact h.mono (by simpa using b)
  | snoc _ l q b h => exact h.snoc l q fun f m => by linarith [b f m]

theorem of_fun (q : ∀ i, Q (D i)) (l : Monotone D) : ∀ n, Chain A Q (D 0) (D n) (cost · D n)
  | 0 => nil (q 0) fun _ _ => le_rfl
  | n + 1 => (of_fun q l n).snoc (l n.le_succ) (q _) fun _ _ => (sum_range_succ ..).ge

theorem exists_fun (h : Chain A Q X Y c) : ∃ D n, Monotone D ∧ D 0 = X ∧ (∀ l, n ≤ l → D l = Y) ∧ (∀ l, Q (D l)) ∧ ∀ f ∈ A, cost f D n ≤ c f := by
  induction h with
  | nil q b => exact ⟨fun _ => X, 0, monotone_const, rfl, fun _ _ => rfl, fun _ => q, b⟩
  | @snoc Y Z c c' _ l q b h =>
    obtain ⟨D, n, mono, z, e, p, k⟩ := h
    refine ⟨fun i => if i ≤ n then D i else Z, n + 1, fun i j h => ?_, by simpa, by grind, by grind, fun f m => le_trans ?_ (b f m)⟩
    · dsimp only; split_ifs with a
      exacts [mono h, (mono a).trans ((e n le_rfl).trans_le l), by omega, le_rfl]
    · rw [cost, sum_range_succ]
      exact add_le_add (le_trans (sum_congr rfl (by grind)).le (k f m)) (by simp [e])

variable (keeps : ∀ {Z}, Q Z → ∀ f ∈ A, Keeps f Z) (lat : ∀ {X Y}, Q X → Q Y → Q (X ⊓ Y) ∧ Q (X ⊔ Y))
include keeps

theorem min_single (h : Chain A Q X Y c) : Chain A Q X Y fun f => min (c f) (exc (img f Y) X) := by
  induction h with
  | nil q b => exact nil q (by simpa using b)
  | @snoc Y Z c c' k l q b h =>
    refine h.snoc l q fun f m => ?_
    have := exc_img_inf_add_exc_img_sup_le (keeps k.mem f m) X Z
    rw [inf_eq_left.2 l, inf_eq_right.2 k.le, sup_eq_right.2 l, sup_eq_left.2 k.le] at this
    have := b f m; grind

include lat

theorem cut (h : Chain A Q X Y c) (z : Q Z) :
    ∃ a b, Chain A Q (Z ⊓ X) (Z ⊓ Y) a ∧ Chain A Q (Z ⊔ X) (Z ⊔ Y) b ∧ ∀ f ∈ A, a f + b f ≤ c f := by
  obtain ⟨D, n, mono, rfl, e, q, k⟩ := h.exists_fun
  rw [← e n le_rfl]
  exact ⟨_, _, of_fun (fun i => (lat z (q i)).1) (monotone_const.inf mono) n, of_fun (fun i => (lat z (q i)).2) (monotone_const.sup mono) n,
    fun f m => (cost_chainFunctional_inf_add_sup_le (keeps z f m) D n).trans (k f m)⟩

theorem refine (h : Chain A Q X Y c) (k : Chain A Q X Y c') : Chain A Q X Y fun f => min (c f) (c' f) := by
  induction k generalizing c with
  | nil q b => exact (h.min_single keeps).mono fun f m => min_le_min_left _ ((excess_eq_zero₂.2 (keeps q f m)).trans_le (b f m))
  | snoc k l q b ih =>
    obtain ⟨a, a', u, v, s⟩ := h.cut keeps lat k.mem
    rw [inf_eq_left.2 l, inf_eq_right.2 k.le] at u; rw [sup_eq_right.2 l, sup_eq_left.2 k.le] at v
    exact ((ih u).trans (v.min_single keeps)).mono fun f m => by have := s f m; have := b f m; clear ih keeps lat; grind

end Chain
end FormsAsCovers.Tuples.Stable
