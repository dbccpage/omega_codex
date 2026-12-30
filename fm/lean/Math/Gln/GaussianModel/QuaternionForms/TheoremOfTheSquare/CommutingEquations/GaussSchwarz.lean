import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.CommutingEquations.Basic

namespace QuaternionForms.Square
open scoped Pointwise

variable {R : Type} [CommMonoid R] [Stage R] {ι : Type*} {A L T : Sub R} {f g h w : R} {a b c d e i j k m n s B : ℕ}

def Bin (B : ℕ) (h f g : R) : Prop := ∀ a b c : ℕ, a + b < c → a + b < B → ⟪h ^ c⟫ ≤ ⟪f ^ a⟫ ⊔ ⟪g ^ b⟫

def Tri (B : ℕ) (h f g w : R) : Prop := ∀ a b c d : ℕ, a + b + c + 1 < d → a + b + c + 1 < B → ⟪h ^ d⟫ ≤ ⟪f ^ a⟫ ⊔ ⟪g ^ b⟫ ⊔ ⟪w ^ c⟫

theorem Bin.self : Bin B f f g := fun _ _ _ _ _ => by sups

theorem Bin.sub (p : Bin B h f g) (a : ℕ) (l : c ≤ B) : ⟪h ^ c⟫ ≤ ⟪f ^ a⟫ ⊔ ⟪g ^ (c - a - 1)⟫ := by
  by_cases z : c - a - 1 = 0
  · simp [z]
  · exact p _ _ _ (by omega) (by omega)

theorem Tri.sub (p : Tri B h f g w) (a b : ℕ) (l : c ≤ B) : ⟪h ^ c⟫ ≤ ⟪f ^ a⟫ ⊔ ⟪g ^ b⟫ ⊔ ⟪w ^ (c - a - b - 2)⟫ := by
  by_cases z : c - a - b - 2 = 0
  · simp [z]
  · exact p _ _ _ _ (by omega) (by omega)

theorem Bin.pow_le_sup_weightedPow (p : Bin B h f g) (r : ∀ j, Reg (L ⊔ ⟪f ^ j⟫) g) (l : c ≤ B) : ⟪h ^ c⟫ ≤ L ⊔ pw f g 1 (c - 2) := by
  have : ⟪f ^ c⟫ ≤ pw f g 1 (c - 2) := le_weightedPow_left (by omega)
  exact (le_sup_weightedPow (n := c) (i := 1) (c := c - 2) r fun j _ => (p.sub (j + 1) l).trans (by sups)).trans (by sups)

theorem Bin.weightedPow_le_sup_weightedPow (p : Bin B h f g) (r : ∀ j, Reg (L ⊔ ⟪f ^ j⟫) g) (l : c + 2 ≤ B) : pw h g 1 (c + 2) ≤ L ⊔ pw f g 1 c :=
  Square.weightedPow_le fun a b _ => smul_im (r := h ^ a) ▸ smul_le_sup_weightedPow (p.pow_le_sup_weightedPow r (by omega)) (le_sup_of_le_right (le_weightedPow_right le_rfl)) (by omega)

theorem gauss_le {t : Finset ι} {g : ι → R} {d : ι → ℕ} (p : ∀ k ∈ t, Bin B (g k) f (w ^ d k)) (r : ∀ j, Reg (L ⊔ ⟪f ^ j⟫) w) (l : c ≤ B)
    (i : ℕ) : ⟪(∏ k ∈ t, g k) ^ c⟫ ≤ L ⊔ pw f w i ((c - 2) * ∑ k ∈ t, min i (d k)) := by
  rw [← Finset.prod_pow, Finset.mul_sum]
  refine prod_le_sup_weightedPow fun k m => ((p k m).pow_le_sup_weightedPow (fun j => (r j).pow _) l).trans (sup_le_sup_left (weightedPow_le fun a b e => ?_) _)
  rw [← pow_mul, ← e, add_mul, mul_comm (d k)]; exact monomial_le_weightedPow (by gcongr <;> simp)

theorem le_sup_smul_weightedPow (r : ∀ j, Lat (L ⊔ ⟪f ^ j⟫) w) (p : ∀ j ≤ k, ⟪w ^ (s + j * i)⟫ ≤ L ⊔ ⟪f ^ j⟫ ⊔ ⟪g⟫) (l : k * i ≤ c) :
    ⟪w ^ (s + i + c)⟫ ≤ L ⊔ ⟪f ^ k⟫ ⊔ g • pw f w i c := by
  have : col (L ⊔ ⟪f ^ k⟫ ⊔ ⟪w ^ (s + i + c)⟫) g ≤ L ⊔ ⟪f ^ k⟫ ⊔ pw f w i c := le_sup_weightedPow (fun j => (r j).reg) fun j o => by
    rw [← (r _ (p _ o)).col_smul]; refine col_mono ?_; sups
    have := Nat.mul_le_mul_right i o.le
    rw [show s + i + c = s + (j + 1) * i + (c - j * i) by rw [add_mul]; omega, pow_add w, smul_im]
    exact mul_le_sup (p _ o) le_sup_right
  grw [le_sup_smul_col ((im_pow_le (by omega : _ ≤ s + i + c)).trans (p k le_rfl)), this, smul_sup]; sups

theorem pw_add_le_sup_smul_pw (r : ∀ j, Lat (L ⊔ ⟪f ^ j⟫) w) (p : ∀ j ≤ k, ⟪w ^ (s + j * i)⟫ ≤ L ⊔ ⟪f ^ j⟫ ⊔ ⟪g⟫) (l : k * i ≤ c) :
    pw f w i (s + i + c) ≤ L ⊔ ⟪f ^ k⟫ ⊔ g • pw f w i c := iSup_le fun j => by
  obtain o | o := le_total k j
  · exact im_mul_le_left.trans (by sups)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le o
  rw [add_mul] at l
  have : g • f ^ j • pw f w i (c - j * i) ≤ g • pw f w i c := smul_mono (by
    simpa using monomial_smul_weightedPow (f := f) (w := w) (a := c) (j := j) (i := i) (m := 0) (c := c - j * i) (by omega))
  grw [show s + i + c - j * i = s + i + (c - j * i) by omega, ← smul_im, le_sup_smul_weightedPow (k := k) r (fun j _ => p j (by omega)) (by omega),
    smul_sup, smul_sup, smul_im, ← pow_add, smul_comm (f ^ j) g]
  sups

theorem le_gauss {t : Finset ι} {g : ι → R} {s : ι → ℕ} (r : ∀ j, Lat (L ⊔ ⟪f ^ j⟫) w)
    (p : ∀ n ∈ t, ∀ j ≤ k, ⟪w ^ (s n + j * i)⟫ ≤ L ⊔ ⟪f ^ j⟫ ⊔ ⟪g n⟫) : pw f w i (∑ n ∈ t, (s n + i) + k * i) ≤ L ⊔ ⟪f ^ k⟫ ⊔ ⟪∏ n ∈ t, g n⟫ := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons n t _ q =>
    simp only [Finset.prod_cons, Finset.sum_cons, Finset.forall_mem_cons] at p ⊢
    grw [add_assoc, pw_add_le_sup_smul_pw r p.1 (by omega), q p.2, smul_sup, smul_im]; sups

structure Simplex (B : ℕ) (X : ι → R) (w : R) : Prop where
  near (s t : ι) : Bin B (X s) (X t) w
  far {s t : ι} : s ≠ t → Bin B w (X s) (X t)

theorem Simplex.schwarz {X : ι → R} (p : Simplex B X w) (r : ∀ t j, Lat (L ⊔ ⟪X t ^ j⟫) w) (o : ι) {S : Finset ι}
    (l : (S.card + 1) * (e + 8) ≤ B) (h : ∀ t ∈ S, A ≤ L ⊔ pw (X o) w 1 ((S.card + 1) * (e + 8)) ⊔ ⟪X t ^ (e + 2)⟫) :
    A ≤ L ⊔ pw (X o) w 1 (S.card * e) := by
  induction S using Finset.cons_induction generalizing A with
  | empty => exact le_sup_of_le_right (le_trans (by simp) (le_weightedPow_right (m := 0) (by simp)))
  | cons s S ns q =>
    simp only [Finset.card_cons, Finset.forall_mem_cons] at l h ⊢
    rw [add_one_mul] at l h
    have big : (S.card + 1) * e + 8 ≤ (S.card + 1) * (e + 8) := by nlinarith
    rw [add_one_mul _ e] at big ⊢
    generalize (S.card + 1) * (e + 8) = c at *
    have : pw (X o) w 1 (c + (e + 8)) ≤ pw (X o) w 1 (S.card * e + e) := weightedPow_anti (by omega)
    refine (le_sup_smul_col h.1).trans (sup_le (by sups) (smul_le_sup_weightedPow ((p.near s o).pow_le_sup_weightedPow (fun j => (r o j).reg) (by omega))
      (q (by omega) fun t m => ?_) (by omega)))
    have far (j) (_ : j ≤ e + 2) : ⟪w ^ (e + 3 + j * 1)⟫ ≤ L ⊔ ⟪X t ^ j⟫ ⊔ ⟪X s ^ (e + 2)⟫ :=
      (p.far (s := t) (t := s) (by grind) j (e + 2) _ (by omega) (by omega)).trans (by sups)
    have h₁ := (p.near o t).weightedPow_le_sup_weightedPow (c := e + 3 + 1 + (c + 2)) (fun j => (r t j).reg) (by omega)
    have h₂ := pw_add_le_sup_smul_pw (c := c + 2) (r t) far (by omega)
    have h₃ := (p.near t o).weightedPow_le_sup_weightedPow (c := c) (fun j => (r o j).reg) (by omega)
    rw [show e + 3 + 1 + (c + 2) + 2 = c + (e + 8) by omega] at h₁
    have h₄ := h.2 t m
    exact (col_mono (by order)).trans (((r t _ (far _ le_rfl)).col_smul (A := pw (X t) w 1 (c + 2))).trans_le (by order))

end QuaternionForms.Square
