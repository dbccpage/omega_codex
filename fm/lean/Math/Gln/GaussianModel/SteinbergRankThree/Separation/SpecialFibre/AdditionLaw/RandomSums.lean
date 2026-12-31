import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Mathlib.Algebra.Order.BigOperators.Expect

noncomputable section
namespace SteinbergRankThree.Separation.Formula
open GaussianFoundations Maass Finset
open scoped BigOperators

variable {L : Lin} [Tensor L] {U : Type} {n m : ℕ} {S : Set Site} {α p : ℝ}

theorem rk_sup_eq (X Y : L.Sub Unit) : rk (X ⊔ Y) = rk X + rk Y - rk (X ⊓ Y) := eq_sub_of_add_eq (rk_sup_add_inf X Y)

def surplus (α : ℝ) (Z Z' B : L.Sub Unit) : ℝ := rk B - (1 - α) * rk Z - α * rk Z'

theorem excess_le_surplus_sub {Z Z' B P A : L.Sub Unit} (l : Z ≤ B) (l' : B ≤ Z') (z : On Sᶜ Z) (z' : On Sᶜ Z') (p : On Sᶜ P) (a : On S A) (r : rk A = α) :
    exc (Z ⊔ P ⊓ Z' ⊓ A) (Z ⊔ P ⊓ B) ≤ surplus α Z (P ⊔ Z') (P ⊓ A ⊔ B) - surplus α Z Z' B ∧
      exc (Z ⊔ P ⊓ B) (Z ⊔ P ⊓ Z' ⊓ A) ≤ surplus α Z (P ⊔ Z') (P ⊓ A ⊔ B) - surplus α (P ⊔ Z) (P ⊔ Z') (P ⊔ B) := by
  have m {X} (x : On Sᶜ X) : rk (X ⊓ A) = rk X * α := r ▸ (On.indep_compl a x).symm.rk_inf
  have h := excess_sup_sup Z (P ⊓ Z' ⊓ A) Z (P ⊓ B)
  rw [excess_self₃, excess_eq_rank_sub_rank_inf₂ (_ ⊓ A), show P ⊓ Z' ⊓ A ⊓ (P ⊓ B) = P ⊓ A ⊓ B by order, m (by sites)] at h
  rw [excess_swap₂ (Z ⊔ P ⊓ Z' ⊓ A) (Z ⊔ P ⊓ B)]
  simp only [surplus, rk_sup_eq, show Z ⊓ (P ⊓ B) = P ⊓ Z by order, show Z ⊓ (P ⊓ Z' ⊓ A) = P ⊓ Z ⊓ A by order, m p, m ((On _).inf p z), m ((On _).inf p z')]
  constructor <;> linarith

variable (P : U → L.Sub Unit)

def join (s : Fin n → U) : L.Sub Unit := univ.sup fun i => P (s i)

omit [Tensor L] in
@[simp] theorem join_nil (s : Fin 0 → U) : join P s = ⊥ := rfl

omit [Tensor L] in
@[simp] theorem join_cons (u) (s : Fin n → U) : join P (Fin.cons u s) = P u ⊔ join P s := eq_of_forall_ge_iff (by simp [join, Fin.forall_fin_succ])

omit [Tensor L] in
@[simp] theorem join_append (s : Fin n → U) (t : Fin m → U) : join P (Fin.append s t) = join P s ⊔ join P t :=
  eq_of_forall_ge_iff (by simp [join, Fin.forall_fin_add])

theorem on_join {P : U → L.Sub Unit} (h : ∀ u, On S (P u)) (s : Fin n → U) : On S (join P s) := (On S).finsetSup fun _ _ => h _

variable [Fintype U]

theorem expect_cons (f : (Fin (n + 1) → U) → ℝ) : 𝔼 s, f s = 𝔼 s : Fin n → U, 𝔼 u, f (Fin.cons u s) := by
  rw [expect_comm, ← expect_product']; exact (Fintype.expect_equiv (Fin.consEquiv fun _ => U) _ _ fun _ => rfl).symm

theorem expect_append (f : (Fin (n + m) → U) → ℝ) : 𝔼 s, f s = 𝔼 s : Fin n → U, 𝔼 t, f (Fin.append s t) := by
  rw [← expect_product']; exact (Fintype.expect_equiv (Fin.appendEquiv n m) _ _ fun _ => rfl).symm

def spread (n : ℕ) : ℝ := 𝔼 s : Fin n → U, rk (join P s)

def meanExcess (u : U) (n : ℕ) : ℝ := 𝔼 s : Fin n → U, exc (P u) (join P s)

theorem meanExcess_nonneg (u n) : 0 ≤ meanExcess P u n := expect_nonneg fun _ _ => exc_nonneg ..
theorem spread_nonneg (n) : 0 ≤ spread P n := expect_nonneg fun _ _ => rk_nonneg _

@[simp] theorem meanExcess_zero (u) : meanExcess P u 0 = rk (P u) := by simp [meanExcess]

variable [Nonempty U]

theorem antitone_meanExcess (u) : Antitone (meanExcess P u) := antitone_nat_of_succ_le fun n => by
  rw [meanExcess, expect_cons]
  exact expect_le_expect fun _ _ => expect_le univ_nonempty fun _ _ => excess_mono₃ le_rfl (by simp)

theorem spread_eq (n) : spread P n = ∑ i ∈ range n, 𝔼 u, meanExcess P u i := by
  induction n with
  | zero => simp [spread]
  | succ n ih => rw [sum_range_succ, ← ih]; simp [spread, meanExcess, expect_cons, exc, expect_sub_distrib, expect_comm (univ : Finset U)]

theorem le_spread (n : ℕ) : n * 𝔼 u, meanExcess P u (n - 1) ≤ spread P n := by
  simpa [spread_eq] using card_nsmul_le_sum (range n) _ _ fun i h =>
    expect_le_expect (s := univ) fun u _ => antitone_meanExcess P u (Nat.le_sub_one_of_lt (mem_range.1 h))

theorem spread_le (h : ∀ u, rk (P u) = p) (n) : spread P n ≤ n * p := by
  simpa [spread_eq, h] using sum_le_card_nsmul (range n) _ _ fun i _ => expect_le_expect (s := univ) fun u _ => antitone_meanExcess P u i.zero_le

variable (A : U → L.Sub Unit)

def layerError (a b : ℕ) : ℝ := 𝔼 s : Fin a → U, 𝔼 t : Fin b → U, 𝔼 u,
  dist (join P s ⊔ P u ⊓ (join P s ⊔ join (P ⊓ A) t)) (join P s ⊔ P u ⊓ (join P s ⊔ join P t) ⊓ A u)

variable {P A}

theorem sum_layerError (p : ∀ u, On Sᶜ (P u)) (o : ∀ u, On S (A u)) (r : ∀ u, rk (A u) = α) (N : ℕ) :
    ∑ a ∈ range N, ∑ b ∈ range N, layerError P A a (2 * N + b) ≤ 3 * N * (spread (P ⊓ A) (4 * N) - α * spread P (4 * N)) := by
  let D a b := 𝔼 s : Fin a → U, 𝔼 t : Fin b → U, surplus α (join P s) (join P s ⊔ join P t) (join P s ⊔ join (P ⊓ A) t)
  have key (a b) : D a b ≤ D a (b + 1) ∧ D (a + 1) b ≤ D a (b + 1) ∧ layerError P A a b ≤ 2 * (D a (b + 1) - D a b) + (D a b - D (a + 1) b) := by
    have k (s : Fin a → U) (t : Fin b → U) (u) := excess_le_surplus_sub (Z' := join P s ⊔ join P t) (B := join P s ⊔ join (P ⊓ A) t) le_sup_left
      (sup_le_sup_left (sup_mono_fun fun _ _ => inf_le_left) _) (on_join p s) ((On _).sup (on_join p s) (on_join p t)) (p u) (o u) (r u)
    rw [show D a b = 𝔼 s : Fin a → U, 𝔼 t : Fin b → U, 𝔼 _u : U, surplus α (join P s) (join P s ⊔ join P t) (join P s ⊔ join (P ⊓ A) t) by simp [D]]
    simp only [D, expect_cons, join_cons, expect_comm (univ : Finset U) (univ : Finset (Fin b → U)), sup_assoc, Pi.inf_apply,
      sup_left_comm (join P _), ← expect_sub_distrib, mul_expect, ← expect_add_distrib]
    refine ⟨?_, ?_, ?_⟩ <;> refine expect_le_expect fun s _ => expect_le_expect fun t _ => expect_le_expect fun u _ => ?_
    · exact sub_nonneg.1 ((exc_nonneg ..).trans (k s t u).1)
    · exact sub_nonneg.1 ((exc_nonneg ..).trans (k s t u).2)
    · rw [dist_eq_excess_add_excess]; linarith [k s t u]
  have mono (a) : Monotone (D a) := monotone_nat_of_le_succ fun b => (key a b).1
  have pos (a b : ℕ) : 0 ≤ D a b := le_trans (expect_nonneg fun s _ => by simp [surplus, sub_mul]) (mono a b.zero_le)
  have le (a b) (h : a + b ≤ 4 * N) : D a b ≤ D 0 (4 * N) := by
    induction a generalizing b with
    | zero => exact mono 0 (by omega)
    | succ a ih => exact (key a b).2.1.trans (ih _ (by omega))
  have h₁ : ∑ a ∈ range N, ∑ b ∈ range N, (D a (2 * N + b + 1) - D a (2 * N + b)) ≤ ∑ a ∈ range N, D 0 (4 * N) := sum_le_sum fun a h =>
    (sum_range_sub (fun b => D a (2 * N + b)) N).trans_le ((sub_le_self _ (pos ..)).trans (le _ _ (by rw [mem_range] at h; omega)))
  have h₂ : ∑ b ∈ range N, ∑ a ∈ range N, (D a (2 * N + b) - D (a + 1) (2 * N + b)) ≤ ∑ a ∈ range N, D 0 (4 * N) := sum_le_sum fun b h =>
    (sum_range_sub' (D · _) N).trans_le ((sub_le_self _ (pos ..)).trans (le _ _ (by rw [mem_range] at h; omega)))
  rw [sum_comm] at h₂
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => (key ..).2.2).trans ?_
  rw [← show D 0 (4 * N) = spread (P ⊓ A) (4 * N) - α * spread P (4 * N) by simp [D, surplus, spread, expect_sub_distrib, mul_expect, rk_bot]]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h₁ h₂ ⊢
  linarith

end SteinbergRankThree.Separation.Formula
