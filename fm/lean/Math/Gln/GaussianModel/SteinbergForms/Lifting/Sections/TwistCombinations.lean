import Gln.GaussianModel.SteinbergForms.Lifting.Toric.HilbertPolynomials
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.CentralCoordinates

noncomputable section

namespace SteinbergForms.Lifting.Spread
open Toric Finset Filter

variable {n : ℕ} {φ ψ : ((Fin 2 → ℕ) → ℝ) → ℝ} {x y : Chow n}

def twist (n : ℕ) : AddChar (Fin 2 → ℕ) (Chow n) := (ch n).compAddMonoidHom ((Nat.castAddMonoidHom ℚ).compLeft _)

theorem twist_node (a : Fin n × Fin n) : ch n (signed (node a)) = twist n ![a.1, a.2] := congrArg _ (by ext; simp [node])

def HasClass (φ : ((Fin 2 → ℕ) → ℝ) → ℝ) (x : Chow n) : Prop := ∃ K : ℝ, ∀ᶠ W in atTop, ∀ (f : _ → ℝ) (δ : ℝ),
  (∀ a ∈ Nets.window (Fin 2) W, ∀ k, |∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j * f (a + Pi.single k j))| ≤ δ) →
    |φ f - ∑ a, dual a x * f ![a.1, a.2]| ≤ K * δ

theorem HasClass.add : HasClass φ x → HasClass ψ y → HasClass (fun f => φ f + ψ f) (x + y) := fun ⟨K, h⟩ ⟨L, k⟩ =>
  ⟨K + L, (h.and k).mono fun _ h f δ l => by
    grw [add_mul, ← h.1 f δ l, ← h.2 f δ l, ← abs_add_le]; simp [add_mul, sum_add_distrib, add_sub_add_comm]⟩

theorem HasClass.smul (c : ℝ) : HasClass φ x → HasClass (c * φ ·) (c • x) := fun ⟨K, h⟩ =>
  ⟨|c| * K, h.mono fun _ h f δ l => by grw [mul_assoc, ← h f δ l, ← abs_mul]; simp [mul_sub, mul_sum, mul_assoc]⟩

theorem HasClass.sum {ι : Type*} {s : Finset ι} {φ : ι → _ → ℝ} {x : ι → Chow n} (h : ∀ i ∈ s, HasClass (φ i) (x i)) :
    HasClass (∑ i ∈ s, φ i ·) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ ih => simpa only [sum_cons] using (h i (by simp)).add (ih fun i m => h i (by simp [m]))

variable [NeZero n]

theorem hasClass_twist (a) : HasClass (· a) (twist n a) := by
  induction a using WellFoundedLT.induction with | _ a ih
  by_cases! h : ∀ k, a k < n
  · obtain ⟨b, rfl⟩ : ∃ b : Fin n × Fin n, a = ![b.1.1, b.2.1] := ⟨(⟨_, h 0⟩, ⟨_, h 1⟩), List.ofFn_inj.1 rfl⟩
    refine ⟨0, .of_forall fun _ f _ _ => ?_⟩
    simp [twist, dual_chernCharacter, eval_lagrangeBasis_node, Fintype.sum_prod_type]
  obtain ⟨k, l⟩ := h
  obtain ⟨b, rfl⟩ : ∃ b, a = b + Pi.single k n := ⟨a - Pi.single k n, funext fun i => by by_cases i = k <;> simp [*]⟩
  have zero : ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j • (n.choose j : ℝ) • twist n (b + Pi.single k j) = 0 := by
    obtain ⟨G, g⟩ := exists_aeval_expo_eq_one_add (n := n)
    have e j : twist n (Pi.single k j) = line n k 1 ^ j := by rw [← AddChar.map_nsmul_eq_pow]; fin_cases k <;> simp [twist, chernCharacter_apply]
    have : twist n b * (-line n k 1 + 1) ^ n = 0 := by simp [line_apply, (g _ (ξ_pow n k)).1, neg_pow (_ * _), mul_pow, ξ_pow]
    rw [← this, add_pow, mul_sum]
    exact sum_congr rfl fun j _ => by simp [AddChar.map_add_eq_mul, e, Algebra.smul_def]; ring
  have small : HasClass (fun f => ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j * f (b + Pi.single k j))) (0 : Chow n) :=
    ⟨1, (eventually_all.2 fun k => eventually_ge_atTop (b k)).mono fun _ m f δ l => by simpa using l b (Nets.mem_window.2 m) k⟩
  have rest := HasClass.sum (s := range n) fun j m => ((ih (b + Pi.single k j)
    (add_lt_add_right (Pi.single_strictMono k (mem_range.1 m)) b)).smul (n.choose j)).smul ((-1) ^ j)
  rw [← zero] at small
  convert (small.add (rest.smul (-1))).smul ((-1) ^ n) using 1 <;> simp [sum_range_succ, smul_smul, ← mul_assoc, ← mul_pow]

theorem exists_undo (q : ℕ) {w : ℕ} {c : ℕ → ℝ} (h : ∑ j ∈ range w, c j = 1) (d : ℕ → Fin 2 → ℕ) : ∃ v : Fin n × Fin n → ℝ,
    HasClass (fun f => ∑ a, v a * beta n q fun b => ∑ j ∈ range w, c j * f (![a.1.1, a.2.1] + b + d j)) (β n q) := by
  obtain ⟨u, e⟩ : ∃ u, u * ∑ j ∈ range w, c j • twist n (d j) = 1 := (isUnit_sum h _).exists_left_inv
  refine ⟨(dual · u), ?_⟩
  simp only [beta_eq]
  convert HasClass.sum (s := univ) fun (a : Fin n × Fin n) _ => (HasClass.sum (s := univ) fun (b : Fin n × Fin n) _ => (HasClass.sum (s := range w) fun j _ =>
    (hasClass_twist (n := n) (![a.1.1, a.2.1] + ![b.1.1, b.2.1] + d j)).smul (c j)).smul (dual b (β n q))).smul (dual a u)
  simp only [AddChar.map_add_eq_mul, mul_assoc, ← mul_smul_comm (c _), ← mul_sum, ← mul_smul_comm (dual _ (β n q)), ← twist_node]
  simp only [mul_smul_comm (dual _ _), ← smul_mul_assoc, ← sum_mul, expand]
  rw [mul_left_comm, e, mul_one]

omit [NeZero n] in
theorem exists_window_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {a : ι → Fin 2 → ℕ} {W} (h : ∀ i ∈ s, ∀ k, a i k ≤ W) :
    ∃ k : _ → ℝ, ∀ f : _ → ℝ, ∑ b ∈ Nets.window (Fin 2) W, k b * f b = ∑ i ∈ s, c i * f (a i) :=
  ⟨fun b => ∑ i ∈ s, if a i = b then c i else 0, fun f => by
    simp only [sum_mul, sum_comm (t := s), ite_mul, zero_mul, sum_ite_eq]
    exact sum_congr rfl fun i m => ite_eq_left (Nets.mem_window.2 (h i m))⟩

end SteinbergForms.Lifting.Spread
