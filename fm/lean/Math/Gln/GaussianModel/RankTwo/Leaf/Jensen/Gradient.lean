import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Module

namespace RankTwoForms.Leaf.Jensen
open Finset Filter Topology Matrix

variable {α β : Type} [Fintype α] [Fintype β] {c : β → α → ℝ}

theorem climb {f : (α → ℝ) → ℝ} {ν d : α → ℝ} {v U : ℝ} (h : ∀ ν, 0 ≤ ν → ∑ i, ν i = v → f ν ≤ f (ν + d) + U) (z : ∑ i, d i = 0) (R : ℕ) (p : 0 ≤ ν)
    (e : ∑ i, ν i = v) (p' : 0 ≤ ν + (R : ℝ) • d) : f ν ≤ f (ν + (R : ℝ) • d) + R * U := by
  induction R with
  | zero => simp
  | succ R ih =>
    have q : 0 ≤ ν + (R : ℝ) • d := fun i => by
      have a := p i; have b := p' i; simp at a b ⊢; obtain _ | _ := le_total 0 (d i) <;> nlinarith [R.cast_nonneg (α := ℝ)]
    rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]; linarith [ih q, h _ q (by simp [sum_add_distrib, ← mul_sum, z, e])]

theorem cycle {f : Option β → (α → ℝ) → ℝ} {Φ : β → α → ℝ} {U : β → ℝ} {m D E : ℝ} {R : ℕ} (z : ∀ j, ∑ i, c j i = 0) (l : ∀ i, R * ∑ j, |c j i| ≤ m)
    (h : ∀ ν, 0 ≤ ν → ∑ i, ν i = Fintype.card α * m → f none ν ≤ f none (ν + -∑ j, c j) + D ∧
      ∀ j : β, f j ν ≤ f j (ν + c j) + U j ∧ |f none ν - f j ν - ν ⬝ᵥ Φ j| ≤ E) : ∑ j, (R * (c j ⬝ᵥ Φ j - U j) - 2 * E) ≤ R * D := by
  let ν (u : Finset β) : α → ℝ := (fun _ => m) + (R : ℝ) • ∑ j ∈ u, c j
  have p (u) : 0 ≤ ν u := fun i => by
    have := (neg_le_abs _).trans ((abs_sum_le_sum_abs (c · i) u).trans (sum_le_univ_sum_of_nonneg (by simp)))
    simp [ν]; nlinarith [l i, R.cast_nonneg (α := ℝ)]
  have e (u) : ∑ i, ν u i = Fintype.card α * m := by simp [ν, sum_add_distrib, ← mul_sum, sum_comm (t := u), z]
  have up (u) : ∑ j ∈ u, (R * (c j ⬝ᵥ Φ j - U j) - 2 * E) ≤ f none (ν u) - f none (ν ∅) := by
    induction u using Finset.cons_induction with
    | empty => simp
    | cons j u n ih =>
      have k : ν (u.cons j n) = ν u + (R : ℝ) • c j := by simp only [ν, sum_cons]; module
      have := abs_le.1 ((h _ (p (u.cons j n)) (e _)).2 j).2
      rw [sum_cons]; rw [k] at this ⊢; rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at this
      linarith [climb (fun ν p e => ((h ν p e).2 j).1) (z j) R (p u) (e u) (k ▸ p _), abs_le.1 ((h _ (p u) (e _)).2 j).2]
  have k : ν univ + (R : ℝ) • -∑ j, c j = ν ∅ := by simp [ν]
  linarith [up univ, k ▸ climb (fun ν p e => (h ν p e).1) (by simp [sum_comm (γ := α), z]) R (p univ) (e _) (k ▸ p _)]

def Volumes (g : Matrix α α ℝ) {γ : Type} (Φ : γ → α → ℝ) (D δ E : ℝ) : Prop := ∀ v : ℕ, 0 < v → ∀ C, ∀ η > 0, ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ D' ≤ D,
  ∃ χ : γ → (α → ℝ) → ℝ, ∀ l (ν : α → ℝ), 0 ≤ ν → ∑ i, ν i = v → (∀ l', ν ⬝ᵥ (Φ l' - Φ l) ≤ χ l' (g *ᵥ ν) - χ l (g *ᵥ ν) + v * δ + E + η) ∧
    ∀ ψ q, (∀ i, ψ i + q ∈ Set.Icc 0 C) → r * ν ⬝ᵥ ψ ≤ χ l (g *ᵥ ν + ψ) - χ l (g *ᵥ ν) + q * D' + η

theorem Volumes.jensen [Nonempty α] {g : Matrix α α ℝ} {Φ : Option β → α → ℝ} {D δ E b : ℝ} {a : β → ℝ} {C : ℕ} (h : Volumes g Φ D δ E) (s : g.IsSymm)
    (z : ∀ j, ∑ i, c j i = 0) (lo : ∀ j i, a j ≤ (g *ᵥ c j) i) (hi : ∀ i, ∑ j, (g *ᵥ c j) i ≤ b) (C0 : 0 < C) (l : ∀ i, ∑ j, |c j i| ≤ C) :
    ∑ j, c j ⬝ᵥ (Φ none - Φ j) ≤ D * (b - ∑ j, a j) + 2 * Fintype.card β * Fintype.card α * C * δ := by
  let Q (x : α → ℝ) := |x ⬝ᵥ g *ᵥ x| + 1
  have : Continuous fun s : ℝ => D * (b - ∑ j, a j) + 2 * Fintype.card β * Fintype.card α * C * δ +
    s * (∑ j, Q (c j) + Q (-∑ j, c j) + 2 * Fintype.card β * (E + s ^ 2)) := by fun_prop
  refine ge_of_tendsto ((this.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat) ((eventually_gt_atTop 0).mono fun n n0 => ?_)
  obtain ⟨r, ⟨r0, r1⟩, D', le, χ, h⟩ := h (Fintype.card α * (n * C)) (by simp [*, Fintype.card_pos]) ((n : ℝ)⁻¹ * (b - ∑ j, a j)) ((n : ℝ)⁻¹ ^ 2) (by positivity)
  let f (l ν) := χ l (g *ᵥ ν) - r / 2 * ν ⬝ᵥ g *ᵥ ν
  push_cast at h
  have step (l ν) (p : 0 ≤ ν) (e : ∑ i, ν i = Fintype.card α * (n * C : ℝ)) (x q) (m : ∀ i, (g *ᵥ x) i + q ∈ Set.Icc 0 (b - ∑ j, a j)) :
      f l ν ≤ f l (ν + (n : ℝ)⁻¹ • x) + ((n : ℝ)⁻¹ * D' * q + (n : ℝ)⁻¹ ^ 2 * Q x) := by
    have a := (h l ν p e).2 ((n : ℝ)⁻¹ • g *ᵥ x) ((n : ℝ)⁻¹ * q) fun i => by simpa [← mul_add, n0] using m i
    have b : r / 2 * x ⬝ᵥ g *ᵥ x ≤ |x ⬝ᵥ g *ᵥ x| := by nlinarith [le_abs_self (x ⬝ᵥ g *ᵥ x), abs_nonneg (x ⬝ᵥ g *ᵥ x)]
    have : x ⬝ᵥ g *ᵥ ν = ν ⬝ᵥ g *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, s, dotProduct_comm]
    simp only [f, Q, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, this] at a ⊢
    linarith [mul_le_mul_of_nonneg_left b (sq_nonneg (n : ℝ)⁻¹)]
  have sum (i) := sum_le_sum (s := univ) fun j _ => lo j i
  have := cycle (f := f) (c := fun j => (n : ℝ)⁻¹ • c j) (Φ := fun j => Φ none - Φ j) (R := n ^ 2) (m := n * C)
    (E := Fintype.card α * (n * C) * δ + E + (n : ℝ)⁻¹ ^ 2) (by simp [← mul_sum, z]) (fun i => by simp [← mul_sum]; field_simp; exact l i) fun ν p e =>
    ⟨by rw [← smul_sum, ← smul_neg]; exact step _ ν p e (-∑ j, c j) b fun i => by simp [mulVec_neg, mulVec_sum, hi]; linarith [sum i], fun j =>
    ⟨step _ ν p e _ (-a j) fun i => ⟨by simpa using lo j i, by
      linarith [sum_sub_distrib (G := ℝ) .. ▸ single_le_sum (fun j _ => sub_nonneg.2 (lo j i)) (mem_univ j), hi i]⟩, by
      have a := (h none ν p e).1 j; have b := (h j ν p e).1 none
      simp only [f, dotProduct_sub, abs_le] at a b ⊢; constructor <;> linarith⟩⟩
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, smul_dotProduct, smul_eq_mul, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  have ab := sub_nonneg.2 ((sum (Classical.arbitrary _)).trans (hi _))
  dsimp only [Function.comp]; grw [← le]
  field_simp at this ⊢; push_cast at this; linarith

end RankTwoForms.Leaf.Jensen
