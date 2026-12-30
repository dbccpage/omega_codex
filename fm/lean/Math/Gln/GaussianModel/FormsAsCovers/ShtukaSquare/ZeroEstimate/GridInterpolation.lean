import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Fintype
open scoped BigOperators

variable {k M σ τ α : Type} [Field k] [AddCommGroup M] [Module k M] [Fintype σ] [Fintype τ]

inductive IsPoly (D : σ → ℕ) : ((σ → k) → M) → Prop
  | monomial {d : σ → ℕ} (c : M) : d ≤ D → IsPoly D fun x => (∏ i, x i ^ d i) • c
  | add {f g} : IsPoly D f → IsPoly D g → IsPoly D fun x => f x + g x

namespace IsPoly
variable {D D' : σ → ℕ} {f : (σ → k) → M} {g : (σ → k) → k}

theorem mono (h : IsPoly D f) (l : D ≤ D') : IsPoly D' f := by
  induction h with
  | monomial c m => exact .monomial c (m.trans l)
  | add _ _ a b => exact a.add b

theorem const (c : M) : IsPoly D fun _ : σ → k => c := by
  simpa using monomial (k := k) (d := 0) (D := D) c fun _ => Nat.zero_le _

theorem coord {i} (h : 0 < D i) : IsPoly D fun x : σ → k => x i := by
  classical
  simpa using monomial (k := k) (d := fun j => if j = i then 1 else 0) (D := D) (1 : k) fun j => by grind

theorem smul (a : IsPoly D g) (b : IsPoly D' f) : IsPoly (D + D') fun x => g x • f x := by
  induction a with
  | add _ _ a b => simpa only [add_smul] using a.add b
  | monomial c l =>
    induction b with
    | add _ _ a b => simpa only [smul_add] using a.add b
    | monomial c' l' =>
      convert monomial (k := k) (c • c') (add_le_add l l') using 2
      simp only [smul_smul, smul_eq_mul, Pi.add_apply, pow_add, prod_mul_distrib]
      rw [mul_right_comm]

theorem sum {s : Finset α} {f : α → (σ → k) → M} (h : ∀ a ∈ s, IsPoly D (f a)) : IsPoly D fun x => ∑ a ∈ s, f a x := by
  induction s using Finset.cons_induction with
  | empty => exact const _
  | cons a s _ ih => simpa only [sum_cons] using (h a (by simp)).add (ih fun b m => h b (by simp [m]))

theorem prod {s : Finset α} {D : α → σ → ℕ} {g : α → (σ → k) → k} (h : ∀ a ∈ s, IsPoly (D a) (g a)) :
    IsPoly (∑ a ∈ s, D a) fun x => ∏ a ∈ s, g a x := by
  induction s using Finset.cons_induction with
  | empty => exact const _
  | cons a s _ ih => simpa only [sum_cons, prod_cons, smul_eq_mul] using (h a (by simp)).smul (ih fun b m => h b (by simp [m]))

theorem const_mul (h : IsPoly D g) (c : k) : IsPoly D fun x => c * g x := by simpa using (const (D := 0) c).smul h

theorem sub_const (h : IsPoly D g) (c : k) : IsPoly D fun x => g x - c := by simpa only [sub_eq_add_neg] using h.add (const (-c))

theorem comp (h : IsPoly D f) {Δ : τ → ℕ} {Φ : (τ → k) → σ → k} (p : ∀ i, IsPoly Δ (Φ · i)) :
    IsPoly (∑ i, D i • Δ) fun u => f (Φ u) := by
  induction h with
  | add _ _ a b => exact a.add b
  | @monomial d c l =>
    have q (i) : IsPoly (D i • Δ) (Φ · i ^ d i) :=
      mono (D := d i • Δ) (by simpa using prod (s := range (d i)) fun _ _ => p i) fun j => Nat.mul_le_mul_right _ (l i)
    simpa only [add_zero] using (prod (s := univ) fun i _ => q i).smul (const (D := 0) c)

end IsPoly

variable [DecidableEq σ] {W : σ → Finset k} {w x : σ → k}

open Classical in
def lag (W : σ → Finset k) (w x : σ → k) : k := ∏ i, ∏ a ∈ (W i).erase (w i), (w i - a)⁻¹ * (x i - a)

omit [DecidableEq σ] in
@[simp] theorem lagrange_basis_self : lag W w w = 1 := by
  classical exact Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ m => inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_mem_erase m).symm)

theorem lagrange_basis_of_ne (m : x ∈ piFinset W) (n : w ≠ x) : lag W w x = 0 := by
  classical
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.2 ⟨n.symm, mem_piFinset.1 m i⟩) (by simp))

theorem isPoly_lagrange_basis (m : w ∈ piFinset W) : IsPoly (fun i => #(W i) - 1) (lag W w) := by
  classical
  refine (IsPoly.prod fun i _ => .prod fun a _ => ((IsPoly.coord (D := Pi.single i 1) (by simp)).sub_const a).const_mul _).mono fun j => ?_
  simp [Pi.single_apply, card_erase_of_mem (mem_piFinset.1 m _)]

theorem IsPoly.eq_sum {D} {f : (σ → k) → M} (h : IsPoly D f) (l : ∀ i, D i < #(W i)) (x) : ∑ w ∈ piFinset W, lag W w x • f w = f x := by
  classical
  induction h with
  | add _ _ a b => simp only [smul_add, sum_add_distrib, a, b]
  | @monomial d c le =>
    simp only [smul_smul, ← sum_smul, lag, ← prod_mul_distrib (s := univ)]
    rw [← prod_univ_sum W fun i b => (∏ a ∈ (W i).erase b, (b - a)⁻¹ * (x i - a)) * b ^ d i]
    congr! 2 with i
    have := Lagrange.eq_interpolate (s := W i) (v := id) (f := .X ^ d i) (Set.injOn_id _) (by simpa using (le i).trans_lt (l i))
    simpa [Polynomial.eval_finsetSum, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, mul_comm (_ ^ d i)]
      using congr(Polynomial.eval (x i) $this).symm

theorem expect_piFinset_map {ι : σ → Type} (e : ∀ i, ι i ↪ α) (S : ∀ i, Finset (ι i)) (F : (σ → α) → ℝ) :
    𝔼 u ∈ piFinset fun i => (S i).map (e i), F u = 𝔼 j ∈ piFinset S, F fun i => e i (j i) := by
  classical
  simp only [map_eq_image]
  rw [piFinset_image, expect_image]
  exact fun _ _ _ _ h => funext fun i => (e i).injective (congrFun h i)

theorem expect_le_of_subgrids {W : σ → Finset α} {L : σ → ℕ} {F : (σ → α) → ℝ} {a : ℝ} (pos : ∀ i, 0 < L i) (le : ∀ i, L i ≤ #(W i))
    (h : ∀ U : σ → Finset α, (∀ i, U i ⊆ W i) → (∀ i, #(U i) = L i) → 𝔼 u ∈ piFinset U, F u ≤ a) : 𝔼 w ∈ piFinset W, F w ≤ a := by
  have _nz (i) : NeZero #(W i) := ⟨((pos i).trans_le (le i)).ne'⟩
  let e (i) : Fin #(W i) ↪ α := (W i).equivFin.symm.toEmbedding.trans (.subtype _)
  have mem (i j) : e i j ∈ W i := Subtype.prop _
  have all : (fun i => univ.map (e i)) = W := funext fun i => eq_of_subset_of_card_le (by simp [subset_iff, mem]) (by simp)
  have one := expect_piFinset_map e (fun _ => univ) F
  rw [all, piFinset_univ] at one
  have _ne (i) : Nonempty (Fin (L i)) := ⟨0, pos i⟩
  calc _ = 𝔼 j : ∀ i, Fin (L i), 𝔼 g : ∀ i, Fin #(W i), F fun i => e i (g i + (j i).castLE (le i)) := by
        rw [one, ← Fintype.expect_const (ι := ∀ i, Fin (L i)) (Finset.expect univ _)]
        exact expect_congr rfl fun j _ => (Fintype.expect_equiv (Equiv.addRight fun i => (j i).castLE (le i)) _ _ fun _ => rfl).symm
    _ ≤ a := by
      rw [expect_comm]
      refine expect_le univ_nonempty fun g _ => ?_
      have := h (fun i => univ.map ((Fin.castLEEmb (le i)).trans ((addLeftEmbedding (g i)).trans (e i)))) (by simp [subset_iff, mem]) (by simp)
      rwa [expect_piFinset_map, piFinset_univ] at this

end FormsAsCovers.Blur.Zero
