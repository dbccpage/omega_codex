import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.AnalyticMatrices

noncomputable section

namespace SteinbergRankThree
open Maass Half Filter Matrix
open scoped Kronecker

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {U V W X : σ → Type} {μ ν : ∀ i, (P → Cl) → Matrix (V i) (W i) Cl} {ρ ρ' : ℕ} {θ θ' : ℝ}

structure Acts (μ : ∀ i, (P → Cl) → Matrix (V i) (W i) Cl) : Prop where
  map_add (i) {𝕜 f g} : IsFn 𝕜 f → IsFn 𝕜 g → (μ i fun z => f z + g z) = μ i f + μ i g
  map_smul (i) {𝕜 f} (c : Cl) : IsFn 𝕜 f → (μ i fun z => c * f z) = c • μ i f
  blocks {ι ι' : σ → Type} {m : P → ∀ i, Matrix (ι i) (ι' i) Cl} : IsAnalytic m →
    Ordinary fun i => .of fun (p : V i × ι i) (q : W i × ι' i) => μ i (fun z => m z i p.2 q.2) p.1 q.1

namespace Acts

theorem ordinary {ι ι' : σ → Type} {m : P → ∀ i, Matrix (ι i) (ι' i) Cl} {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} (h : Acts μ) (k : IsAnalytic m) :
    Ordinary (actOn μ m) := h.blocks k

theorem zero : Acts fun i (_ : P → Cl) => (0 : Matrix (V i) (W i) Cl) := ⟨by simp, by simp, fun _ => .zero⟩

theorem add (h : Acts μ) (k : Acts ν) : Acts fun i f => μ i f + ν i f where
  map_add i _ _ _ a b := by rw [h.map_add i a b, k.map_add i a b]; abel
  map_smul i _ _ c a := by rw [h.map_smul i c a, k.map_smul i c a, smul_add]
  blocks m := (h.blocks m).add (k.blocks m)

theorem sub (h : Acts μ) (k : Acts ν) : Acts fun i f => μ i f - ν i f where
  map_add i _ _ _ a b := by rw [h.map_add i a b, k.map_add i a b]; abel
  map_smul i _ _ c a := by rw [h.map_smul i c a, k.map_smul i c a, smul_sub]
  blocks m := (h.blocks m).sub (k.blocks m)

theorem sum {α : Type} {s : Finset α} {μ : α → ∀ i, (P → Cl) → Matrix (V i) (W i) Cl} (h : ∀ x, Acts (μ x)) :
    Acts fun i f => ∑ x ∈ s, μ x i f := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons x s _ k => simpa only [Finset.sum_cons] using (h x).add k

theorem mul_left [∀ i, Fintype (V i)] {u : ∀ i, Matrix (U i) (V i) Cl} (h : Acts μ) (o : Ordinary u) : Acts fun i f => u i * μ i f where
  map_add i _ _ _ a b := by rw [h.map_add i a b, Matrix.mul_add]
  map_smul i _ _ c a := by rw [h.map_smul i c a, Matrix.mul_smul]
  blocks {ι ι' m} a := (o.mul (b := fun i => .of fun x (q : ι i × W i × ι' i) => μ i (fun z => m z i q.1 q.2.2) x q.2.1)
    ((h.blocks a).of_entries fun _ _ _ k x q => k (x, q.1) q.2)).of_entries fun _ _ _ k p q => k p.1 (p.2, q)

theorem transpose (h : Acts μ) : Acts fun i f => (μ i f)ᵀ where
  map_add i _ _ _ a b := by rw [h.map_add i a b]; rfl
  map_smul i _ _ c a := by rw [h.map_smul i c a]; rfl
  blocks a := (h.blocks a).of_entries fun _ _ _ k p q => k (q.1, p.2) (p.1, q.2)

theorem mul_right [∀ i, Fintype (W i)] {v : ∀ i, Matrix (W i) (X i) Cl} (h : Acts μ) (o : Ordinary v) : Acts fun i f => μ i f * v i := by
  simpa using (h.transpose.mul_left o.transpose).transpose

theorem submatrix (h : Acts μ) (e : ∀ i, U i → V i) (e' : ∀ i, X i → W i) : Acts fun i f => (μ i f).submatrix (e i) (e' i) where
  map_add i _ _ _ a b := by rw [h.map_add i a b]; rfl
  map_smul i _ _ c a := by rw [h.map_smul i c a]; rfl
  blocks a := (h.blocks a).of_entries fun i _ _ k p q => k (e i p.1, p.2) (e' i q.1, q.2)

theorem kronecker {u : ∀ i, Matrix (U i) (X i) Cl} (h : Acts μ) (o : Ordinary u) : Acts fun i f => μ i f ⊗ₖ u i where
  map_add i _ _ _ a b := by rw [h.map_add i a b, add_kronecker]
  map_smul i _ _ c a := by rw [h.map_smul i c a, smul_kronecker]
  blocks a := ((h.blocks a).kronecker o).of_entries fun _ _ _ k p q => k ((p.1.1, p.2), p.1.2) ((q.1.1, q.2), q.1.2)

theorem blockDiagonal {α : Type} [Finite α] [DecidableEq α] {μ : α → ∀ i, (P → Cl) → Matrix (V i) (W i) Cl} (h : ∀ x, Acts (μ x)) :
    Acts fun i f => blockDiagonal fun x => μ x i f := by
  have := Fintype.ofFinite α
  convert sum (s := .univ) fun x => (h x).kronecker (.const (single x x 1))
  ext p q; simp [blockDiagonal_apply, Matrix.sum_apply, single_apply, ite_and]

theorem jetMul {o : σ → ℕ} [IsOrder o] (z : P) : Acts fun i f => jetMul (o i) z f :=
  ⟨fun _ => jetMul_add, fun _ => jetMul_const_mul, (·.ordinary_jets z)⟩

end Acts

syntax "acts_step" : tactic

macro_rules | `(tactic| acts_step) => `(tactic| with_reducible first
  | assumption | apply Acts.zero | apply Acts.add | apply Acts.sub | apply Acts.sum | apply Acts.mul_right | apply Acts.mul_left
  | apply Acts.submatrix | apply Acts.kronecker | apply Acts.blockDiagonal | apply Acts.jetMul | intro _)

macro (name := actsTactic) &"acts" : tactic => `(tactic| ((repeat' acts_step) <;> first | fun_prop | solve_by_elim))

def SmallOn (ρ : ℕ) (θ : ℝ) (μ : ∀ i, (P → Cl) → Matrix (V i) (W i) Cl) : Prop := ∀ 𝕜, ∃ c : ℝ, ∀ᶠ i in σ.𝒰, ∀ f, IsFn 𝕜 f → ∀ B > 0,
  (∀ z ∈ region P ρ, ‖f z‖ ≤ B) → ∀ u v, ‖μ i f u v‖ ≤ c * B * (ℓ : ℝ) ^ (-θ * σ.N i)

theorem SmallOn.mono (h : SmallOn ρ θ μ) (l : ρ ≤ ρ') (k : θ' ≤ θ) : SmallOn ρ' θ' μ := fun 𝕜 =>
  let ⟨c, h⟩ := h 𝕜
  ⟨|c|, h.mono fun i h f a B p b u v => (h f a B p (fun z m => b z (region_mono l m)) u v).trans (by
    gcongr; exacts [le_abs_self c, mod_cast one_lt_ell.le])⟩

end SteinbergRankThree
