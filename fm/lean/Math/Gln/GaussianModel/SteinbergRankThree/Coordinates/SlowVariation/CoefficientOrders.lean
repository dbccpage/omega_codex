import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.HasseDerivative

noncomputable section

namespace SteinbergRankThree.Coordinates
open Half MvPolynomial
open Finsupp (weight)
open scoped Pointwise

variable [Datum] {P ι : Type} [Leaf P] {𝕜 : Coef} {y : P} {s t : ℝ} {c d : P → Cl}

namespace ZeroJet

theorem mono (h : ZeroJet 𝕜 y t c) (l : s ≤ t) : ZeroJet 𝕜 y s c := ⟨h.1, fun α k => h.2 α (k.trans_le l)⟩

theorem congr (h : ZeroJet 𝕜 y t c) (e : ∀ x, c x = d x) : ZeroJet 𝕜 y t d := funext e ▸ h

theorem of_isFn (h : IsFn 𝕜 c) : ZeroJet 𝕜 y 0 c := ⟨h, fun _ k => absurd k (Nat.cast_nonneg _).not_gt⟩

theorem of_eq_zero (h : IsFn 𝕜 c) (e : c y = 0) : ZeroJet 𝕜 y 1 c := ⟨h, fun α k => by
  obtain rfl : α = 0 := by simpa [Finsupp.degree_eq_zero_iff] using k
  simpa [h.constantCoeff_taylor]⟩

@[simp] theorem zero : ZeroJet 𝕜 y t fun _ => 0 := ⟨isFn_zero, by simp⟩

theorem add (h : ZeroJet 𝕜 y t c) (k : ZeroJet 𝕜 y t d) : ZeroJet 𝕜 y t fun x => c x + d x :=
  ⟨h.1.add k.1, fun α l => by rw [← Pi.add_def, h.1.taylor_add k.1, map_add, h.2 α l, k.2 α l, add_zero]⟩

theorem mul (h : ZeroJet 𝕜 y s c) (k : ZeroJet 𝕜 y t d) : ZeroJet 𝕜 y (s + t) fun x => c x * d x := by
  classical
  refine ⟨h.1.mul k.1, fun α l => ?_⟩
  rw [← Pi.mul_def, h.1.taylor_mul k.1, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p m => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add, Nat.cast_add] at l
  exact mul_eq_zero.2 ((lt_or_lt_of_add_lt_add l).imp (h.2 _) (k.2 _))

theorem mul_left (h : ZeroJet 𝕜 y t c) (k : IsFn 𝕜 d) : ZeroJet 𝕜 y t fun x => d x * c x := by simpa using (of_isFn k).mul h

theorem mul_right (h : ZeroJet 𝕜 y t c) (k : IsFn 𝕜 d) : ZeroJet 𝕜 y t fun x => c x * d x := by simpa using h.mul (of_isFn k)

theorem neg (h : ZeroJet 𝕜 y t c) : ZeroJet 𝕜 y t fun x => -c x := by simpa using h.mul_left isFn_one.neg

theorem sub (h : ZeroJet 𝕜 y t c) (k : ZeroJet 𝕜 y t d) : ZeroJet 𝕜 y t fun x => c x - d x := by
  simpa [sub_eq_add_neg] using h.add k.neg

theorem sum {A : Finset ι} {c : ι → P → Cl} (h : ∀ i ∈ A, ZeroJet 𝕜 y t (c i)) : ZeroJet 𝕜 y t fun x => ∑ i ∈ A, c i x :=
  (Finset.sum_induction c (ZeroJet 𝕜 y t) (fun _ _ => add) zero h).congr (by simp)

end ZeroJet

variable (𝕜 y) in
structure Graded (w : Fin 3 → ℝ) (t : ℝ) (f : P → Pol Cl) : Prop where
  support : ∃ A, ∀ x, (f x).support ⊆ A
  coeff (α) : ZeroJet 𝕜 y (t + weight w α) fun x => (f x).coeff α

omit [Datum] in
@[simp] theorem weight_zero_left (α : Fin 3 →₀ ℕ) : weight (0 : Fin 3 → ℝ) α = 0 := by simp [Finsupp.weight_apply]

namespace Graded
variable {w w' : Fin 3 → ℝ} {f g : P → Pol Cl}

theorem mono (h : Graded 𝕜 y w t f) (l : s ≤ t) : Graded 𝕜 y w s f := ⟨h.1, fun α => (h.2 α).mono (by simpa)⟩

theorem congr (h : Graded 𝕜 y w t f) (e : ∀ x, f x = g x) : Graded 𝕜 y w t g := funext e ▸ h

protected theorem monomial (α) (h : ZeroJet 𝕜 y (t + weight w α) c) : Graded 𝕜 y w t fun x => monomial α (c x) :=
  ⟨⟨{α}, fun _ => support_monomial_subset⟩, fun β => by by_cases e : α = β <;> simp_all [coeff_monomial]⟩

@[simp] theorem zero : Graded 𝕜 y w t fun _ => 0 := ⟨⟨∅, by simp⟩, by simp⟩

protected theorem C (h : IsFn 𝕜 c) : Graded 𝕜 y w 0 fun x => C (c x) := .monomial 0 (by simpa using ZeroJet.of_isFn h)

protected theorem X (j) : Graded 𝕜 y w (-w j) fun _ => X j := .monomial _ (by simpa [Finsupp.weight_single] using ZeroJet.of_isFn isFn_one)

theorem plain_X (j) : Graded 𝕜 y 0 0 fun _ => X j := (Graded.X j).mono (by simp)

theorem add (h : Graded 𝕜 y w t f) (k : Graded 𝕜 y w t g) : Graded 𝕜 y w t fun x => f x + g x := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro h.1 k.1
  exact ⟨⟨A ∪ B, fun x => support_add.trans (Finset.union_subset_union (a x) (b x))⟩, fun α => by simpa using (h.2 α).add (k.2 α)⟩

theorem mul (h : Graded 𝕜 y w s f) (k : Graded 𝕜 y w t g) : Graded 𝕜 y w (s + t) fun x => f x * g x := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro h.1 k.1
  refine ⟨⟨A + B, fun x => (support_mul ..).trans (Finset.add_subset_add (a x) (b x))⟩, fun α => ?_⟩
  simp only [coeff_mul]
  refine .sum fun p m => ((h.2 _).mul (k.2 _)).mono ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add]; linarith

theorem smul (h : Graded 𝕜 y w t f) (k : ZeroJet 𝕜 y s c) : Graded 𝕜 y w (s + t) fun x => c x • f x :=
  ((Graded.monomial (c := c) (t := s) 0 (by simpa)).mul h).congr fun _ => C_mul'

theorem sub (h : Graded 𝕜 y w t f) (k : Graded 𝕜 y w t g) : Graded 𝕜 y w t fun x => f x - g x := by
  simpa [sub_eq_add_neg] using h.add ((k.smul (.of_isFn isFn_one.neg)).mono (zero_add _).ge)

theorem sum {A : Finset ι} {f : ι → P → Pol Cl} (h : ∀ i ∈ A, Graded 𝕜 y w t (f i)) : Graded 𝕜 y w t fun x => ∑ i ∈ A, f i x :=
  (Finset.sum_induction f (Graded 𝕜 y w t) (fun _ _ => add) zero h).congr (by simp)

theorem prod {A : Finset ι} {f : ι → P → Pol Cl} {t : ι → ℝ} (h : ∀ i, Graded 𝕜 y w (t i) (f i)) :
    Graded 𝕜 y w (∑ i ∈ A, t i) fun x => ∏ i ∈ A, f i x := by
  induction A using Finset.cons_induction with
  | empty => simpa using Graded.C isFn_one
  | cons i A _ k => simpa using (h i).mul k

theorem plain_prod {A : Finset ι} {f : ι → P → Pol Cl} (h : ∀ i, Graded 𝕜 y w 0 (f i)) : Graded 𝕜 y w 0 fun x => ∏ i ∈ A, f i x := by
  simpa using prod h

theorem pow (h : Graded 𝕜 y w t f) (n : ℕ) : Graded 𝕜 y w (n * t) fun x => f x ^ n := by simpa using prod (A := .range n) fun _ => h

theorem of_eq_zero (h : Graded 𝕜 y w' s f) (e : f y = 0) (l : ∀ x α, (f x).coeff α ≠ 0 → t + weight w α ≤ 1) : Graded 𝕜 y w t f := by
  refine ⟨h.1, fun α => ?_⟩
  by_cases! k : ∃ x, (f x).coeff α ≠ 0
  exacts [(ZeroJet.of_eq_zero (h.2 α).1 (by simp [e])).mono (l _ _ k.choose_spec), by simp [k]]

theorem exists_sum (h : Graded 𝕜 y w t f) : ∃ A : Finset (Fin 3 →₀ ℕ), ∀ x, ∑ α ∈ A, (f x).coeff α • monomial α 1 = f x :=
  h.1.imp fun A a x => by rw [← Finset.sum_subset (a x) (by simp)]; simp [smul_monomial]

theorem test (h : Graded 𝕜 y w t f) (L : P → Pol Cl →ₗ[Cl] Cl) (k : ∀ α, ZeroJet 𝕜 y s fun x => (f x).coeff α * L x (monomial α 1)) :
    ZeroJet 𝕜 y s fun x => L x (f x) :=
  let ⟨A, e⟩ := h.exists_sum; (ZeroJet.sum (A := A) fun α _ => k α).congr fun x => by simpa using congrArg (L x) (e x)

theorem linear (h : Graded 𝕜 y w t f) (L : P → Module.End Cl (Pol Cl))
    (k : ∀ α, Graded 𝕜 y w' s fun x => (f x).coeff α • L x (monomial α 1)) : Graded 𝕜 y w' s fun x => L x (f x) :=
  let ⟨A, e⟩ := h.exists_sum; (sum (A := A) fun α _ => k α).congr fun x => by simpa using congrArg (L x) (e x)

theorem algHom (h : Graded 𝕜 y w t f) {S : P → Pol Cl →ₐ[Cl] Pol Cl} (k : ∀ j, Graded 𝕜 y w (-w j) fun x => S x (X j)) :
    Graded 𝕜 y w t fun x => S x (f x) :=
  h.linear (fun x => (S x).toLinearMap) fun α => (((prod (A := .univ) fun j => (k j).pow (α j)).smul (h.2 α)).mono
    (by simp [Finsupp.weight_apply, Finsupp.sum_fintype])).congr fun x => by simp [monomial_eq]

theorem plain_algHom (h : Graded 𝕜 y 0 t f) {S : P → Pol Cl →ₐ[Cl] Pol Cl} (k : ∀ j, Graded 𝕜 y 0 0 fun x => S x (X j)) :
    Graded 𝕜 y 0 t fun x => S x (f x) := h.algHom (by simpa)

protected theorem shifted (h : Graded 𝕜 y 0 t f) {v : P → Fin 3 → Cl} (k : ∀ j, IsFn 𝕜 (v · j)) :
    Graded 𝕜 y 0 t fun x => shifted (v x) (f x) := h.plain_algHom fun j => by simpa using (plain_X j).add (.C (k j))

theorem of_le (h : Graded 𝕜 y w' s f) (l : ∀ x α, (f x).coeff α ≠ 0 → t + weight w α ≤ 0) : Graded 𝕜 y w t f := by
  refine ⟨h.1, fun α => ?_⟩
  by_cases! k : ∃ x, (f x).coeff α ≠ 0
  exacts [(ZeroJet.of_isFn (h.2 α).1).mono (l _ _ k.choose_spec), by simp [k]]

end Graded
end SteinbergRankThree.Coordinates
