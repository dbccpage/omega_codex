import Gln.GaussianModel.TensorProducts.HodgeSign.Defs

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Finset

section
variable {M A : Type*} [CommRing M] [Algebra ℂ M] {S T U : Set M} {k l : ℝ} {x y : M}

inductive Sums (S : Set M) : ℝ → M → Prop
  | zero : Sums S 0 0
  | of {x : M} (c : ℂ) : x ∈ S → Sums S (max 1 ‖c‖) (c • x)
  | add {k l : ℝ} {x y : M} : Sums S k x → Sums S l y → Sums S (k + l) (x + y)
  | le {k l : ℝ} {x : M} : Sums S k x → k ≤ l → Sums S l x

namespace Sums

theorem nonneg (h : Sums S k x) : 0 ≤ k := by
  induction h with
  | le _ l h => exact h.trans l
  | _ => positivity

theorem single (h : x ∈ S) : Sums S 1 x := by simpa using of 1 h
theorem congr (h : Sums S k x) (e : x = y) : Sums S k y := e ▸ h

theorem smul (h : Sums S k x) {c : ℂ} (one : 1 ≤ l) (b : ‖c‖ ≤ l) : Sums S (l * k) (c • x) := by
  induction h with
  | zero => simpa using zero
  | of d m =>
    rw [smul_smul]
    exact (of _ m).le (max_le (one_le_mul_of_one_le_of_one_le one (le_max_left ..)) (by rw [norm_mul]; gcongr; exact le_max_right ..))
  | add _ _ a b => rw [mul_add, smul_add]; exact a.add b
  | le _ e a => exact a.le (by gcongr)

theorem neg (h : Sums S k x) : Sums S k (-x) := by simpa using h.smul (c := -1) le_rfl (by simp)
theorem sub (a : Sums S k x) (b : Sums S l y) : Sums S (k + l) (x - y) := (a.add b.neg).congr (sub_eq_add_neg ..).symm

theorem sum {s : Finset A} {x : A → M} (h : ∀ a ∈ s, Sums S k (x a)) : Sums S (#s * k) (∑ a ∈ s, x a) := by
  induction s using cons_induction with
  | empty => simpa using zero
  | cons a s _ ih => rw [forall_mem_cons] at h; rw [sum_cons, card_cons]; exact (h.1.add (ih h.2)).le (by push_cast; linarith)

theorem map (h : Sums S k x) (f : M →ₗ[ℂ] M) (z : 0 ≤ l) (b : ∀ x ∈ S, Sums T l (f x)) : Sums T (k * l) (f x) := by
  induction h with
  | zero => simpa using zero
  | of d m => rw [map_smul]; exact (b _ m).smul (le_max_left ..) (le_max_right ..)
  | add _ _ a b => rw [add_mul, map_add]; exact a.add b
  | le _ e a => exact a.le (by gcongr)

theorem bind (h : Sums S k x) (z : 0 ≤ l) (b : ∀ x ∈ S, Sums T l x) : Sums T (k * l) x := h.map .id z b
theorem mono (h : Sums S k x) (s : S ⊆ T) : Sums T k x := by simpa using h.bind zero_le_one fun _ m => single (s m)

theorem mul_right (h : Sums S k x) (b : ∀ x ∈ S, x * y ∈ T) : Sums T k (x * y) := by
  simpa using h.map (.mulRight ℂ y) zero_le_one fun _ m => single (b _ m)

theorem exists_sum (h : Sums S k x) : ∃ (A : Type) (_ : Fintype A) (c : A → ℂ) (y : A → M), Fintype.card A ≤ k ∧ (∀ a, ‖c a‖ ≤ k) ∧ (∀ a, y a ∈ S) ∧
    x = ∑ a, c a • y a := by
  induction h with
  | zero => exact ⟨Empty, inferInstance, 0, 0, by simp⟩
  | @of x d m => exact ⟨Unit, inferInstance, fun _ => d, fun _ => x, by simpa⟩
  | add p q a b =>
    obtain ⟨⟨A, _, c, y, n, l, m, rfl⟩, A', _, c', y', n', l', m', rfl⟩ := And.intro a b
    exact ⟨A ⊕ A', inferInstance, Sum.elim c c', Sum.elim y y', by simpa using add_le_add n n',
      Sum.forall.2 ⟨fun a => le_add_of_le_of_nonneg (l a) q.nonneg, fun a => le_add_of_nonneg_of_le p.nonneg (l' a)⟩, Sum.forall.2 ⟨m, m'⟩, by simp⟩
  | le _ e a => obtain ⟨A, _, c, y, n, l, m⟩ := a; exact ⟨A, ‹_›, c, y, n.trans e, fun a => (l a).trans e, m⟩

end Sums
end

variable {P : Type} [Divisors P] {H K u v V : P → ℝ} {S T : Set P} {x y : Cls P} {c : ℝ}

def Beside (H : P → ℝ) (S : Set P) (u : P → ℝ) : Prop := ∃ L, Dominates L u ∧ (∀ p, L p ≤ H p) ∧ ∀ p ∈ S, L p = H p

def monomials (H : P → ℝ) (S : Set P) : Submonoid (Cls P) := .closure (cl '' {u | Beside H S u})

structure IsDominatedProduct (H V : P → ℝ) (x : Cls P) : Prop where
  nonneg (p) : 0 ≤ V p
  dominates : Dominates H V
  mem : x ∈ monomials H V.support

def products (H B : P → ℝ) : Set (Cls P) := {y | ∃ V x, IsDominatedProduct H V x ∧ (∀ p, V p ≤ B p) ∧ y = cl V * x}

def errors (H B : P → ℝ) (G : Set P) (δ : ℝ) (F : Set ((P → ℝ) × (P → ℝ))) : Set (Cls P) :=
  {y | ∃ V x, IsDominatedProduct H V x ∧ (∀ p, V p ≤ B p) ∧ ((∀ p ∈ G, V p ≤ δ * majorant p) ∧ y = cl V * x ∨
    ∃ f ∈ F, Beside H V.support f.2 ∧ (∀ p ∈ G, V p ≤ |f.1 p| + δ * majorant p) ∧ y = cl V * cl f.2 * x)}

namespace Beside
theorem of_dominates (h : Dominates H u) : Beside H S u := ⟨H, h, fun _ => le_rfl, fun _ _ => rfl⟩
theorem divisor : Beside H S u → IsDivisor u | ⟨_, d, _⟩ => ⟨_, d⟩
theorem congr (h : Beside H S u) (e : ∀ p, H p = K p) (f : ∀ p, u p = v p) : Beside K S v := funext e ▸ funext f ▸ h
theorem shrink (s : T ⊆ S) : Beside H S u → Beside H T u | ⟨L, d, l, e⟩ => ⟨L, d, l, fun p m => e p (s m)⟩
theorem neg : Beside H S u → Beside H S fun p => -u p | ⟨L, d, l⟩ => ⟨L, d.neg, l⟩
theorem smul (b : |c| ≤ 1) : Beside H S u → Beside H S fun p => c * u p | ⟨L, d, l⟩ => ⟨L, d.shrink b, l⟩

theorem add : Beside H S u → Beside K S v → Beside (fun p => H p + K p) S fun p => u p + v p
  | ⟨_, d, l, e⟩, ⟨_, d', l', e'⟩ => ⟨_, d.add d', fun p => add_le_add (l p) (l' p), fun p m => congrArg₂ _ (e p m) (e' p m)⟩

theorem const_mul (z : 0 ≤ c) : Beside H S u → Beside (fun p => c * H p) S fun p => c * u p
  | ⟨_, d, l, e⟩ => ⟨_, d.const_mul z, fun p => mul_le_mul_of_nonneg_left (l p) z, fun p m => congrArg _ (e p m)⟩

theorem mono (h : Beside H S u) (k : IsConvex fun p => K p - H p) : Beside K S u := (h.add (of_dominates k.dominates_zero)).congr (by simp) (by simp)
theorem mem (h : Beside H S u) : cl u ∈ monomials H S := Submonoid.subset_closure ⟨u, h, rfl⟩
end Beside

theorem monomials_anti (s : T ⊆ S) : monomials H S ≤ monomials H T := Submonoid.closure_mono (Set.image_mono fun _ => Beside.shrink s)

theorem monomials_mono (k : IsConvex fun p => K p - H p) : monomials H S ≤ monomials K S := Submonoid.closure_mono (Set.image_mono fun _ h => Beside.mono h k)

theorem IsDominatedProduct.mono (h : IsDominatedProduct H V x) (k : IsConvex fun p => K p - H p) : IsDominatedProduct K V x := ⟨h.1, h.2.mono k, monomials_mono k h.3⟩
theorem IsDominatedProduct.mul (h : IsDominatedProduct H V x) (m : y ∈ monomials H V.support) : IsDominatedProduct H V (x * y) := ⟨h.1, h.2, mul_mem h.3 m⟩

end GaussianTensorProducts.Polar
