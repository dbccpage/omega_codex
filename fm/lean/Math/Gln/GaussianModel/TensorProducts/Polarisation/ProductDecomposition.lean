import Gln.GaussianModel.TensorProducts.Polarisation.Differences

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Finset MaxClosedConvexSet

variable {P : Type} [Divisors P] {𝒦 : MaxClosedConvexSet P} {S : Set P} {B : P → ℝ} {Λ Q Q' c : ℝ} {φ V : P × ℝ → ℝ}

theorem MaxClosedConvexSet.Reach.scale {C} (z : 0 < c) : 𝒦.Reach Q C → 𝒦.Reach (c * Q) fun H => C fun p => c⁻¹ * H p
  | ⟨q, Φ, f, h⟩ => ⟨mul_nonneg z.le q, Φ, f, fun θ _ m k => h θ _ m ((k.const_mul (inv_pos.2 z).le).congr fun p => by field_simp)⟩

theorem MaxClosedConvexSet.Reach.add [𝒦.Convex] {u v : (P → ℝ) → P → ℝ} (a : 𝒦.Reach Q fun H θ => Beside H S (u θ)) (b : 𝒦.Reach Q' fun H θ => Beside H S (v θ)) :
    𝒦.Reach (2 * (Q + Q')) fun H θ => Beside H S fun p => u θ p + v θ p :=
  ((a.and b).scale two_pos).mono fun _ _ _ h => (h.1.add h.2).congr (fun _ => by ring) fun _ => rfl

variable (𝒦 S B Λ) in
structure IsFactor (φ : P × ℝ → ℝ) : Prop where
  beside : 𝒦.Reach (2 * Λ) fun H θ => Beside H S fun p => φ (p, θ p)
  clip : ∃ ψ, 𝒦.maps.Diff (Prod.fst ⁻¹' S) Λ ψ ∧ ∀ x, clip (B x.1) (ψ x) = clip (B x.1) (φ x)

variable (𝒦 S B Λ) in
structure IsHead (V : P × ℝ → ℝ) : Prop where
  diff : 𝒦.maps.Diff .univ Λ V
  le (x) : |V x| ≤ B x.1
  zero (x : P × ℝ) : x.1 ∉ S → V x = 0

variable [𝒦.Convex]

theorem IsFactor.of_diff (h : 𝒦.maps.Diff .univ Λ φ) : IsFactor 𝒦 S B Λ φ := ⟨h.reach.mono fun _ _ _ => .of_dominates, φ, h.on, fun _ => rfl⟩
theorem IsFactor.le (h : IsFactor 𝒦 S B Λ φ) (l : Λ ≤ Q) : IsFactor 𝒦 S B Q φ := ⟨h.1.le (by gcongr), h.2.imp fun _ => .imp_left (·.le l)⟩

omit [𝒦.Convex] in
theorem IsFactor.neg (h : IsFactor 𝒦 S B Λ φ) (z : ∀ p, 0 ≤ B p) : IsFactor 𝒦 S B Λ fun x => -φ x :=
  ⟨h.1.mono fun _ _ _ => .neg, let ⟨_, d, e⟩ := h.2; ⟨_, d.neg, fun x => by have := e x; have := z x.1; unfold Grand.Limit.clip at *; grind⟩⟩

def below (H θ : P → ℝ) (l : List (P × ℝ → ℝ)) : Set (Cls P) := {y | ∃ V x, IsDominatedProduct H V x ∧ (∀ φ ∈ l, ∀ p, V p ≤ |φ (p, θ p)|) ∧ y = cl V * x}

def product (θ : P → ℝ) (l : List (P × ℝ → ℝ)) : Cls P := (l.map fun φ => cl fun p => φ (p, θ p)).prod

@[simp] theorem product_nil (θ : P → ℝ) : product θ [] = 1 := rfl
@[simp] theorem product_cons (θ : P → ℝ) (l) : product θ (φ :: l) = cl (fun p => φ (p, θ p)) * product θ l := List.prod_cons
@[simp] theorem product_append (θ : P → ℝ) (l m) : product θ (l ++ m) = product θ l * product θ m := by simp [product]

@[simp] theorem product_ofFn (θ : P → ℝ) {k} (φ : Fin k → _) : product θ (.ofFn φ) = ∏ j, cl fun p => φ j (p, θ p) := by
  rw [product, List.map_ofFn, List.prod_ofFn]; rfl

variable (P) in
theorem exists_reach_sums_product (k : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {𝒦 : MaxClosedConvexSet P} [𝒦.Convex] {S B Λ V l}, l.length = k → IsHead 𝒦 S B Λ V → (∀ φ ∈ l, IsFactor 𝒦 S B Λ φ) →
    𝒦.Reach (C * Λ) fun H θ => Sums (below H θ (V :: l)) C (product θ (V :: l)) := by
  have signs {k : ℕ} {C : ℝ} (one : 1 ≤ C) (h : ∀ {𝒦 : MaxClosedConvexSet P} [𝒦.Convex] {S B Λ V l}, l.length = k → IsHead 𝒦 S B Λ V → (∀ x, 0 ≤ V x) →
      (∀ φ ∈ l, IsFactor 𝒦 S B Λ φ) → 𝒦.Reach (C * Λ) fun H θ => Sums (below H θ (V :: l)) C (product θ (V :: l))) :
      ∃ C ≥ (1 : ℝ), ∀ {𝒦 : MaxClosedConvexSet P} [𝒦.Convex] {S B Λ V l}, l.length = k → IsHead 𝒦 S B Λ V → (∀ φ ∈ l, IsFactor 𝒦 S B Λ φ) →
        𝒦.Reach (C * Λ) fun H θ => Sums (below H θ (V :: l)) C (product θ (V :: l)) := by
    refine ⟨C + C, by linarith, fun {𝒦} _ {S B Λ V l} n v f => ?_⟩
    have part {V} (v : IsHead 𝒦 S B Λ V) : 𝒦.Reach (C * Λ) fun H θ => Sums (below H θ (V :: l)) C (product θ ((fun x => max (V x) 0) :: l)) :=
      have le (x) : |max (V x) 0| ≤ |V x| := by grind
      (h n ⟨v.1.pos, fun x => (le x).trans (v.2 x), fun x m => by simp [v.3 x m]⟩ (by simp) f).mono fun _ _ _ s =>
        s.mono fun _ ⟨W, x, a, b, e⟩ => ⟨W, x, a, List.forall_mem_cons.2 ((List.forall_mem_cons.1 b).imp_left fun b p => (b p).trans (le _)), e⟩
    refine (((part v).and (part ⟨v.1.neg, by simpa using v.2, by simpa using v.3⟩)).le (add_mul ..).ge).mono fun H θ _ s => ?_
    exact (s.1.sub (s.2.mono (by simp [below]))).congr (by simp only [product_cons, ← sub_mul, ← cl_parts])
  induction k with
  | zero =>
    refine signs one_le_two fun {𝒦} _ {S B Λ V l} n v z _ => v.1.reach.mono fun H θ _ d => ?_
    obtain rfl := List.eq_nil_of_length_eq_zero n
    exact (Sums.single (by exact ⟨_, 1, ⟨fun _ => z _, d, one_mem _⟩, by simp [le_abs_self], by simp⟩)).le one_le_two
  | succ k ih =>
    obtain ⟨C, one, ih⟩ := ih
    refine signs (C := 6 * C + 40) (by linarith) fun {𝒦} _ {S B Λ V l} n v z f => ?_
    obtain ⟨φ, l, rfl⟩ := List.exists_cons_of_length_eq_add_one n
    rw [List.forall_mem_cons] at f
    have o := v.1.1
    have part {φ} (g : IsFactor 𝒦 S B Λ φ) :
        𝒦.Reach ((3 * C + 20) * Λ) fun H θ => Sums (below H θ (V :: φ :: l)) C (product θ (V :: (fun x => max (φ x) 0) :: l)) := by
      obtain ⟨ψ, d, e⟩ := g.2
      have le (x) : |min (V x) (max (φ x) 0)| ≤ |V x| ∧ |min (V x) (max (φ x) 0)| ≤ |φ x| := by have := z x; clear * - this; grind
      have w : IsHead 𝒦 S B (Λ + Λ + Λ) fun x => min (V x) (max (φ x) 0) :=
        ⟨((v.1.on.min d.pos).congr fun x _ => by have a := e x; have b := v.2 x; clear * - a b; unfold Grand.Limit.clip at a; grind).clip v.1
          (fun x => by simp [z x]) (by simp) v.3, fun x => (le x).1.trans (v.2 x), fun x m => by simp [v.3 x m]⟩
      refine (((ih (Nat.succ_injective n) w fun χ m => (f.2 χ m).le (by linarith)).and
        ((IsFactor.of_diff (B := B) (v.1.sub w.1)).1.add g.1)).le (by linarith)).mono fun H θ m ⟨s, b⟩ => 
        (s.mul_right (y := cl fun p => V (p, θ p) - min (V (p, θ p)) (max (φ (p, θ p)) 0) + φ (p, θ p)) ?_).congr ?_
      · rintro _ ⟨W, x, a, u, rfl⟩
        simp only [List.forall_mem_cons] at u
        refine ⟨W, _, a.mul (b.shrink (T := W.support) fun p n => by_contra fun m => n ?_).mem, ?_, mul_assoc ..⟩
        · exact le_antisymm (by simpa [v.3 (p, θ p) m] using u.1 p) (a.1 p)
        · simpa only [List.forall_mem_cons] using ⟨fun p => (u.1 p).trans (le _).1, fun p => (u.1 p).trans (le _).2, u.2⟩
      have dv := v.1.divisor m
      have dw := w.1.divisor m
      have df : IsDivisor fun p => φ (p, θ p) := (b.divisor.sub (dv.sub dw)).congr (by simp)
      simp only [product_cons]
      rw [← mul_assoc, cl_mul_eq_min dv (df.max .zero), mul_right_comm, ← cl_add, ← cl_sub]
      exact congrArg (· * _) (cl_mul_congr dw b.divisor ((dv.add (df.max .zero)).sub dw) fun p => by have := z (p, θ p); clear * - this; grind)
    refine (((part f.1).and (part (f.1.neg fun p => (abs_nonneg _).trans (v.2 (p, 0))))).le (by linarith)).mono fun H θ _ s => ?_
    exact ((s.1.sub (s.2.mono (by simp [below]))).le (by linarith)).congr (by simp only [product_cons, ← mul_sub, ← sub_mul, ← cl_parts])

end GaussianTensorProducts.Polar
