import Mathlib

namespace Maass
open Filter Topology Matrix
open scoped Kronecker

structure Scale where
  I : Type
  [countable : Countable I]
  𝒰 : Ultrafilter I
  N : I → ℕ
  tendsto_N : Tendsto N 𝒰 atTop
  base : I → ℕ
  base_pos (i) : 0 < base i
  base_le (i) : base i ≤ N i
  le_base : ∃ j, ∀ᶠ i in 𝒰, N i ≤ base i ^ j

attribute [instance] Scale.countable
instance : CoeSort Scale Type := ⟨Scale.I⟩

namespace Scale
variable (σ : Scale)

theorem N_pos (i) : 0 < σ.N i := (σ.base_pos i).trans_le (σ.base_le i)

theorem tendsto_cast : Tendsto (fun i => (σ.N i : ℝ)) σ.𝒰 atTop := tendsto_natCast_atTop_atTop.comp σ.tendsto_N

theorem exists_slow {P : ℕ → σ → Prop} (h : ∀ m, ∀ᶠ i in σ.𝒰, P m i) : ∃ m : σ → ℕ, Tendsto m σ.𝒰 atTop ∧ ∀ᶠ i in σ.𝒰, P (m i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (P · i) (σ.N i), tendsto_atTop.2 fun m => ?_, (h 0).mono fun i p => Nat.findGreatest_spec (P := (P · i)) (Nat.zero_le _) p⟩
  filter_upwards [h m, σ.tendsto_N.eventually_ge_atTop m] with i p l using Nat.le_findGreatest l p

def Poly (d : σ → ℕ) : Prop := ∃ j, ∀ᶠ i in σ.𝒰, d i ≤ σ.N i ^ j

variable {σ} {d e : σ → ℕ}

theorem Poly.mono (h : σ.Poly e) (l : ∀ᶠ i in σ.𝒰, d i ≤ e i) : σ.Poly d := h.imp fun _ h => (l.and h).mono fun _ h => h.1.trans h.2

theorem Poly.N : σ.Poly σ.N := ⟨1, by simp⟩

theorem Poly.const (c : ℕ) : σ.Poly fun _ => c := Poly.N.mono (σ.tendsto_N.eventually_ge_atTop c)

theorem Poly.mul : σ.Poly d → σ.Poly e → σ.Poly fun i => d i * e i
  | ⟨j, h⟩, ⟨j', h'⟩ => ⟨j + j', by filter_upwards [h, h'] with i a b; rw [pow_add]; gcongr⟩

theorem Poly.pow (h : σ.Poly d) : ∀ n : ℕ, σ.Poly fun i => d i ^ n
  | 0 => .const 1
  | n + 1 => (h.pow n).mul h

theorem Poly.add (h : σ.Poly d) (h' : σ.Poly e) : σ.Poly fun i => d i + e i := by
  obtain l | l := σ.𝒰.em fun i => d i ≤ e i
  exacts [((Poly.const 2).mul h').mono (l.mono (by omega)), ((Poly.const 2).mul h).mono (l.mono (by omega))]

theorem Poly.le_exp (h : σ.Poly d) {c : ℝ} (p : 0 < c) : ∀ᶠ i in σ.𝒰, d i ≤ Real.exp (c * σ.N i) := by
  obtain ⟨j, h⟩ := h
  filter_upwards [h, σ.tendsto_cast.eventually ((isLittleO_pow_exp_pos_mul_atTop j p).bound one_pos)] with i a b
  exact (Nat.cast_le.2 a).trans (by simpa using b)

end Scale

namespace Adic
variable {σ : Scale} {α β γ δ : σ → Type*} {W W' E : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup W']

def Moderate (x : ∀ i, α i → W) : Prop := ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ a, ‖x i a‖ ≤ Real.exp (C * σ.N i)

def Null (x : ∀ i, α i → W) : Prop := ∀ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ a, ‖x i a‖ ≤ Real.exp (C * σ.N i)

def Bounded (a : ∀ i, Matrix (α i) (β i) W) : Prop := ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ Real.exp (C * σ.N i)

variable {x y : ∀ i, α i → W} {a b : ∀ i, Matrix (α i) (β i) W}

theorem bounded_iff : Bounded a ↔ Moderate fun i (p : α i × β i) => a i p.1 p.2 := by simp [Bounded, Moderate]

theorem Null.moderate (h : Null x) : Moderate x := ⟨0, h 0⟩

theorem Moderate.of_le_one (h : ∀ i a, ‖x i a‖ ≤ 1) : Moderate x := ⟨0, by simp [h]⟩

theorem Moderate.of_le {c : ℝ} (h : ∀ᶠ i in σ.𝒰, ∀ a, ‖x i a‖ ≤ c) : Moderate x := ⟨1, by
  filter_upwards [h, σ.tendsto_cast.eventually_ge_atTop c] with i h l a
  linarith [h a, Real.add_one_le_exp (1 * σ.N i)]⟩

theorem Bounded.of_le_one (h : ∀ i u v, ‖a i u v‖ ≤ 1) : Bounded a := ⟨0, by simp [h]⟩

@[simp] theorem Null.zero : Null fun i => (0 : α i → W) := fun _ => by simp [Real.exp_nonneg]

@[simp] theorem Moderate.zero : Moderate fun i => (0 : α i → W) := Null.zero.moderate

theorem Moderate.mono {z : ∀ i, β i → W'} (h : Moderate x) (C : ℝ)
    (l : ∀ᶠ i in σ.𝒰, ∀ r > 0, (∀ a, ‖x i a‖ ≤ r) → ∀ b, ‖z i b‖ ≤ Real.exp (C * σ.N i) * r) : Moderate z :=
  let ⟨D, h⟩ := h
  ⟨C + D, by filter_upwards [h, l] with i h l; simpa [add_mul, Real.exp_add] using l _ (Real.exp_pos _) h⟩

theorem Null.mono {z : ∀ i, β i → W'} (h : Null x) (C : ℝ)
    (l : ∀ᶠ i in σ.𝒰, ∀ r > 0, (∀ a, ‖x i a‖ ≤ r) → ∀ b, ‖z i b‖ ≤ Real.exp (C * σ.N i) * r) : Null z := fun D => by
  filter_upwards [h (D - C), l] with i h l; simpa [← Real.exp_add, ← add_mul] using l _ (Real.exp_pos _) h

theorem Moderate.comp (h : Moderate x) (e : ∀ i, β i → α i) : Moderate fun i b => x i (e i b) := h.imp fun _ h => h.mono fun _ h _ => h _

theorem Null.comp (h : Null x) (e : ∀ i, β i → α i) : Null fun i b => x i (e i b) := fun C => (h C).mono fun _ h _ => h _

theorem Moderate.congr (h : Moderate x) (e : ∀ᶠ i in σ.𝒰, x i = y i) : Moderate y := h.mono 0 (e.mono fun _ e => by simp [e])

theorem Null.congr (h : Null x) (e : ∀ᶠ i in σ.𝒰, x i = y i) : Null y := h.mono 0 (e.mono fun _ e => by simp [e])

theorem Bounded.congr (h : Bounded a) (e : ∀ᶠ i in σ.𝒰, a i = b i) : Bounded b := h.imp fun _ h => (h.and e).mono fun _ h => h.2 ▸ h.1

theorem Moderate.eventually (h : Moderate x) : ∀ᶠ C : ℝ in atTop, ∀ᶠ i in σ.𝒰, ∀ a, ‖x i a‖ ≤ Real.exp (C * σ.N i) :=
  let ⟨D, h⟩ := h
  (eventually_ge_atTop D).mono fun _ l => h.mono fun _ h a => (h a).trans (by gcongr)

theorem moderate_sum {z : ∀ i, α i ⊕ β i → W} : Moderate z ↔ (Moderate fun i a => z i (.inl a)) ∧ Moderate fun i b => z i (.inr b) :=
  ⟨fun h => ⟨h.comp _, h.comp _⟩, fun h => (h.1.eventually.and h.2.eventually).exists.imp fun _ h => by simpa using h⟩

theorem null_sum {z : ∀ i, α i ⊕ β i → W} : Null z ↔ (Null fun i a => z i (.inl a)) ∧ Null fun i b => z i (.inr b) := by
  simp [Null, forall_and]

private theorem add_le (x y : ∀ i, α i → W) :
    ∀ᶠ i in σ.𝒰, ∀ r > 0, (∀ a, ‖Sum.elim (x i) (y i) a‖ ≤ r) → ∀ b, ‖(x i + y i) b‖ ≤ Real.exp (1 * σ.N i) * r := by
  filter_upwards [(Scale.Poly.const (σ := σ) 2).le_exp one_pos] with i l r p h b
  grw [← l]; exact (norm_add_le_of_le (h (.inl b)) (h (.inr b))).trans_eq (by simp [two_mul])

theorem Moderate.add (h : Moderate x) (h' : Moderate y) : Moderate fun i => x i + y i :=
  Moderate.mono (moderate_sum.2 ⟨by exact h, by exact h'⟩) 1 (add_le x y)

theorem Null.add (h : Null x) (h' : Null y) : Null fun i => x i + y i := Null.mono (null_sum.2 ⟨by exact h, by exact h'⟩) 1 (add_le x y)

theorem Moderate.neg (h : Moderate x) : Moderate fun i => -x i := by simpa [Moderate] using h

theorem Null.neg (h : Null x) : Null fun i => -x i := by simpa [Null] using h

theorem Moderate.sub (h : Moderate x) (h' : Moderate y) : Moderate fun i => x i - y i := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Null.sub (h : Null x) (h' : Null y) : Null fun i => x i - y i := by simpa only [sub_eq_add_neg] using h.add h'.neg

@[simp] theorem Bounded.zero : Bounded fun i => (0 : Matrix (α i) (β i) W) := .of_le_one (by simp)

theorem Bounded.add (h : Bounded a) (h' : Bounded b) : Bounded fun i => a i + b i := bounded_iff.2 ((bounded_iff.1 h).add (bounded_iff.1 h'))

theorem Bounded.sub (h : Bounded a) (h' : Bounded b) : Bounded fun i => a i - b i := bounded_iff.2 ((bounded_iff.1 h).sub (bounded_iff.1 h'))

theorem Bounded.neg (h : Bounded a) : Bounded fun i => -a i := bounded_iff.2 (bounded_iff.1 h).neg

theorem Bounded.transpose (h : Bounded a) : Bounded fun i => (a i)ᵀ := h.imp fun _ h => h.mono fun _ h _ _ => h _ _

theorem Bounded.submatrix (h : Bounded a) (e : ∀ i, γ i → α i) (f : ∀ i, δ i → β i) : Bounded fun i => (a i).submatrix (e i) (f i) :=
  h.imp fun _ h => h.mono fun _ h _ _ => h _ _

theorem Bounded.eventually (h : Bounded a) : ∀ᶠ C : ℝ in atTop, ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ Real.exp (C * σ.N i) := by
  simpa only [Prod.forall] using (bounded_iff.1 h).eventually

theorem Bounded.fromRows {b : ∀ i, Matrix (γ i) (β i) W} (h : Bounded a) (h' : Bounded b) : Bounded fun i => fromRows (a i) (b i) :=
  (h.eventually.and h'.eventually).exists.imp fun _ h => by simpa using h

variable [NormedField E] {a : ∀ i, Matrix (α i) (β i) E}

@[simp] theorem Bounded.one [∀ i, DecidableEq (α i)] : Bounded fun i => (1 : Matrix (α i) (α i) E) :=
  .of_le_one fun _ _ _ => by rw [one_apply]; split <;> simp

theorem Bounded.kronecker {b : ∀ i, Matrix (γ i) (δ i) E} : Bounded a → Bounded b → Bounded fun i => a i ⊗ₖ b i
  | ⟨C, h⟩, ⟨D, h'⟩ => ⟨C + D, by
    filter_upwards [h, h'] with i h h' u v
    grw [kroneckerMap_apply, norm_mul, h, h', add_mul, Real.exp_add]⟩

variable [IsUltrametricDist E] [∀ i, Fintype (β i)] {x : ∀ i, β i → E}

theorem norm_dotProduct_le {n : Type*} [Fintype n] {x y : n → E} {r s : ℝ} (p : 0 ≤ r) (q : 0 ≤ s) (h : ∀ a, ‖x a‖ ≤ r) (h' : ∀ a, ‖y a‖ ≤ s) :
    ‖x ⬝ᵥ y‖ ≤ r * s := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => by grw [norm_mul, h, h']

theorem Bounded.moderate (h : Bounded a) (m : Moderate x) : Moderate fun i => a i *ᵥ x i :=
  let ⟨C, h⟩ := h
  m.mono C (h.mono fun _ h _ p l u => norm_dotProduct_le (Real.exp_nonneg _) p.le (h u) l)

theorem Bounded.null (h : Bounded a) (m : Null x) : Null fun i => a i *ᵥ x i :=
  let ⟨C, h⟩ := h
  m.mono C (h.mono fun _ h _ p l u => norm_dotProduct_le (Real.exp_nonneg _) p.le (h u) l)

theorem Bounded.mul {b : ∀ i, Matrix (β i) (γ i) E} : Bounded a → Bounded b → Bounded fun i => a i * b i
  | ⟨C, h⟩, ⟨D, h'⟩ => ⟨C + D, by
    filter_upwards [h, h'] with i h h' u v
    rw [add_mul, Real.exp_add]; exact norm_dotProduct_le (Real.exp_nonneg _) (Real.exp_nonneg _) (h u) (h' · v)⟩

end Adic
end Maass
