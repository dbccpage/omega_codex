import Gln.GaussianModel.TensorProducts.LocalCalculus.GoodDivisors

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P]

def Normed {ι : Type} (R : ι → ℝ) (u : ι → P → ℝ) : Prop := ∃ Q, Bounded R Q ∧ ∀ i, DominatedSizeLE (u i) (Q i)

def Under {ι : Type} (R : ι → ℝ) (u B : ι → P → ℝ) : Prop :=
  ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ ∀ i p, |u i p| ≤ Q i * |B i p| + δ i * majorant p

inductive Bdd : ∀ {ι : Type}, (ι → ℝ) → (ι → Cls P) → Prop
  | const {ι} {R : ι → ℝ} {c : ι → ℂ} : Bounded R c → Bdd R fun i => algebraMap ℂ _ (c i)
  | cl {ι} {R : ι → ℝ} {u : ι → P → ℝ} : Normed R u → Bdd R fun i => cl (u i)
  | add {ι} {R : ι → ℝ} {x y} : Bdd R x → Bdd R y → Bdd R fun i => x i + y i
  | mul {ι} {R : ι → ℝ} {x y} : Bdd R x → Bdd R y → Bdd R fun i => x i * y i
  | sum_finset {ι} {R : ι → ℝ} {A : ι → Type} {s : ∀ i, Finset (A i)} {y : ∀ i, A i → Cls P} :
    Bounded R (fun i => (#(s i) : ℝ)) → Bdd (fun x : Σ i, s i => R x.1) (fun x => y x.1 x.2) → Bdd R fun i => ∑ a ∈ s i, y i a

inductive IsNegligibleClass : ∀ {ι : Type}, (ι → ℝ) → (ι → Cls P) → Prop
  | const {ι} {R : ι → ℝ} {c : ι → ℂ} : Negligible R c → IsNegligibleClass R fun i => algebraMap ℂ _ (c i)
  | small {ι} {R : ι → ℝ} {u : ι → P → ℝ} : Normed R u → NegligibleSize R u → IsNegligibleClass R fun i => cl (u i)
  | flat {ι} {R δ : ι → ℝ} {D Y : ι → P → ℝ} : Normed R D → (∀ i, 0 ≤ D i) → (∀ i, IsConvex (Y i)) → BoundedSize R Y → Negligible R δ →
    (∀ i k (H : Fin k → P → ℝ), (∀ a, IsConvex (H a)) → (∀ a, SizeLE (H a) 1) → (deg (cl (D i) * cl (Y i) * ∏ a, cl (H a))).re ≤ δ i) →
    IsNegligibleClass R fun i => cl (D i) * cl (Y i)
  | add {ι} {R : ι → ℝ} {x y} : IsNegligibleClass R x → IsNegligibleClass R y → IsNegligibleClass R fun i => x i + y i
  | mul {ι} {R : ι → ℝ} {x y} : IsNegligibleClass R x → Bdd R y → IsNegligibleClass R fun i => x i * y i
  | sum_finset {ι} {R : ι → ℝ} {A : ι → Type} {s : ∀ i, Finset (A i)} {y : ∀ i, A i → Cls P} :
    Bounded R (fun i => (#(s i) : ℝ)) → IsNegligibleClass (fun x : Σ i, s i => R x.1) (fun x => y x.1 x.2) → IsNegligibleClass R fun i => ∑ a ∈ s i, y i a

inductive Supp : ∀ {ι : Type}, (ι → ℝ) → (ι → P → ℝ) → (ι → Cls P) → Prop
  | negl {ι} {R : ι → ℝ} {B y} : IsNegligibleClass R y → Supp R B y
  | cl {ι} {R : ι → ℝ} {B u} : Normed R u → Under R u B → Supp R B fun i => cl (u i)
  | add {ι} {R : ι → ℝ} {B x y} : Supp R B x → Supp R B y → Supp R B fun i => x i + y i
  | mul {ι} {R : ι → ℝ} {B x y} : Supp R B x → Bdd R y → Supp R B fun i => x i * y i
  | sum_finset {ι} {R : ι → ℝ} {B : ι → P → ℝ} {A : ι → Type} {s : ∀ i, Finset (A i)} {y : ∀ i, A i → Cls P} :
    Bounded R (fun i => (#(s i) : ℝ)) → Supp (fun x : Σ i, s i => R x.1) (fun x => B x.1) (fun x => y x.1 x.2) → Supp R B fun i => ∑ a ∈ s i, y i a

inductive Err : ∀ {ι : Type}, (ι → ℝ) → (ι → Set P) → (ι → P → ℝ) → (ι → Cls P) → Prop
  | negl {ι} {R : ι → ℝ} {G B y} : IsNegligibleClass R y → Err R G B y
  | idle {ι} {R : ι → ℝ} {G B W} : Normed R W → Under R W B → NegligibleOn R G W → Err R G B fun i => cl (W i)
  | flat {ι} {R : ι → ℝ} {𝒯 : Theory R P} {B W Y} : Normed R W → Under R W B → 𝒯.IsFlat W Y → Err R 𝒯.good B fun i => cl (W i) * cl (Y i)
  | add {ι} {R : ι → ℝ} {G B x y} : Err R G B x → Err R G B y → Err R G B fun i => x i + y i
  | mul {ι} {R : ι → ℝ} {G B x y} : Err R G B x → Bdd R y → Err R G B fun i => x i * y i
  | sum_finset {ι} {R : ι → ℝ} {G : ι → Set P} {B : ι → P → ℝ} {A : ι → Type} {s : ∀ i, Finset (A i)} {y : ∀ i, A i → Cls P} : Bounded R (fun i => (#(s i) : ℝ)) →
    Err (fun x : Σ i, s i => R x.1) (fun x => G x.1) (fun x => B x.1) (fun x => y x.1 x.2) → Err R G B fun i => ∑ a ∈ s i, y i a

def Over {ι : Type} (R : ι → ℝ) (G : ι → Set P) (B : ι → P → ℝ) : Prop := NegligibleOn R (fun i => (G i)ᶜ) B

variable {ι κ J : Type} {R t a : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)} {u v B B' : ι → P → ℝ} {x y y' : ι → Cls P} {c : ι → ℂ}
  {G G' : ι → Set P}

theorem exists_deg_le (P : Type) [Setting I n P] : ∃ C ≥ (0 : ℝ), ∀ {k : ℕ} {D : P → ℝ} {H : Fin k → P → ℝ} {ε : ℝ} {M : Fin k → ℝ}, IsDivisor D → SizeLE D ε →
    (∀ a, DominatedSizeLE (H a) (M a)) → ‖deg (cl D * ∏ a, cl (H a))‖ ≤ C * ε * ∏ a, M a := by
  have := Pos.top_nonneg P
  refine ⟨Pos.top P * 3 ^ (2 * half n), by positivity, fun {k D H ε M} d s h => ?_⟩
  have := s.nonneg; have := prod_nonneg (s := univ) fun a _ => (h a).1.nonneg
  by_cases e : 1 + #(univ : Finset (Fin k)) = 2 * half n
  · grw [((Pos.le_cl d s).prod univ h).deg, prod_mul_distrib, prod_const, ← mul_assoc, mul_right_comm _ ε]
    gcongr; exacts [by norm_num, by omega]
  rw [Setting.graded (mul_mem_grade (cl_mem_grade d) (prod_mem_grade fun a _ => Pos.divisor (h a))) e, norm_zero]; positivity

theorem deg_eq_zero_of_cube {b D Y Y' : P → ℝ} (c : IsConvex b) (cube : cl b ^ 3 = 0) (d : IsDivisor D) (l : ∀ p, |D p| ≤ b p) (y : IsConvex Y) (y' : IsConvex Y')
    (m : Y ≤ b) (m' : Y' ≤ b) {k : ℕ} {x : Cls P} (h : x ∈ grade P k) : deg (cl D * cl Y * cl Y' * x) = 0 := by
  refine norm_le_zero_iff.1 (Pos.ConvexProductsLe.grade (fun x k => ?_) h).deg
  have k := k.any
  have h₁ := ((k.cons y' trivial).cons y trivial).norm_le d c.isDivisor l
  have h₂ := ((k.cons y' trivial).cons c trivial).mono y.isDivisor c.isDivisor m
  have h₃ := ((k.cons c trivial).cons c trivial).mono y'.isDivisor c.isDivisor m'
  rw [show cl b * (cl b * (cl b * x)) = 0 by linear_combination x * cube, map_zero, mul_left_comm, mul_left_comm (cl Y')] at h₃
  rw [mul_left_comm] at h₂
  rw [mul_assoc, mul_assoc]; exact h₁.trans (h₂.trans h₃)

def Theory.on (R : ι → ℝ) (G : ι → Set P) : Theory R P := ⟨G, fun _ _ => 0, fun _ => majorant⟩
theorem Theory.Actual.normed (h : 𝒯.Actual u) : Normed R u := (Theory.Actual.full_iff (𝒯 := 𝒯)).1 h.full

namespace Normed
theorem actual (h : Normed R u) (𝒯 : Theory R P) : 𝒯.full.Actual u := Theory.Actual.full_iff.2 h
private theorem all (h : Normed R u) : (Theory.on R fun _ => .univ).Actual u := h.actual (.on R fun _ => .univ)
theorem divisor (h : Normed R u) (i) : IsDivisor (u i) := h.all.divisor i
theorem size (h : Normed R u) : BoundedSize R u := h.all.size
theorem of_convex (h : ∀ i, IsConvex (u i)) (b : BoundedSize R u) : Normed R u := let ⟨M, m, s⟩ := b; ⟨M, m, fun i => ⟨s i, _, s i, (h i).dominates⟩⟩
protected theorem const {u : P → ℝ} (h : IsDivisor u) : Normed R fun _ => u := let ⟨H, d⟩ := h; let ⟨a, s⟩ := d.exists_size; let ⟨b, t⟩ := d.convex.exists_size
  ⟨_, .const (max a b), fun _ => ⟨s.mono le_sup_left, H, t.mono le_sup_right, d⟩⟩
protected theorem congr (h : Normed R u) (e : ∀ i p, u i p = v i p) : Normed R v := funext₂ e ▸ h
protected theorem add (h : Normed R u) (k : Normed R v) : Normed R fun i p => u i p + v i p := (h.all.add k.all).normed
protected theorem sub (h : Normed R u) (k : Normed R v) : Normed R fun i p => u i p - v i p := (h.all.sub k.all).normed
protected theorem neg (h : Normed R u) : Normed R fun i p => -u i p := h.all.neg.normed
protected theorem min (h : Normed R u) (k : Normed R v) : Normed R fun i p => min (u i p) (v i p) := (h.all.min k.all (.of_size (h.size.min k.size))).normed
protected theorem max (h : Normed R u) (k : Normed R v) : Normed R fun i p => max (u i p) (v i p) := (h.all.max k.all (.of_size (h.size.max k.size))).normed
protected theorem abs (h : Normed R u) : Normed R fun i p => |u i p| := h.max h.neg
theorem const_mul (h : Normed R u) (b : Bounded R a) : Normed R fun i p => a i * u i p := (h.all.const_mul b).normed
theorem sum_finset {u : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : Normed (fun x : Σ i, s i => R x.1) fun x => u x.1 x.2) :
    Normed R fun i p => ∑ a ∈ s i, u i a p := (Theory.Actual.sum_finset (𝒯 := .on R fun _ => .univ) b h.all).normed
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (h : Normed R u) : Normed R fun i p => u i (flow (t i) p) := (h.all.flow b).normed
protected theorem comp (h : Normed R u) (e : κ → ι) : Normed (fun k => R (e k)) fun k => u (e k) := (h.all.comp e).normed
end Normed

namespace Under
theorem iff : Under R u B ↔ (Theory.on R fun _ => .univ).Below u B := by simp [Under, Theory.Below, Theory.on]
theorem below (h : Under R u B) (𝒯 : Theory R P) : 𝒯.Below u B := (iff.1 h).shrink fun _ _ _ => trivial
theorem of_le_mul (b : Bounded R a) (l : ∀ i p, |u i p| ≤ a i * B i p) : Under R u B := iff.2 (.of_le_mul b fun i p _ => l i p)
theorem of_le (l : ∀ i p, |u i p| ≤ B i p) : Under R u B := of_le_mul (.const 1) (by simpa)
protected theorem refl : Under R u u := iff.2 .refl
protected theorem trans (h : Under R u B) (k : Under R B B') : Under R u B' := iff.2 ((iff.1 h).trans (iff.1 k))
protected theorem comp (h : Under R u B) (e : κ → ι) : Under (fun k => R (e k)) (fun k => u (e k)) fun k => B (e k) := iff.2 ((iff.1 h).comp e)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (h : Under R u B) : Under R (fun i p => u i (flow (t i) p)) fun i p => B i (flow (t i) p) :=
  iff.2 (((iff.1 h).flow b).shrink fun _ => le_rfl)
protected theorem min (h : Under R u B) (k : Under R v B') : Under R (fun i p => min |u i p| |v i p|) fun i p => min |B i p| |B' i p| := by
  obtain ⟨Q, δ, q, d, h⟩ := h
  obtain ⟨Q', δ', q', d', k⟩ := k
  refine ⟨_, _, q.max q', d.max d', fun i p => ?_⟩
  have := majorant_pos p
  simp only [abs_of_nonneg (le_min (abs_nonneg (_ : ℝ)) (abs_nonneg _))]
  obtain e | e := min_choice |B i p| |B' i p| <;> rw [e]
  exacts [min_le_of_left_le ((h i p).trans (by gcongr <;> simp)), min_le_of_right_le ((k i p).trans (by gcongr <;> simp))]
theorem isOver (h : Under R u B) (k : Over R G B) : Over R G u := (h.below (.on R fun i => (G i)ᶜ)).idle k
end Under

theorem Over.of_zero (h : ∀ i, ∀ p ∉ G i, B i p = 0) : Over R G B := NegligibleOn.of_eq_zero h

namespace Bdd
protected theorem congr (h : Bdd R x) (e : ∀ i, x i = y i) : Bdd R y := funext e ▸ h
protected theorem zero : Bdd R fun _ => (0 : Cls P) := by simpa using const (P := P) (R := R) (.const 0)
protected theorem one : Bdd R fun _ => (1 : Cls P) := by simpa using const (P := P) (R := R) (.const 1)
protected theorem smul (h : Bdd R x) (b : Bounded R c) : Bdd R fun i => c i • x i := ((const b).mul h).congr fun _ => (Algebra.smul_def ..).symm
protected theorem neg (h : Bdd R x) : Bdd R fun i => -x i := (h.smul (.const (-1))).congr (by simp)
protected theorem sub (h : Bdd R x) (k : Bdd R y) : Bdd R fun i => x i - y i := (h.add k.neg).congr fun _ => by ring
protected theorem pow (h : Bdd R x) (k : ℕ) : Bdd R fun i => x i ^ k := by
  induction k with | zero => simpa using Bdd.one | succ _ ih => simpa only [pow_succ] using ih.mul h
protected theorem sum {s : Finset J} {y : J → ι → Cls P} (h : ∀ j ∈ s, Bdd R (y j)) : Bdd R fun i => ∑ j ∈ s, y j i := by
  induction s using cons_induction with
  | empty => exact .zero
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [sum_cons] using h.1.add (ih h.2)
protected theorem prod {s : Finset J} {y : J → ι → Cls P} (h : ∀ j ∈ s, Bdd R (y j)) : Bdd R fun i => ∏ j ∈ s, y j i := by
  induction s using cons_induction with
  | empty => exact .one
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [prod_cons] using h.1.mul (ih h.2)
protected theorem star (h : Bdd R x) : Bdd R fun i => star (x i) := by
  induction h with
  | const b => simp only [← algebraMap_star_comm]; exact .const (b.mono (by simp))
  | cl h => simpa using Bdd.cl h
  | add _ _ a b => simpa only [star_add] using a.add b
  | mul _ _ a k => simpa only [star_mul'] using a.mul k
  | sum_finset b _ ih => simp only [star_sum]; exact .sum_finset b ih
protected theorem comp (h : Bdd R x) (e : κ → ι) : Bdd (fun k => R (e k)) fun k => x (e k) := by
  induction h generalizing κ with
  | const b => exact .const (b.comp e)
  | cl h => exact .cl (h.comp e)
  | add _ _ a b => exact (a e).add (b e)
  | mul _ _ a k => exact (a e).mul (k e)
  | @sum_finset _ _ _ s _ b _ ih => exact .sum_finset (b.comp e) (ih fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (h : Bdd R x) : Bdd R fun i => (isMap_flow P (t i)).pull (x i) := by
  induction h with
  | const k => simp only [AlgHom.commutes]; exact .const k
  | cl h => simpa using Bdd.cl (h.flow b)
  | add _ _ a k => simpa only [map_add] using (a b).add (k b)
  | mul _ _ a k => simpa only [map_mul] using (a b).mul (k b)
  | sum_finset k _ ih => simp only [map_sum]; exact .sum_finset k (ih (b.comp Sigma.fst))
theorem exists_le (h : Bdd R x) : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i {y b}, Pos.ConvexProductsLe y b → Pos.ConvexProductsLe (y * x i) (b * Q i) := by
  induction h with
  | const b => exact ⟨_, b.norm, fun _ _ _ h => (h.smul _).cast (by rw [Algebra.smul_def, mul_comm]) (mul_comm ..).le⟩
  | cl h => obtain ⟨_, q, d⟩ := h; exact ⟨_, (Bounded.const 3).mul q, fun i _ _ h => h.dom (d i)⟩
  | add _ _ a b =>
    obtain ⟨_, q, a⟩ := a; obtain ⟨_, r, b⟩ := b
    exact ⟨_, q.add r, fun i _ _ h => by simpa only [mul_add] using (a i h).add (b i h)⟩
  | mul _ _ a b =>
    obtain ⟨_, q, a⟩ := a; obtain ⟨_, r, b⟩ := b
    exact ⟨_, q.mul r, fun i _ _ h => by simpa only [mul_assoc] using b i (a i h)⟩
  | sum_finset b _ ih =>
    obtain ⟨_, q, k⟩ := ih
    obtain ⟨Q, q, -, l⟩ := q.exists_uniform Sigma.fst
    exact ⟨_, b.mul q, fun i _ _ h => (Pos.ConvexProductsLe.sum fun a m => (k ⟨i, a, m⟩ h).mono (mul_le_mul_of_nonneg_left (le_of_abs_le (l ⟨i, a, m⟩)) h.nonneg)).cast
      (mul_sum ..).symm (mul_left_comm ..).le⟩
protected theorem deg (h : Bdd R x) : Bounded R fun i => deg (x i) :=
  let ⟨_, q, l⟩ := h.exists_le; ((Bounded.const (Pos.top P)).mul q).of_le fun i => by simpa using (l i Pos.le_one).deg
end Bdd

namespace IsNegligibleClass
theorem of_le (d : Normed R u) (z : ∀ i p, 0 ≤ u i p) (c : ∀ i, IsConvex (v i)) (s : BoundedSize R v) (e : Negligible R a)
    (l : ∀ i, Pos.ConvexProductsLe (cl (u i) * cl (v i)) (a i)) : IsNegligibleClass R fun i => cl (u i) * cl (v i) := flat d z c s e fun i => (Pos.le_iff (d.divisor i) (z i) (c i)).1 (l i)
theorem bdd (h : IsNegligibleClass R x) : Bdd R x := by
  induction h with
  | const b => exact .const b.bounded
  | small h => exact .cl h
  | flat d _ c s => exact (Bdd.cl d).mul (.cl (.of_convex c s))
  | add _ _ a b => exact a.add b
  | mul _ k a => exact a.mul k
  | sum_finset b _ ih => exact .sum_finset b ih
protected theorem congr (h : IsNegligibleClass R x) (e : ∀ i, x i = y i) : IsNegligibleClass R y := funext e ▸ h
protected theorem zero : IsNegligibleClass R fun _ => (0 : Cls P) := by simpa using const (P := P) (R := R) .zero
theorem of_eq (e : ∀ i, x i = 0) : IsNegligibleClass R x := IsNegligibleClass.zero.congr fun i => (e i).symm
theorem mul_left (h : IsNegligibleClass R x) (k : Bdd R y) : IsNegligibleClass R fun i => y i * x i := (h.mul k).congr fun _ => mul_comm ..
protected theorem smul (h : IsNegligibleClass R x) (b : Bounded R c) : IsNegligibleClass R fun i => c i • x i := (h.mul_left (.const b)).congr fun _ => (Algebra.smul_def ..).symm
protected theorem neg (h : IsNegligibleClass R x) : IsNegligibleClass R fun i => -x i := (h.smul (.const (-1))).congr (by simp)
protected theorem sub (h : IsNegligibleClass R x) (k : IsNegligibleClass R y) : IsNegligibleClass R fun i => x i - y i := (h.add k.neg).congr fun _ => by ring
protected theorem symm (h : IsNegligibleClass R fun i => x i - y i) : IsNegligibleClass R fun i => y i - x i := h.neg.congr (by simp)
protected theorem trans (h : IsNegligibleClass R fun i => x i - y i) (k : IsNegligibleClass R fun i => y i - y' i) : IsNegligibleClass R fun i => x i - y' i := (h.add k).congr (by simp)
protected theorem sum {s : Finset J} {y : J → ι → Cls P} (h : ∀ j ∈ s, IsNegligibleClass R (y j)) : IsNegligibleClass R fun i => ∑ j ∈ s, y j i := by
  induction s using cons_induction with
  | empty => exact .zero
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [sum_cons] using h.1.add (ih h.2)
protected theorem star (h : IsNegligibleClass R x) : IsNegligibleClass R fun i => star (x i) := by
  induction h with
  | const b => simp only [← algebraMap_star_comm]; exact .const (b.mono (by simp))
  | small h k => simpa using small h k
  | flat a b c d e f => simpa using flat a b c d e f
  | add _ _ a b => simpa only [star_add] using a.add b
  | mul _ k a => simpa only [star_mul'] using a.mul k.star
  | sum_finset b _ ih => simp only [star_sum]; exact .sum_finset b ih
protected theorem comp (h : IsNegligibleClass R x) (e : κ → ι) : IsNegligibleClass (fun k => R (e k)) fun k => x (e k) := by
  induction h generalizing κ with
  | const b => exact .const (b.comp e)
  | small h k => exact .small (h.comp e) (k.comp e)
  | flat a z c s d l => exact .flat (a.comp e) (fun _ => z _) (fun _ => c _) (s.comp e) (d.comp e) fun _ => l _
  | add _ _ a b => exact (a e).add (b e)
  | mul _ k a => exact (a e).mul (k.comp e)
  | @sum_finset _ _ _ s _ b _ ih => exact .sum_finset (b.comp e) (ih fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (h : IsNegligibleClass R x) :
    IsNegligibleClass R fun i => (isMap_flow P (t i)).pull (x i) := by
  induction h with
  | const k => simp only [AlgHom.commutes]; exact .const k
  | small h k => simpa using small (h.flow b) ((Pos.negligible_flow b k.on).size (by simp))
  | flat a z c s d l =>
    obtain ⟨_, q, h⟩ := Pos.exists_le_flow P b
    simpa using of_le (a.flow b) (fun i _ => z i _) (fun i => (isMap_flow P _).convex (c i)) (Pos.size_flow b s) (q.mul_negligible d) fun i =>
      h i (a.divisor i) (c i).isDivisor ((Pos.le_iff (a.divisor i) (z i) (c i)).2 (l i))
  | add _ _ a k => simpa only [map_add] using (a b).add (k b)
  | mul _ k a => simpa only [map_mul] using (a b).mul (k.flow b)
  | sum_finset k _ ih => simp only [map_sum]; exact .sum_finset k (ih (b.comp Sigma.fst))
end IsNegligibleClass

namespace Supp
theorem bdd (h : Supp R B x) : Bdd R x := by
  induction h with
  | negl h => exact h.bdd
  | cl h => exact .cl h
  | add _ _ a b => exact a.add b
  | mul _ k a => exact a.mul k
  | sum_finset b _ ih => exact .sum_finset b ih
protected theorem congr (h : Supp R B x) (e : ∀ i, x i = y i) : Supp R B y := funext e ▸ h
protected theorem zero : Supp R B fun _ => (0 : Cls P) := .negl .zero
theorem of_eq (e : ∀ i, x i = 0) : Supp R B x := Supp.zero.congr fun i => (e i).symm
theorem mul_left (h : Supp R B x) (k : Bdd R y) : Supp R B fun i => y i * x i := (h.mul k).congr fun _ => mul_comm ..
protected theorem smul (h : Supp R B x) (b : Bounded R c) : Supp R B fun i => c i • x i := (h.mul_left (.const b)).congr fun _ => (Algebra.smul_def ..).symm
protected theorem neg (h : Supp R B x) : Supp R B fun i => -x i := (h.smul (.const (-1))).congr (by simp)
protected theorem sub (h : Supp R B x) (k : Supp R B y) : Supp R B fun i => x i - y i := (h.add k.neg).congr fun _ => by ring
protected theorem symm (h : Supp R B fun i => x i - y i) : Supp R B fun i => y i - x i := h.neg.congr (by simp)
protected theorem trans (h : Supp R B fun i => x i - y i) (k : Supp R B fun i => y i - y' i) : Supp R B fun i => x i - y' i := (h.add k).congr (by simp)
protected theorem sum {s : Finset J} {y : J → ι → Cls P} (h : ∀ j ∈ s, Supp R B (y j)) : Supp R B fun i => ∑ j ∈ s, y j i := by
  induction s using cons_induction with
  | empty => exact .zero
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [sum_cons] using h.1.add (ih h.2)
protected theorem star (h : Supp R B x) : Supp R B fun i => star (x i) := by
  induction h with
  | negl h => exact .negl h.star
  | cl h k => simpa using Supp.cl h k
  | add _ _ a b => simpa only [star_add] using a.add b
  | mul _ k a => simpa only [star_mul'] using a.mul k.star
  | sum_finset b _ ih => simp only [star_sum]; exact .sum_finset b ih
protected theorem comp (h : Supp R B x) (e : κ → ι) : Supp (fun k => R (e k)) (fun k => B (e k)) fun k => x (e k) := by
  induction h generalizing κ with
  | negl h => exact .negl (h.comp e)
  | cl h k => exact .cl (h.comp e) (k.comp e)
  | add _ _ a b => exact (a e).add (b e)
  | mul _ k a => exact (a e).mul (k.comp e)
  | @sum_finset _ _ _ _ s _ b _ ih => exact .sum_finset (b.comp e) (ih fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (h : Supp R B x) :
    Supp R (fun i p => B i (flow (t i) p)) fun i => (isMap_flow P (t i)).pull (x i) := by
  induction h with
  | negl h => exact .negl (h.flow b)
  | cl h k => simpa using Supp.cl (h.flow b) (k.flow b)
  | add _ _ a k => simpa only [map_add] using (a b).add (k b)
  | mul _ k a => simpa only [map_mul] using (a b).mul (k.flow b)
  | sum_finset k _ ih => simp only [map_sum]; exact .sum_finset k (ih (b.comp Sigma.fst))
end Supp

namespace Err
theorem bdd (h : Err R G B x) : Bdd R x := by
  induction h with
  | negl h => exact h.bdd
  | idle h => exact .cl h
  | flat h _ f => exact (Bdd.cl h).mul (.cl f.actual.normed)
  | add _ _ a b => exact a.add b
  | mul _ k a => exact a.mul k
  | sum_finset b _ ih => exact .sum_finset b ih
protected theorem congr (h : Err R G B x) (e : ∀ i, x i = y i) : Err R G B y := funext e ▸ h
protected theorem zero : Err R G B fun _ => (0 : Cls P) := .negl .zero
theorem of_eq (e : ∀ i, x i = 0) : Err R G B x := Err.zero.congr fun i => (e i).symm
theorem mul_left (h : Err R G B x) (k : Bdd R y) : Err R G B fun i => y i * x i := (h.mul k).congr fun _ => mul_comm ..
protected theorem smul (h : Err R G B x) (b : Bounded R c) : Err R G B fun i => c i • x i := (h.mul_left (.const b)).congr fun _ => (Algebra.smul_def ..).symm
protected theorem neg (h : Err R G B x) : Err R G B fun i => -x i := (h.smul (.const (-1))).congr (by simp)
protected theorem sub (h : Err R G B x) (k : Err R G B y) : Err R G B fun i => x i - y i := (h.add k.neg).congr fun _ => by ring
protected theorem symm (h : Err R G B fun i => x i - y i) : Err R G B fun i => y i - x i := h.neg.congr (by simp)
protected theorem trans (h : Err R G B fun i => x i - y i) (k : Err R G B fun i => y i - y' i) : Err R G B fun i => x i - y' i := (h.add k).congr (by simp)
protected theorem sum {s : Finset J} {y : J → ι → Cls P} (h : ∀ j ∈ s, Err R G B (y j)) : Err R G B fun i => ∑ j ∈ s, y j i := by
  induction s using cons_induction with
  | empty => exact .zero
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [sum_cons] using h.1.add (ih h.2)
protected theorem star (h : Err R G B x) : Err R G B fun i => star (x i) := by
  induction h with
  | negl h => exact .negl h.star
  | idle a b c => simpa using idle a b c
  | flat a b c => simpa using flat a b c
  | add _ _ a b => simpa only [star_add] using a.add b
  | mul _ k a => simpa only [star_mul'] using a.mul k.star
  | sum_finset b _ ih => simp only [star_sum]; exact .sum_finset b ih
protected theorem comp (h : Err R G B x) (e : κ → ι) : Err (fun k => R (e k)) (fun k => G (e k)) (fun k => B (e k)) fun k => x (e k) := by
  induction h generalizing κ with
  | negl h => exact .negl (h.comp e)
  | idle a b c => exact .idle (a.comp e) (b.comp e) (c.comp e)
  | flat a b c => exact .flat (a.comp e) (b.comp e) (c.comp e)
  | add _ _ a b => exact (a e).add (b e)
  | mul _ k a => exact (a e).mul (k.comp e)
  | @sum_finset _ _ _ _ _ s _ b _ ih => exact .sum_finset (b.comp e) (ih fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (h : Err R G B x) :
    Err R (fun i => flow (t i) ⁻¹' G i) (fun i p => B i (flow (t i) p)) fun i => (isMap_flow P (t i)).pull (x i) := by
  induction h with
  | negl h => exact .negl (h.flow b)
  | idle h k e => simpa using idle (h.flow b) (k.flow b) (Pos.negligible_flow b e)
  | flat h k e => simp only [map_mul, IsMap.pull_cl]; exact flat (h.flow b) (k.flow b) (e.flow b)
  | add _ _ a k => simpa only [map_add] using (a b).add (k b)
  | mul _ k a => simpa only [map_mul] using (a b).mul (k.flow b)
  | sum_finset k _ ih => simp only [map_sum]; exact .sum_finset k (ih (b.comp Sigma.fst))
end Err

theorem IsNegligibleClass.exists_le (h : IsNegligibleClass R x) : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, Pos.ConvexProductsLe (x i) (δ i) := by
  induction h with
  | const b => exact ⟨_, b.norm.mul_bounded (.const (Pos.top P)), fun _ => (Pos.le_one.smul _).cast (Algebra.algebraMap_eq_smul_one _).symm le_rfl⟩
  | small h k => obtain ⟨_, d, s⟩ := k; exact ⟨_, (Bounded.const (Pos.top P)).mul_negligible d, fun i => Pos.le_cl (h.divisor i) (s i)⟩
  | flat a z c _ d l => exact ⟨_, d, fun i => (Pos.le_iff (a.divisor i) (z i) (c i)).2 (l i)⟩
  | add _ _ a b => obtain ⟨_, q, a⟩ := a; obtain ⟨_, r, b⟩ := b; exact ⟨_, q.add r, fun i => (a i).add (b i)⟩
  | mul _ b a => obtain ⟨_, q, a⟩ := a; obtain ⟨_, r, b⟩ := b.exists_le; exact ⟨_, q.mul_bounded r, fun i => b i (a i)⟩
  | sum_finset b _ ih =>
    obtain ⟨_, q, k⟩ := ih
    obtain ⟨Q, q, -, l⟩ := q.exists_uniform Sigma.fst
    exact ⟨_, b.mul_negligible q, fun i => .sum fun a m => (k ⟨i, a, m⟩).mono (le_of_abs_le (l ⟨i, a, m⟩))⟩
protected theorem IsNegligibleClass.deg (h : IsNegligibleClass R x) : Negligible R fun i => deg (x i) := let ⟨_, d, l⟩ := h.exists_le; d.of_le fun i => (l i).deg
theorem Bdd.isNegligibleClass_smul (h : Bdd R x) (b : Negligible R c) : IsNegligibleClass R fun i => c i • x i := ((IsNegligibleClass.const b).mul h).congr fun _ => (Algebra.smul_def ..).symm

theorem Supp.mono (h : Supp R B x) (l : Under R B B') : Supp R B' x := by
  induction h with
  | negl h => exact .negl h
  | cl h k => exact .cl h (k.trans l)
  | add _ _ a b => exact (a l).add (b l)
  | mul _ k a => exact (a l).mul k
  | sum_finset b _ ih => exact .sum_finset b (ih (l.comp Sigma.fst))
theorem Normed.supp_mul (h : Normed R u) (k : Normed R v) : Supp R (fun i p => min |u i p| |v i p|) fun i => cl (u i) * cl (v i) := by
  have key {a b : ι → P → ℝ} (x : Normed R a) (y : Normed R b) :
      Supp R (fun i p => min |a i p| |b i p|) fun i => cl (fun p => max (a i p) 0) * cl fun p => max (b i p) 0 := by
    have x := x.max (.const .zero); have y := y.max (.const .zero)
    exact ((Supp.cl (x.min y) (.of_le fun _ _ => by grind)).mul (((Bdd.cl x).add (.cl y)).sub (.cl (x.min y)))).congr
      fun i => (cl_mul_eq_min (x.divisor i) (y.divisor i)).symm
  have a := key h.neg k; have b := key h k.neg; have c := key h.neg k.neg
  simp only [abs_neg] at a b c
  exact ((((key h k).sub a).sub b).add c).congr fun i => by rw [cl_parts (u i), cl_parts (v i)]; ring
theorem Supp.cl_mul (k : Supp R B' y) (h : Normed R u) (l : Under R u B) : Supp R (fun i p => min |B i p| |B' i p|) fun i => GaussianTensorProducts.cl (u i) * y i := by
  induction k with
  | negl k => exact .negl (k.mul_left (.cl h))
  | cl k m => exact (h.supp_mul k).mono (l.min m)
  | add _ _ a b => simpa only [mul_add] using (a h l).add (b h l)
  | mul _ b a => simpa only [mul_assoc] using (a h l).mul b
  | sum_finset b _ ih => simp only [mul_sum]; exact .sum_finset b (ih (h.comp Sigma.fst) (l.comp Sigma.fst))
theorem Supp.inter (h : Supp R B x) (k : Supp R B' y) : Supp R (fun i p => min |B i p| |B' i p|) fun i => x i * y i := by
  induction h with
  | negl h => exact .negl (h.mul k.bdd)
  | cl h l => exact k.cl_mul h l
  | add _ _ a b => simpa only [add_mul] using (a k).add (b k)
  | mul _ b a => exact ((a k).mul b).congr fun _ => mul_right_comm ..
  | sum_finset b _ ih => simp only [sum_mul]; exact .sum_finset b (ih (k.comp Sigma.fst))
theorem Supp.negligible_of_negligibleSize (h : Supp R B x) (e : NegligibleSize R B) : IsNegligibleClass R x := by
  induction h with
  | negl h => exact h
  | cl h k => exact .small h (((Under.iff.1 k).idle e.on).size fun _ _ _ => trivial)
  | add _ _ a b => exact (a e).add (b e)
  | mul _ k a => exact (a e).mul k
  | sum_finset b _ ih => exact .sum_finset b (ih (e.comp Sigma.fst))
theorem Supp.error_of_negligibleOn (h : Supp R B x) (e : NegligibleOn R G B) : Err R G B x := by
  induction h with
  | negl h => exact .negl h
  | cl h k => exact .idle h k ((k.below (.on _ G)).idle e)
  | add _ _ a b => exact (a e).add (b e)
  | mul _ k a => exact (a e).mul k
  | sum_finset b _ ih => exact .sum_finset b (ih (e.comp Sigma.fst))
theorem Supp.err_mul (h : Supp R B x) (e : 𝒯.IsFlat B u) : Err R 𝒯.good B fun i => x i * GaussianTensorProducts.cl (u i) := by
  induction h with
  | negl h => exact .negl (h.mul (.cl e.actual.normed))
  | cl h k => exact .flat h k (e.mono (k.below _))
  | add _ _ a b => simpa only [add_mul] using (a e).add (b e)
  | mul _ k a => exact ((a e).mul k).congr fun _ => mul_right_comm ..
  | sum_finset b _ ih => simp only [sum_mul]; exact .sum_finset b (ih (e.comp Sigma.fst))
theorem Theory.IsFlat.isNegligibleClass_mul_of_isFlat (e : 𝒯.IsFlat u v) (h : Normed R u) (o : Over R 𝒯.good u) : IsNegligibleClass R fun i => cl (u i) * cl (v i) := by
  obtain ⟨δ, d, pos, small⟩ := NegligibleOn.exists_pos o
  have key {w : ι → P → ℝ} (k : Normed R w) (l : ∀ i p, w i p ≤ |u i p|) : IsNegligibleClass R fun i => cl (fun p => max (w i p) 0) * cl (v i) := by
    have k := k.max (.const .zero)
    have l (i p) := max_le (l i p) (abs_nonneg _)
    obtain ⟨Q, q, dom⟩ := id k
    obtain ⟨ε, b, le⟩ := e.exists_le (q.max (.const 1)) d pos
    exact .of_le k (by simp) e.convex e.actual.size b fun i => le i _ (Pos.dom_mono le_sup_left (dom i)) (by simp) (fun p m => (l i p).trans (small i p m)) fun p _ =>
      le_add_of_le_of_nonneg ((l i p).trans (le_mul_of_one_le_left (abs_nonneg _) le_sup_right)) (mul_pos (pos i) (majorant_pos p)).le
  exact ((key h fun _ _ => le_abs_self _).sub (key h.neg fun _ _ => neg_le_abs _)).congr fun i => by rw [cl_parts (u i)]; ring
theorem Supp.apart (h : Supp R B x) (k : Supp R B' y) (e : NegligibleSize R fun i p => min |B i p| |B' i p|) : IsNegligibleClass R fun i => x i * y i := (h.inter k).negligible_of_negligibleSize e

namespace Err
theorem supp (h : Err R G B x) : Supp R B x := by
  induction h with
  | negl h => exact .negl h
  | idle h k => exact .cl h k
  | flat h k f => exact (Supp.cl h k).mul (.cl f.actual.normed)
  | add _ _ a b => exact a.add b
  | mul _ k a => exact a.mul k
  | sum_finset b _ ih => exact .sum_finset b ih
theorem mono (h : Err R G B x) (l : Under R B B') : Err R G B' x := by
  induction h with
  | negl h => exact .negl h
  | idle h k e => exact .idle h (k.trans l) e
  | flat h k e => exact .flat h (k.trans l) e
  | add _ _ a b => exact (a l).add (b l)
  | mul _ k a => exact (a l).mul k
  | sum_finset b _ ih => exact .sum_finset b (ih (l.comp Sigma.fst))
theorem shrink (h : Err R G B x) (l : ∀ i, G' i ⊆ G i) : Err R G' B x := by
  induction h with
  | negl h => exact .negl h
  | idle h k e => exact .idle h k (e.mono l)
  | flat h k e => exact .flat (𝒯 := (Theory.on _ G').full) h k (e.change e.actual.full l .refl)
  | add _ _ a b => exact (a l).add (b l)
  | mul _ k a => exact (a l).mul k
  | sum_finset b _ ih => exact .sum_finset b (ih fun x => l x.1)
theorem inter (h : Err R G B x) (k : Supp R B' y) : Err R G (fun i p => min |B i p| |B' i p|) fun i => x i * y i := by
  induction h with
  | negl h => exact .negl (h.mul k.bdd)
  | idle h l e => exact ((k.cl_mul h .refl).error_of_negligibleOn (e.of_le fun _ _ _ => by simp [abs_of_nonneg])).mono (l.min .refl)
  | flat h l e =>
    exact (((k.cl_mul h .refl).err_mul (e.mono (Theory.Below.refl.of_abs fun _ _ _ => by simp [abs_of_nonneg]))).mono (l.min .refl)).congr fun _ => mul_right_comm ..
  | add _ _ a b => simpa only [add_mul] using (a k).add (b k)
  | mul _ b a => exact ((a k).mul b).congr fun _ => mul_right_comm ..
  | sum_finset b _ ih => simp only [sum_mul]; exact .sum_finset b (ih (k.comp Sigma.fst))
theorem negligible_of_error_of_over (h : Err R G B x) (o : Over R G B) : IsNegligibleClass R x := by
  induction h with
  | negl h => exact h
  | idle h k e => exact .small h ((e.union (k.isOver o)).size (by simp))
  | flat h k e => exact e.isNegligibleClass_mul_of_isFlat h (k.isOver o)
  | add _ _ a b => exact (a o).add (b o)
  | mul _ k a => exact (a o).mul k
  | sum_finset b _ ih => exact .sum_finset b (ih (NegligibleOn.comp o Sigma.fst))
theorem kill (h : Err R G B x) (k : Supp R B' y) (o : Over R G fun i p => min |B i p| |B' i p|) : IsNegligibleClass R fun i => x i * y i := (h.inter k).negligible_of_error_of_over o
theorem kill_cl (h : Err R G B x) (k : Normed R u) (o : Over R G u) : IsNegligibleClass R fun i => cl (u i) * x i :=
  (h.kill (.cl k .refl) (NegligibleOn.of_le o fun _ _ _ => by simp [abs_of_nonneg])).congr fun _ => mul_comm ..
end Err

end GaussianTensorProducts
