import Gln.GaussianModel.MaassForms.Line.Frames.LaurentSeries
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Size

noncomputable section
namespace Maass.Line.Quadratic
open GaussianFoundations Adic Polynomial Filter
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [CharZero E] (Q : Quadratic ℓ E) (S : Finset (Fin 2 → ℚ))

inductive Built : ℕ → E → Prop
  | zero {n} : Built n 0
  | one {n} : Built n 1
  | sub {a b} : a ∈ S → b ∈ S → Built 1 (Q.pos b - Q.pos a)
  | inv {a b} : a ∈ S → b ∈ S → Built 1 (Q.pos b - Q.pos a)⁻¹
  | neg_one : Built 1 (-1)
  | add {n x y} : Built n x → Built n y → Built (n + 1) (x + y)
  | mul {m n x y} : Built m x → Built n y → Built (m + n) (x * y)

def BuiltSeries (n : ℕ) (g : PowerSeries E) : Prop := ∀ s, Q.Built S (3 * (n + s)) (g.coeff s)

def MulDivDegreeBoundCost (d : ℕ) (h : PowerSeries E) : Prop :=
  ∀ n g, (Q.BuiltSeries S n g → Q.BuiltSeries S (n + d) (g * h)) ∧ (Q.BuiltSeries S n (g * h) → Q.BuiltSeries S (n + d) g)

variable {Q S} {a b : Fin 2 → ℚ} {d e : ℕ} {g h : PowerSeries E} {n : (Fin 2 → ℚ) →₀ ℕ}

theorem Built.mono {x} (h : Q.Built S d x) (l : d ≤ e := by omega) : Q.Built S e x := by simpa [l] using h.mul (.one (n := e - d))

theorem Built.admissible {F : Type} [Field F] [NumberField F] {f : F →+* E} {z : F} (e : f z = Q.z) {τ : Scale} {ι κ : τ → Type}
    {a : ∀ i, Matrix (ι i) (κ i) E} (C : ℕ) (h : ∀ i u v, Q.Built S (C * τ.N i) (a i u v)) : ∃ b, Adic.Admissible b ∧ ∀ i, (b i).map f = a i := by
  have big (y : F) : ∀ᶠ D : Spot F →₀ ℝ in atTop, ∀ v : Spot F, v.abs y ≤ Real.exp (D v * (1 : ℕ)) := (exists_abs_le y).elim fun D h =>
    (eventually_ge_atTop D).mono fun _ l v => (h.2 v).trans (by simpa using l v)
  let p (a b : Fin 2 → ℚ) : F := b 0 - z * b 1 - (a 0 - z * a 1)
  obtain ⟨D, l, neg, q⟩ := ((eventually_ge_atTop (.single none (Module.finrank ℚ F))).and <| (big (-1)).and <|
    S.eventually_all.2 fun a _ => S.eventually_all.2 fun b _ => (big (p a b)).and (big (p a b)⁻¹)).exists
  have {n x} (h : Q.Built S n x) : ∃ y, f y = x ∧ ∀ v : Spot F, v.abs y ≤ Real.exp (D v * n) := by
    have pos (v) (n : ℕ) : 0 ≤ D v * n := mul_nonneg ((Finsupp.single_nonneg.2 (by simp)).trans l v) n.cast_nonneg
    induction h with
    | zero => exact ⟨0, by simp [Real.exp_nonneg]⟩
    | one => exact ⟨1, by simp [pos]⟩
    | sub x y => exact ⟨_, by simp [p, e, pos_apply], (q _ x _ y).1⟩
    | inv x y => exact ⟨_, by simp [p, e, pos_apply], (q _ x _ y).2⟩
    | neg_one => exact ⟨-1, by simp, neg⟩
    | @add n _ _ _ _ hx hy =>
      obtain ⟨⟨x, rfl, a⟩, y, rfl, b⟩ := And.intro hx hy
      refine ⟨∑ i, ![x, y] i, by simp, fun v => (v.abs_sum_le _ _ (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1)
        (by simpa using ⟨a v, b v⟩)).trans ?_⟩
      simpa [mul_add, add_comm] using l v
    | mul _ _ hx hy =>
      obtain ⟨⟨x, rfl, a⟩, y, rfl, b⟩ := And.intro hx hy
      exact ⟨x * y, by simp, fun v => (abs_mul_le_exp (a v) (b v)).trans_eq (by simp [mul_add])⟩
  choose b x y using fun i u v => this (h i u v)
  exact ⟨b, ⟨C • D, .of_forall fun i v _ _ => (y i _ _ v).trans_eq (by simp; ring)⟩, fun i => Matrix.ext (x i)⟩

theorem builtSeries_X_pow (d) : Q.BuiltSeries S 0 (.X ^ d) := fun s => by rw [PowerSeries.coeff_X_pow]; split; exacts [.one, .zero]

theorem MulDivDegreeBoundCost.mul (x : Q.MulDivDegreeBoundCost S d g) (y : Q.MulDivDegreeBoundCost S e h) : Q.MulDivDegreeBoundCost S (d + e) (g * h) := fun n f => by
  rw [← mul_assoc, ← add_assoc]
  exact ⟨fun b => (y ..).1 ((x ..).1 b), fun b => add_right_comm n e d ▸ (x ..).2 ((y ..).2 b)⟩

theorem MulDivDegreeBoundCost.pow (x : Q.MulDivDegreeBoundCost S 1 g) : ∀ d, Q.MulDivDegreeBoundCost S d (g ^ d)
  | 0 => by simp [MulDivDegreeBoundCost]
  | d + 1 => (x.pow d).mul x

theorem mulDivDegreeBoundCost_linear (x : a ∈ S) (y : b ∈ S) : Q.MulDivDegreeBoundCost S 1 (.X + .C (Q.pos b - Q.pos a)) := fun n g => by
  have p : Q.Built S 1 _ := .sub x y
  have q : Q.Built S 1 _ := .inv x y
  generalize Q.pos b - Q.pos a = δ at p q
  have zero : (g * (.X + .C δ)).coeff 0 = g.coeff 0 * δ := by simp
  have succ (s) : (g * (.X + .C δ)).coeff (s + 1) = g.coeff s + g.coeff (s + 1) * δ := by simp [mul_add]
  constructor
  · rintro h (_ | s)
    exacts [zero ▸ ((h 0).mul p).mono, succ s ▸ (Built.add (n := 3 * (n + (s + 1)) + 1) (h s).mono ((h _).mul p)).mono]
  intro h s
  by_cases z : δ = 0
  · convert (h (s + 1)).mono (e := 3 * (n + 1 + s)) using 1; rw [succ]; simp [z]
  induction s with
  | zero => convert ((h 0).mul q).mono (e := 3 * (n + 1 + 0)); rw [zero]; simp [z]
  | succ s ih =>
    convert ((Built.add (n := 3 * (n + 1 + s) + 1) (h (s + 1)).mono (ih.mul .neg_one)).mul q) using 1
    rw [succ]; simp [z]

theorem mulDivDegreeBoundCost_taylor_zeros (s : n.support ⊆ S) (m : b ∈ S) : Q.MulDivDegreeBoundCost S n.degree (taylor (Q.pos b) (Q.zeros n) : E[X]) := by
  rw [zeros, Finsupp.prod, Finsupp.degree_apply]; generalize n.support = t at s
  induction t using Finset.induction with
  | empty => simp [MulDivDegreeBoundCost]
  | insert a t z ih =>
    rw [Finset.insert_subset_iff] at s
    simpa [z, taylor_mul, add_sub_assoc] using ((mulDivDegreeBoundCost_linear (Q := Q) s.1 m).pow (n a)).mul (ih s.2)

theorem built_zeros (s : n.support ⊆ S) (m : 0 ∈ S) (t) : Q.Built S (6 * n.degree) ((Q.zeros n).coeff t) := by
  obtain l | l := le_or_gt t n.degree
  · simpa using ((mulDivDegreeBoundCost_taylor_zeros (Q := Q) s m ..).1 (builtSeries_X_pow 0) t).mono (e := 6 * n.degree)
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa)]; exact .zero

theorem built_series {j} (l : j < n a) (x : a ∈ S) (y : b ∈ S) : Q.BuiltSeries S n.degree (Q.series n b (a, j)) := fun s =>
  (((mulDivDegreeBoundCost_linear x y).pow (j + 1) ..).2 (Q.series_mul_pow l ▸ builtSeries_X_pow _) s).mono (by have := n.le_degree a; omega)

theorem built_of_numer {I : Type} [Fintype I] {c : I ↪ (Fin 2 → ℚ) × ℕ} (hc : ∀ {a j}, (a, j) ∈ Set.range c ↔ j < n a) (s : n.support ⊆ S) (m : 0 ∈ S)
    {x} (l : d ≤ n.degree) (e : Q.numer n c x = X ^ d) (u) : Q.Built S (9 * n.degree) (x u) := by
  have b : (c u).1 ∈ S := s (Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt (hc.1 ⟨u, rfl⟩)))
  have p := n.le_degree (c u).1
  have q := Finsupp.degree_mono (le_self_add.trans_eq (n.erase_add_single (c u).1))
  rw [← Q.coeff_expand hc x u]
  refine ((mulDivDegreeBoundCost_taylor_zeros (n := n.erase (c u).1) (subset_trans (by simp [Finset.erase_subset]) s) b d _).2 ?_ _).mono
  rw [Q.expand_mul hc, e]
  simpa using ((mulDivDegreeBoundCost_linear (Q := Q) m b).pow d ..).1 (builtSeries_X_pow 0)

end Maass.Line.Quadratic
