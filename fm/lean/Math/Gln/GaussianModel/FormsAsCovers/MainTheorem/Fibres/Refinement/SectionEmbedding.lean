import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.TwoPencilProduct

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit Finset Filter TensorProduct Polynomial
open Series (single)

variable {P P' A A' : Type} [Divisors P] [Divisors P'] [Ring A] [Ring A'] {d d' : ℕ} {F : Tests.Filtration (convex P) d A} {F' : Tests.Filtration (convex P') d' A'}

section
variable {Q Q' v : P → ℝ} {β β' : ℝ} {p p' : A[X]} {s : A}

variable (F) in
def polys (v Q : P → ℝ) (β : ℝ) : AddSubgroup A[X] where
  carrier := {p | ∀ k, p.coeff k ∈ F.sec (Q + k • v) ∧ (β < k → p.coeff k = 0)}
  zero_mem' := by simp
  add_mem' a b k := coeff_add (R := A) .. ▸ ⟨add_mem (a k).1 (b k).1, fun l => by rw [(a k).2 l, (b k).2 l, add_zero]⟩
  neg_mem' a k := by simpa using a k

def atOne : A[X] →+* A := eval₂RingHom' (.id _) 1 .one_right

theorem polys_mono (m : p ∈ polys F v Q β) (l : Q ≤ Q') (l' : β ≤ β') : p ∈ polys F v Q' β' := fun k => ⟨sec_mono (m k).1 (add_le_add l le_rfl), fun lt => (m k).2 (l'.trans_lt lt)⟩

theorem monomial_mem {k : ℕ} (m : s ∈ F.sec (Q + k • v)) (l : k ≤ β) : monomial k s ∈ polys F v Q β := fun j => by
  obtain rfl | e := eq_or_ne k j <;> simp [coeff_monomial, l.not_gt, *, -nsmul_eq_mul]

theorem polys_mul (a : p ∈ polys F v Q β) (b : p' ∈ polys F v Q' β') : p * p' ∈ polys F v (Q + Q') (β + β') := fun k => by
  rw [coeff_mul]
  refine ⟨sum_mem fun i m => sec_congr (F.mul (a _).1 (b _).1) (by rw [← mem_antidiagonal.1 m]; module), fun l => sum_eq_zero fun i m => ?_⟩
  rw [← mem_antidiagonal.1 m, Nat.cast_add] at l
  obtain l | l := lt_or_lt_of_add_lt_add l
  exacts [by rw [(a _).2 l, zero_mul], by rw [(b _).2 l, mul_zero]]

theorem exists_quotient (zero : F.X = 0) (c : IsConvex Q) (u : v ∈ units P) (m : p ∈ polys F v Q β) (z : atOne p = 0) : ∃ p' ∈ polys F v Q β, (1 - X) * p' = p := by
  obtain ⟨n, lt⟩ := exists_gt p.natDegree
  have sum (j) : ∑ i ∈ range (j + n), p.coeff i = 0 := by simpa [atOne, eval₂_eq_sum_range' _ (lt.trans_le (n.le_add_left j))] using z
  have tail (j) : ∑ i ∈ range j, p.coeff i = -∑ i ∈ range n, p.coeff (j + i) := eq_neg_of_add_eq_zero_left ((sum_range_add ..).symm.trans (sum j))
  obtain ⟨p', e⟩ : ∃ p' : A[X], ∀ k, p'.coeff k = ∑ i ∈ range (k + 1), p.coeff i := ⟨∑ k ∈ range n, monomial k (∑ i ∈ range (k + 1), p.coeff i), fun k => by
    simp only [finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range, ite_eq_left_iff]
    exact fun l => (Nat.sub_add_cancel (by omega : n ≤ k + 1) ▸ sum _).symm⟩
  refine ⟨p', fun k => ⟨sec_inf zero (c.plus (Divisors.unit_mem (nsmul_mem u k))) ((convex_pos u).nsmul' n) ((convex_pos (neg_mem u)).nsmul' k) ?_ ?_ ?_, fun l => ?_⟩, ?_⟩
  · ext x; obtain z | z := le_total (v x) 0 <;> simp [posPart_def, z, mul_nonpos_of_nonneg_of_nonpos, mul_nonneg]
  · refine (e k).trans (tail _) ▸ neg_mem (sum_mem fun i l => sec_mono (m _).1 fun x => ?_)
    have : (i + 1 : ℝ) ≤ n := mod_cast mem_range.1 l
    obtain z | z := le_total (v x) 0 <;> simp [posPart_def, z] <;> nlinarith [i.cast_nonneg (α := ℝ)]
  · refine e k ▸ sum_mem fun i l => sec_mono (m _).1 fun x => ?_
    have : (i : ℝ) ≤ k := mod_cast mem_range_succ_iff.1 l
    obtain z | z := le_total (v x) 0 <;> simp [posPart_def, z] <;> nlinarith [i.cast_nonneg (α := ℝ)]
  · rw [e, tail, sum_eq_zero fun i _ => (m _).2 (l.trans_le (Nat.cast_le.2 (by omega))), neg_zero]
  · ext (_ | k) <;> simp [sub_mul, e, sum_range_succ _ (_ + 1)]

end

theorem commutator (f : A →+* A') {u x r p t} (c : ∀ p, Commute (f p) u) (e : x * r = p * t - t * p) : f x * (u * f r) = f p * (u * f t) - u * f t * f p := by
  rw [(c x).left_comm, (c p).left_comm, ← map_mul, e, map_sub, map_mul, map_mul, mul_sub, mul_assoc]

variable [Algebra ℚ A] [Algebra ℚ A'] {Λ : Type} [AddCommGroup Λ]

def right : A'[X] →+* Terms A A' Λ := eval₂RingHom' (Series.const.comp Algebra.TensorProduct.includeRight.toRingHom) (single (1, 0) 1)
  fun _ => (Series.commute .one_left).symm

@[simp] theorem right_monomial (k : ℕ) (s : A') : right (monomial k s) = (single (k, 0) (1 ⊗ₜ s) : Terms A A' Λ) := by
  induction k with
  | zero => simp [right, Prod.mk_zero_zero]
  | succ k ih => rw [← monomial_mul_X, map_mul, ih]; simp [right]

theorem commute_right (k) (a : A) (p : A'[X]) : Commute (right p) (single k (a ⊗ₜ 1) : Terms A A' Λ) := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => exact map_add (right (A := A) (A' := A') (Λ := Λ)) .. ▸ a.add_left b
  | monomial => simp [commute_iff_eq, add_comm]

namespace Product
variable (X : Product F F') (z z' : P → ℝ) (w w' : P' → ℝ)

structure Legs : Prop where
  left (q : ℕ) : (q + 1 : ℝ) • (X.u q).1.1⁺ = z ∧ (q + 1 : ℝ) • (X.u q).2.1⁺ = z'
  right (q : ℕ) : (q + 1 : ℝ) • (X.v q).1.1⁺ = w ∧ (q + 1 : ℝ) • (X.v q).2.1⁺ = w'

def Spreads (g : ℝ × ℝ) (s : A') (p : ℕ → A'[X]) : Prop :=
  (∀ q, atOne (p q) = s) ∧ ∃ σ, ∀ q, p q ∈ polys F' (X.v q).2 (g.1 • w + square (X.v q) σ 0 0) (g.2 * (q + 1) + σ)

variable {X z z' w w'} {g g' : ℝ × ℝ} {s t : A'} {p p' : ℕ → A'[X]}

theorem Spreads.add : X.Spreads w g s p → X.Spreads w g t p' → X.Spreads w g (s + t) (p + p') | ⟨e, σ, a⟩, ⟨e', σ', b⟩ => ⟨by simp [e, e'], σ + σ', fun q =>
  add_mem (polys_mono (a q) (add_le_add le_rfl (square_mono (by simp))) (by simp)) (polys_mono (b q) (add_le_add le_rfl (square_mono (by simp))) (by simp))⟩

theorem Spreads.mul : X.Spreads w g s p → X.Spreads w g' t p' → X.Spreads w (g + g') (s * t) (p * p') | ⟨e, σ, a⟩, ⟨e', σ', b⟩ => ⟨by simp [e, e'], σ + σ', fun q =>
  polys_mono (polys_mul (a q) (b q)) (le_of_eq (by simp only [square, Prod.fst_add]; module)) (by simp; linarith)⟩

namespace Legs
variable (h : X.Legs z z' w w') (pos : 0 ≤ g)
include h pos

theorem isConvex : IsConvex (g.1 • w) := Divisors.smul_mem pos.1 ((h.right 0).1 ▸ Divisors.smul_mem (by simp) (convex_pos (Subtype.prop _)))

theorem spreads_one : X.Spreads w g 1 1 := ⟨by simp, 0, fun q => monomial_mem (k := 0) (s := 1) (F'.one (by
  simpa [square, (h.right q).1] using smul_nonneg pos.1 (smul_nonneg (by positivity : (0 : ℝ) ≤ q + 1) (posPart_nonneg (X.v q).1.1)))) (by
    simpa using mul_nonneg pos.2 (by positivity))⟩

theorem exists_spreads (m : s ∈ F'.sec (plane w w' g)) : ∃ p, X.Spreads w g s p := by
  have key (q) : s ∈ (polys F' (X.v q).2 (g.1 • w + square (X.v q) (d' + 1) 0 0) (g.2 * (q + 1) + (d' + 1 : ℕ))).map atOne.toAddMonoidHom := by
    refine spread X.whole'.zero (X.v q).2.2 (h.isConvex pos) (n := ⌈g.2 * (q + 1)⌉₊) (sec_mono m (add_le_add le_rfl ?_)) fun k l s m =>
      ⟨_, monomial_mem (k := k) (sec_mono m fun x => ?_) ?_, by simp [atOne]⟩
    · rw [← (h.right q).2, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]; exact smul_le_smul_of_nonneg_right (Nat.le_ceil _) (posPart_nonneg _)
    · have : (d' + 1 : ℝ) * max ((X.v q).2.1 x) 0 ≤ (d' + 1) * (|(X.v q).1.1 x| + |(X.v q).2.1 x|) := by gcongr; grind
      simp [square, posPart_def]; linarith
    · grw [Nat.cast_le.2 l, Nat.ceil_lt_add_one (mul_nonneg pos.2 (by positivity))]; simp
  choose p m e using key
  exact ⟨p, e, _, m⟩

theorem mem_level {q ρ σ : ℕ} {i} {k : ℤ × Λ} {D a p} (x : a ∈ F.sec (D + square (X.u q) ρ (-i) (-k.1)))
    (m : p ∈ polys F' (X.v q).2 (g.1 • w + square (X.v q) (σ + ρ) i k.1) (g.2 * (q + 1) + σ)) :
    single k (a ⊗ₜ 1) * Finer.right p ∈ X.level q (D + plane z z' g) (σ + ρ + (d' + 1)) := by
  rw [p.as_sum_support, map_sum, mul_sum]
  refine sum_mem fun l ne => ?_
  have le := not_lt.1 (mt (m l).2 (mem_support_iff.1 ne))
  simp only [right_monomial, Series.single_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine spread (N := (X.level q _ _).comap ((single (k + ((l : ℤ), 0))).comp (TensorProduct.mk ℚ A A' a).toAddMonoidHom)) X.whole'.zero (X.v q).1.2
    (convex_square (u := X.v q) (ρ := σ + ρ) (i := i) (k := k.1 + l)) (n := ⌈g.1 * (q + 1)⌉₊) (sec_mono (m l).1 fun y => ?_) fun j top s m =>
      single_mem (i + j) (sec_mono x fun y => ?_) (sec_mono m fun y => ?_)
  · have := mul_le_mul_of_nonneg_right (Nat.le_ceil (g.1 * (q + 1))) (le_max_right ((X.v q).1.1 y) 0)
    simp [← (h.right q).1, square, posPart_def]; linarith
  · have key {n : ℕ} {a c : ℝ} (u : ℝ) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (l : n ≤ a + c) : n * u ≤ a * max u 0 + c * |u| := by
      obtain z | z := le_total u 0 <;> simp [z, abs_of_nonneg, abs_of_nonpos] <;> nlinarith [n.cast_nonneg (α := ℝ)]
    have a0 : 0 ≤ g.1 * (q + 1) := mul_nonneg pos.1 (by positivity)
    have := key (n := j) (c := σ + (d' + 1)) ((X.u q).1.1 y) a0 (by positivity) (by grw [Nat.cast_le.2 top, Nat.ceil_lt_add_one a0]; linarith [σ.cast_nonneg (α := ℝ), d'.cast_nonneg (α := ℝ)])
    have := key (n := l) (c := σ + (d' + 1)) ((X.u q).2.1 y) (mul_nonneg pos.2 (by positivity : (0 : ℝ) ≤ q + 1)) (by positivity) (by linarith [d'.cast_nonneg (α := ℝ)])
    simp [← (h.left q).1, ← (h.left q).2, square, posPart_def]; linarith
  · have : (d' + 1 : ℝ) * max ((X.v q).1.1 y) 0 ≤ (d' + 1) * (|(X.v q).1.1 y| + |(X.v q).2.1 y|) := by gcongr; grind
    simp [square, posPart_def]; linarith

theorem mem_sec : X.Spreads w g s p → (fun q => Finer.right (p q)) ∈ X.sec Λ (plane z z' g) := fun ⟨_, σ, m⟩ => Product.mem_sec _ fun q => by
  simpa only [zero_add, ← Algebra.TensorProduct.one_def, Series.single_one, one_mul] using
    h.mem_level (ρ := 0) (i := 0) (k := (0 : ℤ × Λ)) (D := 0) pos (F.one (by simp [square])) (m q)

omit h pos in
theorem step_smul (s : ℕ → Terms A A' Λ) (q) : ((X.all Λ).X • s) q = Finer.right (1 - Polynomial.X) * s q := by
  rw [map_sub, map_one, ← monomial_one_one_eq_X, right_monomial]; rfl

theorem unique (a : X.Spreads w g s p) (b : X.Spreads w g s p') : ∃ r ∈ X.sec Λ (plane z z' g),
    (fun q => Finer.right (p q)) = (fun q => Finer.right (p' q)) + (X.all Λ).X • r := by
  obtain ⟨zero, σ, m⟩ := a.add (t := -s) (p' := -p') ⟨by simp [b.1], b.2.imp fun _ m q => neg_mem (m q)⟩
  choose r m eq using fun q => exists_quotient X.whole'.zero ((h.isConvex pos).plus convex_square) (X.v q).2.2 (m q) (by simpa using zero q)
  have k : (fun q => Finer.right (r q)) ∈ X.sec Λ (plane z z' g) := Product.mem_sec _ fun q => by
    simpa only [zero_add, ← Algebra.TensorProduct.one_def, Series.single_one, one_mul] using
      h.mem_level (ρ := 0) (i := 0) (k := (0 : ℤ × Λ)) (D := 0) pos (F.one (by simp [square])) (m q)
  exact ⟨_, k, funext fun q => by rw [Pi.add_apply, step_smul, ← map_mul, eq]; simp⟩

theorem commute (a : X.Spreads w g s p) (c : ∀ t, Commute s t) {y D'} (m : y ∈ X.sec Λ D') : ∃ r ∈ X.sec Λ (D' + plane z z' g),
    (fun q => Finer.right (p q)) * y - y * (fun q => Finer.right (p q)) = (X.all Λ).X • r := by
  obtain ⟨⟨ρ, k⟩, one, σ, a⟩ := And.intro (Eventually.exists m) a
  have key (q) : Finer.right (p q) * y q - y q * Finer.right (p q) ∈ (X.level q (D' + plane z z' g) (σ + ρ + (d' + 1))).map (.mulLeft (Finer.right (1 - Polynomial.X))) := by
    refine level_le (N := .comap (AddMonoidHom.mulLeft (Finer.right (p q) : Terms A A' Λ) - AddMonoidHom.mulRight (Finer.right (p q)))
      ((X.level q (D' + plane z z' g) (σ + ρ + (d' + 1))).map (.mulLeft (Finer.right (1 - Polynomial.X))))) (fun k i u x t m => ?_) (k q)
    replace m := monomial_mem (v := (X.v q).2) (k := 0) (Q := square (X.v q) ρ i k.1) (sec_congr m) le_rfl
    obtain ⟨r, m, eq⟩ := exists_quotient (Q := g.1 • w + square (X.v q) (σ + ρ) i k.1) (β := g.2 * (q + 1) + σ) X.whole'.zero ((h.isConvex pos).plus convex_square) (X.v q).2.2
      (sub_mem (polys_mono (polys_mul (a q) m) (le_of_eq (by unfold square; module)) (by simp)) (polys_mono (polys_mul m (a q)) (le_of_eq (by unfold square; module)) (by simp)))
      (by rw [map_sub, map_mul, map_mul, one, c, sub_self])
    refine ⟨_, h.mem_level pos x m, ?_⟩
    have : single k (u ⊗ₜ[ℚ] t) = single k (u ⊗ₜ 1) * Finer.right (monomial 0 t) := by rw [right_monomial]; simp [Prod.mk_zero_zero]
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
    exact this ▸ commutator (Finer.right (A := A) (Λ := Λ)) (commute_right k u) eq
  choose r k eq using key
  exact ⟨r, Product.mem_sec _ k, funext fun q => (eq q).symm.trans (step_smul r q).symm⟩

end Legs
end Product
end FormsAsCovers.Summit.Fibres.Finer
