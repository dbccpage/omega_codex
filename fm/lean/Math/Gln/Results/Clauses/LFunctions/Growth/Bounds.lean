import Gln.Results.Clauses.LFunctions.Growth.SelbergClassDefs
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.OrderOfGrowth

set_option autoImplicit false

open Complex

namespace MainClauses.ArithmeticGeometry

variable {g h : ℂ → ℂ}

theorem OrderLeOne.growth (a : OrderLeOne g) {p : ℝ} (hp : 1 < p) : Grand.Growth p Set.univ g := by
  obtain ⟨K, hK⟩ := a (p - 1) (by linarith)
  refine ⟨|K| + 1, by positivity, fun s _ => (hK s).trans ?_⟩
  have u : 1 ≤ (1 + ‖s‖) ^ p := Real.one_le_rpow (by linarith [norm_nonneg s]) (by linarith)
  have v : ‖s‖ ^ p ≤ (1 + ‖s‖) ^ p := Real.rpow_le_rpow (norm_nonneg s) (by linarith) (by linarith)
  rw [add_sub_cancel, add_mul, one_mul, Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.2 v) (Real.exp_pos _).le (Real.exp_pos _).le
  nlinarith [Real.add_one_le_exp (|K| * (1 + ‖s‖) ^ p), le_abs_self K, abs_nonneg K]

theorem OrderLeOne.mul (a : OrderLeOne g) (b : OrderLeOne h) : OrderLeOne fun s => g s * h s :=
  Grand.orderLeOne_of_growth fun _ hp => (a.growth hp).mul (b.growth hp)

theorem OrderLeOne.shift (a : OrderLeOne g) (c : ℂ) : OrderLeOne fun s => g (s + c) :=
  Grand.orderLeOne_of_growth fun _ hp => (a.growth hp).comp hp.le (· + c) ‖c‖ (norm_nonneg _) (fun _ _ => trivial) fun _ => norm_add_le _ _

theorem OrderLeOne.const (c : ℂ) : OrderLeOne fun _ => c := Grand.orderLeOne_of_growth fun _ hp => .const hp.le c

theorem BoundedInStrips.const (c : ℂ) : BoundedInStrips fun _ => c := fun _ _ => ⟨_, fun _ _ _ => le_rfl⟩

theorem BoundedInStrips.mul (a : BoundedInStrips g) (b : BoundedInStrips h) : BoundedInStrips fun s => g s * h s := fun x y => by
  obtain ⟨K, a⟩ := a x y
  obtain ⟨L, b⟩ := b x y
  exact ⟨K * L, fun s u v => (norm_mul _ _).trans_le (mul_le_mul (a s u v) (b s u v) (norm_nonneg _) ((norm_nonneg _).trans (a s u v)))⟩

theorem BoundedInStrips.sub (a : BoundedInStrips g) (b : BoundedInStrips h) : BoundedInStrips fun s => g s - h s := fun x y => by
  obtain ⟨K, a⟩ := a x y
  obtain ⟨L, b⟩ := b x y
  exact ⟨K + L, fun s u v => (norm_sub_le _ _).trans (add_le_add (a s u v) (b s u v))⟩

theorem BoundedInStrips.shift (a : BoundedInStrips g) (c : ℂ) : BoundedInStrips fun s => g (s + c) := fun x y =>
  (a (x + c.re) (y + c.re)).imp fun _ a s u v => a _ (by rw [add_re]; linarith) (by rw [add_re]; linarith)

theorem BoundedInStrips.cpow {C : ℝ} (pos : 0 < C) : BoundedInStrips fun s => ((C : ℂ) ^ (s / 2))⁻¹ := fun x y => by
  refine ⟨Real.exp (|Real.log C| * (|x| + |y|)), fun s u v => ?_⟩
  beta_reduce
  rw [← cpow_neg, norm_cpow_eq_rpow_re_of_pos pos, Real.rpow_def_of_pos pos]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul, neg_re, div_ofNat_re]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;> linarith [le_abs_self y, neg_abs_le x, abs_nonneg x, abs_nonneg y]

theorem BoundedInStrips.pow_shift (a : ∀ N : ℕ, BoundedInStrips fun s => s ^ N * g s) (c : ℂ) (N : ℕ) : BoundedInStrips fun s => s ^ N * g (s + c) := by
  have key (M : ℕ) : BoundedInStrips fun s => (s - c) ^ N * (s ^ M * g s) := by
    induction N generalizing M with
    | zero => simpa using a M
    | succ N ih =>
      convert (ih (M + 1)).sub ((const c).mul (ih M)) using 2
      ring
  simpa using (key 0).shift c

theorem hasProd_inv_mul {ι : Type} {u v : ι → ℂ} {a b : ℂ} (p : HasProd (fun i => (u i)⁻¹) a) (q : HasProd (fun i => (v i)⁻¹) b) :
    HasProd (fun i => (u i * v i)⁻¹) (a * b) := by
  simpa only [mul_inv] using p.mul q

theorem poly_shift (a : RankinSelbergTheory.Poly g) (x : ℝ) : RankinSelbergTheory.Poly fun s => g (s + x) := fun u v => by
  obtain ⟨B, N, a⟩ := a (u + x) (v + x)
  refine ⟨B, N, fun s lo hi => ?_⟩
  simpa using a (s + x) (by simpa using lo) (by simpa using hi)

end MainClauses.ArithmeticGeometry
