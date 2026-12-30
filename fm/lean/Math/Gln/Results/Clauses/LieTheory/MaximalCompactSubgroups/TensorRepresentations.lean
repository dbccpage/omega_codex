import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Kronecker

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace TensorPowers

variable {n : Type} [Fintype n] [DecidableEq n]

theorem matrixTensorPower_one (a : ℕ) : matrixTensorPower a (1 : Matrix n n ℂ) = 1 := by
  ext i j
  simp only [matrixTensorPower, of_apply, one_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_const, Finset.prod_const_one, funext_iff]

theorem matrixTensorPower_mul (a : ℕ) (x y : Matrix n n ℂ) : matrixTensorPower a (x * y) = matrixTensorPower a x * matrixTensorPower a y := by
  ext i j
  simp only [matrixTensorPower, of_apply, mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

omit [DecidableEq n] in
theorem trace_tensorPower (a : ℕ) (x : Matrix n n ℂ) : (matrixTensorPower a x).trace = x.trace ^ a := by
  simp only [Matrix.trace, diag_apply, matrixTensorPower, of_apply, Fintype.sum_pow]

theorem apply (a b : ℕ) (g : GL n ℂ) (i j) :
    tens a b g i j = (∏ s, g.val (i.1 s) (j.1 s)) * ∏ s, g⁻¹.val (j.2 s) (i.2 s) := rfl

theorem span : ∀ f ∈ regularFunctionsGL n, f ∈ Submodule.span ℂ {f : GL n ℂ → ℂ | ∃ a b i j, f = fun g => tens a b g i j} := by
  refine ZariskiClosure.ind (fun i j => ?_) (fun i j => ?_) (fun c => ?_) (fun _ _ => add_mem) fun f f' h h' => ?_
  · exact Submodule.subset_span ⟨1, 0, (fun _ => i, Fin.elim0), (fun _ => j, Fin.elim0), by funext g; simp [apply]⟩
  · exact Submodule.subset_span ⟨0, 1, (Fin.elim0, fun _ => j), (Fin.elim0, fun _ => i), by funext g; simp [apply]⟩
  · have e : (fun _ : GL n ℂ => c) = c • fun g : GL n ℂ => tens 0 0 g (Fin.elim0, Fin.elim0) (Fin.elim0, Fin.elim0) := by
      funext g; simp [apply]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, _, _, rfl⟩)
  · have h2 := Submodule.mul_mem_mul h h'
    rw [Submodule.span_mul_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨a, b, i, j, rfl⟩, _, ⟨a', b', i', j', rfl⟩, rfl⟩
    refine ⟨a + a', b + b', (Fin.append i.1 i'.1, Fin.append i.2 i'.2), (Fin.append j.1 j'.1, Fin.append j.2 j'.2), ?_⟩
    funext g
    simp only [Pi.mul_apply, apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    ring

end TensorPowers

theorem st_tens : St_Tens where
  tensorPowerOne := TensorPowers.matrixTensorPower_one
  tensorPowerMul := TensorPowers.matrixTensorPower_mul
  one a b := by
    rw [tens, _root_.inv_one, Units.val_one, transpose_one, TensorPowers.matrixTensorPower_one, TensorPowers.matrixTensorPower_one, one_kronecker_one]
  mul a b g h := by
    simp only [tens, _root_.mul_inv_rev, Units.val_mul, transpose_mul, TensorPowers.matrixTensorPower_mul, mul_kronecker_mul]
  trace a b g := by rw [tens, trace_kronecker, TensorPowers.trace_tensorPower, TensorPowers.trace_tensorPower, trace_transpose]
  mem _ _ _ _ := by
    simp only [TensorPowers.apply]
    exact ZariskiClosure.mul_mem' (ZariskiClosure.prod_mem' fun _ => ZariskiClosure.entry_mem _ _) (ZariskiClosure.prod_mem' fun _ => ZariskiClosure.entry_inv_mem _ _)
  span := TensorPowers.span
  faithful := by
    intro n _ _ g h e
    ext i j
    simpa [TensorPowers.apply] using congrFun (congrFun e (fun _ => i, Fin.elim0)) (fun _ => j, Fin.elim0)

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
