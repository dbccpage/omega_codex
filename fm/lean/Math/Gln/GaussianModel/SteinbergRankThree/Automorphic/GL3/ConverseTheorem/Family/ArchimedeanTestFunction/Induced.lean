import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Casimir

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic Complex

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {χ : Fin n → ℤ × ℂ} {Φ : G k n → ℂ}

namespace Calculus

theorem induced_right (h : IsInduced χ Φ) (a) : IsInduced χ (right a Φ) :=
  ⟨h.toIsSmooth.right a, fun _ _ e => h.isLocal _ _ (e.mul .rfl), fun b g hb => by rw [right, mul_assoc, h.borel b _ hb, right]⟩

theorem induced_derivs (h : IsInduced χ Φ) (L) : IsInduced χ (derivs L Φ) :=
  ⟨h.toIsSmooth.derivs L, h.isLocal.derivs L, fun b g hb => derivs_left_eq (fun g => h.borel b g hb) L g⟩

theorem induced_flow (h : IsInduced χ Φ) {X b : Lie n} {t : ℝ} (e : NormedSpace.exp (t • X) = b) (hb : b.BlockTriangular id) :
    Φ (1 * flow X t) = (∏ i, (b i i / ‖b i i‖) ^ (χ i).1 * (‖b i i‖ : ℂ) ^ ((χ i).2 + (n - 1 - 2 * i.1))) * Φ 1 := by
  subst e
  rw [one_mul, ← mul_one (flow X t)]
  exact h.borel _ 1 hb

theorem induced_upper (h : IsInduced χ Φ) {i j : Fin n} (lt : i < j) (c : ℂ) : derivs [.single i j c] Φ 1 = 0 := by
  have low (t : ℝ) {a b} (le : b ≤ a) : NormedSpace.exp (t • Matrix.single i j c) a b = (1 : Lie n) a b := by
    have := congrArg Prod.fst (flow_apply_of_sq (k := k) (X := .single i j c) (by simp [lt.ne']) t a b)
    rw [flow_apply, Matrix.single_apply_of_ne _ _ _ _ _ (by omega)] at this
    exact this.trans (by simp [Matrix.one_apply, apply_ite Prod.fst])
  have (t : ℝ) : Φ (1 * flow (.single i j c) t) = Φ 1 := by
    rw [induced_flow h rfl fun a b (e : b < a) => (low t e.le).trans (Matrix.one_apply_ne e.ne')]
    simp only [low t le_rfl]
    simp
  simp only [derivs, this, deriv_const]

theorem induced_diagonal (h : IsInduced χ Φ) (x : Fin n → ℂ) : derivs [.diagonal x] Φ 1 =
    (∑ i, ((x i).im * I * (χ i).1 + (x i).re * ((χ i).2 + (n - 1 - 2 * i.1)))) * Φ 1 := by
  set s := ∑ i, ((x i).im * I * (χ i).1 + (x i).re * ((χ i).2 + (n - 1 - 2 * i.1)))
  have (t : ℝ) : Φ (1 * flow (.diagonal x) t) = exp (t * s) * Φ 1 := by
    rw [induced_flow h (b := .diagonal fun i => exp (t * x i)) (by
      rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, exp_eq_exp_ℂ]; rfl) (Matrix.blockTriangular_diagonal _),
      Finset.mul_sum, exp_sum]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [Matrix.diagonal_apply_eq, norm_exp, cpow_def_of_ne_zero (by simp), ← ofReal_log (Real.exp_nonneg _), Real.log_exp,
      ofReal_exp, ← exp_sub, ← exp_int_mul, ← exp_add, re_ofReal_mul]
    congr 1
    push_cast
    linear_combination -((χ i).1 * t) * re_add_im (x i)
  simp only [derivs, this]
  exact ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const s).cexp).mul_const (Φ 1)).deriv.trans (by simp)

theorem casimir_induced_one (h : IsInduced χ Φ) : casimir Φ 1 = (∑ i, (((χ i).1 : ℂ) ^ 2 + (χ i).2 ^ 2)) * Φ 1 := by
  let s (i : Fin n) : ℂ := (χ i).2 + (n - 1 - 2 * i.1)
  have diag {Φ : G k n → ℂ} (h : IsInduced χ Φ) (i) (c : ℂ) :
      derivs [.single i i c] Φ 1 = (c.im * I * (χ i).1 + c.re * s i) * Φ 1 := by
    rw [← Matrix.diagonal_single, induced_diagonal h, Fintype.sum_eq_single i fun j ne => by simp [ne], Pi.single_eq_same]
  have up {i j} (lt : i < j) (c X) : derivs [.single i j c, X] Φ 1 = 0 := induced_upper (induced_derivs h [X]) lt c
  have down {i j} (lt : j < i) (c) : derivs [.single i j c, .single j i c] Φ 1 =
      derivs [.single i i (c * c)] Φ 1 - derivs [.single j j (c * c)] Φ 1 := by
    have := congrFun (derivs_comm h.toIsSmooth (.single i j c) (.single j i c)) 1
    rw [Pi.sub_apply, up lt, sub_zero] at this
    rw [this]
    simp only [derivs_eq_gradient h.toIsSmooth, map_sub, Matrix.single_mul_single_same]
  have term (i j) : derivs [.single i j 1, .single j i 1] Φ 1 - derivs [.single i j I, .single j i I] Φ 1 =
      ((if i = j then s i ^ 2 + (χ i).1 ^ 2 else 0) + (if j < i then 2 * s i else 0) - if j < i then 2 * s j else 0) * Φ 1 := by
    obtain lt | rfl | lt := lt_trichotomy i j
    · simp [up lt, lt.ne, lt.not_gt]
    · rw [derivs_cons _ [_], derivs_cons _ [_], diag (induced_derivs h _), diag (induced_derivs h _), diag h, diag h]
      simp
      linear_combination -((χ i).1 ^ 2 * Φ 1) * I_sq
    · simp [down lt, diag h, lt, lt.ne']
      ring
  simp only [casimir, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, term, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul, ← add_mul]
  congr 1
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then 2 * s j else 0), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((n - 1 - i.1 : ℕ) : ℂ) = n - 1 - i.1 := by rw [Nat.cast_sub (by omega), Nat.cast_pred i.pos]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq, ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_gt_eq_Iio,
    Finset.filter_lt_eq_Ioi]
  simp only [Finset.sum_const, Fin.card_Iio, Fin.card_Ioi, nsmul_eq_mul, this, s]
  ring

end Calculus
open Calculus

theorem casimir_induced (h : IsInduced χ Φ) : casimir Φ = (∑ i, (((χ i).1 : ℂ) ^ 2 + (χ i).2 ^ 2)) • Φ := by
  ext g
  simpa [casimir_right h.toIsSmooth, right] using casimir_induced_one (induced_right h g)

theorem eq_zero_of_omits (h : IsInduced χ Φ) (om : Omits (fun i => (χ i).1) Φ) : Φ = 0 := by
  ext g
  obtain ⟨s, c, one, zero⟩ := om
  obtain ⟨u, hu, t, κ, hκ, rfl, -⟩ := iwasawa g
  have circ (t : Fin n → Circle) (g) : Φ (atInfinity (circleDiag t) * g) = (∏ i, (t i : ℂ) ^ (χ i).1) * Φ g := by
    have e : (circleDiag t).1 = .diagonal fun i => (t i : ℂ) := rfl
    simpa [e] using h.borel (circleDiag t) g (Matrix.blockTriangular_diagonal _)
  have : Φ (atInfinity (infPart κ)) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, right, one_mul, map_mul, circ, smul_eq_mul, ← mul_assoc (c _),
      ← Finset.sum_mul, one, Pi.zero_apply] using congrFun (zero _ hκ.1) 1
  have tri : (u * torus t).1.BlockTriangular id := (mem_Uni.1 hu).1.mul (Matrix.blockTriangular_diagonal _)
  rw [h.isLocal _ (atInfinity (infPart (u * torus t)) * atInfinity (infPart κ)) (agree_none_iff.2 (by simp)),
    h.borel _ _ fun i j e => congrArg Prod.fst (tri e), this, mul_zero, Pi.zero_apply]

end AutomorphicGLn.Family
