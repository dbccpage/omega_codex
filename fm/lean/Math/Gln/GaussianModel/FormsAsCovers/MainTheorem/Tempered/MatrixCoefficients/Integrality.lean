import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.BlockCentre

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity.Capelli (Weights HasParameters rooted)
open Polynomial

variable {k : ℕ} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} {t d : Bool → A} {z : A}

theorem exists_hamilton (μ : Fin (k + 2) → ℂ) (e) : ∃ p ≠ (0 : ℂ[X]), ∀ f : Weights (k + 2), HasParameters (rightF e) μ f → ∀ a b, aeval (rightF e).transpose p a b f = 0 := by
  have ne (ν : Fin (k + 2) → ℂ) : (rooted ν).comp (-X) ≠ 0 := comp_neg_X_eq_zero_iff.not.2 (monic_prod_X_sub_C ν .univ).ne_zero
  refine ⟨_, ne fun i => 1 - (k + 2 : ℕ) - μ i, fun f h a b => ?_⟩
  rw [aeval_comp, map_neg, aeval_X]
  refine HasParameters.aeval (f := f) (fun c => ?_) (isGL_neg_transpose (isGL_rightF e)) a b
  rw [capAt_dual (isGL_rightF e), smul_assoc, h, smul_smul, ← Fin.prod_const, ← Finset.prod_mul_distrib]; congr 2; ext; ring

theorem null_square (e) {B : Matrix (Fin (k + 2)) (Fin (k + 2)) _} (m : B ∈ (finiteOrder σ μ).matrix) (a c) : letI P := (rightF (n := k + 2) e).transpose
    Null σ μ 1 ((P * (P * B)) (top a) c - (tr e + 1) * (P * B) (top a) c + (block (rightF e) 0 + tr e) * B (top a) c) := by
  have row {B : Matrix (Fin (k + 2)) (Fin (k + 2)) _} (m : B ∈ (finiteOrder σ μ).matrix) a :
      Null σ μ 1 (((rightF (n := k + 2) e).transpose * B) (top a) c - ∑ b, rightF e (top b) (top a) * B (top b) c) := by
    convert Finset.sum_induction (s := .univ) _ (Null σ μ 1) (fun _ _ => .add) .zero fun (i : Fin k) _ => (Null.base (m i.succ.succ c)).step e i a
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two, ← add_assoc]; exact add_sub_cancel_left ..
  convert (((row (mul_mem (fun _ _ => rightAlg_le (rightF_mem e _ _) : (rightF e).transpose ∈ (finiteOrder σ μ).matrix) m) a).add
    ((row m 0).left (Algebra.subset_adjoin ⟨e, 0, a, rfl⟩))).add ((row m 1).left (Algebra.subset_adjoin ⟨e, 1, a, rfl⟩))).sub ((row m a).left (add_mem (levi_mem e).1 (one_mem _))) using 1
  have := (block_rules (isGL_rightF (n := k + 2) e) a).2.1 fun b => B (top b) c
  simp only [Fin.sum_univ_two, mul_sub, tr] at this ⊢
  linear_combination (norm := abel) this

variable (h : ActsAsBlockOperators ρ t d z) (fin : ∀ a, ρ a ∈ finiteOrder σ μ)
include h

theorem ActsAsBlockOperators.root_integral (e) {S : Type*} [CommRing S] [Algebra ℂ S] (f : A →ₐ[ℂ] S) (zero : ∀ a ∈ null fin 1, f a = 0) {x y : S}
    (sum : x + y = f (t e) + 1) (prod : x * y = f (d e) + f (t e)) : IsIntegral ℂ x := by
  obtain ⟨p, ne, kills⟩ := exists_hamilton (μ e) e
  have square := @null_square k σ μ e
  have mem : (rightF e).transpose ∈ (finiteOrder σ μ).matrix := fun _ _ => rightAlg_le (rightF_mem e _ _)
  have first : (rightF (n := k + 2) e).transpose 0 0 + (rightF e).transpose 1 1 = tr e := rfl
  generalize (rightF (n := k + 2) e).transpose = P at kills square mem first
  have key (p : ℂ[X]) : ∃ u v, Null σ μ 1 (aeval P p 0 0 + aeval P p 1 1 - ρ u) ∧ Null σ μ 1 ((P * aeval P p) 0 0 + (P * aeval P p) 1 1 - ρ v) ∧
      f v - y * f u = aeval x p * (x - y - 1) ∧ f v - x * f u = aeval y p * (y - x - 1) := by
    induction p using Polynomial.induction_on with
    | C c =>
      refine ⟨c • (1 + 1), c • t e, by simpa [Algebra.algebraMap_eq_smul_one] using .zero, by simpa [Algebra.algebraMap_eq_smul_one, h.trace, ← first] using .zero, ?_⟩
      simp only [Algebra.smul_def, map_mul, map_add, map_one, AlgHom.commutes, aeval_C]; constructor <;> linear_combination -algebraMap ℂ S c * sum
    | add _ _ i j =>
      obtain ⟨⟨u, v, a, b, c, d⟩, u', v', a', b', c', d'⟩ := And.intro i j
      refine ⟨u + u', v + v', ?_⟩
      simp only [map_add, mul_add, Matrix.add_apply]
      exact ⟨by convert a.add a' using 1; abel, by convert b.add b' using 1; abel, by linear_combination c + c', by linear_combination d + d'⟩
    | monomial j c i =>
      rw [pow_succ', mul_left_comm]; generalize C c * X ^ j = p at i
      obtain ⟨u, v, a, b, i, j⟩ := i
      have m := Algebra.adjoin_singleton_le mem (aeval_mem_adjoin_singleton ℂ P (p := p))
      refine ⟨v, (t e + 1) * v - (d e + t e) * u, ?_⟩
      simp only [map_mul, map_sub, map_add, map_one, aeval_X, h.trace, h.det]
      refine ⟨b, ?_, by linear_combination x * i - f v * sum + f u * prod, by linear_combination y * j - f v * sum + f u * prod⟩
      convert (((square m 0 0).add (square m 1 1)).add (b.left (add_mem (levi_mem e).1 (one_mem _)))).sub (a.left (add_mem (levi_mem e).2 (levi_mem e).1)) using 1
      simp only [top, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, mul_sub]; abel
  obtain ⟨u, v, a, b, i, j⟩ := key p
  have dead {D u} (a : Null σ μ 1 (D - ρ u)) (k : ∀ f, HasParameters (rightF e) (μ e) f → D f = 0) : f u = 0 :=
    zero u (by simpa using! (Null.kills 0 fun u i => k _ (u.char i e)).sub a)
  rw [dead a fun f c => by simp [kills f c], dead b fun f c => by simp [Matrix.mul_apply, kills f c]] at i j
  obtain ⟨w, eq⟩ := sub_dvd_eval_sub (x - 1) y (p.map (algebraMap ℂ S))
  simp only [eval_map_algebraMap] at eq
  refine IsAlgebraic.isIntegral ⟨p * p.comp (X + C (-1)), mul_ne_zero ne (comp_X_add_C_ne_zero_iff.2 ne), Infinity.Capelli.eq_zero_of_neg ?_⟩
  simp only [map_mul, aeval_comp, map_neg, map_one, ← sub_eq_add_neg, map_sub, aeval_X]
  linear_combination 2 * aeval x p * eq + (aeval y p - 2 * w) * i + aeval x p * j

theorem ActsAsBlockOperators.integral_one (e) : IsIntegral ℂ (Ideal.Quotient.mk (null fin 1) (t e)) ∧ IsIntegral ℂ (Ideal.Quotient.mk (null fin 1) (d e)) := by
  obtain _ | _ := subsingleton_or_nontrivial (A ⧸ null fin 1)
  · constructor <;> exact ⟨1, monic_one, Subsingleton.elim ..⟩
  obtain ⟨q, eq⟩ : ∃ q : (A ⧸ null fin 1)[X], q = X ^ 2 - C (Ideal.Quotient.mk _ (t e + 1)) * X + C (Ideal.Quotient.mk _ (d e + t e)) := ⟨_, rfl⟩
  have monic : q.Monic := by rw [eq]; monicity!
  have inj : Function.Injective (algebraMap (A ⧸ null fin 1) (AdjoinRoot q)) := (injective_iff_map_eq_zero _).2 fun a z => by_contra fun ne =>
    AdjoinRoot.mk_ne_zero_of_natDegree_lt monic (C_ne_zero.2 ne) (by rw [natDegree_C, show q.natDegree = 2 by rw [eq]; compute_degree!]; simp) z
  let f : A →ₐ[ℂ] AdjoinRoot q := (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ (null fin 1))
  obtain ⟨x, root⟩ : ∃ x, x ^ 2 - f (t e + 1) * x + f (d e + t e) = 0 := ⟨.root q, .trans (by simp [f]) ((congrArg (AdjoinRoot.mk q) eq).symm.trans AdjoinRoot.mk_self)⟩
  simp only [map_add, map_one] at root
  have zero a (m : a ∈ null fin 1) : f a = 0 := by simp [f, Ideal.Quotient.eq_zero_iff_mem.2 m]
  have a := h.root_integral fin e f zero (add_sub_cancel x _) (by linear_combination -root)
  have b := h.root_integral fin e f zero (sub_add_cancel _ x) (by linear_combination -root)
  have first : IsIntegral ℂ (f (t e)) := by simpa using (a.add b).sub isIntegral_one
  have := (faithfulSMul_iff_algebraMap_injective ..).2 inj
  exact ⟨(isIntegral_algebraMap_iff (B := AdjoinRoot q)).1 first,
    (isIntegral_algebraMap_iff (B := AdjoinRoot q)).1 (show IsIntegral ℂ (f _) by convert (a.mul b).sub first; linear_combination root)⟩

theorem ActsAsBlockOperators.integral (e J) : IsIntegral ℂ (Ideal.Quotient.mk (null fin J) (t e)) ∧ IsIntegral ℂ (Ideal.Quotient.mk (null fin J) (d e)) := by
  have key {a D} (eq : ρ a = D) (i : IsIntegral ℂ (Ideal.Quotient.mk (null fin 1) a)) (m : D ∈ levi k) (quad : ∀ e (i : Fin k) b, Quadratic D (rightF e i.succ.succ (top b))) :
      IsIntegral ℂ (Ideal.Quotient.mk (null fin J) a) := by
    obtain ⟨p, monic, one⟩ := integral_iff.1 i
    subst eq
    exact integral_iff.2 (by simpa only [aeval_algHom_apply] using! Null.exists_monic m quad monic (by rw [aeval_algHom_apply]; exact one) J)
  obtain ⟨a, b⟩ := h.integral_one fin e
  have m := sub_mem (levi_mem (k := k) e).1 (one_mem _)
  have rules e' (i : Fin k) b : Quadratic (tr e) (rightF e' i.succ.succ (top b)) ∧ Quadratic (disc (rightF e)) (rightF e' i.succ.succ (top b)) := by
    obtain rfl | ne := eq_or_ne e e'
    · exact (block_rules (isGL_rightF e) b).2.2 i
    obtain ⟨x, y⟩ := commute_block (rightF_mixed ne · · i.succ.succ (top b))
    exact ⟨quadratic_of_commute x, quadratic_of_commute (((x.sub_left (.one_left _)).mul_left (x.sub_left (.one_left _))).sub_left (y.smul_left _))⟩
  have x := key (h.trace e) a (levi_mem e).1 (rules · · · |>.1)
  have y := key (a := (t e - 1) * (t e - 1) - (4 : ℂ) • d e) (D := disc (rightF e)) (by simp [disc, h.trace, h.det, tr])
    (((a.sub isIntegral_one).mul (a.sub isIntegral_one)).sub (b.smul (4 : ℂ))) (sub_mem (mul_mem m m) (Subalgebra.smul_mem _ (levi_mem e).2 _)) (rules · · · |>.2)
  refine ⟨x, ?_⟩
  rw [show d e = (4⁻¹ : ℂ) • ((t e - 1) * (t e - 1) - ((t e - 1) * (t e - 1) - (4 : ℂ) • d e)) by module]
  exact (((x.sub isIntegral_one).mul (x.sub isIntegral_one)).sub y).smul (4⁻¹ : ℂ)

end FormsAsCovers.Summit.Tempered.Coef
