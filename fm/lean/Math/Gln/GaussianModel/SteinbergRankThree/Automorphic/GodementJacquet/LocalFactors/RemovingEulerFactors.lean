import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.PhragmenLindelof
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.LocalCharacters

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Factors

open NumberField GaussianFoundations.Ideles Filter Topology Finset ComplexConjugate Standard.Types Twists
open Complex (I exp)

variable [Datum] {S : Finset (Place E)} {α : Place E → Fin 3 → ℂ} {v : Place E}

theorem log_conductor (n : v ∉ S) (χ) :
    Real.log (conductor S χ) = Real.log (conductor (S.cons v n) χ) + depth v ((Local.prime v).comp χ) * Real.log (pnorm v) := by
  classical
  obtain ⟨P, r, p, h⟩ := exists_level (χ.comp ⟨QuotientGroup.mk' _, continuous_quot_mk⟩)
  have z (w) (m : w ∉ P) : depth w ((Local.prime w).comp χ) = 0 := Nat.le_zero.1 <| depth_le.2 fun u e _ => (comp_prime χ u).trans <|
    h _ (by simp) (fun x => by obtain rfl | n := eq_or_ne x w <;> simp [fin_ne, *]) fun x k => by simpa [fin_ne (ne_of_mem_of_not_mem k m)]
  have e (S) : Real.log (conductor S χ) = ∑ w ∈ insert v P, if w ∈ S then 0 else depth w ((Local.prime w).comp χ) * Real.log (pnorm w) := by
    rw [conductor, finprod_eq_prod_of_mulSupport_subset (s := insert v P) _ fun w n => mem_insert_of_mem (by_contra fun m => n (by simp [z w m])),
      Nat.cast_prod, Real.log_prod fun w _ => by split <;> simp [Nat.ne_zero_of_lt (one_lt_pnorm w)]]
    exact sum_congr rfl fun w _ => by split <;> simp
  rw [← sub_eq_iff_eq_add', e, e, ← sum_sub_distrib, sum_eq_single_of_mem v (by simp) (by simp +contextual)]
  simp [n]

theorem cons (F : Factors S α) (h : Small S α) (n : v ∉ S) : Nonempty (Factors (S.cons v n) α) := by
  classical
  have q : (pnorm v : ℂ) ≠ 0 := mod_cast (pnorm_pos v).ne'
  let z (θ : Char (v.adicCompletion E)) : ℂ := if depth v θ = 0 then θ (ϖ v) else 0
  let P (θ) (s : ℂ) := ∏ i, (1 - α v i * (z θ * (pnorm v : ℂ) ^ (-s)))
  let δ (θ) := P θ (-5) / conj (P θ 6) * (θ (ϖ v) : ℂ) ^ (3 * depth v θ)
  have val (χ) : z ((Local.prime v).comp χ) = value χ v := by rw [value, ← comp_ϖ]
  have d (θ) : Differentiable ℂ (P θ) := by unfold P; fun_prop (disch := exact .inl q)
  have le (θ) (s : ℂ) (i) : ‖α v i * (z θ * (pnorm v : ℂ) ^ (-s))‖ ≤ (pnorm v : ℝ) ^ (3 - s.re) := by
    grw [norm_mul, norm_mul, h v n i, show ‖z θ‖ ≤ 1 by unfold z; split <;> simp, Complex.norm_natCast_cpow_of_pos (mod_cast pnorm_pos v)]
    simp [sub_eq_add_neg, Real.rpow_add (pnorm_pos v)]
  have ne (θ) {s : ℂ} (l : 5 < s.re) : P θ s ≠ 0 := prod_ne_zero_iff.2 fun i _ =>
    (isUnit_one_sub_of_norm_lt_one ((le θ s i).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_pnorm' v) (by linarith)))).ne_zero
  have tw (θ) (t : ℝ) : δ (twist θ t) = P θ (-5 + t * I) / conj (P θ (6 + t * I)) *
      ((θ (ϖ v) : ℂ) ^ (3 * depth v θ) / exp (3 * (depth v θ * Real.log (pnorm v) : ℝ) * t * I)) := by
    have (s : ℂ) : z (twist θ t) * (pnorm v : ℂ) ^ (-s) = z θ * (pnorm v : ℂ) ^ (-(s + t * I)) := by
      simp only [z, depth_twist, twist_ϖ, ite_mul, zero_mul, Complex.cpow_def_of_ne_zero q, Circle.coe_mul, Circle.coe_exp, mul_assoc, ← Complex.exp_add]
      push_cast; ring_nf
    simp only [δ, P, this, depth_twist, twist_ϖ, Circle.coe_mul, Circle.coe_exp, mul_pow, ← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg]
    congr 3; push_cast; ring
  have up {p} (m : p ∈ placesWithInfinite S) : Function.update F.γ (.inl v) δ p = F.γ p := Function.update_of_ne (ne_of_mem_of_not_mem m (by simpa [placesWithInfinite])) ..
  refine ⟨{
    L χ s := F.L χ s * P ((Local.prime v).comp χ) s
    entire χ := (F.entire χ).mul (d _)
    hasProd χ s l := ?_
    damped χ R x := ?_
    d := F.d
    γ := Function.update F.γ (.inl v) δ
    continuous p θ := ?_
    product χ := ?_
    deep w m := ?_
    real w := by rw [up (by simp [placesWithInfinite])]; exact F.real w }⟩
  · refine ((hasProd_subtype_iff_of_mulSupport_subset (s := {w | w ∉ S.cons v n}) fun w k m => k ?_).2
      ((F.hasProd_cut χ l).mul (hasProd_ite_eq v (P ((Local.prime v).comp χ) s)))).congr_fun fun ⟨w, m⟩ => ?_
    · obtain rfl | m := mem_cons.1 m
      · simpa [cut, n, P, val] using inv_mul_cancel₀ (ne ((Local.prime w).comp χ) l)
      · simp [cut, m, ne_of_mem_of_not_mem m n]
    · have m := not_or.1 (mt mem_cons.2 m); simp [cut, m, mul_assoc]
  · obtain ⟨m, a, e, C, k⟩ := F.damped χ R x
    refine ⟨m, a, e, |C| * ∏ _ : Fin 3, (1 + (pnorm v : ℝ) ^ (3 + R)), fun s l => ⟨(k s l).1, ?_⟩⟩
    grw [← mul_assoc, norm_mul, (k s l).2.trans (le_abs_self C), norm_prod]; gcongr with i
    grw [norm_sub_le, norm_one, le]; gcongr
    exacts [(one_lt_pnorm' v).le, by linarith [neg_abs_le s.re]]
  · obtain rfl | m := eq_or_ne p (.inl v)
    · rw [Function.update_self]
      have := (d θ).continuous
      exact .congr (.fun_mul (.div₀ (by fun_prop) (by fun_prop) fun t => (map_ne_zero _).2 (ne θ (by norm_num)))
        (by fun_prop (disch := simp))) fun t => (tw θ t).symm
    · rw [Function.update_of_ne m]; exact F.continuous p θ
  · obtain ⟨c, k⟩ := F.product χ
    refine ⟨c / ((Local.prime v).comp χ (ϖ v) : ℂ) ^ (3 * depth v ((Local.prime v).comp χ)), fun t => ?_⟩
    rw [show placesWithInfinite (S.cons v n) = insert (.inl v) (placesWithInfinite S) by ext (_ | _) <;> simp [placesWithInfinite], prod_insert (by simpa [placesWithInfinite]), Function.update_self,
      prod_congr rfl fun p m => congrFun (up m) _, mul_left_comm, div_mul_eq_mul_div, ← k]
    refine .trans ?_ (congrArg (· * _) (tw ((Local.prime v).comp χ) t).symm)
    simp only [ratio, log_conductor n χ, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add, map_mul]
    field_simp [Circle.coe_ne_zero]
  · obtain rfl | m := mem_cons.1 m
    · refine ⟨1, fun θ l => ⟨depth w θ * Real.log (pnorm w), by simp, fun t => ?_⟩⟩
      rw [Function.update_self]
      exact (tw θ t).trans (by simp [δ, P, z, Nat.one_le_iff_ne_zero.1 l, Complex.exp_neg, div_eq_mul_inv])
    · rw [up (by simpa [placesWithInfinite])]; exact F.deep w m

theorem enlarge (F : Factors S α) (h : Small S α) {S'} (l : S ⊆ S') : Nonempty (Factors S' α) := by
  classical
  rw [← union_eq_left.2 l]; clear l
  induction S' using Finset.induction with
  | empty => exact ⟨by simpa⟩
  | insert v P _ ih =>
    by_cases m : v ∈ P ∪ S
    · rwa [insert_union, insert_eq_of_mem m]
    · simpa using ih.some.cons (fun w n => h w (n <| mem_union_right _ ·)) m

end SteinbergRankThree.Analysis.Standard.Factors
