import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Eigenspace
import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FundamentalDomain

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom continuous_upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {𝔫 : Ideal (𝓞 F)} {v : Place F} {k : GAt v} {φ : Fn F}

theorem mem_localLevel_of_lt (l : absAt v 𝔫 < 1) (h : Forms.Within (absAt v 𝔫) (k.1 - 1)) : k ∈ localLevel v 𝔫 := by
  obtain ⟨⟨a, b⟩, m⟩ := Finite.exists_max fun p : Fin 2 × Fin 2 => ‖(k⁻¹.1 - 1) p.1 p.2‖
  refine ⟨h, fun i j => (m (i, j)).trans (not_lt.1 fun big => ?_)⟩
  have e : (k⁻¹.1 - 1) * (k.1 - 1) + (k.1 - 1) = -(k⁻¹.1 - 1) := by rw [mul_sub, sub_mul, k.inv_mul]; noncomm_ring
  refine ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ((Forms.Within.mul (fun i j => m (i, j)) h a b).trans_lt
    (mul_lt_of_lt_one_right ((absAt_pos ..).trans big) l)) ((h a b).trans_lt big))).ne ?_
  rw [← Matrix.add_apply, e]; exact norm_neg _

theorem conj_mem_localLevel (l : absAt v 𝔫 < 1) (m : k ∈ localLevel v 𝔫) {ϖ : (v.adicCompletion F)ˣ} {a b : v.adicCompletion F}
    (p : ‖ϖ.1‖ ≤ 1) (q : ‖a‖ ≤ 1) (r : ‖b‖ ≤ 1) (e : ‖a - b + k.1 0 1 / ϖ‖ ≤ absAt v 𝔫) :
    (diagonalGL ϖ 1 * upperRightHom b)⁻¹ * (k * (diagonalGL ϖ 1 * upperRightHom a)) ∈ localLevel v 𝔫 := by
  refine mem_localLevel_of_lt l ?_
  rw [show ((diagonalGL ϖ 1 * upperRightHom b)⁻¹ * (k * (diagonalGL ϖ 1 * upperRightHom a))).1 - 1 =
    !![k.1 0 0 - 1 + -b * (ϖ * k.1 1 0), a - b + k.1 0 1 / ϖ + a * (k.1 0 0 - 1) + -b * (a * (ϖ * k.1 1 0) + (k.1 1 1 - 1));
      ϖ * k.1 1 0, a * (ϖ * k.1 1 0) + (k.1 1 1 - 1)] by
    rw [mul_inv_rev, diagonalGL_inv, ← AddChar.map_neg_eq_inv]
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct] <;> grind [ϖ.ne_zero]]
  have add {x y : v.adicCompletion F} (a : ‖x‖ ≤ absAt v 𝔫) (b : ‖y‖ ≤ _) := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
  have mul {x y : v.adicCompletion F} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ absAt v 𝔫) := (norm_mul_le_of_le a b).trans_eq (one_mul _)
  have ⟨A, C, D⟩ : ‖k.1 0 0 - 1‖ ≤ absAt v 𝔫 ∧ ‖ϖ * k.1 1 0‖ ≤ absAt v 𝔫 ∧ ‖k.1 1 1 - 1‖ ≤ absAt v 𝔫 := ⟨m.1 0 0, mul p (by simpa using m.1 1 0), m.1 1 1⟩
  rw [← norm_neg] at r
  simp only [Forms.Within, Fin.forall_fin_two]
  exact ⟨⟨add A (mul r C), add (add e (mul q A)) (mul r (add (mul q C) D))⟩, C, add (mul q C) D⟩

theorem Eigen.sum_local (e : Eigen f 𝔫 φ) (d : v.asIdeal ∣ 𝔫) {ι : Type} [Fintype ι] (A : ι → GAt v)
    (h : ∀ k ∈ localLevel v 𝔫, ∃ σ : ι ≃ ι, ∀ i, (A (σ i))⁻¹ * (k * A i) ∈ localLevel v 𝔫) : Eigen f 𝔫 (∑ i, rightBy (localGL v (A i)) φ) where
  left := by simp [mul_assoc, e.left]
  central := by simp [mul_assoc, e.central, Finset.mul_sum]
  cuspidal g := by
    simp only [constTerm, BoundedContinuousFunction.sum_apply, rightBy_apply, mul_assoc]
    exact (integral_finsetSum _ fun i _ => Tate.integrableOn_domain (φ.continuous.comp' (continuous_upperRightHom.mul_const (g * localGL v (A i))))).trans
      (Finset.sum_eq_zero fun _ _ => e.cuspidal _)
  right g k m := by
    rw [mem_congruence] at m
    obtain ⟨σ, s⟩ := h _ (m.2 v)
    simp only [BoundedContinuousFunction.sum_apply, rightBy_apply]
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [mul_assoc, ← mul_inv_cancel_left (localGL v (A (σ i))) (k * _), ← mul_assoc, e.right]
    exact mem_congruence.2 ⟨by simp [m.1], fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]⟩
  hecke w ϖ n u g := by
    have := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
    have c (g : GA F) (a k) : g * localGL w a * localGL v k = g * localGL v k * localGL w a := by
      rw [mul_assoc, localGL_comm (ev_localGL_ne (by grind) k), mul_assoc]
    have s := e.hecke w ϖ n u
    simp only [← map_one (atFin w), ← localGL_diagonal, ← localGL_upper, finsum_eq_sum_of_fintype] at s ⊢
    simp only [BoundedContinuousFunction.sum_apply, rightBy_apply, c]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]; simp only [s]

attribute [local instance] Fintype.ofFinite in
theorem exists_atkin_operator_preserves_eigen (n : 𝔫 ≠ ⊥) (d : v.asIdeal ∣ 𝔫) {ϖ : (v.adicCompletion F)ˣ} (u : ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (x : ι → v.adicCompletion F), (∀ i, ‖x i‖ ≤ 1) ∧
      ∀ φ, Eigen f 𝔫 φ → Eigen f 𝔫 (∑ i, rightBy (localGL v (diagonalGL ϖ 1 * upperRightHom (x i))) φ) := by
  obtain ⟨c, -, r⟩ := exists_norm_eq_absAt v n
  generalize algebraMap F (v.adicCompletion F) c = c at r
  have z : c ≠ 0 := norm_pos_iff.1 (r ▸ absAt_pos ..)
  have l : absAt v 𝔫 ≤ ‖ϖ.1‖ := by simpa [u] using (absAt_le_pow n (n := 1)).2 (by rwa [pow_one])
  have lt : ‖ϖ.1‖ < 1 := norm_lt_one_iff.2 u.le
  let j (b : 𝓞 F) := algebraMap F (v.adicCompletion F) b
  have int (b) : ‖c / ϖ * j b‖ ≤ 1 := by grw [norm_mul, norm_div, r, l, norm_int_le, div_self_le_one, one_mul]
  refine ⟨𝓞 F ⧸ v.asIdeal, inferInstance, inferInstance, fun b => c / ϖ * j b.out, fun _ => int _, fun φ e => e.sum_local d _ fun k m => ?_⟩
  obtain ⟨a, near⟩ := exists_int_near v (y := k.1 0 1 / c) (by rw [norm_div, r, div_le_one (absAt_pos ..)]; simpa using m.1 0 1) one_pos
  refine ⟨.addRight (Ideal.Quotient.mk _ a), fun b => conj_mem_localLevel (l.trans_lt lt) m lt.le (int _) (int _) ?_⟩
  have := norm_lt_one_iff.1 ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt near
    ((norm_int_lt_iff v (b.out + a - (b + Ideal.Quotient.mk _ a).out)).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by simp)))))
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_mul_le_of_le (le_refl ‖c / ϖ‖) this).trans_eq (by rw [← u, ← r]; simp))
  simp only [j, Equiv.coe_addRight, map_sub, map_add]; field_simp; ring

end Automorphic.Vectors
