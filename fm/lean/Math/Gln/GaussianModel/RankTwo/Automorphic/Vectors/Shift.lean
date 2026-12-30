import Gln.GaussianModel.RankTwo.Automorphic.Vectors.RadialDerivative

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Polynomial hiding map map_mul map_add map_one map_pow map_sub map_sum map_smul map_neg map_zero
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical NNReal
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} (R : Space f) {H : Fn F} {Ω : Set (GA F)} {ν : Idele F →* ℝ≥0}

def dominated (Ω : Set (GA F)) (ν : Idele F →* ℝ≥0) : Ideal (Fn F) where
  carrier := {H | ∃ K : ℝ≥0, ∀ k ∈ Ω, ∀ y, ‖H (diagonalGL y 1 * k)‖ ≤ K * ν y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨K, p⟩ ⟨L, q⟩ => ⟨K + L, fun k m y => (norm_add_le_of_le (p k m y) (q k m y)).trans_eq (add_mul ..).symm⟩
  smul_mem' G _ := fun ⟨K, p⟩ => ⟨‖G‖₊ * K, fun k m y => (norm_mul_le_of_le (G.norm_coe_le_norm _) (p k m y)).trans_eq (mul_assoc ..).symm⟩

theorem leftBy_dominated (t : Idele F) : H ∈ dominated Ω ν → leftBy (diagonalGL t 1) H ∈ dominated Ω ν := fun ⟨K, p⟩ =>
  ⟨K * ν t, fun k m y => by simpa [← mul_assoc, diagonalGL_mul] using p k m (t * y)⟩

def sizeInf (w : InfinitePlace F) : Idele F →* ℝ≥0 := ⟨⟨fun y => ‖(inf w y).1‖₊, by simp⟩, by simp⟩
def sizeAt (v : Place F) : Idele F →* ℝ≥0 := ⟨⟨fun y => ‖ev v y.1‖₊, by simp⟩, by simp⟩

def Space.Bounds (t : Idele F) (ν : Idele F →* ℝ≥0) : Prop :=
  ∃ p : ℂ[X], p.Monic ∧ ∀ {S φ Ω}, R.Has S φ → IsCompact Ω → aeval (leftBy (diagonalGL t 1)) p (W φ) ∈ dominated Ω ν

theorem Space.bounds_prime (v : Place F) (A : ℕ) : R.Bounds (primeIdele v) (sizeAt v ^ A) := by
  refine ⟨_, monic_mul_leadingCoeff_inv (R.ne v), fun {S φ Ω} m c => ?_⟩
  obtain ⟨r, p, z⟩ := exists_low (m.recur v) c
  generalize e : aeval (leftBy (diagonalGL (primeIdele v) 1)) (R.P v * _) (W φ) = H
  refine ⟨.mk (‖H‖ / r ^ A) (by positivity), fun k m y => show _ ≤ ‖H‖ / r ^ A * ‖ev v y.1‖ ^ A from ?_⟩
  obtain l | l := le_total ‖ev v y.1‖ r
  · rw [show H (diagonalGL y 1 * k) = 0 by simp [← e, z k m y l], norm_zero]; positivity
  · grw [← l, div_mul_cancel₀ _ (by positivity), H.norm_coe_le_norm]

theorem exists_shift_poly {e : mixedSpace F} {c : ℝ → (mixedSpace F)ˣ} (one : c 0 = 1) (d : ∀ t, HasDerivAt (c · |>.1) (c t * e) t)
    (le : ∀ t ≤ 0, ν (archIdele (c t)) ≤ 1) {p : ℂ[X]} (mon : p.Monic) : ∃ q : ℂ[X], q.Monic ∧ ∀ K : ℝ≥0, ∃ L : ℝ≥0, ∀ H : Fn F, Smooth H →
      (∀ y, ‖aeval (der !![e, 0; 0, 0]) p H (diagonalGL y 1)‖ ≤ K * ν y) →
        ∀ y, ‖aeval (leftBy (diagonalGL (archIdele (c (-1))) 1)) q H (diagonalGL y 1)‖ ≤ L * ν y := by
  induction mon using monic_induction with
  | one => exact ⟨1, monic_one, fun K => ⟨K, by simp⟩⟩
  | step r p _ ih =>
  obtain ⟨q, mon, ih⟩ := ih
  refine ⟨(X - C (Complex.exp (-r))) * q, (monic_X_sub_C _).mul mon, fun K => ?_⟩
  obtain ⟨L, ih⟩ := ih K
  refine ⟨.mk (Real.exp ‖r‖ * L) (by positivity), fun H s l y => ?_⟩
  replace ih := ih (der !![e, 0; 0, 0] H - r • H) ((smooth F).sub_mem (smooth_der _ _) ((smooth F).smul_mem r s))
    (by simpa only [mul_comm _ p, map_mul (aeval _), map_sub (aeval _), aeval_X, aeval_C] using! l)
  rw [map_mul]
  have eq (φ : Fn F) := aeval_rightBy (φ := φ) q (diagonalGL (archIdele (c (-1))) 1)
  generalize aeval (leftBy (diagonalGL (archIdele (c (-1))) 1)) q = T at *
  have a (t) : diagonalGL y 1 * archGL (diagonalGL (c t) 1) = diagonalGL (y * archIdele (c t)) 1 := by simp [archGL_diagonal, diagonalGL_mul]
  have b (t) := (s.comp (T.restrictScalars ℝ) fun _ _ => eq ..).hasDerivAt (c := fun t => diagonalGL (c t) 1) (t := t) (X := !![e, 0; 0, 0])
    (by simp [d, hasDerivAt_const]) (diagonalGL y 1)
  simp only [a, s.der_comp (T.restrictScalars ℝ) fun _ _ => eq ..] at b
  have := (convex_Icc (-1 : ℝ) 0).norm_image_sub_le_of_norm_hasDerivWithin_le (C := Real.exp ‖r‖ * (L * ν y)) (x := 0) (y := -1)
    (f' := fun t : ℝ => Complex.exp (-r * (t + 1)) * T (der !![e, 0; 0, 0] H - r • H) (diagonalGL (y * archIdele (c t)) 1))
    (fun t _ => (((((hasDerivAt_id t).ofReal_comp.add_const 1).const_mul (-r)).cexp.mul (b t)).congr_deriv (by simp; ring)).hasDerivWithinAt)
    (fun t m => norm_mul_le_of_le (by
      have : ‖(t + 1 : ℂ)‖ ≤ 1 := by norm_cast; exact abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩
      grw [Complex.norm_exp_le_exp_norm, norm_mul, this]; simp) (by grw [ih, map_mul, le t m.2, mul_one])) (by simp) (by simp)
  simpa [one, diagonalGL_mul, mul_comm y, mul_assoc] using this

theorem Space.bounds_infinite (w : InfinitePlace F) (A : ℕ) : ∃ t, inorm (archIdele t) < 1 ∧ R.Bounds (archIdele t) (sizeInf w ^ A) := by
  obtain ⟨e, he⟩ : ∃ e : mixedSpace F, ∀ σ, embAt σ e = if .mk σ = w then 1 else 0 := by
    let e : mixedSpace F := (fun u => if u = w then 1 else 0, fun u => if u = w then 1 else 0)
    have h (u : InfinitePlace F) : embAt u.embedding e = if u = w then 1 else 0 :=
      u.isReal_or_isComplex.elim (fun h => (embAt_real ⟨u, h⟩ e).trans (by simp [e, apply_ite])) fun h => embAt_complex ⟨u, h⟩ e
    refine ⟨e, fun σ => ?_⟩
    obtain a | a := InfinitePlace.embedding_mk_eq σ
    exacts [by rw [← h, a], by simpa [a, embAt_conjugate] using congr(conj $(h (.mk σ)))]
  let c (t : ℝ) := (NormedSpace.isUnit_exp (t • e)).unit
  have hc (u t) : mixedEmbedding.normAtPlace u (c t).1 = Real.exp (if u = w then t else 0) := by
    rw [← u.mk_embedding, ← norm_embAt, IsUnit.unit_spec, NormedSpace.map_exp _ (embAt _).toLinearMap.continuous_of_finiteDimensional]
    simp [he, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp, apply_ite Complex.re]
  have size (y : Idele F) : ((sizeInf w ^ A) y : ℝ) = mixedEmbedding.normAtPlace w (arch y.1) ^ A := by rw [normAtPlace_arch]; rfl
  have sum : der !![e, 0; 0, 0] = ∑ σ with .mk σ = w, radial σ := by
    rw [der_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [radial, ← (lie σ).map_zero, ← apply_ite]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> split <;> simp [*]
  obtain ⟨p, mon, D, h⟩ := R.exists_radial_sum {σ | .mk σ = w} A
  obtain ⟨q, mon, l⟩ := exists_shift_poly (ν := sizeInf w ^ A) (c := c) (by ext : 1; simp [c]) (hasDerivAt_exp_smul_const e)
    (fun t l => by rw [← NNReal.coe_le_one, size, arch_archIdele, hc]; exact pow_le_one₀ (by positivity) (by simpa)) mon
  refine ⟨c (-1), ?_, q, mon, fun {S φ Ω} m i => ?_⟩
  · simp [inorm_eq, mixedEmbedding.norm_apply, hc, ← Real.exp_nat_mul, ← Real.exp_sum, InfinitePlace.mult_pos]
  choose K b using fun σ => m.smooth.operator_le (D σ).2 i
  refine (l (∑ σ with .mk σ = w, (2 * NNReal.pi) ^ A * K σ)).imp fun L l k i y => ?_
  obtain ⟨T, m⟩ := m.exists_right k
  rw [← rightBy_apply, ← aeval_rightBy, ← W_rightBy]
  refine l _ m.smooth.whittaker (fun y => ?_) y
  have a (Y : Mat F) (n : ℕ) : ∀ {φ}, Smooth φ → (der Y ^ n) (W φ) = W ((der Y ^ n) φ) := by
    induction n with
    | zero => simp
    | succ n ih => intro φ s; simp only [pow_succ, Module.End.mul_apply, s.der_W, ih (smooth_der Y φ)]
  have a (Y : Mat F) : aeval (der Y) p (W (rightBy k φ)) = W (aeval (der Y) p (rightBy k φ)) := by
    simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, a Y _ m.smooth]
  have pow (σ) (n : ℕ) {φ} (m : R.Has T φ) : ‖W ((lieE σ ^ n) φ) (diagonalGL y 1)‖ ≤ (2 * Real.pi * ‖embAt σ (arch y.1)‖) ^ n * ‖φ‖ := by
    induction n with
    | zero => simpa using W_le φ _
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, (m.operator (D := lieE σ ^ n) (pow_mem (lie_mem_operators _ _) n)).whittaker_lieE]
      grw [norm_mul, ih]; simp [pow_succ', mul_assoc, abs_of_pos Real.pi_pos]
  rw [a, sum, h _ _ m, map_sum, BoundedContinuousFunction.sum_apply, NNReal.coe_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun σ j => ?_
  grw [pow σ A (m.operator (D σ).2), b σ k i, norm_embAt, (Finset.mem_filter.1 j).2, size]
  apply le_of_eq; push_cast [NNReal.coe_real_pi]; ring

end Automorphic.Vectors
