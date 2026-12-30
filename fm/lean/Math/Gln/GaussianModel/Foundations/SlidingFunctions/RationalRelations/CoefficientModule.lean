import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.DimensionBound
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Kronecker
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.ExactRelations

namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Filter Topology Set Matrix
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {M : Coefs ℓ}

theorem norm_le_of_fracPow {n} {a : ℤ_[ℓ]} (h : ℓ ^ n * ‖fracPow n a‖ < 1) : ℓ ^ n * ‖a‖ ≤ 1 := by
  have p := hℓ.1.pos
  rw [fracPow_apply, ZMod.toAddCircle_apply, ← mul_one (_ / _), AddCircle.norm_div_natCast, one_mul, Nat.cast_pow, mul_div_cancel₀ _ (by positivity),
    Nat.cast_lt_one, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h
  have := (a.toZModPow n).val_lt
  grw [(a.norm_le_pow_iff_mem_span_pow n).2 (PadicInt.ker_toZModPow (p := ℓ) n ▸ (ZMod.val_eq_zero (a.toZModPow n)).1 (by omega))]
  simp [p.ne']

theorem Free.independent {o : Fin M.s → Orbit M} (f : Free o) {b} {a : _ → ℤ} (h : ∀ x, ∃ j, (vecCons b o j).form ⬝ᵥ x ≠ a j) :
    LinearIndependent ℤ_[ℓ] fun j => (Fin.snoc (M.form (vecCons b o j).i (vecCons b o j).σ) (a j) : _ → ℤ_[ℓ]) := by
  let A : Matrix _ _ ℤ_[ℓ] := of fun j => Fin.snoc (M.form (vecCons b o j).i (vecCons b o j).σ) (a j)
  refine linearIndependent_rows_of_det_ne_zero (A := A) fun e => ?_
  obtain ⟨v, n, z⟩ := exists_mulVec_eq_zero_iff.2 ((PadicInt.Coe.ringHom.map_det A).symm.trans (by rw [e, map_zero]))
  replace z (j) : (vecCons b o j).form ⬝ᵥ Fin.init v = -(a j * v (.last _)) := by
    simpa [mulVec, dotProduct, Fin.sum_univ_castSucc, A, eq_neg_iff_add_eq_zero, Orbit.form, Fin.init] using! congrFun z j
  by_cases l : v (.last _) = 0
  · exact n (funext (Fin.lastCases l (congrFun (f.bijective.1 (a₁ := Fin.init v) (a₂ := 0) (funext fun j => by simpa [l] using z j.succ)))))
  · simpa [z, field] using h (-(v (.last _))⁻¹ • Fin.init v)

variable {L : Lin} [World L] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) (c : Lead R)
  [Averaging L] (B : Frame M) [Box T c B] {x : Fin M.s → ℤ_[ℓ]} {α β : ℂ}
include B

theorem exists_relation (cl : ∀ i σ, ∀ᶠ g in 𝓝 1, M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x) (β1 : ‖β‖ ≤ 1)
    (slides : ∀ u : ℂ, T.Slide c M fun _ ζ => (u * (β * (α * Z.pos ζ).exp)).re) {o : Fin (M.s + 1) → Orbit M} {a : _ → ℤ}
    (inj : Function.Injective fun j => (o j).p) (ind : LinearIndependent ℤ_[ℓ] fun j => (Fin.snoc (M.form (o j).i (o j).σ) (a j) : _ → ℤ_[ℓ]))
    {K : ℝ} (K0 : 0 ≤ K) : ∀ᶠ N : ℕ in atTop, ∃ m : _ → ℤ, (∀ j, |(m j : ℝ)| ≤ (ℓ ^ 6) ^ N) ∧ m ⬝ᵥ a ≠ 0 ∧
      K ^ N * ‖∑ j, m j * (M.form (o j).i (o j).σ ⬝ᵥ x)‖ < 1 ∧ K ^ N * ‖∑ j, m j * (β * (o j).pow α)‖ < 1 := by
  have one : (1 : ℝ) < ℓ := mod_cast hℓ.1.one_lt
  have pos := hℓ.1.pos
  have t := tendsto_pow_atTop_atTop_of_one_lt one
  obtain ⟨E, ten, large⟩ := ((eventually_ge_atTop 10).and (t.eventually_gt_atTop (2 * K))).exists
  let w (j) := β * (o j).pow α
  filter_upwards [not_coordinate T c B cl β1 slides inj ind ten (le_self_pow₀ one.le (n := 4 * M.s + 7) (by simp)), eventually_ne_atTop 0,
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_pow_atTop_atTop_of_one_lt hℓ.1.one_lt)).eventually (kronecker (Option (Fin 2)) (Fin (M.s + 1))),
    t.eventually_ge_atTop (2 * ∑ j, ‖w j‖), t.eventually_ge_atTop 2] with N ⟨y, far⟩ N0 kron big two
  set X : ℝ := ℓ ^ (E * N) with hX
  have X0 : 0 < X := by positivity
  have below {i} (l : i ≤ 10) : ((ℓ : ℝ) ^ N) ^ i ≤ X := by rw [← pow_mul']; exact pow_le_pow_right₀ one.le (by gcongr; omega)
  have X2 : 2 ≤ X := two.trans (by simpa using @below 1)
  have small {r : ℝ} (l : X * r ≤ 2) : K ^ N * r < 1 := by
    have : 2 * K ^ N < X := by grw [le_self_pow₀ (one_le_two (α := ℝ)) N0, ← mul_pow, hX, pow_mul]; gcongr
    nlinarith only [this, l, X0, pow_nonneg K0 N]
  by_contra no
  let e : Fin 2 → ℂ := ![1, .I]
  have e1 (i) : ‖e i‖ = 1 := by fin_cases i <;> simp [e]
  have ⟨q, le, near⟩ := kron (fun i j => i.elim (fracPow (E * N) (M.form (o j).i (o j).σ ⬝ᵥ x)) fun i => ↑((e i * w j).re / X))
    (a · • y.toAddCircle) ((ℓ ^ (E * N)) ^ 2) (by positivity) fun m le near => by
      replace le (j) : |(m j : ℝ)| ≤ (ℓ ^ 6) ^ N := mod_cast (le j).trans_eq (show _ = ((ℓ : ℤ) ^ 6) ^ N by simp; ring)
      simp only [Nat.cast_pow, ← hX] at near
      suffices m ⬝ᵥ a = 0 by simp only [smul_smul, ← Finset.sum_smul]; exact smul_eq_zero_of_left this _
      refine by_contra fun n => no ⟨m, le, n, small ((norm_le_of_fracPow ?_).trans one_le_two), small ?_⟩
      · simp only [map_sum, ← zsmul_eq_mul, map_zsmul]
        exact (mul_le_mul_of_nonneg_right (le_self_pow₀ (a := X) (by linarith) two_ne_zero) (norm_nonneg _)).trans_lt (near none)
      have b : 2 * ‖∑ j, m j * w j‖ ≤ X := by
        grw [norm_sum_le_of_le (n := fun j => (ℓ ^ 6) ^ N * ‖w j‖) _ fun j _ => by grw [norm_mul, Complex.norm_intCast, le], ← Finset.mul_sum,
          mul_left_comm, big, ← @below 7 (by simp)]
        exact le_of_eq (by ring)
      have (i : Fin 2) : X * |(e i * ∑ j, m j * w j).re| < 1 := by
        have := near i
        simp only [Option.elim, ← AddCircle.coe_zsmul, ← QuotientAddGroup.mk_sum] at this
        rw [show ∑ j, m j • ((e i * w j).re / X) = (e i * ∑ j, m j * w j).re / X by
          rw [Finset.mul_sum, Complex.re_sum, Finset.sum_div]; congr with j; simp; ring, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2] at this
        · rw [abs_div, abs_of_pos X0] at this; exact lt_of_eq_of_lt (by field_simp) this
        · grw [abs_div, abs_of_pos X0, div_le_iff₀ X0, Complex.abs_re_le_norm, norm_mul, e1, abs_one]; linarith
      grw [Complex.norm_le_abs_re_add_abs_im, mul_add, ← one_add_one_eq_two]
      exact add_le_add (by simpa only [e, cons_val_zero, one_mul] using (this 0).le)
        (by simpa only [e, cons_val_one, cons_val_zero, Complex.I_mul_re, abs_neg] using (this 1).le)
  replace le (i) : |(q i : ℝ)| ≤ X ^ 2 * (X * X ^ (4 * (M.s + 1))) := by
    refine le_trans (b := X ^ 2 * (2 * ((ℓ ^ N) ^ 2) ^ (4 * (M.s + 1)))) ?_ (by gcongr; exact below (by simp))
    simpa using (Int.cast_le (R := ℝ)).2 (le i)
  obtain ⟨j, far⟩ := far (q none) ((∑ i : Fin 2, q i * e i) / X) <| by
    grw [norm_div, Complex.norm_of_nonneg X0.le, norm_sum_le]
    simp only [norm_mul, e1, mul_one, Complex.norm_intCast, Fin.sum_univ_two]
    grw [le, le, ← two_mul, X2, pow_right_comm (ℓ : ℝ) (_ + 7), ← hX]
    exact le_of_eq (by field_simp; ring)
  refine ((inv_lt_iff_one_lt_mul₀' (by positivity)).1 far).not_ge (le_of_eq_of_le ?_ (near j))
  simp only [Function.comp, Nat.cast_pow, Fintype.sum_option, Option.elim, ← AddCircle.coe_zsmul, ← QuotientAddGroup.mk_sum]
  rw [add_comm, div_mul_eq_mul_div, Complex.div_ofReal_re, Finset.sum_mul, Complex.re_sum, Finset.sum_div]
  congr 5 with i; simp [w]; ring

variable [Systems.Densities]

include T c in
theorem rational_class (cl : ∀ i σ, ∀ᶠ g in 𝓝 1, M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x)
    (alg : ∀ o : Orbit M, IsAlgebraic ℚ (fn M o.i (x ·) o.σ)) (φ : ℚ_[ℓ] →+ ℚ) : ∃ y, ∀ o : Orbit M, fn M o.i y o.σ = φ (fn M o.i (x ·) o.σ) :=
  Nearly.linear (fun _ _ _ f off h _ K => (exists_relation T c B (α := 0) (β := 0) cl (by simp) (fun _ => by simp only [zero_mul, mul_zero]; exact (T.sliding c M).zero_mem)
    (f.cons_primes off) (f.independent h) K).mono fun _ ⟨m, l, n, s, _⟩ => ⟨m, l, n, by simpa [fn_coe, PadicInt.norm_def, PadicInt.coe_sum] using s⟩)
      normalised_padic alg φ

theorem rational_pow (re : T.Slide c M fun _ ζ => (α * Z.pos ζ).exp.re) (im : T.Slide c M fun _ ζ => (α * Z.pos ζ).exp.im) :
    (∀ o : Orbit M, IsAlgebraic ℚ (o.pow α)) ∧ ∀ φ : ℂ →+ ℚ, ∃ y, ∀ o : Orbit M, fn M o.i y o.σ = φ (o.pow α) :=
  have h : Nearly fun o : Orbit M => o.pow α := fun _ _ _ f off h _ K => (exists_relation T c B (x := 0) (α := α) (β := 1) (by simp) (by simp)
    (fun u => by simp only [one_mul]; exact sub_mem ((T.sliding c M).smul_mem u.re re) ((T.sliding c M).smul_mem u.im im))
    (f.cons_primes off) (f.independent h) K).mono fun _ ⟨m, l, n, _, s⟩ => ⟨m, l, n, by simpa using s⟩
  ⟨h.isAlgebraic, h.linear normalised_complex h.isAlgebraic⟩

end GaussianFoundations.SlidingFunctions.Relations
