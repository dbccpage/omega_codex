import Gln.GaussianModel.MaassForms.Variety.Degree.Block

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory
noncomputable section

namespace Degree
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D E v w s Λ : ℝ}

structure Spread (μ : Measure ℝ) (D v : ℝ) : Prop where
  first : Integrable (fun x => x - D) μ
  second : Integrable (fun x => (x - D) ^ 2) μ
  mean : ∫ x, x - D ∂μ = 0
  var : ∫ x, (x - D) ^ 2 ∂μ ≤ v * μ.real .univ

theorem Spread.conv (a : Spread μ D v) (b : Spread ν E w) : Spread (μ ∗ ν) (D + E) (v + w) := by
  have e (x y : ℝ) : (x + y - (D + E)) ^ 2 = (x - D) ^ 2 + (y - E) ^ 2 + 2 * ((x - D) * (y - E)) := by ring
  have i := (a.second.comp_fst ν).add (b.second.comp_snd μ)
  have j := (a.first.mul_prod b.first).const_mul 2
  constructor
  · rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, add_sub_add_comm]
    exact (a.first.comp_fst ν).add (b.first.comp_snd μ)
  · rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, e]
    exact i.add j
  · rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
    simp only [add_sub_add_comm]
    rw [integral_add (a.first.comp_fst ν) (b.first.comp_snd μ), integral_fun_fst (· - D), integral_fun_snd (· - E), a.mean, b.mean]; simp
  · have m : (μ ∗ ν).real .univ = μ.real .univ * ν.real .univ := by
      rw [Measure.conv, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, ← Set.univ_prod_univ, measureReal_prod_prod]
    rw [m, Measure.conv, integral_map (by fun_prop) (by fun_prop)]
    simp only [e]
    rw [integral_add (by exact i) j, integral_add (a.second.comp_fst ν) (b.second.comp_snd μ), integral_fun_fst fun x => (x - D) ^ 2,
      integral_fun_snd fun x => (x - E) ^ 2, integral_const_mul, integral_prod_mul (· - D) (· - E), a.mean, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left a.var (measureReal_nonneg (μ := ν) (s := .univ)),
      mul_le_mul_of_nonneg_left b.var (measureReal_nonneg (μ := μ) (s := .univ))]

theorem Spread.integral_abs (a : Spread μ D v) (p : 0 < s) (l : v ≤ s ^ 2) : ∫ x, |x - D| ∂μ ≤ s * μ.real .univ := by
  have : ∫ x, 2 * s * |x - D| ∂μ ≤ ∫ x, (x - D) ^ 2 + s ^ 2 ∂μ :=
    integral_mono (a.first.abs.const_mul _) (a.second.add (integrable_const _)) fun x => by nlinarith [sq_abs (x - D), sq_nonneg (|x - D| - s)]
  rw [integral_const_mul, integral_add a.second (integrable_const _), integral_const, smul_eq_mul] at this
  exact le_of_mul_le_mul_left (by linarith [a.var, mul_le_mul_of_nonneg_right l (measureReal_nonneg (μ := μ) (s := .univ))]) p

theorem exists_spread (l : 0 ≤ Λ) (a : ∀ᵐ x ∂μ, 0 ≤ x) (b : ∀ᵐ x ∂μ, x ≤ Λ) :
    ∃ D, 0 ≤ D ∧ D ≤ Λ ∧ ∫ x, x ∂μ = D * μ.real .univ ∧ Spread μ D (Λ * D) := by
  obtain rfl | z := eq_zero_or_neZero μ
  · exact ⟨0, le_rfl, l, by simp, by constructor <;> simp⟩
  have p : 0 < μ.real .univ := measureReal_univ_pos
  have m : MemLp (fun x => x) 2 μ := memLp_of_bounded (a.and b) (by fun_prop) 2
  have i := m.integrable one_le_two
  obtain ⟨D, e⟩ : ∃ D, ∫ x, x ∂μ = D * μ.real .univ := ⟨_, (div_mul_cancel₀ _ p.ne').symm⟩
  have j : Integrable (fun x => (x - D) ^ 2) μ := (m.sub (memLp_const D)).integrable_sq
  refine ⟨D, nonneg_of_mul_nonneg_left (e ▸ integral_nonneg_of_ae a) p, le_of_mul_le_mul_right ?_ p, e, i.sub (integrable_const _), j, ?_, ?_⟩
  · simpa [e, mul_comm] using integral_mono_ae i (integrable_const Λ) b
  · simp [integral_sub i (integrable_const D), e, mul_comm]
  · refine (integral_mono_ae (g := fun x => (Λ - 2 * D) * x + 2 * D ^ 2) j ((i.const_mul _).add (integrable_const _)) ?_).trans_eq ?_
    · filter_upwards [a, b] with x a b; nlinarith [sq_nonneg D]
    · rw [integral_add (i.const_mul _) (integrable_const _), integral_const_mul, e, integral_const, smul_eq_mul]; ring

theorem one_add_pow_le {η : ℝ} (p : 0 ≤ η) {m : ℕ} (l : 2 * m * η ≤ 1) : (1 + η) ^ m ≤ 1 + 2 * m * η := by
  induction m with
  | zero => simp
  | succ m h => push_cast at l ⊢; rw [pow_succ]; have := h (by linarith); nlinarith

end Degree

namespace Height
open Degree
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {X : Sys Ω} {Λ D t η v s δ : ℝ} {μ : Measure ℝ}

theorem HasLaw.pow (x : h.HasLaw X t η μ) (s : Spread μ D v) (m : ℕ) : ∃ ν, h.HasLaw (X ^ m) t ((1 + η) ^ m - 1) ν ∧ Spread ν (m * D) (m * v) := by
  induction m with
  | zero => exact ⟨_, by simpa using h.hasLaw_one t, integrable_dirac (by simp), integrable_dirac (by simp), by simp, by simp⟩
  | succ m i =>
    obtain ⟨ν, y, r⟩ := i
    have := x.finite; have := y.finite
    exact ⟨_, pow_succ X m ▸ (y.mul x).mono le_rfl (le_of_eq (by ring)), by simpa [add_mul] using r.conv s⟩

theorem even_pow (x : X.Over k F) (l : 0 < Λ) (hi : h.tilt X Λ ≤ D + δ) (lo : D - δ ≤ h.tilt X (Λ / 2)) {m : ℕ} (e : η ≤ 1) (small : 8 * m * δ ≤ Λ * η)
    (ls : Λ ≤ s) (var : m * (Λ * (D + 9 * δ)) ≤ s ^ 2) : h.Even (X ^ m) (m * D) (5 * s) η := by
  obtain ⟨θ, μ, y, b, mean, err⟩ := h.exists_hasLaw x l.le
  have := y.finite
  obtain ⟨M, p, le, i, sp⟩ := exists_spread l.le y.nonneg b
  obtain ⟨ν, z, sp⟩ := y.pow sp m
  have := z.finite
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have s0 := l.trans_le ls
  have mono := h.tilt_mono X (half_pos l).le (half_le_self l.le)
  have near : |M - D| ≤ 9 * δ := by
    have ⟨a, b⟩ := abs_le.1 y.mass
    have a : M - M * θ ≤ h.tilt X Λ - Λ * θ := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left a p]) x.pos
    have b : h.tilt X Λ - Λ * θ ≤ M + M * θ := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left b p]) x.pos
    have := mul_le_mul_of_nonneg_right le y.error_nonneg
    rw [abs_le]; constructor <;> linarith
  have w : 2 * m * θ ≤ η := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left (show Λ * θ ≤ 4 * δ by linarith) m0]) l
  have z := z.mono le_rfl (η' := η) (by linarith [one_add_pow_le y.error_nonneg (w.trans e)])
  have b : h.Block (X ^ m) (m * M) (s * (1 + η)) Λ η := ⟨ν, z, (sp.integral_abs s0 (le_trans (by gcongr; linarith [le_of_abs_le near]) var)).trans
    (by linarith [mul_le_mul_of_nonneg_left z.mass_le s0.le])⟩
  refine (b.shift _).even ?_ (by linarith) le_rfl
  have : |m * M - m * D| ≤ 9 / 8 * s := by
    rw [← mul_sub, abs_mul, abs_of_nonneg m0]; linarith [mul_le_mul_of_nonneg_left near m0, mul_le_mul_of_nonneg_left e l.le]
  nlinarith [z.error_nonneg]

end Height
end
end Maass
