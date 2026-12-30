import Gln.GaussianModel.MaassForms.Automorphic.Decay.PeriodicMean
import Gln.GaussianModel.MaassForms.Automorphic.Decay.HorocyclePeriod

noncomputable section
namespace Maass.Automorphic.Decay
open Adelic Filter Topology MeasureTheory Set Function
open scoped MatrixGroups
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {φ : G ℓ → ℝ}

def mean (φ : G ℓ → ℝ) (v : H ℓ) (g : G ℓ) (γ : RationalGLUnitDet ℓ) : ℝ := Classical.epsilon (HasMean (horo φ v g γ))

def weyl : SL(2, ℚ) := ⟨!![0, -1; 1, 0], by simp⟩

variable (ℓ) in
def climb (n : ℕ) : SL(2, ℚ) := ⟨!![((ℓ : ℚ) ^ n)⁻¹, 0; 0, (ℓ : ℚ) ^ n], by simp [NeZero.ne]⟩

section
variable (h : Smooth φ) {v : H ℓ} {g : G ℓ} {γ δ : RationalGLUnitDet ℓ}

theorem mean_mul (m : rat δ ∈ Γe ℓ) : mean φ v g (γ * δ) = mean φ v g γ := by simp only [mean, horo_mul m]

theorem two_cusps (γ : RationalGLUnitDet ℓ) : ∃ δ, rat δ ∈ Γe ℓ ∧ ((γ * δ).1 1 0 = 0 ∨ (γ * δ * slToRationalGL weyl⁻¹).1 1 0 = 0) := by
  obtain l | l := lt_or_ge ‖(γ.1 1 0 : ℚ_[ℓ])‖ ‖(γ.1 1 1 : ℚ_[ℓ])‖
  · have p := (norm_nonneg _).trans_lt l
    have z : γ.1 1 1 ≠ 0 := by simpa using p
    rw [← div_lt_one p] at l
    exact ⟨slToRationalGL (lower (-(γ.1 1 0 / γ.1 1 1))), rat_mem_edge (by simp [l.le]) (by simpa), .inl (by simp [Matrix.mul_apply, mul_div_cancel₀ _ z])⟩
  by_cases z : γ.1 1 0 = 0
  · exact ⟨1, by simp, .inl (by simpa)⟩
  exact ⟨slToRationalGL (upper (-(γ.1 1 1 / γ.1 1 0))), rat_mem_edge (by simp [div_le_one_of_le₀ l]) (by simp),
    .inr (by simp [-map_inv, show weyl 1 1 = 0 from rfl, Matrix.adjugate_fin_two, Matrix.mul_apply, mul_div_cancel₀ _ z])⟩

include h

theorem hasMean_horo (v g γ) : HasMean (horo φ v g γ) (mean φ v g γ) := by
  obtain ⟨T, z, p⟩ := horo_periodic h isCompact_singleton γ
  exact Classical.epsilon_spec ⟨_, hasMean_of_periodic (T := T) (continuous_horo h) (by simpa using p g rfl 1 v) (by positivity)⟩

theorem mean_triangular (z : δ.1 1 0 = 0) : mean φ v g (δ * γ) = mean φ v (g * rat δ) γ := by
  obtain ⟨a, z, e⟩ := horo_triangular (φ := φ) (v := v) (g := g) (γ := γ) z
  exact (hasMean_horo h ..).unique ((hasMean_horo h ..).comp z 0) (by simpa)

theorem mean_upper (q : ℚ) : mean φ v g (slToRationalGL (upper q) * γ) = mean φ v g γ := by
  have t : Tendsto (fun z : ℚ_[ℓ] => q - z) (𝓝 q) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨r, a, b⟩ := denseRange_rat_finite.mem_nhds
    (prod_mem_nhds (horo_shift h (isCompact_singleton (x := g))) (t.eventually (horo_small γ)))
  refine (hasMean_horo h ..).unique ((hasMean_horo h ..).comp one_ne_zero r) fun x => ?_
  have e := a r rfl g rfl 1 v (slToRationalGL (upper (q - r)) * γ) x
  rw [b _ (by simp), ← mul_assoc, ← map_mul, ← upper_add] at e
  simpa using e

theorem sum_mean (v g odd) : ∑ i, mean φ v g (slToRationalGL (adjacentEdgeMatrix ℓ odd i)) = 0 :=
  (HasMean.sum (fun _ => hasMean_horo h ..) _).unique .zero fun _ => sum_value h.continuous h.compact ..

theorem mean_even (v g) : mean φ v g 1 + ℓ * mean φ v g (slToRationalGL weyl) = 0 := by
  have w : adjacentEdgeMatrix ℓ false none = weyl := Subtype.ext (by simp [adjacentEdgeMatrix, weyl])
  have e (j : Fin ℓ) : mean φ v g (slToRationalGL (adjacentEdgeMatrix ℓ false j)) =
      mean φ v g (slToRationalGL weyl) + if j = 0 then mean φ v g 1 - mean φ v g (slToRationalGL weyl) else 0 := by
    split_ifs with z
    · simp [z, adjacentEdgeMatrix]
    have n : ‖(j : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime (by simpa) j.2 Fact.out)
    obtain ⟨b, e⟩ : ∃ b : SL(2, ℚ), b.1 = !![(j : ℚ), 1; 0, (j : ℚ)⁻¹] := ⟨⟨_, by simp [z]⟩, rfl⟩
    have k : adjacentEdgeMatrix ℓ false j = upper (j : ℚ)⁻¹ * (weyl * b) := Subtype.ext (by
      simp only [Matrix.SpecialLinearGroup.coe_mul]; simp [adjacentEdgeMatrix, weyl, e, z])
    rw [k, map_mul, mean_upper h, map_mul, mean_mul (rat_mem_edge (by simp [e, n]) (by simp [e])), add_zero]
  have s := sum_mean h v g false
  simp [Fintype.sum_option, e, w, Finset.sum_add_distrib] at s
  linarith

theorem mean_odd (v g) : ℓ * mean φ v g 1 + mean φ v (g * rat (slToRationalGL (climb ℓ 1))) (slToRationalGL weyl) = 0 := by
  have w : adjacentEdgeMatrix ℓ true none = climb ℓ 1 * weyl := Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_mul]; simp [adjacentEdgeMatrix, weyl, climb, NeZero.ne, neg_div])
  have e (j : Fin ℓ) : mean φ v g (slToRationalGL (adjacentEdgeMatrix ℓ true j)) = mean φ v g 1 := by simpa [adjacentEdgeMatrix] using mean_upper h (γ := 1) (j / ℓ)
  have s := sum_mean h v g true
  rw [Fintype.sum_option, w, map_mul, mean_triangular h rfl] at s
  simpa [e, add_comm] using s

theorem mean_climb (v g n) : mean φ v (g * rat (slToRationalGL (climb ℓ n))) 1 = (ℓ ^ n) ^ 2 * mean φ v g 1 := by
  induction n with
  | zero => simp [show climb ℓ 0 = 1 from Subtype.ext (by simp [climb, Matrix.one_fin_two])]
  | succ n k =>
    have e : climb ℓ (n + 1) = climb ℓ n * climb ℓ 1 := Subtype.ext (by
      simp only [Matrix.SpecialLinearGroup.coe_mul]; simp [climb, pow_succ, mul_comm])
    simp only [e, map_mul, ← mul_assoc]
    linear_combination mean_even h v (g * rat (slToRationalGL (climb ℓ n)) * rat (slToRationalGL (climb ℓ 1))) -
      ℓ * mean_odd h v (g * rat (slToRationalGL (climb ℓ n))) + ℓ ^ 2 * k

omit h in
theorem alt_climb (n x) : alt (rat (slToRationalGL (climb ℓ n)) * real (upper x) : G ℓ) = (ℓ ^ n) ^ 2 := by
  have l : (1 : ℝ) ≤ ℓ ^ n := one_le_pow₀ (mod_cast NeZero.pos ℓ)
  have k : Real.exp (Real.log (((ℓ : ℝ) ^ n) ^ 2) / 2) = ℓ ^ n := by
    rw [← Real.log_sqrt (by positivity), Real.sqrt_sq (by positivity), Real.exp_log (by linarith)]
  have e : (climb ℓ n).map (algebraMap ℚ ℝ) = dilation ((ℓ ^ n) ^ 2) := by
    ext i j; simp only [dilation, Real.exp_neg, k]; fin_cases i <;> fin_cases j <;> simp <;> simp [climb]
  have u (p : Away ℓ) : ‖(ℓ : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes p.2.1 Fact.out).2 p.2.2)
  rw [rat_slToRationalGL, (commute_real_fin _ _).eq, mul_assoc, ← map_mul, e]
  refine alt_horocycle (mem_level.2 ⟨_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩) (one_le_pow₀ l) x <;> intro p <;> simp <;> simp [climb, u]

theorem mean_one (v g) : mean φ v g 1 = 0 := by
  have s : Smooth fun u => φ (g * u) := by simpa using h.translate g 1
  obtain ⟨B, b⟩ := s.continuous.bounded_above_of_compact_support s.compact
  obtain ⟨C, -, c⟩ := value_le_sqrt s.compact B
  replace c := c (fun u => φ (g * u)) (fun u => le_indicator_apply (fun _ => b u) fun m =>
    abs_nonpos_iff.2 (image_eq_zero_of_notMem_tsupport m :)) v
  have l : (1 : ℝ) < ℓ := mod_cast Nat.Prime.one_lt Fact.out
  by_contra z
  obtain ⟨n, a⟩ := pow_unbounded_of_one_lt (C * ‖v‖ / |mean φ v g 1|) l
  have k := (hasMean_horo h v (g * rat (slToRationalGL (climb ℓ n))) 1).abs_le (C := C * ‖v‖ * ℓ ^ n) fun x => by
    grw [horo, map_one, mul_one, mul_assoc g, value_mul, c, alt_climb, Real.sqrt_sq (by positivity)]
  rw [mean_climb h, abs_mul, abs_sq] at k
  rw [div_lt_iff₀ (by positivity)] at a
  nlinarith [show (0 : ℝ) < ℓ ^ n by positivity]

theorem mean_eq_zero (v g γ) : mean φ v g γ = 0 := by
  obtain ⟨δ, m, e | e⟩ := two_cusps γ <;> rw [← mean_mul m]
  · rw [← mul_one (γ * δ), mean_triangular h e, mean_one h]
  · rw [← inv_mul_cancel_right (γ * δ) (slToRationalGL weyl), ← map_inv, mean_triangular h e]
    generalize g * _ = g
    simpa [mean_one h, NeZero.ne] using mean_even h v g

end

variable {γ : G ℓ}

theorem exists_period (h : Smooth φ) (g : G ℓ) (m : γ ∈ Γ ℓ) :
    ∃ T : ℕ, 0 < T ∧ ∀ v, Periodic (fun x : ℝ => value φ v (g * real (upper x) * γ : G ℓ)) T := by
  obtain ⟨γ, rfl⟩ := m
  obtain ⟨T, z, p⟩ := horo_periodic h (isCompact_singleton (x := g)) γ
  exact ⟨T, z, by simpa [horo] using p g rfl 1⟩

theorem constant_eq_zero (h : Smooth φ) (v) (g : G ℓ) (m : γ ∈ Γ ℓ) {T : ℝ}
    (p : Periodic (fun x : ℝ => value φ v (g * real (upper x) * γ : G ℓ)) T) :
    ∫ x in 0..T, value φ v (g * real (upper x) * γ : G ℓ) = 0 := by
  obtain ⟨γ, rfl⟩ := m
  obtain rfl | z := eq_or_ne T 0
  · simp
  simpa [mean_eq_zero h, z, horo] using
    (hasMean_of_periodic (f := horo φ v g γ) (continuous_horo h) p z).unique (hasMean_horo h v g γ) fun _ => rfl

end Maass.Automorphic.Decay
