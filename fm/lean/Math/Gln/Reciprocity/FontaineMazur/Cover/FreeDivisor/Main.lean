import Gln.Reciprocity.FontaineMazur.Cover.FreeDivisor.Convolution
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Norm

namespace FontaineMazurTheory.Cover

open Free

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}

theorem HasFreeBumps.exists_freeBy (h : HasFreeBumps G V) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C, ∀ D : Pt K → ℝ, IsBump D → LivesNear 0 R D → NormLE 1 D → FreeBy G V C D := by
  obtain ⟨A, A0, paraboloid⟩ := exists_paraboloid K
  obtain ⟨B, coefficient⟩ := exists_freeBy_coefficient h (R := R + 1 + 1) (by linarith)
  obtain ⟨ψ, testψ, ψ0, -, ψone, ψzero⟩ := exists_window hR
  obtain ⟨χ, test, χ0, χ1, one, zero⟩ := exists_window (R := R + 1) (by linarith)
  obtain ⟨N₂, C₂, n₂, f₂⟩ := exists_freeBy_multiples G V (test.mul_left (contDiff_id.pow 2)) one_pos
  obtain ⟨N₁, C₁, n₁, f₁⟩ := exists_freeBy_multiples G V (test.mul_left contDiff_id) (A := 2 * R + 3) (by linarith)
  obtain ⟨N₀, C₀, n₀, f₀⟩ := exists_freeBy_multiples G V test (A := R + 2 + (R + 1) ^ 2 + 3 * A) (by positivity)
  have null := (n₂.add n₁).add n₀
  obtain ⟨C', cap⟩ := exists_freeBy_base G V (null.smooth.add testψ.isSmooth) (add_nonneg null.nonneg ψ0)
  refine ⟨_, fun D hD near norm u => FreeAt.divide (C := max C' (C₂ + C₁ + C₀ + A * B))
    (.of_touch ((isDivisor_base null.nonneg null.regular.integrable).add hD.isDivisor) fun x => ?_) null hD⟩
  have out : ∀ y : Pt K, R < |y.u| → D y = 0 := fun y h => near.eq_zero (by simpa)
  obtain far | hx := le_total (R + 1) |x.u|
  · refine ⟨_, ⟨continuous_base (null.continuous.add testψ.continuous), (cap u).mono (le_max_left ..), fun y => ?_⟩,
      by simp [ψzero _ far, out x (by linarith)]⟩
    obtain h | h := le_or_gt |y.u| R
    · simpa [ψone _ h] using le_of_abs_le (norm y).1
    · simp [out y h, ψ0]
  obtain ⟨a, ℓ, ha, hℓ, above⟩ := paraboloid D norm x
  obtain ⟨g, cont, free, eq⟩ := coefficient ℓ hℓ
  have bx := abs_le.1 hx
  have ba := abs_le.1 ha
  have bD := abs_le.1 (norm x).1
  have bℓ := abs_le.1 ((abs_entries_le ℓ x.sheet).trans hℓ)
  have bax := abs_le.1 (show |a * x.u| ≤ 1 * (R + 1) by rw [abs_mul]; gcongr)
  have sq := sq_le_sq' bx.1 bx.2
  have sum := (((f₂ 1 abs_one.le).add (f₁ (a - 2 * x.u) (abs_le.2 ⟨by linarith, by linarith⟩))).add
    (f₀ (D x - a * x.u + x.u ^ 2 - A * (2 + ℓ (entries x.sheet))) (abs_le.2 (by
      constructor <;> linarith [sq_nonneg x.u, mul_le_mul_of_nonneg_left bℓ.1 A0.le,
        mul_le_mul_of_nonneg_left bℓ.2 A0.le])))).add (free.smul A0.le)
  refine ⟨_, ⟨?_, (sum u).mono (le_max_right ..), fun y => ?_⟩, ?_⟩
  · have := n₀.continuous; have := n₁.continuous; have := n₂.continuous; have := test.continuous
    fun_prop
  · have g0 := mul_nonneg A0.le ((free 0).isDivisor.apply_nonneg y)
    have e₁ : χ y.u * D y = D y := by
      obtain h | h := le_or_gt |y.u| R
      · rw [one _ (by linarith), one_mul]
      · simp [out y h]
    have e₂ : A * χ y.u * g y = A * χ y.u * (2 + ℓ (entries y.sheet)) := by
      obtain h | h := le_total |y.u| (R + 1 + 1)
      · rw [eq y h]
      · simp [zero _ h]
    simp only [Pi.add_apply, base_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, id]
    linarith [mul_le_mul_of_nonneg_left (above y) (χ0 y.u), mul_le_mul_of_nonneg_left (χ1 y.u) g0]
  · simp only [Pi.add_apply, base_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, id, one _ hx, eq x (by linarith)]
    ring

theorem HasFreeBumps.smallAreFree (h : HasFreeBumps G V) : SmallAreFree G V := fun R => by
  obtain ⟨C, free⟩ := h.exists_freeBy (le_max_right R 0)
  refine ⟨max C 1, by positivity, fun {u τ D} pos small => ?_⟩
  have norm := (small.normLE.left (.central u)⁻¹).smul_abs τ⁻¹
  have := (free (τ⁻¹ • left (.central u)⁻¹ D) ((small.isBump.left _).smul (by positivity))
    (by simpa using ((small.livesNear.left (.central u)⁻¹).smul τ⁻¹).mono (le_max_left R 0))
    (by simpa [abs_of_pos pos, pos.ne'] using norm)).smul pos.le u
  simpa [FreeAt, pos.ne'] using this.mono (C' := max C 1 * τ) (by rw [mul_comm]; gcongr; simp)

end FontaineMazurTheory.Cover
