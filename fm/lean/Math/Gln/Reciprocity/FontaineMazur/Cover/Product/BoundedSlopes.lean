import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Product.FreeDivisors
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Norm

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}

theorem SmallAreFree.hasBoundedSlopes (h : SmallAreFree G V) : HasBoundedSlopes G V := by
  intro R
  obtain ⟨c, hc, c0, _, _, C₁, C₁0, plateau⟩ := exists_base_plateau (K := K) |R|
  obtain ⟨C₂, C₂0, free⟩ := h (|R| + 1)
  obtain ⟨C₃, C₃0, slopes⟩ := exists_slopes_base_smul (V := V) (a := -(|R| + 1)) (b := |R| + 1) hc c0 fun u ne =>
    abs_le.1 (by simpa using (plateau 0).1.livesNear ⟨u, 1⟩ (by simpa))
  obtain ⟨C, le₁, le₂, le₃⟩ : ∃ C, 2 * C₂ * (C₁ + 1) + C₃ ≤ C ∧ 2 * (|R| + 1) * C₁ ≤ C ∧ 2 * Real.exp (|R| + 1) + 1 ≤ C :=
    ⟨_, le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨C, lt_of_lt_of_le (by positivity) le₃, fun {E d S} hS {u τ D} τ0 hD lt => ?_⟩
  have d0 := hS.pos
  replace le₁ := mul_le_mul_of_nonneg_right le₁ τ0.le
  have p₁ : 0 < C₂ * (τ * C₁ + τ) := by positivity
  have p₂ := mul_pos C₃0 τ0
  have below := (plateau u).2 (hD.livesNear.mono (le_abs_self R)) hD.normLE
  replace hD := hD.mono (R' := |R| + 1) (by linarith [le_abs_self R]) le_rfl
  have big := (plateau u).1.smul τ0.le
  have freeL := free (by positivity) (big.sub hD below)
  have freeD := free (by positivity) (hD.mono le_rfl (le_add_of_nonneg_left (mul_pos τ0 C₁0).le))
  have least := freeD.slopesGE hS (by linarith)
  refine ⟨least.mono (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos u).le)), ?_⟩
  obtain ⟨S₂, hS₂⟩ := hS.exists_degree (mul_pos two_pos d0)
  obtain ⟨T, _, ⟨t⟩⟩ := hS₂.exists_tensor hS
  have key := hS₂.slopesLE_of_product hS.toIsWeakCurve t (σ := (2 * d * Real.exp (|R| + 1) + C₃ * τ) * Real.exp u)
    freeL.isDivisor freeD.isDivisor (by linarith [freeD.deg_le]) (freeL.slopesGE_shift hS₂ (by linarith)) least
  rw [sub_add_cancel, ← add_mul] at key
  exact (key (big.admissible (by positivity) (by linarith [mul_le_mul_of_nonneg_right le₂ τ0.le]))
    (slopes hS₂.toIsPrecurve τ τ0.le (by linarith) u).2.2 (by positivity)).mono
    (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right le₃ d0.le]) (Real.exp_pos u).le)

end FontaineMazurTheory.Cover
