import Gln.ZilberPink.SiegelEffective.EffectiveHeightGeometry.ScaleBounds
set_option autoImplicit false
namespace SiegelEffective
open SiegelZilberPink

def BoundedByPower (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace BoundedByPower
variable {f f' : ℕ → ℕ} {c c' : ℕ}
theorem const (a : ℕ) : BoundedByPower a fun _ => a := fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)
theorem id : BoundedByPower 1 fun X => X := fun X _ => by simp
theorem mul (h : BoundedByPower c f) (h' : BoundedByPower c' f') : BoundedByPower (c + c') fun X => f X * f' X := fun X hX => by
  rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)
theorem add (h : BoundedByPower c f) (h' : BoundedByPower c' f') : BoundedByPower (max c c' + 1) fun X => f X + f' X := fun X hX => by
  have a : f X ≤ X ^ max c c' := (h X hX).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have b : f' X ≤ X ^ max c c' := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have := Nat.mul_le_mul_left (X ^ max c c') hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
theorem pow (h : BoundedByPower c f) (n : ℕ) : BoundedByPower (c * n) fun X => f X ^ n := fun X hX => by
  rw [pow_mul]; exact Nat.pow_le_pow_left (h X hX) n
theorem ex (h : BoundedByPower c f) : ∃ c', c' = c ∧ ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c' := ⟨c, rfl, h⟩
end BoundedByPower

theorem ps_mono {σ : Type} {f : MvPolynomial σ ℤ} {b b' : ℕ} (h : ScaleAuxiliaryFunction.PS f b (2 ^ b)) (hb : b ≤ b') : ScaleAuxiliaryFunction.PS f b' (2 ^ b') :=
  fun t ρ h1 h2 => (h t ρ h1 h2).trans (mul_le_mul (pow_le_pow_right₀ one_le_two hb) (pow_le_pow_right₀ h1 hb)
    (by positivity) (by positivity))
theorem ps_cyc {σ : Type} (i : σ) {n Y : ℕ} (h : n + 1 ≤ Y) : ScaleAuxiliaryFunction.PS (MvPolynomial.X i ^ n - 1) Y (2 ^ Y) := fun t ρ h1 h2 => by
  rw [map_sub, map_pow, MvPolynomial.aeval_X, map_one]
  have a : ‖t i ^ n‖ ≤ ρ ^ Y := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (h2 i) n).trans (pow_le_pow_right₀ h1 (by omega))
  have b : 1 ≤ ρ ^ Y := one_le_pow₀ h1
  have c : (2 : ℝ) ≤ 2 ^ Y := le_self_pow₀ one_le_two (by omega)
  have d := norm_sub_le (t i ^ n) 1
  rw [norm_one] at d
  nlinarith
theorem sum_log (M : ℕ) : ∃ C : ℕ, C = (M + 1) * M ∧ ∑ p ∈ Finset.range (M + 1), Real.log p ≤ C := ⟨_, rfl, by
  have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun p : ℕ => Real.log p) (M : ℝ) fun p hp =>
    (Real.log_le_self (Nat.cast_nonneg p)).trans (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)))
  simpa using this⟩

variable {g M b b' c c' : ℕ}
theorem Good.mono (h : Good g M b) (hb : b ≤ b') : Good g M b' := by
  have b0 : (0 : ℝ) < b := Nat.cast_pos.2 (h.pos.trans_le h.le.1)
  have bb : (b : ℝ) ≤ b' := Nat.cast_le.2 hb
  have bi : 1 / (b' : ℝ) ≤ 1 / b := one_div_le_one_div_of_le b0 bb
  refine ⟨h.low, ⟨h.le.1.trans hb, h.le.2.trans hb⟩, h.dvd, h.lvl, h.gal, h.as, ⟨h.red.1, h.red.2.1, h.red.2.2.trans
    (by exact_mod_cast hb)⟩, h.base, fun τ hτ => ?_, fun τ k _ c₀ y h1 h2 h3 => (h.sz τ k c₀ y h1 h2 h3).trans ?_,
    fun c => ?_, fun e c => ?_⟩
  · obtain ⟨⟨i, h1⟩, h2, h3⟩ := h.decay τ hτ
    have s0 : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => (hτ.1.2.diag_pos (i := i)).le
    exact ⟨⟨i, bi.trans h1⟩, fun i => (h2 i).trans bb, fun T hT => (h3 T hT).trans (by gcongr)⟩
  · have l0 : 0 ≤ Real.log |(NumberField.discr k : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
    gcongr
  · obtain ⟨P, p0, p1, p2⟩ := h.rel0 c
    exact ⟨P, p0, ps_mono p1 hb, p2⟩
  · obtain ⟨P, p0, p1, p2⟩ := h.rel1 e c
    exact ⟨P, p0, p1.trans hb, p2⟩
theorem TateComplexityEstimateAt.mono (h : TateComplexityEstimateAt g M b) (hb : b ≤ b') : TateComplexityEstimateAt g M b' := fun τ k η h1 h2 =>
  let ⟨N, n1, n2⟩ := h τ k η h1 h2
  ⟨N, n1, n2.trans (pow_le_pow_right₀ (by have := h2.1; have : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _; linarith) hb)⟩
theorem ThetaEquationsAt.mono (h : ThetaEquationsAt g M b) (hb : b ≤ b') : ThetaEquationsAt g M b' := fun c₀ =>
  let ⟨𝓔, e0, e1⟩ := h c₀
  ⟨𝓔, fun f hf => ps_mono (e0 f hf) hb, e1⟩
theorem LevelHypotheses.mono (h : LevelHypotheses g M b) (hb : b ≤ b') : LevelHypotheses g M b' := ⟨h.1.mono hb, h.2.1.mono hb, h.2.2.mono hb⟩
theorem HeightBoundAt.mono (h : HeightBoundAt g M c) (hc : c ≤ c') : HeightBoundAt g M c' := fun τ k N h1 h2 => by
  have l0 : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have w : (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c' :=
    pow_le_pow_right₀ (by have : 0 ≤ Module.finrank ℚ k * Real.log (3 * N) := by positivity
                          linarith) hc
  rcases h τ k N h1 h2 with ⟨a, s, s0, hs⟩ | ⟨𝔫, X, a1, a2, a3, a4, a5, a6⟩
  · exact Or.inl ⟨a.trans w, s, s0, fun i => ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 w)⟩⟩
  · exact Or.inr ⟨𝔫, X, a1, a2, a3, a4, a5, a6.trans w⟩
end SiegelEffective
