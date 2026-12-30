import Gln.Reciprocity.FontaineMazur.Traces.Torus.Characters
import Gln.Reciprocity.FontaineMazur.Traces.RandomRounding

noncomputable section

open Finset Real Filter PadicInt
open scoped BigOperators

namespace FontaineMazurTheory.Traces

theorem exists_character_of_notMem {M : Type*} [AddCommGroup M] {A : AddSubgroup M} {a : M}
    (h : a ∉ A) {Λ : ℝ} (hΛ : 0 < Λ) : ∃ ω : M →+ UnitAddCircle, (∀ b ∈ A, ω b = 0) ∧
      (‖ω a - ((1 / 2 : ℝ) : UnitAddCircle)‖ ≤ Λ⁻¹ ∨
        ∃ m : ℕ, 2 ≤ m ∧ m ≤ Λ ∧ ω a = ((1 / m : ℝ) : UnitAddCircle)) := by
  have ne : addOrderOf (a : M ⧸ A) ≠ 1 := by simpa using h
  have ex := fun x => exists_character_apply_eq A (a := a) (x := x)
  generalize addOrderOf (a : M ⧸ A) = m at ne ex
  rcases m.eq_zero_or_pos with rfl | pos
  · obtain ⟨ω, zero, e⟩ := ex (1 / 2 : ℝ) (zero_smul _ _)
    exact ⟨ω, zero, .inl (by simp [e, hΛ.le])⟩
  have torsion (k : ℕ) : m • ((k / m : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp [field]⟩
  rcases le_total (m : ℝ) Λ with small | large
  · obtain ⟨ω, zero, e⟩ := ex _ (torsion 1)
    exact ⟨ω, zero, .inr ⟨m, by omega, small, by simpa using e⟩⟩
  obtain ⟨ω, zero, e⟩ := ex _ (torsion (m / 2))
  refine ⟨ω, zero, .inl ?_⟩
  rw [e, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans (le_trans ?_ (inv_anti₀ hΛ large))
  have h1 : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by norm_cast; omega
  have h2 : (m : ℝ) ≤ 2 * (m / 2 : ℕ) + 1 := by norm_cast; omega
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> field_simp <;> linarith

namespace Rep

variable (R : Rep)

def HasNewTrace (Λ ε : ℝ) (q : ℕ) : Prop :=
  q.Prime ∧ ∃ s : Set ℚ_[R.ℓ], IsSmall Λ s ∧ ∃ (j : ℕ) (A : AddSubgroup ℚ_[R.ℓ]) (ignored : Finset ℕ),
    1 ≤ j ∧ weight ignored ≤ ε ∧ (R.trace q j : ℚ_[R.ℓ]) ∈ s \ A ∧
    ∀ p, R.Good p → p ∉ ignored → (q : ℝ) ^ j / exp 1 ≤ p → p < q ^ j →
      (R.trace p 1 : ℚ_[R.ℓ]) ∈ s ∩ A

@[reducible] def matrixAction (n : ℕ) :
    DistribMulAction R.Γ (Matrix (Fin R.r) (Fin R.r) (ZMod (R.ℓ ^ n))) where
  smul g v := v * matrixMod R.ρ n g⁻¹
  one_smul v := show v * matrixMod R.ρ n 1⁻¹ = v by simp
  mul_smul g h v := show v * matrixMod R.ρ n (g * h)⁻¹ = v * matrixMod R.ρ n h⁻¹ * matrixMod R.ρ n g⁻¹ by
    simp [mul_assoc]
  smul_zero _ := zero_mul _
  smul_add _ _ _ := add_mul _ _ _

attribute [local instance] matrixAction

variable {R}

theorem seesMore_of_character {ξ : Multipliers R.ℓ} {n m q j : ℕ} {s : Set ℚ_[R.ℓ]} {η δ ε : ℝ}
    (near : ∀ ω : Fin ξ.m → ℚ_[R.ℓ] →+ UnitAddCircle, ∃ u : ZMod (R.ℓ ^ n), ∀ a : ℤ_[R.ℓ], ↑a ∈ s →
      𝔼 i, ‖ξ.point (toZModPow n a * u) i - ω i a‖ ≤ η)
    {ignored : Finset ℕ} {ω : ℚ_[R.ℓ] →+ UnitAddCircle} (mem : (R.trace q j : ℚ_[R.ℓ]) ∈ s)
    (before : ∀ p, R.Good p → p ∉ ignored → (q : ℝ) ^ j / exp 1 ≤ p → p < q ^ j →
      (R.trace p 1 : ℚ_[R.ℓ]) ∈ s ∧ ω (R.trace p 1) = 0)
    (value : ‖ω (R.trace q j) - ((1 / m : ℝ) : UnitAddCircle)‖ ≤ δ) (light : weight ignored ≤ ε)
    (le : η + m * δ ≤ ε) :
    R.SeesMore (ξ.point.comp (Matrix.traceAddMonoidHom (Fin R.r) (ZMod (R.ℓ ^ n)))) m ε q j := by
  refine ⟨ignored, light, fun g hg k => ?_⟩
  obtain ⟨u, hu⟩ := near fun i => (k i : ℕ) • ω
  have read (g : R.Γ) : (g⁻¹ • Matrix.scalar (Fin R.r) u).trace = toZModPow n (R.ρ g).trace * u := by
    change (Matrix.scalar (Fin R.r) u * matrixMod R.ρ n g⁻¹⁻¹).trace = _
    simp [Matrix.trace, mul_sum, mul_comm]
  have nonneg : 0 ≤ δ := (norm_nonneg _).trans value
  refine ⟨Matrix.scalar _ u, ?_, fun p good notMem lower upper g' hg' => ?_⟩
  · simp only [AddMonoidHom.comp_apply, Matrix.traceAddMonoidHom_apply, read, R.trace_pow_of_isConj hg]
    refine le_trans ?_ ((add_le_add (hu _ mem) (Fintype.expect_const (ι := Fin ξ.m) _).le).trans le)
    rw [← expect_add_distrib]
    refine expect_le_expect fun i _ =>
      (norm_sub_le_norm_sub_add_norm_sub (E := UnitAddCircle) _ _ _).trans (add_le_add le_rfl ?_)
    rw [AddMonoidHom.nsmul_apply, ← mul_one_div, ← nsmul_eq_mul, AddCircle.coe_nsmul, ← smul_sub]
    exact norm_nsmul_le.trans (mul_le_mul (mod_cast (k i).2.le) value (norm_nonneg _) (by positivity))
  · obtain ⟨mem, zero⟩ := before p good notMem lower upper
    simp only [AddMonoidHom.comp_apply, Matrix.traceAddMonoidHom_apply, read, R.trace_of_isConj hg']
    refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans le)
    simpa [zero] using hu _ mem

theorem BoundedConductor.card_hasNewTrace_le (h : R.BoundedConductor) : ∃ C : ℕ, 0 < C ∧
    ∀ᶠ Λ : ℝ in atTop, ∀ t : Finset ℕ, (∀ q ∈ t, R.HasNewTrace Λ (Λ ^ C)⁻¹ q) → #t ≤ Λ ^ C := by
  obtain ⟨γ, level⟩ := h
  obtain ⟨C, unseen⟩ := R.exists_exceptions
  refine ⟨(3 * C + 3) * (C + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop γ,
    eventually_ge_atTop (9 * (R.r : ℝ) ^ 2 * log R.ℓ),
    (isLittleO_pow_exp_atTop (n := (3 * C + 3) * (C + 1))).bound one_pos] with Λ three hγ large hexp t new
  have one : 1 ≤ Λ := by linarith
  replace hexp : exp (-Λ) ≤ (Λ ^ ((3 * C + 3) * (C + 1)))⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (by simpa [abs_of_nonneg (zero_le_one.trans one)] using hexp)
  have le₁ : Λ ≤ Λ ^ 3 := le_self_pow₀ one (by norm_num)
  have le₂ : Λ ^ 3 ≤ Λ ^ (3 * C + 3) := pow_le_pow_right₀ one (by omega)
  have le₃ : (Λ ^ 3) ^ C * 3 ≤ Λ ^ (3 * C + 3) := by rw [pow_add, pow_mul]; gcongr; linarith
  rw [pow_mul] at hexp new ⊢
  generalize Λ ^ (3 * C + 3) = Λ₂ at *
  have one₂ : 1 ≤ Λ₂ := by linarith
  choose! prime s small rest using new
  obtain ⟨ξ, near⟩ := (t.eventually_all.2 fun q hq => (small q hq).eventually_exists_near one).exists
  obtain ⟨n, lower, upper⟩ : ∃ n : ℕ, 8 * Λ ^ 2 * ξ.m ≤ n ∧ n ≤ 9 * Λ ^ 2 * ξ.m := by
    refine ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans ?_⟩
    linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) one) (Nat.one_le_cast.2 ξ.pos)]
  have few {Λ' : ℝ} (le : Λ ^ 3 ≤ Λ') := unseen (Λ := Λ') (ι := Fin ξ.m)
    (V := Matrix (Fin R.r) (Fin R.r) (ZMod (R.ℓ ^ n))) (level n) (by linarith)
    (fun g hg v => show v * matrixMod R.ρ n g⁻¹ = v by rw [MonoidHom.mem_ker.1 (inv_mem hg), mul_one])
    (by
      have := log_natCast_nonneg R.ℓ
      calc _ = n * ((R.r : ℝ) ^ 2 * log R.ℓ) := by
            rw [Nat.card_congr Matrix.of.symm]; simp; ring
        _ ≤ 9 * Λ ^ 2 * ξ.m * ((R.r : ℝ) ^ 2 * log R.ℓ) := by gcongr
        _ = ξ.m * (Λ ^ 2 * (9 * (R.r : ℝ) ^ 2 * log R.ℓ)) := by ring
        _ ≤ _ := by grw [large, ← le, Fintype.card_fin, ← pow_succ])
    (ξ.point.comp (Matrix.traceAddMonoidHom _ _))
  obtain ⟨E₁, card₁, mem₁⟩ := few le_rfl
  obtain ⟨E₂, card₂, mem₂⟩ := few le₂
  have inv₁ : (Λ₂ ^ (C + 1))⁻¹ ≤ Λ₂⁻¹ := inv_anti₀ (by positivity) (le_self_pow₀ one₂ (by omega))
  have inv₂ : (Λ₂ ^ (C + 1))⁻¹ ≤ (Λ₂ ^ C)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one₂ (by omega))
  have inv₃ : 3 * Λ₂⁻¹ ≤ ((Λ ^ 3) ^ C)⁻¹ := by field_simp; linarith
  have sub : t ⊆ E₁ ∪ E₂ := fun q hq => by
    obtain ⟨j, A, ignored, hj, light, ⟨mem, notMem⟩, before⟩ := rest q hq
    obtain ⟨ω, zero, value⟩ := exists_character_of_notMem (A := A) notMem (Λ := Λ₂) (by positivity)
    have sees {m δ ε} := seesMore_of_character (m := m) (δ := δ) (ε := ε) (ω := ω) (near q hq n lower)
      mem fun p a b c d => ⟨(before p a b c d).1, zero _ (before p a b c d).2⟩
    rcases value with value | ⟨m, two, le, value⟩
    · have : 0 ≤ Λ₂⁻¹ := by positivity
      exact mem_union_left _ (mem₁ (m := 2) (prime q hq) hj le_rfl (by push_cast; linarith)
        (sees (δ := Λ₂⁻¹) (by simpa using value) (by linarith) (by push_cast; linarith)))
    · exact mem_union_right _ (mem₂ (prime q hq) hj two le
        (sees (δ := 0) (by simp [value]) (by linarith) (by linarith)))
  calc (#t : ℝ) ≤ #E₁ + #E₂ := mod_cast (card_le_card sub).trans (card_union_le _ _)
    _ ≤ Λ₂ ^ C * 2 := by linarith [pow_le_pow_left₀ (by positivity) le₂ C]
    _ ≤ _ := by rw [pow_succ]; gcongr; linarith

end Rep

end FontaineMazurTheory.Traces
