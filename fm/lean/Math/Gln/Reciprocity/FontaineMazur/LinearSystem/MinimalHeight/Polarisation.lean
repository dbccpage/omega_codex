import Gln.Reciprocity.FontaineMazur.LinearSystem.MinimalHeight.Height

open MetricLattice

namespace FontaineMazurTheory.System.Minimal

theorem nonpos_of_polarise {P : ℝ → ℝ → Prop} (mem : ∀ {s u}, P s u → 0 ≤ s * (1 - s))
    (step : ∀ {s u}, P s u → ∃ v w, P (s ^ 2) v ∧ P (2 * s - s ^ 2) w ∧ 2 * u ≤ v + w)
    (ends : ∀ ε > 0, ∃ K > 0, ∀ {s u}, P s u → u ≤ ε + K * (s * (1 - s))) {s u} (h : P s u) : u ≤ 0 := by
  suffices ∀ ε > 0, u ≤ 3 * ε by by_contra! pos; linarith [this (u / 4) (by positivity)]
  intro ε pos
  obtain ⟨K, hK, ends⟩ := ends ε pos
  have le_one (s : ℝ) : s * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have gain : 0 < ε * (ε / K) ^ 2 := by positivity
  have key (n : ℕ) : ∀ b, 2 * ε ≤ b → ε + K ≤ b + n * (ε * (ε / K) ^ 2) →
      ∀ {s u}, P s u → u ≤ ε * (s * (1 - s)) + b := by
    induction n with
    | zero =>
      intro b _ le s u h
      push_cast at le
      linear_combination ends h + K * le_one s + ε * mem h + le
    | succ n ih =>
      intro b hb le s u h
      obtain small | large := le_total (s * (1 - s)) (ε / K)
      · linear_combination ends h + (le_div_iff₀ hK).1 small + ε * mem h + hb
      · obtain ⟨v, w, hv, hw, mean⟩ := step h
        push_cast at le
        replace ih := @ih (b + ε * (ε / K) ^ 2) (by linarith) (by linarith)
        linear_combination (mean + ih hv + ih hw) / 2 + ε * pow_le_pow_left₀ (by positivity) large 2
  obtain ⟨n, hn⟩ := exists_nat_ge (K / (ε * (ε / K) ^ 2))
  linear_combination key n (2 * ε) le_rfl (by linarith [(div_le_iff₀ gain).1 hn]) h + ε * le_one s

variable {Λ : DepthSpace} {M : System Λ}

theorem nonpos_of_copies (dims : M.DimsMultiply) (g : SubFun M)
    (copies : ∀ (κ : Type) [Fintype κ] (Z : M.Sub κ), M.FinDeg Z →
      2 * Fintype.card κ * g Z ≤ g (M.left κ Z ⊓ M.right κ Z) + g (M.left κ Z ⊔ M.right κ Z))
    (low : ∀ ε > (0 : ℝ), ∃ K, ∀ (κ : Type) [Fintype κ] (Z : M.Sub κ), M.FinDeg Z →
      g Z ≤ ε * Fintype.card κ + K * val Z)
    (high : ∀ ε > (0 : ℝ), ∃ K, ∀ (κ : Type) [Fintype κ] (Z : M.Sub κ), M.FinDeg Z →
      g Z ≤ ε * Fintype.card κ + K * (Fintype.card κ - val Z))
    {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : M.FinDeg S) : g S ≤ 0 := by
  obtain _ | ne := isEmpty_or_nonempty ι
  · obtain ⟨K, h⟩ := low 1 one_pos
    simpa [RankModule.val_eq_dim, RankModule.dim_of_isEmpty] using h ι S hS
  let P (s u : ℝ) := ∃ (κ : Type) (_ : Fintype κ) (Z : M.Sub κ), Nonempty κ ∧ M.FinDeg Z ∧
    val Z / Fintype.card κ = s ∧ g Z / Fintype.card κ = u
  have mem {s u} : P s u → 0 ≤ s ∧ 0 ≤ 1 - s := by
    rintro ⟨κ, _, Z, _, -, rfl, -⟩
    exact ⟨div_nonneg (CompleteMetricLattice.val_nonneg Z) (by positivity),
      sub_nonneg.2 (div_le_one_of_le₀ (val_le_card Z) (by positivity))⟩
  suffices g S / Fintype.card ι ≤ 0 by rwa [div_le_iff₀ (by positivity), zero_mul] at this
  refine nonpos_of_polarise (P := P) (fun h => mul_nonneg (mem h).1 (mem h).2) ?_ (fun ε pos => ?_)
    ⟨ι, _, S, ne, hS, rfl, rfl⟩
  · rintro _ _ ⟨κ, _, Z, _, hZ, rfl, rfl⟩
    have pos : (0 : ℝ) < Fintype.card κ := by positivity
    have sum := val_sup_add_val_inf (M.left κ Z) (M.right κ Z)
    rw [dims Z hZ, val_left, val_right, ← eq_sub_iff_add_eq] at sum
    refine ⟨_, _, ⟨κ × κ, _, _, inferInstance, hZ.left.inf hZ.right, ?_, rfl⟩,
      ⟨κ × κ, _, _, inferInstance, hZ.left.sup hZ.right, ?_, rfl⟩, ?_⟩ <;> rw [Fintype.card_prod, Nat.cast_mul]
    · rw [dims Z hZ]; ring
    · rw [sum]; field_simp; ring
    · field_simp
      linarith [copies κ Z hZ]
  · obtain ⟨K, low⟩ := low ε pos
    obtain ⟨K', high⟩ := high ε pos
    refine ⟨max (K + K') 1, by positivity, fun {s u} h => ?_⟩
    obtain ⟨h₀, h₁⟩ := mem h
    obtain ⟨l, r⟩ : u ≤ ε + K * s ∧ u ≤ ε + K' * (1 - s) := by
      obtain ⟨κ, _, Z, _, hZ, rfl, rfl⟩ := h
      have pos : (0 : ℝ) < Fintype.card κ := by positivity
      constructor <;> field_simp <;> linarith [low κ Z hZ, high κ Z hZ]
    linear_combination mul_le_mul_of_nonneg_left l h₁ + s * r +
      mul_le_mul_of_nonneg_left (le_max_left (K + K') 1) (mul_nonneg h₀ h₁)

end FontaineMazurTheory.System.Minimal
