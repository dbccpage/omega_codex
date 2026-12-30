import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.FewPoles
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.Characters
import Gln.Reciprocity.FontaineMazur.Traces.Integrality.Main

noncomputable section

open Finset Real Filter NumberField PadicInt FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Rep
open scoped BigOperators

namespace FontaineMazurTheory.DeRham.Integral.Poles

variable {R : Rep} {E : Type} [Field E] [NumberField E] (ι : 𝓞 E →+* ℤ_[R.ℓ])

def IsNew (s : Set ℚ_[R.ℓ]) (ε : ℝ) (q : ℕ) : Prop :=
  q.Prime ∧ ∃ (j : ℕ) (A : AddSubgroup ℚ_[R.ℓ]) (ignored : Finset ℕ),
    1 ≤ j ∧ weight ignored ≤ ε ∧ (R.trace q j : ℚ_[R.ℓ]) ∈ s \ A ∧
    ∀ p, R.Good p → p ∉ ignored → (q : ℝ) ^ j / exp 1 ≤ p → p < q ^ j → (R.trace p 1 : ℚ_[R.ℓ]) ∈ s ∩ A

attribute [local instance] matrixAction

theorem card_isNew_le : ∃ C : ℕ, 0 < C ∧ ∀ᶠ Λ : ℝ in atTop, ∀ D ≠ 0, ∀ t : Finset ℕ,
    (∀ q ∈ t, IsNew (fractions ι D Λ) (Λ ^ C)⁻¹ q) → #t ≤ Λ ^ C := by
  obtain ⟨γ, level⟩ := R.exists_level
  obtain ⟨C, unseen⟩ := R.exists_exceptions
  refine ⟨(3 * C + 3) * (C + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (γ : ℝ), eventually_exists_near ι,
    eventually_ge_atTop ((R.r : ℝ) ^ 2 * log R.ℓ),
    (isLittleO_pow_exp_atTop (n := (3 * C + 3) * (C + 1))).bound one_pos]
    with Λ three hγ ⟨n, upper, near⟩ large hexp D ne t new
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
  choose prime rest using new
  let ξ : Multipliers R.ℓ := ⟨1, one_pos, 1⟩
  replace near (ω : Fin 1 → ℚ_[R.ℓ] →+ UnitAddCircle) : ∃ u : ZMod (R.ℓ ^ n), ∀ a : ℤ_[R.ℓ],
      ↑a ∈ fractions ι D Λ → 𝔼 i : Fin 1, ‖ξ.point (toZModPow n a * u) i - ω i a‖ ≤ exp (-Λ) := by
    simpa [ξ, Multipliers.point] using near D ne (ω 0)
  have few {Λ' : ℝ} (le : Λ ^ 3 ≤ Λ') := unseen (Λ := Λ') (ι := Fin ξ.m)
    (V := Matrix (Fin R.r) (Fin R.r) (ZMod (R.ℓ ^ n))) ((level n).map (·.mono inf_le_left))
    (by grw [upper, hγ]; linarith)
    (fun g hg v => show v * matrixMod R.ρ n g⁻¹ = v by rw [MonoidHom.mem_ker.1 (inv_mem hg), mul_one])
    (by
      have := log_natCast_nonneg R.ℓ
      calc _ = n * ((R.r : ℝ) ^ 2 * log R.ℓ) := by
            rw [Nat.card_congr Matrix.of.symm]; simp; ring
        _ ≤ Λ ^ 2 * Λ := by gcongr; linarith
        _ ≤ _ := by simpa [ξ, ← pow_succ] using le)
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
    have sees {m δ ε} := seesMore_of_character (m := m) (δ := δ) (ε := ε) (ω := ω) (ξ := ξ) near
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

variable {ι}

theorem FewPoles.exists_card_outside_le (poles : FewPoles ι) :
    ∃ (A : Submodule ℤ ℚ_[R.ℓ]) (k : ℕ), A.FG ∧ ∀ X ≥ 1, #(R.outside A X) ≤ 2 * log X ^ k := by
  obtain ⟨C, hC, small⟩ := poles
  replace small := tendsto_log_atTop.eventually small
  obtain ⟨D, hD, few⟩ := card_isNew_le ι
  replace few := ((tendsto_pow_atTop hC.ne').comp tendsto_log_atTop).eventually few
  simp only [Function.comp_apply, ← pow_mul] at few
  have hk := Nat.mul_pos hC hD
  generalize C * D = k at few hk
  obtain ⟨X₀, large⟩ := eventually_atTop.1 <| (eventually_ge_atTop 4).and <| small.and <| few.and <|
    Integers.eventually_log_pow_le (2 * exp 1) (2 * k + 1) one_half_pos
  obtain ⟨A, fg, start⟩ := R.exists_outside_eq_empty X₀
  refine ⟨A, k, fg, fun X one => ?_⟩
  obtain ⟨N, le⟩ := exists_nat_ge X
  induction N generalizing X with
  | zero => push_cast at le; linarith
  | succ N ih =>
  rcases le_total X X₀ with low | high
  · simpa [start X low] using pow_nonneg (log_nonneg one) k
  obtain ⟨four, ⟨d, ne, small⟩, few, root⟩ := large X high
  have mem {q j} (good : R.Good q) (hj : 1 ≤ j) (le : (q : ℝ) ^ (j : ℕ) ≤ X) :
      ↑(R.trace q j) ∈ fractions ι d (log X ^ C) :=
    ⟨_, small q j good hj (log_pow q j ▸ log_le_log (pow_pos (mod_cast good.1.pos) j) le), rfl⟩
  rw [← sqrt_eq_rpow] at root
  push_cast at le
  have pos : 0 < log X := log_pos (by linarith)
  have two : 2 ≤ √X := le_sqrt_of_sq_le (by linarith)
  have early : #(R.outside A √X) ≤ log X ^ k := by
    refine (ih _ (by linarith) (by nlinarith [sq_sqrt (zero_le_one.trans one)])).trans ?_
    rw [log_sqrt (by linarith), div_pow]
    field_simp
    exact le_self_pow₀ one_le_two hk.ne'
  set ignored := (R.outside A (X - 1)).filter fun p : ℕ => √X / exp 1 ≤ p ∧ p ≤ X
  have card : #ignored ≤ 2 * log X ^ k := by
    refine (Nat.cast_le.2 (card_filter_le _ _)).trans ((ih _ (by linarith) (by linarith)).trans ?_)
    have := log_nonneg (x := X - 1) (by linarith)
    gcongr <;> linarith
  have light : weight ignored ≤ (log X ^ k)⁻¹ := by
    refine (sum_le_card_nsmul _ _ (log X / (√X / exp 1)) fun p hp => ?_).trans ?_
    · obtain ⟨-, lower, upper⟩ := mem_filter.1 hp
      have : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) lower
      gcongr
    grw [nsmul_eq_mul, card]
    field_simp
    exact le_trans (le_of_eq (by ring)) root
  have late := few d ne (R.outside A X \ R.outside A √X) fun q hq => by
    simp only [Finset.mem_sdiff, mem_outside] at hq
    obtain ⟨⟨good, j, hj, upper, notMem⟩, not⟩ := hq
    have lower : √X ≤ (q : ℝ) ^ j := le_of_not_ge fun le => not ⟨good, j, hj, le, notMem⟩
    refine ⟨good.1, j, A.toAddSubgroup, ignored, hj, light, ⟨mem good hj upper, notMem⟩,
      fun p good kept above below => ?_⟩
    have : (p : ℝ) + 1 ≤ (q : ℝ) ^ j := mod_cast below
    exact ⟨mem good le_rfl (by linarith), by_contra fun h => kept (mem_filter.2
      ⟨mem_outside.2 ⟨good, 1, le_rfl, by linarith, h⟩, le_trans (by gcongr) above, by linarith⟩)⟩
  have : (#(R.outside A X) : ℝ) ≤ #(R.outside A X \ R.outside A √X) + #(R.outside A √X) :=
    mod_cast card_le_card_sdiff_add_card
  linarith

open Integers in
theorem FewPoles.exists_isIntegral (poles : FewPoles ι) : ∃ exceptions : Set ℕ,
    (∃ c < (1 : ℝ), ∀ᶠ X : ℝ in atTop, ({p ∈ exceptions | (p : ℝ) ≤ X}.ncard : ℝ) ≤ X ^ c) ∧
    ∀ p, R.Good p → p ∉ exceptions → IsIntegral ℤ (R.trace p 1 : ℚ_[R.ℓ]) := by
  obtain ⟨A, k, fg, few⟩ := poles.exists_card_outside_le
  obtain ⟨J, hJ, integral⟩ := exists_isIntegral_trace fg R.r
  set kept := {p | R.Good p ∧ ∀ j, 1 ≤ j → j ≤ J → ↑(R.trace p j) ∈ A}
  replace integral (p) (hp : p ∈ kept) : IsIntegral ℤ (R.trace p 1 : ℚ_[R.ℓ]) := by
    have e (j : ℕ) : (PadicInt.Coe.ringHom.mapMatrix (R.ρ (R.frob p)) ^ j).trace = R.trace p j := by
      rw [← map_pow, ← map_pow]
      exact (AddMonoidHom.map_trace PadicInt.Coe.ringHom _).symm
    rw [← e, pow_one]
    exact integral _ fun j a b => e j ▸ hp.2 j a b
  refine ⟨{p | R.Good p ∧ p ∉ kept}, ⟨1 / 2, by norm_num, ?_⟩,
    fun p good notMem => integral p (by_contra fun h => notMem ⟨good, h⟩)⟩
  · filter_upwards [eventually_ge_atTop 1, eventually_log_pow_le (2 * J ^ k) k one_half_pos]
      with X one le
    rw [mul_assoc, ← mul_pow, ← log_pow] at le
    refine le_trans (Nat.cast_le.2 ?_) ((few _ (one_le_pow₀ one)).trans le)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard fun p ⟨⟨good, notMem⟩, le⟩ => mem_outside.2 ⟨good, ?_⟩
    contrapose! notMem
    exact ⟨good, fun j a b => notMem j a
      ((pow_le_pow_left₀ p.cast_nonneg le j).trans (pow_le_pow_right₀ one b))⟩

end FontaineMazurTheory.DeRham.Integral.Poles
