import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.NoPoles
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.TateTwist

noncomputable section

open Real Filter NumberField Matrix FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth

namespace FontaineMazurTheory.DeRham.Integral

variable {Γ n A : Type} [Group Γ] [Fintype n] [DecidableEq n] [CommRing A]

@[simps] def dual (M : Γ →* Matrix n n A) : Γ →* Matrix n n A where
  toFun g := (M g⁻¹)ᵀ
  map_one' := by simp
  map_mul' := by simp

theorem ker_le_dual (M : Γ →* Matrix n n A) : M.ker ≤ (dual M).ker := fun g h => by
  simp [MonoidHom.mem_ker.1 (inv_mem h)]

def IsPadding {r : ℕ} (M : Γ →* Matrix n n A) (ρ : Γ →* Matrix (Fin r) (Fin r) A) : Prop :=
  ∀ i j, (∃ a b, ∀ g, ρ g i j = M g a b) ∨ (∀ g, ρ g i j = 0) ∨ ∀ g, ρ g i j = 1

namespace Poles

theorem exists_isPadding (M : Γ →* Matrix n n A) (k : ℕ) :
    ∃ ρ : Γ →* Matrix (Fin (Fintype.card n + k)) (Fin (Fintype.card n + k)) A,
      IsPadding M ρ ∧ M.ker ≤ ρ.ker ∧ ∀ g, (ρ g).trace = (M g).trace + k := by
  have e : Fin (Fintype.card n + k) ≃ n ⊕ Fin k := Fintype.equivOfCardEq (by simp)
  refine ⟨⟨⟨fun g => (fromBlocks (M g) 0 0 1).submatrix e e, by simp⟩, by simp [fromBlocks_multiply]⟩,
    fun i j => ?_, fun g h => by simp [MonoidHom.mem_ker.1 h], fun g => ?_⟩
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b
    exacts [.inl ⟨a, b, fun _ => rfl⟩, by simp, by simp, by by_cases h : a = b <;> simp [h]]
  · exact (e.sum_comp fun i => fromBlocks (M g) 0 0 1 i i).trans (by simp [trace])

variable {E : Type} [Field E] [NumberField E]

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι' : E →+* ℚ_[ℓ]} {ι : 𝓞 E →+* ℤ_[ℓ]} {good : ℕ → Prop}
  {t : ℕ → ℕ → ℤ_[ℓ]} {a a' : ℝ}

theorem Heights.isFraction (h : Heights ι good t a) (hι : ∀ z : 𝓞 E, ι' z = ι z) (lt : a < a') :
    ∀ᶠ p : ℕ in atTop, good p → IsFraction ι' (t p 1) (log p ^ a') := by
  obtain ⟨C, hC, h⟩ := h
  have k0 := degree_pos E
  filter_upwards [(tendsto_log_atTop.eventually ((eventually_ge_atTop 1).and ((tendsto_rpow_atTop
    (sub_pos.2 lt)).eventually_ge_atTop ((2 * degree E + 1) * C)))).natCast_atTop] with p ⟨one, large⟩ hp
  specialize h p 1 _ hp one (by simp)
  obtain ⟨d, pos, le, y, eq⟩ := h.exists_nat
  rw [rpow_sub (by positivity), le_div_iff₀ (by positivity)] at large
  have : 0 ≤ (degree E + 1) * C * log p ^ a := by positivity
  exact ⟨d, y, pos, by rw [hι, ← eq]; simp [mul_comm], le_exp_of_log_le (by linarith),
    houseLE_iff.1 ((h.houseLE (by rwa [map_natCast]) (houseLE_natCast d)).mono (by linarith))⟩

theorem Heights.house_le (h : Heights ι good t a) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ p : ℕ in atTop, good p →
    IsIntegral ℤ (t p 1 : ℚ_[ℓ]) → ∃ b, ι b = t p 1 ∧ house (b : E) ≤ exp ((p : ℝ) ^ ε) := by
  obtain ⟨C, -, h⟩ := h
  filter_upwards [((tendsto_log_atTop.eventually_ge_atTop 1).and ((isLittleO_log_rpow_rpow_atTop a pos).const_mul_left
    ((degree E + 1) * C)).eventuallyLE).natCast_atTop] with p ⟨one, large⟩ hp integral
  specialize h p 1 _ hp one (by simp)
  have ⟨z, y, ne, eq, _⟩ := h
  obtain ⟨b, rfl⟩ := dvd_of_isIntegral (y := y) (PadicInt.Coe.ringHom.comp ι) integral ne
    (congrArg PadicInt.Coe.ringHom eq)
  have : ι b = t p 1 := mul_left_cancel₀ (map_ne ι ne) (by rw [← map_mul, ← eq, mul_comm])
  rw [norm_of_nonneg (rpow_nonneg p.cast_nonneg ε)] at large
  exact ⟨b, this, houseLE_iff.1 ((h.houseLE (by simp [this]) (houseLE_one le_rfl)).mono
    (by linarith [(le_norm_self _).trans large]))⟩

theorem Heights.restrict {good' : ℕ → Prop} (h : Heights ι good t a) (le : ∀ q, good' q → good q) :
    Heights ι good' t a :=
  let ⟨C, hC, h⟩ := h; ⟨C, hC, fun q j x g => h q j x (le q g)⟩

end

variable {R : Rep} {ι' : E →+* ℚ_[R.ℓ]} {ι : 𝓞 E →+* ℤ_[R.ℓ]} {t : ℕ → ℚ_[R.ℓ]} {a c : ℝ}

theorem mostPrimes (hι : ∀ z : 𝓞 E, ι' z = ι z) (eq : ∀ p, R.Good p → t p = R.trace p 1)
    (h : CommonDenominators ι' t a c) : MostPrimes ι a c := by
  filter_upwards [h, tendsto_exp_atTop.eventually_ge_atTop R.first] with x ⟨D, d, pos, le, h, sum⟩ first
  refine ⟨D, d, pos, le, fun p hp => ⟨(h p hp).1, (h p hp).2.imp fun b hb => PadicInt.ext ?_⟩, sum⟩
  rw [← hι, ← hb, eq p ⟨(mem_window.1 hp).1, Nat.cast_le.1 (first.trans (mem_window.1 hp).2.1)⟩]
  push_cast; ring

theorem areSmallIntegers (hι : ∀ z : 𝓞 E, ι' z = ι z) (hc : 0 < c) (heights : Heights ι R.Good R.trace a)
    (most : ∀ a a', 1 ≤ a → a < a' → Heights ι R.Good R.trace a → MostPrimes ι a' c) (k w : ℕ)
    (eq : ∀ p, R.Good p → t p = R.trace p 1 - k * p ^ w) : AreSmallIntegers t := by
  obtain ⟨δ, hδ, δ1, heights, every⟩ := exists_everyPower_near_one hc heights most
  obtain ⟨exceptions, few, integral⟩ := (every.fewPoles hδ δ1 heights).exists_isIntegral
  refine ⟨E, inferInstance, inferInstance, ι', exceptions, few, fun ε pos => ?_⟩
  filter_upwards [(heights.add one_le_two (.neg (.mul (.natCast one_le_two k) (.prime_pow one_le_two w)))).house_le pos,
    eventually_ge_atTop R.first] with p h first prime kept
  have good : R.Good p := ⟨prime, first⟩
  obtain ⟨b, hb, le⟩ := h good (by
    simpa using (integral p good kept).add (isIntegral_algebraMap (x := (-(k * p ^ w) : ℤ))))
  exact ⟨b, by rw [hι, hb, eq p good]; push_cast; ring, le⟩

end Poles

end FontaineMazurTheory.DeRham.Integral
