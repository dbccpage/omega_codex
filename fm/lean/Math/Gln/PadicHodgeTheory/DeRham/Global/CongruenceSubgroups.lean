import Mathlib

noncomputable section

namespace GlobalDeRham

variable {Γ : Type} [Group Γ] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (χ : Γ →* ℤ_[ℓ]ˣ)

abbrev modPow (n : ℕ) : Γ →* ZMod (ℓ ^ n) :=
  (PadicInt.toZModPow n).toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp χ)

theorem mem_ker_modPow_iff_dvd {n : ℕ} {γ : Γ} :
    γ ∈ (modPow χ n).ker ↔ (ℓ : ℤ_[ℓ]) ^ n ∣ (χ γ : ℤ_[ℓ]) - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_one,
    MonoidHom.mem_ker]
  rfl

theorem mem_ker_modPow {n : ℕ} {γ : Γ} :
    γ ∈ (modPow χ n).ker ↔ ‖((χ γ : ℤ_[ℓ]) : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ n := by
  have h : ‖((χ γ : ℤ_[ℓ]) : ℚ_[ℓ]) - 1‖ = ‖(χ γ : ℤ_[ℓ]) - 1‖ := by rw [PadicInt.norm_def]; simp
  rw [mem_ker_modPow_iff_dvd, h, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simp

theorem isOpen_ker_modPow [TopologicalSpace Γ] (cont : Continuous χ) (n : ℕ) :
    IsOpen ((modPow χ n).ker : Set Γ) := by
  have h1 : Continuous fun g => (χ g : ℤ_[ℓ]) := Units.continuous_val.comp cont
  have h2 : Continuous fun g => ((χ g : ℤ_[ℓ]) : ℚ_[ℓ]) := continuous_subtype_val.comp h1
  have pos : (ℓ : ℝ)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 hℓ.out.ne_zero))
  have h3 := (IsUltrametricDist.isOpen_closedBall (1 : ℚ_[ℓ]) pos).preimage h2
  convert h3 using 1
  ext g
  rw [SetLike.mem_coe, mem_ker_modPow, Set.mem_preimage, mem_closedBall_iff_norm]

theorem index_le_of_fibres {H : Subgroup Γ} {S : Type} [Finite S] (f : Γ → S)
    (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) : H.index ≤ Nat.card S := by
  refine Nat.card_le_card_of_injective (fun q : Γ ⧸ H => f q.out) fun q q' eq => ?_
  rw [← q.out_eq', ← q'.out_eq']
  exact QuotientGroup.eq.2 (h _ _ eq)

theorem inv_mul_mem_ker_modPow {n : ℕ} {a b : Γ} (h : (ℓ : ℤ_[ℓ]) ^ n ∣ (χ b : ℤ_[ℓ]) - χ a) :
    a⁻¹ * b ∈ (modPow χ n).ker := by
  rw [mem_ker_modPow_iff_dvd]
  have : (χ (a⁻¹ * b) : ℤ_[ℓ]) - 1 = ((χ a)⁻¹ : ℤ_[ℓ]ˣ) * ((χ b : ℤ_[ℓ]) - χ a) := by
    simp [mul_sub]
  rw [this]
  exact h.mul_left _

theorem dvd_of_toZModPow_eq {n : ℕ} {x y : ℤ_[ℓ]} (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    (ℓ : ℤ_[ℓ]) ^ n ∣ y - x := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h, sub_self]

theorem index_ker_modPow (n : ℕ) : (modPow χ n).ker.index ≤ ℓ ^ n := by
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩
  refine (index_le_of_fibres (fun g => PadicInt.toZModPow n (χ g : ℤ_[ℓ])) fun a b eq => ?_).trans (Nat.card_zmod _).le
  exact inv_mul_mem_ker_modPow χ (dvd_of_toZModPow_eq eq)

theorem relIndex_ker_modPow (n i : ℕ) : (modPow χ (n + i)).ker.relIndex (modPow χ n).ker ≤ ℓ ^ i := by
  have : NeZero (ℓ ^ i) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩
  choose c hc using fun g : (modPow χ n).ker => (mem_ker_modPow_iff_dvd χ).1 g.2
  refine (index_le_of_fibres (fun g => PadicInt.toZModPow i (c g)) fun a b eq => ?_).trans (Nat.card_zmod _).le
  refine Subgroup.mem_subgroupOf.2 (inv_mul_mem_ker_modPow χ ?_)
  have : (χ b : ℤ_[ℓ]) - χ a = (ℓ : ℤ_[ℓ]) ^ n * (c b - c a) := by
    rw [mul_sub, ← hc, ← hc]; ring
  rw [this, pow_add]
  exact mul_dvd_mul_left _ (dvd_of_toZModPow_eq eq)

end GlobalDeRham
