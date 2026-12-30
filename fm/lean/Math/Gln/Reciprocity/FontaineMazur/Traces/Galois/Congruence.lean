import Gln.Reciprocity.FontaineMazur.Traces.Representation

noncomputable section

namespace FontaineMazurTheory.Traces.Galois

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  (ρ : G →* Matrix ι ι ℤ_[ℓ]) (χ : G →* ℤ_[ℓ]) (n : ℕ)

theorem index_ker_le_card {M : Type} [Monoid M] [Finite M] (f : G →* M) :
    f.ker.index ≠ 0 ∧ f.ker.index ≤ Nat.card M := by
  rw [← f.ker_toHomUnits, Subgroup.index_ker]
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective _
    (Units.val_injective.comp Subtype.val_injective)⟩

theorem ker_le_ker_matrixMod : ρ.ker ≤ (matrixMod ρ n).ker := fun g hg => by
  rw [MonoidHom.mem_ker, matrixMod, MonoidHom.comp_apply, hg, map_one]

theorem ker_le_ker_characterMod : χ.ker ≤ (characterMod χ n).ker := fun g hg => by
  rw [MonoidHom.mem_ker, characterMod_apply, hg, map_one]

theorem mem_ker_matrixMod {g : G} : g ∈ (matrixMod ρ n).ker ↔ ∃ X, ρ g - 1 = ℓ ^ n • X := by
  have : g ∈ (matrixMod ρ n).ker ↔ (PadicInt.toZModPow n).mapMatrix (ρ g - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    rfl
  rw [this]
  constructor
  · intro h
    have dvd (i j) : (ℓ : ℤ_[ℓ]) ^ n ∣ (ρ g - 1) i j := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
      exact congrFun₂ h i j
    choose X hX using dvd
    exact ⟨.of X, Matrix.ext fun i j => by rw [hX, Matrix.smul_apply]; simp⟩
  · rintro ⟨X, hX⟩
    rw [hX, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ZMod.natCast_self, zero_smul]

open Polynomial in
theorem pow_mem_ker_matrixMod {g : G} (hg : g ∈ (matrixMod ρ 1).ker) :
    g ^ ℓ ^ n ∈ (matrixMod ρ n).ker := by
  obtain ⟨A, hA⟩ := (mem_ker_matrixMod ρ 1).1 hg
  obtain ⟨q, hq⟩ := (pow_dvd_pow _ n.le_succ).trans
    (dvd_sub_pow_of_dvd_sub (R := ℤ[X]) (p := ℓ) (a := (ℓ : ℤ[X]) * X + 1) (b := 1) (by simp) n)
  refine (mem_ker_matrixMod ρ n).2 ⟨aeval A q, ?_⟩
  rw [map_pow, eq_add_of_sub_eq hA]
  simpa using congrArg (aeval A) hq

theorem exists_index_ker_matrixMod_dvd :
    ∃ k, (matrixMod ρ n).ker.index ∣ ℓ ^ k * (matrixMod ρ 1).ker.index := by
  have : IsPGroup ℓ ((matrixMod ρ 1).ker.map (matrixMod ρ n).toHomUnits) := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨n, Subtype.ext (Units.ext ((map_pow _ _ _).symm.trans (pow_mem_ker_matrixMod ρ n hg)))⟩
  obtain ⟨k, hk⟩ := this.exists_card_eq
  use k
  rw [← hk, ← Subgroup.relIndex_ker, MonoidHom.ker_toHomUnits, ← Subgroup.inf_relIndex_right,
    Subgroup.relIndex_mul_index inf_le_right]
  exact Subgroup.index_dvd_of_le inf_le_left

theorem index_inf_le : ((matrixMod ρ n).ker ⊓ (characterMod χ n).ker).index ≤
    (ℓ ^ (Fintype.card ι ^ 2 + 1)) ^ n := by
  refine Subgroup.index_inf_le.trans
    ((Nat.mul_le_mul (index_ker_le_card _).2 (index_ker_le_card _).2).trans (le_of_eq ?_))
  rw [Nat.card_congr Matrix.of.symm]
  simp
  ring

theorem continuous_toZModPow : Continuous (PadicInt.toZModPow n : ℤ_[ℓ] → ZMod (ℓ ^ n)) := by
  refine continuous_of_continuousAt_zero _ (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hℓ.out.pos) (-n))] with x hx
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact mem_closedBall_zero_iff.1 hx

variable [TopologicalSpace G] {ρ χ}

theorem isOpen_ker_matrixMod (hρ : Continuous ρ) : IsOpen ((matrixMod ρ n).ker : Set G) :=
  (isOpen_discrete {1}).preimage (hρ.matrix_map (continuous_toZModPow n))

theorem isOpen_ker_characterMod (hχ : Continuous χ) : IsOpen ((characterMod χ n).ker : Set G) :=
  (isOpen_discrete {1}).preimage ((continuous_toZModPow n).comp hχ)

end FontaineMazurTheory.Traces.Galois
