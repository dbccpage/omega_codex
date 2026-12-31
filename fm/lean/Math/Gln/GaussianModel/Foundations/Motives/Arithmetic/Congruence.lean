import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Arithmetic
open Polynomial

theorem one_add_pow {R : Type*} [Ring R] (x : R) (n : ℕ) : ∃ y, (1 + x) ^ n = 1 + n • x + x ^ 2 * y := by
  obtain ⟨y, e⟩ := sq_dvd_add_pow_sub_sub (X : ℤ[X]) 1 n
  exact ⟨aeval x y, by simpa using congrArg (aeval x) (show (1 + X) ^ n = 1 + (n : ℤ[X]) * X + X ^ 2 * y by simp at e; linear_combination e)⟩

theorem one_add_pow_pow {R : Type*} [Ring R] (ℓ k a : ℕ) (x : R) : ∃ y, (1 + ℓ ^ (k + 2) • x) ^ ℓ ^ a = 1 + ℓ ^ (k + a + 2) • (x + ℓ • y) := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨y, e⟩ := ih
    obtain ⟨z, f⟩ := one_add_pow (ℓ ^ (k + a + 2) • (x + ℓ • y)) ℓ
    refine ⟨y + ℓ ^ (k + a) • ((x + ℓ • y) ^ 2 * z), ?_⟩
    rw [pow_succ ℓ a, pow_mul, e, f, _root_.smul_pow, smul_mul_assoc]; module

variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

theorem pow_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V] [Module.Finite (ZMod ℓ) V] {f : Module.End (ZMod ℓ) V} {n a : ℕ}
    (h : f ^ ℓ ^ n = 1) (l : Module.finrank (ZMod ℓ) V ≤ ℓ ^ a) : f ^ ℓ ^ a = 1 := by
  have e (n) : (f - 1) ^ ℓ ^ n = f ^ ℓ ^ n - 1 := by simpa using congrArg (aeval f) (sub_pow_char_pow (p := ℓ) (X : (ZMod ℓ)[X]) 1 n)
  have := (f - 1).aeval_self_charpoly
  rw [IsNilpotent.charpoly_eq_X_pow_finrank ⟨ℓ ^ n, by rw [e, h, sub_self]⟩, aeval_X_pow] at this
  rw [← sub_eq_zero, ← e, pow_eq_zero_of_le l this]

def reduce (k : ℕ) : Matrix (Fin r) (Fin r) ℤ_[ℓ] →+* Matrix (Fin r) (Fin r) (ZMod (ℓ ^ k)) := (PadicInt.toZModPow k).mapMatrix

variable {k : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ_[ℓ]}

theorem reduce_eq_iff_mem : reduce k A = reduce k B ↔ ∀ i j, A i j - B i j ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k} := by
  simp [← Matrix.ext_iff, reduce, ← PadicInt.ker_toZModPow, sub_eq_zero]

theorem reduce_eq_iff_dist : reduce k A = reduce k B ↔ ∀ i j, dist (A i j) (B i j) ≤ (ℓ : ℝ) ^ (-k : ℤ) := by
  simp only [reduce_eq_iff_mem, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem reduce_eq_iff : reduce k A = reduce k B ↔ ∃ X, A = B + ℓ ^ k • X := by
  rw [reduce_eq_iff_mem]
  simp only [Ideal.mem_span_singleton, dvd_def, sub_eq_iff_eq_add', Classical.skolem, ← Nat.cast_pow, ← nsmul_eq_mul, ← Matrix.ext_iff]
  rfl

variable {G : Type*} [Group G] [TopologicalSpace G] (ρ : G →ₜ* Matrix (Fin r) (Fin r) ℤ_[ℓ]) {g : G}

def level (k : ℕ) : Subgroup G := ((reduce k).toMonoidHom.comp ρ.toMonoidHom).ker

theorem mem_level : g ∈ level ρ k ↔ reduce k (ρ g) = reduce k 1 := by rw [map_one]; rfl

theorem level_anti : Antitone (level ρ) := antitone_nat_of_succ_le fun k g => by
  simp only [mem_level, reduce_eq_iff, pow_succ, mul_smul]; exact fun ⟨_, e⟩ => ⟨_, e⟩

theorem index_level (k : ℕ) : (level ρ k).index ∈ Set.Ioc 0 (ℓ ^ (k * r ^ 2)) := by
  let f := (reduce k).toMonoidHom.comp ρ.toMonoidHom
  rw [level, ← f.ker_toHomUnits, Subgroup.index_ker]
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_injective _ (Units.val_injective.comp Subtype.val_injective)).trans <| by
    rw [Nat.card_congr Matrix.of.symm]; simp [sq, pow_mul]⟩

theorem exists_level_le [CompactSpace G] {H : Subgroup G} (o : IsOpen (H : Set G)) (h : ∀ g, ρ g = 1 → g ∈ H) : ∃ k, level ρ k ≤ H := by
  refine exists_subset_nhds_of_compactSpace (V := fun k => (level ρ k : Set G)) (level_anti ρ).directed_ge (fun k => ?_) (o.mem_nhdsSet.2 fun g m => h g ?_)
  · change IsClosed {g | g ∈ level ρ k}
    simp only [mem_level, reduce_eq_iff_dist, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ((ρ.continuous.matrix_elem i j).dist continuous_const) continuous_const
  · refine Matrix.ext fun i j => eq_of_forall_dist_le fun ε e => ?_
    obtain ⟨k, l⟩ := PadicInt.exists_pow_neg_lt ℓ e
    exact (reduce_eq_iff_dist.1 ((mem_level ρ).1 (Set.mem_iInter.1 m k)) i j).trans l.le

theorem exists_stable : ∃ k, ∀ a, ∀ g ∈ level ρ (k + a + 2), ∃ h ∈ level ρ (k + 2), (h ^ ℓ ^ a)⁻¹ * g ∈ level ρ (k + a + 2 + 1) := by
  let P (k : ℕ) := reduce 1 '' {X | ∃ g, ρ g = 1 + ℓ ^ (k + 2) • X}
  obtain ⟨k, s⟩ := WellFoundedGT.monotone_chain_condition ⟨P, monotone_nat_of_le_succ <| by
    rintro k _ ⟨X, ⟨g, e⟩, rfl⟩
    obtain ⟨Y, f⟩ := one_add_pow_pow ℓ k 1 X
    exact ⟨X + ℓ • Y, ⟨g ^ ℓ ^ 1, by rw [map_pow, e, f]⟩, reduce_eq_iff.2 ⟨Y, by rw [pow_one]⟩⟩⟩
  refine ⟨k, fun a g m => ?_⟩
  obtain ⟨X, e⟩ := reduce_eq_iff.1 ((mem_level ρ).1 m)
  obtain ⟨X', ⟨h, f⟩, c⟩ := (s (k + a) (by simp)).ge ⟨X, ⟨g, e⟩, rfl⟩
  obtain ⟨Y, p⟩ := one_add_pow_pow ℓ k a X'
  obtain ⟨Z, rfl⟩ := reduce_eq_iff.1 c
  refine ⟨h, (mem_level ρ).2 (reduce_eq_iff.2 ⟨_, f⟩), (MonoidHom.eq_iff _).1 (reduce_eq_iff (A := ρ g) (B := ρ (h ^ ℓ ^ a)) |>.2 ⟨-Y - Z, ?_⟩)⟩
  rw [map_pow, e, f, p]; module

theorem exists_level [CompactSpace G] : ∃ k, ∀ (H : Subgroup G) (a : ℕ), IsOpen (H : Set G) → (∀ g, ρ g = 1 → g ∈ H) →
    (∀ g (n : ℕ), g ^ ℓ ^ n ∈ H → g ^ ℓ ^ a ∈ H) → level ρ (k + a) ≤ H := by
  obtain ⟨k, s⟩ := exists_stable ρ
  refine ⟨k + 2, fun H a o t u => ?_⟩
  obtain ⟨n, l⟩ := exists_level_le ρ o t
  rw [add_right_comm]
  refine Nat.decreasingInduction' (P := fun b => level ρ (k + b + 2) ≤ H) (fun b _ ab ih g m => ?_) (a.le_add_right n) ((level_anti ρ (by omega)).trans l)
  obtain ⟨h, i, j⟩ := s b g m
  obtain ⟨X, e⟩ := reduce_eq_iff.1 ((mem_level ρ).1 i)
  obtain ⟨Y, f⟩ := one_add_pow_pow ℓ k n X
  have := u h n (l (level_anti ρ (show n ≤ k + n + 2 by omega) ((mem_level ρ).2 (reduce_eq_iff.2 ⟨_, by rw [map_pow, e, f]⟩))))
  refine (H.mul_mem_cancel_left (inv_mem ?_)).1 (ih j)
  rw [← pow_mul_pow_sub ℓ ab, pow_mul]; exact pow_mem this _

end GaussianFoundations.Motives.Arithmetic
