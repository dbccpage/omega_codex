import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main

namespace GaussianFoundations.SlidingFunctions.Coefs
open GaussianFoundations.Motives Filter Topology Real
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (M : Coefs ℓ) (n : ℕ)

theorem level_eq : M.level n = Arithmetic.level M.act n := rfl

instance normal_level : (M.level n).Normal := MonoidHom.normal_ker _

theorem antitone_level : Antitone M.level := Arithmetic.level_anti M.act

theorem mem_level_iff_dist {σ} : σ ∈ M.level n ↔ ∀ i j, dist (M.act σ i j) ((1 : Matrix _ _ ℤ_[ℓ]) i j) ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [level_eq, Arithmetic.mem_level, Arithmetic.reduce_eq_iff_dist]

theorem isOpen_level : IsOpen (M.level n : Set GalQ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Eventually.mono ?_ fun σ => (M.mem_level_iff_dist n).2)
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have := ((map_continuous M.act).matrix_elem i j).tendsto 1
  rw [map_one] at this
  exact this (Metric.closedBall_mem_nhds _ (zpow_pos (mod_cast hℓ.out.pos) _))

theorem index_level_le : (M.level n).index ≤ ℓ ^ (n * M.s ^ 2) := (Arithmetic.index_level M.act n).2

theorem mem_level_of_act {σ} (h : M.act σ = 1) : σ ∈ M.level n := by rw [level_eq, Arithmetic.mem_level, h]

variable {M} in
theorem Good.inertia_le_level {p} (h : M.Good p) (n : ℕ) : inertia p ≤ M.level n := fun σ m => M.mem_level_of_act n (h.unramified σ m)

theorem tame_level : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ j : ℝ, C * n ≤ j → Tame j (M.level n) := by
  obtain ⟨B, b⟩ := eventually_atTop.1 M.unramified
  obtain ⟨A, a⟩ := exists_nat_ge (1 + ∑ p ∈ .range B, log (p : ℕ))
  refine ⟨A + B + M.s ^ 2 * ℓ + 1, by simp, fun n pos j l => ?_⟩
  obtain ⟨_, g, e⟩ := GalQ.fixedField_spec _ (M.isOpen_level n)
  have u p (l : B ≤ p) (h : p.Prime) : inertia p ≤ M.level n := fun σ m => M.mem_level_of_act n (b p l h σ m)
  have one : (1 : ℝ) ≤ n := mod_cast pos
  have : (0 : ℝ) ≤ M.s ^ 2 * ℓ * n := by positivity
  push_cast at l
  refine ⟨_, ‹_›, g, e, (genus_le _ (.range B) fun p m h => e.symm ▸ u p (by simpa using m) h).trans ?_, fun p h => u p ?_ p.2⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, e]
    have : log (M.level n).index ≤ log (ℓ ^ (n * M.s ^ 2)) := log_le_log (mod_cast (Arithmetic.index_level M.act n).1) (mod_cast M.index_level_le n)
    grw [this, log_pow, log_le_self ℓ.cast_nonneg]
    push_cast; nlinarith
  · rw [← Nat.cast_le (α := ℝ)]; nlinarith

end GaussianFoundations.SlidingFunctions.Coefs
