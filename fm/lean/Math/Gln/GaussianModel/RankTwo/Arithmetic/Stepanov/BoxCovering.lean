import Gln.GaussianModel.RankTwo.Square.Boxes

noncomputable section
namespace RankTwoForms.Arithmetic.Stepanov
open Filter Topology Finset

variable {ℓ δ ε : ℝ}

def overlap (ℓ : ℝ) : ℝ := (1 + 2 * sideOf ℓ) ^ (datum.d + 1)
def slack (ℓ : ℝ) : ℝ := 4 * sideOf ℓ + (overlap ℓ - 1)

theorem one_le_overlap (ℓ) : 1 ≤ overlap ℓ := one_le_pow₀ (by linarith [sideOf_nonneg ℓ])

theorem eventually_slack (p : 0 < δ) (e : 0 < ε) : ∀ᶠ ℓ in 𝓝 0, sideOf ℓ ≤ δ ∧ slack ℓ ≤ ε :=
  ((continuous_sideOf.tendsto 0).eventually_le_const (by simpa)).and
    (((show Continuous slack by unfold slack overlap; fun_prop).tendsto 0).eventually_le_const (by simpa [slack, overlap]))

theorem exists_near_turn {m : ℕ} (p : 0 < m) (x : UnitAddCircle) : ∃ j ∈ range (m + 1), dist x ((j / m : ℝ) : UnitAddCircle) ≤ (m : ℝ)⁻¹ / 2 := by
  obtain ⟨x, ⟨a, b⟩, rfl⟩ := AddCircle.eq_coe_Ico x
  have q : (0 : ℝ) < m := mod_cast p
  have l := Nat.floor_le (show 0 ≤ x * m + 1 / 2 by positivity); have u := Nat.lt_floor_add_one (x * m + 1 / 2)
  generalize ⌊x * m + 1 / 2⌋₊ = j at l u
  refine ⟨j, mem_range.2 (by rify; nlinarith), ?_⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans (abs_le.2 ⟨?_, ?_⟩) <;> field_simp <;> linarith

theorem exists_cover (p : 0 < ℓ) (l : sideOf ℓ ≤ 2⁻¹) : ∃ T : Finset Posn, #T * ℓ ≤ 2 * overlap ℓ ∧
    ∀ σ : Posn, 2 < σ.1 ∧ σ.1 < 2 + (2 + sideOf ℓ) → ∃ ξ ∈ T, σ ∈ boxAt ξ ℓ := by
  classical
  have a := sideOf_pos p
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, 1 / sideOf ℓ < m ∧ m ≤ 1 / sideOf ℓ + 1 :=
    ⟨⌊1 / sideOf ℓ⌋₊ + 1, mod_cast Nat.lt_floor_add_one _, by push_cast; gcongr; exact Nat.floor_le (by positivity)⟩
  have q : (0 : ℝ) < m := lo.trans' (by positivity)
  field_simp at lo hi
  refine ⟨(range (2 * (m + 1)) ×ˢ (Fintype.piFinset fun _ : Fin datum.d => range (m + 1)) ×ˢ univ).image
    fun j => (2 + j.1 / m, fun i => (j.2.1 i / m : ℝ), j.2.2), ?_, fun σ ⟨x, y⟩ => ?_⟩
  · grw [card_image_le, overlap, ← show (m + 1) * sideOf ℓ ≤ 1 + 2 * sideOf ℓ by linarith, mul_pow, sideOf_pow p.le l]
    exact le_of_eq (by simp [rayNum]; ring)
  choose j mem near using fun i => exists_near_turn (mod_cast q : 0 < m) (σ.2.1 i)
  obtain ⟨k, e⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (mul_pos (sub_pos.2 x) q))
  obtain ⟨b, c⟩ : k < (σ.1 - 2) * m ∧ (σ.1 - 2) * m ≤ k + 1 := by simpa using (Nat.ceil_eq_iff (by simp)).1 e
  refine ⟨_, mem_image_of_mem _ (a := (k, j, σ.2.2)) (mem_product.2 ⟨mem_range.2 (by rify; nlinarith), mem_product.2 ⟨Fintype.mem_piFinset.2 mem, mem_univ _⟩⟩),
    (mem_cubeAt l).2 ⟨?_, ?_, max_lt ((dist_pi_lt_iff (half_pos a)).2 fun i => (near i).trans_lt ?_) (by simpa)⟩⟩ <;> field_simp <;> linarith

end RankTwoForms.Arithmetic.Stepanov
