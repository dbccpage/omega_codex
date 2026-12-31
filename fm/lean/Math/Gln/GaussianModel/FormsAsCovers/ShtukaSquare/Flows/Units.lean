import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.FractionField
import Gln.GaussianModel.QuaternionForms.Plane.Sheaf.RationalRank

namespace FormsAsCovers.Blur.Flows
open GaussianFoundations.Laurent QuaternionForms Grand.Variety

variable (K : Type) {F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F]

theorem exists_complement {a e : F} (h : ‖e‖ = 1 - ‖a‖) : ∃ c, IsUnit (a + emb K F c * e * emb K F c) := by
  let _ : CField F := Skoda.withConsts K F
  obtain ⟨γ, g⟩ := (CField.serves F).exists_generic (Set.to_countable {a, e})
  obtain ⟨c, k : emb K F c = γ⟩ := γ.mem
  exact ⟨c, k ▸ (Sheaf.generic_complement g h).1⟩

theorem exists_unit (J : AddSubgroup F) (mul : ∀ c c', ∀ f ∈ J, emb K F c * f * emb K F c' ∈ J) {f} (m : f ∈ J) (ne : f ≠ 0) : ∃ u, IsUnit u ∧ ∀ g : 𝔖, g • u ∈ J := by
  have step {a f} (x : a ∈ J) (y : f ∈ J) (z : F) {s : ℝ} (p : 0 ≤ s) (l : s ≤ 1) (e : ‖f + z‖ * s = 1 - ‖a‖) : ∃ b ∈ J, 1 - ‖b‖ ≤ ‖z‖ * s := by
    obtain ⟨c, -, rfl⟩ := exists_idempotent (R := K) p l
    obtain ⟨g, apart⟩ := exists_apart_copy c (f + z, z)
    obtain ⟨a₁, a₂⟩ := apart_prod.1 ((emb K F).apart apart)
    obtain ⟨γ, u⟩ := exists_complement K (a := a) (a₁.symm.rank_mul.trans (by simpa using e))
    refine ⟨_, add_mem x (mul γ (g • c * γ) f y), ?_⟩
    rw [add_mul, mul_add, add_mul, ← add_assoc, isUnit_iff_rank] at u
    have := u.ge.trans ((norm_add_le ..).trans (add_le_add le_rfl ((rank_mul_le_mid ..).trans_eq a₂.symm.rank_mul)))
    simp only [map_mul, mul_assoc, OpHom.rank_map, rank_smul] at this ⊢
    linarith
  have near (k : ℕ) : ∃ a ∈ J, 1 - ‖a‖ ≤ (1 - ‖f‖) ^ k := by
    induction k with
    | zero => exact ⟨f, m, by simp⟩
    | succ k i =>
      obtain ⟨a, x, l⟩ := i
      obtain ⟨c, small, u⟩ := exists_isUnit_add K f
      have p (a : F) := sub_nonneg.2 (GaussianFoundations.Laurent.rank_le_one a)
      obtain ⟨b, y, k⟩ := step x m (emb K F c) (p a) (by simp) (by rw [isUnit_iff_rank.1 u, one_mul])
      exact ⟨b, y, k.trans (by rw [pow_succ', OpHom.rank_map]; exact mul_le_mul small l (p a) (p f))⟩
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one one_half_pos (sub_lt_self 1 (norm_pos_iff.2 ne))
  obtain ⟨a, x, l⟩ := near k
  have p : 0 < ‖a‖ := by linarith
  obtain ⟨u, y, k⟩ := step x x 0 (s := (1 - ‖a‖) / ‖a‖) (div_nonneg (sub_nonneg.2 (GaussianFoundations.Laurent.rank_le_one a)) p.le) ((div_le_one p).2 (by linarith))
    (by rw [add_zero, mul_div_cancel₀ _ p.ne'])
  refine ⟨u, isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one u).antisymm (by simpa using k)), fun g => ?_⟩
  obtain ⟨_, ⟨c, rfl⟩, -, e⟩ := Serves.out (K := K) g ∅ (fun _ => u) Set.countable_empty nofun
  replace e : emb K F c * u = g • u * emb K F c := e 0
  simpa [e, mul_assoc, ← map_mul] using mul c c⁻¹.1 u y

end FormsAsCovers.Blur.Flows
