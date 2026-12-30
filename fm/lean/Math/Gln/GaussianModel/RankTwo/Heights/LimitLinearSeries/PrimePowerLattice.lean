import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.RelationPresentation

noncomputable section
namespace RankTwoForms.Heights.Limit.Family
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {E K : Lin} [Tensor E] [Complete E] [Tensor K] [ValuedField K] (F : Family E K) {c e θ : ℝ}

theorem exists_inverse {Z Γ : E.Sub Unit} (z : F.Costs ((1 - rk Z) * c) Z) (n : F.neutral Γ) (r : rk Z < 1) (c0 : 0 ≤ c) (p : 0 < θ) (e0 : 0 < e) :
    ∃ P, F.IsBoundedRelationImage (4 * c) .univ P ∧ ∀ u, Nearly (θ * e) ((1 - rk Z) * e) (lat (F.emb u Γ) ⊔ sub (F.emb u Z)) (ball θ ⊔ sub (F.emb u Z)) →
      Nearly (θ * e) ((1 - rk Z) * e) (ball θ ⊔ sub (F.emb u Z)) (lat (F.emb u Γ) ⊔ sub (F.emb u Z)) →
      Nearly (θ * (5 * e)) (5 * e) (twist θ (P u)) (ball 0 : K.Mod Unit) ∧ Nearly (θ * (5 * e)) (5 * e) (ball 0) (twist θ (P u)) := by
  have r0 := sub_pos.2 r
  have te := mul_pos p e0
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, m * (1 - rk Z) ∈ Set.Icc 1 2 := ⟨⌈1 / (1 - rk Z)⌉₊, (div_le_iff₀ r0).1 (Nat.le_ceil _), by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (a := 1 / (1 - rk Z)) (by positivity)).le r0.le
    rw [add_mul, div_mul_cancel₀ _ r0.ne'] at this; linarith [rk_nonneg Z]⟩
  have k {X} (h : F.IsBoundedRelationImage 0 ∅ᶜ X) : F.IsBoundedRelationImage (2 * c) ∅ᶜ fun u => (X u ⊔ sub (F.emb u Z)).left (Fin m) :=
    ((h.sup (F.relationLattice_sub_emb z (by simp))).left _).mono (by simp; nlinarith)
  have a := k (F.relationLattice_lat_emb (F.of_neutral n) (by simp))
  obtain ⟨Ξ, cΞ, o, h⟩ := F.exists_generators a a Set.countable_empty e0
  refine ⟨_, ((k F.relationLattice_ball_zero).relPreimage cΞ o).mono (by linarith) (by simp), fun u a b => ?_⟩
  obtain ⟨h₁, -, h₂, -⟩ := h u
  have s := b.excess_span_le
  replace a := a.left (Fin m); replace b := b.left (Fin m)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at a b
  have me := mul_le_mul_of_nonneg_right m₂ e0.le
  simp only [Hom.map_relPreimage, twist_sub, Lax.map_left, Hom.map_sup, twist_ball, add_zero]
  refine ⟨?_, (h₁.trans (a.relPreimage _)).mono⟩
  have g := len_le_mul_gens (Y := lat (F.emb u Γ) ⊔ sub (F.emb u Z)) te.le le_rfl
  rw [len_twist_eq_freeRk _ te.le, lat_sup_sub] at g
  replace g := le_of_mul_le_mul_left g te
  replace h₂ := h₂ (θ * e) (2 * e) (by positivity) (by
    rw [Lax.map_left, gens_left, Nat.card_eq_fintype_card, Fintype.card_fin]
    simp [exc] at s
    simp only [exc, Emb.rk_eq] at g
    nlinarith [m.cast_nonneg (α := ℝ)])
  rw [← twist_sub (θ * e) (F.emb u Ξ), ← Hom.map_relPreimage] at h₂
  exact ((b.relPreimage _).trans (h₂.of_twist_left te.le)).mono

end RankTwoForms.Heights.Limit.Family
