import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Fine
open Transport Filter Topology QuaternionForms Robustness.Inner InteriorAlongRays Set
open Grand.Limit (Divisors)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (𝒰 : Ultrafilter ι) (C : ι → Inner.Cover X)

structure IsCell (K : ℕ) (w s a x : ℝ) (B S T : Degs C) : Prop where
  win : ∀ᶠ i in 𝒰, (C i).InNefDegreeRange w (K - 1) (B i)
  source : Inner.Within 𝒰 C B (-(s + x)) x S
  target : Inner.Within 𝒰 C B (a - x) (a + x) T

def IsPlateau (K : ℕ) (Λ δ w s a x : ℝ) : Prop := ∀ ⦃B S T B' S' T'⦄ ⦃ξ : ℝ⦄, IsCell 𝒰 C K w s a x B S T → IsCell 𝒰 C K w s a x B' S' T' → 0 ≤ ξ →
  (∀ᶠ i in 𝒰, Dom (C i).A (ξ • (C i).p) (B' i - B i)) → ∀ᶠ i in 𝒰, letI ε := ENNReal.ofReal (Λ * ξ + δ); letI Γ := (C i).Γ.row; letI Rel := (C i).Rel.row
    Rk (Γ (S i)) (Rel (T i)) ≤ .ofReal Λ ∧ Rk (Γ (S i)) (Rel (T i)) ≤ Rk (Γ (S' i)) (Rel (T' i)) + ε ∧
      (B = B' → Rk (Γ (S i)) (Γ (S' i) ⊔ Rel (T i)) ≤ ε ∧ Rk (Γ (S i) ⊓ Rel (T' i)) (Rel (T i)) ≤ ε)

variable (X)

theorem exists_cells (K : ℕ) : ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {η δ w s a x : ℝ}, IsCover 𝒰 C K η → η ≤ 1 → 0 ≤ s → 0 ≤ x → 2 * x ≤ a →
    s + 2 * x < w → s + 2 * x + a ≤ 1 → Λ * (s + 2 * x + η) ≤ δ → (∀ᶠ i in 𝒰, (C i).IsFlat K (a - 2 * x) (s + 2 * x + a) (δ / 2)) → IsPlateau 𝒰 C K Λ δ w s a x := by
  obtain ⟨Λ, p, k⟩ := exists_lengths X K
  refine ⟨2 * Λ, by positivity, fun {ι 𝒰 C η δ w s a x} h η1 s0 x0 a0 lt one small flat B S T B' S' T' ξ c c' ξ0 dom => ?_⟩
  have move {B y z S y' z'} (k : Inner.Within 𝒰 C B y z S) (u : y = y' + x) (v : z = z' + x) : Inner.Within 𝒰 C (fun i => B i + x • (C i).e) y' z' S :=
    ⟨k.1, k.2.le fun _ _ => by rw [u]; dsimp; linarith only, k.3.le fun _ _ => by rw [v]; dsimp; linarith only⟩
  filter_upwards [k (y := 2 * x) h (by positivity) (sub_nonneg.2 a0) (by positivity) ξ0 lt (by linarith only [one]) (B₁ := fun i => B i + x • (C i).e)
    (B₂ := fun i => B' i + x • (C i).e) ((flat.and (c.1.and (c'.1.and dom))).mono fun i f => ⟨f.1.mono le_rfl (by linarith only) le_rfl,
      (f.2.1.shift x0).mono le_rfl (by linarith only [one, s0, x0, a0]), (f.2.2.1.shift x0).mono le_rfl (by linarith only [one, s0, x0, a0]), f.2.2.2.congr⟩)
    (move c.2 (by ring) (by ring)) (move c.3 (by ring) (by ring)) (move c'.2 (by ring) (by ring)) (move c'.3 (by ring) (by ring))] with i ⟨e₁, e₂, e₃⟩
  have le := ENNReal.ofReal_le_ofReal (show δ / 2 + Λ * (ξ + (s + 2 * x) + η) ≤ 2 * Λ * ξ + δ by linarith only [small, mul_nonneg p.le ξ0])
  exact ⟨e₁.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [p, η1])), e₂.trans (add_le_add le_rfl le), fun e => (e₃ (by rw [e])).imp (·.trans le) (·.trans le)⟩

private theorem tiny (c : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in 𝓝 (0 : ℝ), c * x < ε := ((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_lt_const p

theorem exists_plateau (K A : ℕ) : ∃ Λ > 0, ∀ δ ∈ Ioc (0 : ℝ) 8⁻¹, ∀ w > (0 : ℝ), ∀ V ∈ 𝓝[>] (0 : ℚ), ∃ 𝓥 : Finset ℚ, (∀ v ∈ 𝓥, 0 < v ∧ v ∈ V) ∧ ∀ δ' > (0 : ℝ),
    ∃ 𝓐 : Finset ℚ, ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ᶠ η in 𝓝[>] 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} (C : Bool → ι → Inner.Cover X), (∀ j, IsCover 𝒰 (C j) K η) →
      ∃ v ∈ 𝓥, ∃ a ∈ 𝓐, a ∈ Icc (v / 2) v ∧ 8 * (K * x) ≤ a ∧
        ∀ j, IsInner K δ a 𝒰 (C j) ∧ IsPlateau 𝒰 (C j) K Λ w w (A * v) a x ∧ IsPlateau 𝒰 (C j) K Λ δ' δ' 0 a x := by
  obtain ⟨Λ, p, cells⟩ := exists_cells X K
  refine ⟨Λ, p, fun δ ⟨δ0, small⟩ w w0 V mem => ?_⟩
  obtain ⟨𝓥, good, flat⟩ := exists_flat X K A (lt_min δ0 (half_pos w0)) (inter_mem mem (nhdsWithin_le_nhds ((Rat.continuous_coe_real.tendsto' 0 0 Rat.cast_zero).eventually
    ((tiny 1 δ0).and ((tiny (A + 2) one_pos).and ((tiny (A + 1) w0).and (tiny (2 * Λ * (A + 1)) w0)))))))
  refine ⟨𝓥, fun v m => (good v m).imp_right And.left, fun δ' pos => ?_⟩
  obtain ⟨𝓐, y, y0, flat⟩ := flat _ (half_pos pos)
  use 𝓐
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds ((tiny 2 y0).and ((tiny 2 pos).and ((tiny (4 * Λ) pos).and (𝓥.eventually_all.2 fun v m =>
    (tiny 8 (Rat.cast_pos.2 (good v m).1)).and (tiny (16 * K) (Rat.cast_pos.2 (good v m).1))))))] with x (x0 : 0 < x) ⟨x₁, x₂, x₃, x₄⟩
  filter_upwards [flat, nhdsWithin_le_nhds ((tiny 1 δ0).and ((tiny (2 * Λ) w0).and (tiny (2 * Λ) pos)))] with η flat ⟨η₁, η₂, η₃⟩ ι 𝒰 C cover
  obtain ⟨v, mv, a, ma, mid, flat⟩ := flat C cover
  obtain ⟨⟨v0, -, v₁, v₂, v₃, v₄⟩, x₅, x₆⟩ := And.intro (good v mv) (x₄ v mv)
  replace v0 : (0 : ℝ) < v := Rat.cast_pos.2 v0
  have a₁ : (v / 2 : ℝ) ≤ a := by exact_mod_cast mid.1
  have a₂ : (a : ℝ) ≤ v := Rat.cast_le.2 mid.2
  have s0 : (0 : ℝ) ≤ A * v := by positivity
  have η1 : η ≤ 1 := by linarith only [η₁, small]
  exact ⟨v, mv, a, ma, mid, by linarith only [x₆, a₁], fun j => ⟨⟨(cover j).mono (by linarith only [η₁]), by linarith only [a₁, v0], by linarith only [a₂, v₁], small,
      (flat j).mono fun _ f => f.1.mono (by linarith only [a₁]) (by linarith only [a₂, s0]) (min_le_left ..)⟩,
    cells (cover j) η1 s0 x0.le (by linarith only [x₅, a₁, v0]) (by linarith only [x₅, v₃, v0]) (by linarith only [x₅, v₂, v0, a₂])
      (by linarith only [mul_lt_mul_of_pos_left x₅ p, v₄, η₂, mul_pos p v0])
      ((flat j).mono fun _ f => f.1.mono (by linarith only [x₅, a₁]) (by linarith only [x₅, a₂, v0]) (min_le_right ..)),
    cells (cover j) η1 le_rfl x0.le (by linarith only [x₅, a₁, v0]) (by linarith only [x₂]) (by linarith only [x₅, v₂, v0, a₂, s0]) (by linarith only [x₃, η₃])
      ((flat j).mono fun _ f => f.2.mono (by linarith only [x₁]) (by linarith only [x₁]) le_rfl)⟩⟩

end FormsAsCovers.Summit.Robustness.Fine
