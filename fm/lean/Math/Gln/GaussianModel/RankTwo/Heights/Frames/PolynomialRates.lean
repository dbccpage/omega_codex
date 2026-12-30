import Gln.GaussianModel.RankTwo.Heights.Frames.Defs

namespace RankTwoForms.Heights
open Set
variable {p q : ℝ → ℝ → Prop}

theorem moderate_le (c : ℝ) (k : ℕ) : Moderate fun η ζ => c * ζ ≤ η ^ k := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt c (one_lt_two (α := ℝ))
  refine ⟨n + k, fun η ⟨e, e'⟩ ζ ⟨z, z'⟩ => ?_⟩
  calc c * ζ ≤ 2 ^ n * (η ^ n * η ^ k) := by rw [← pow_add]; gcongr
    _ ≤ 2 ^ n * ((1 / 2) ^ n * η ^ k) := by gcongr
    _ = η ^ k := by simp

namespace Moderate

theorem eventually (h : Moderate p) : ∀ᶠ C : ℕ in Filter.atTop, ∀ η ∈ Ioc (0 : ℝ) (1 / 2), ∀ ζ ∈ Ioc 0 (η ^ C), p η ζ :=
  h.elim fun C h => (Filter.eventually_ge_atTop C).mono fun _ l η e ζ z =>
    h η e ζ ⟨z.1, z.2.trans (pow_le_pow_of_le_one e.1.le (by linarith [e.2]) l)⟩

protected theorem and (h : Moderate p) (k : Moderate q) : Moderate fun η ζ => p η ζ ∧ q η ζ :=
  (h.eventually.and k.eventually).exists.imp fun _ h η e ζ z => ⟨h.1 η e ζ z, h.2 η e ζ z⟩

theorem mono (h : Moderate p) (k : ∀ η ζ, 0 < η → η ≤ 1 / 2 → 0 < ζ → ζ ≤ η → p η ζ → q η ζ) : Moderate q :=
  (h.and (moderate_le 1 1)).imp fun _ h η e ζ z => k η ζ e.1 e.2 z.1 (by simpa using (h η e ζ z).2) (h η e ζ z).1

protected theorem all {α : Type*} [Finite α] {p : α → ℝ → ℝ → Prop} (h : ∀ a, Moderate (p a)) : Moderate fun η ζ => ∀ a, p a η ζ :=
  (Filter.eventually_all.2 fun a => (h a).eventually).exists.imp fun _ h η e ζ z a => h a η e ζ z

protected theorem «exists» (h : Moderate p) {η : ℝ} (e : 0 < η) (e' : η ≤ 1 / 2) : ∃ ζ > 0, ζ ≤ η ∧ p η ζ :=
  (h.mono (q := fun η ζ => ζ ≤ η ∧ p η ζ) fun _ _ _ _ _ => And.intro).elim fun C h => ⟨η ^ C, by positivity, h η ⟨e, e'⟩ _ ⟨by positivity, le_rfl⟩⟩

theorem trans (h : Moderate p) (k : Moderate q) : Moderate fun η ζ => ∃ ξ, ζ ≤ ξ ∧ ξ ≤ η ∧ p η ξ ∧ q ξ ζ := by
  obtain ⟨C, h⟩ := h.mono (q := fun η ζ => ζ ≤ η ∧ p η ζ) fun _ _ _ _ _ => And.intro
  obtain ⟨D, k⟩ := k.mono (q := fun η ζ => ζ ≤ η ∧ q η ζ) fun _ _ _ _ _ => And.intro
  refine ⟨C * D, fun η e ζ z => ?_⟩
  have h := h η e _ ⟨pow_pos e.1 C, le_rfl⟩
  have k := k _ ⟨pow_pos e.1 C, h.1.trans e.2⟩ ζ (by rwa [← pow_mul])
  exact ⟨_, k.1, h.1, h.2, k.2⟩

theorem step (h : Moderate p) (c : ℝ) (n : ℕ)
    (k : ∀ η ξ ζ, 0 < η → η ≤ 1 / 2 → 0 < ξ → ξ ≤ η → c * ξ ≤ η ^ n → 0 < ζ → ζ ≤ ξ → p ξ ζ → q η ζ) : Moderate q :=
  ((moderate_le c n).trans h).mono fun η ζ e e' z _ ⟨ξ, a, b, c, d⟩ => k η ξ ζ e e' (z.trans_le a) b c z a d

theorem slack (h : Moderate p) (c : ℝ) (n : ℕ) : Moderate fun η ζ => ∃ ζ' > 0, ζ ≤ ζ' ∧ ζ' ≤ η ∧ c * ζ ≤ ζ' ^ n ∧ p η ζ' :=
  (h.trans (moderate_le c n)).mono fun _ _ _ _ z _ ⟨ξ, a, b, c, d⟩ => ⟨ξ, z.trans_le a, a, b, d, c⟩

end RankTwoForms.Heights.Moderate
