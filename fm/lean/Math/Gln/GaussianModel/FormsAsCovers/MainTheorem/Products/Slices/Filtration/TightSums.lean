import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.TightSubspaces

namespace FormsAsCovers.Summit.Products.Lat.Flight
open Row Finset

variable {L : Type} [Row L] {w : Weight} {e e' δ U m : ℝ}

theorem tight_split {ι : Type} [Fintype ι] {P Q : ι → L} (t : Tight w P Q e) : ∃ u : ι → ℝ, ∑ i, u i ≤ 3 * e ∧ ∀ i, Tight w (P i) (Q i) (u i) := by
  have key : w.val P ≤ ∑ i, w.least (P i) (Q i) + e := le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨τ, τp, small⟩ := exists_pos_mul_lt pos (Fintype.card ι : ℝ)
    choose N n using fun i => exists_least w (t.le i) τp
    have b := sum_le_sum (s := univ) fun i _ => (least_iff.1 (n i)).2.2
    rw [← w.val_pi N, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at b
    linarith [t.least.le (Y := N) (fun i => (n i).left) fun i => (n i).right]
  refine ⟨fun i => w.val (P i) + w.val (Q i) - 2 * w.least (P i) (Q i), ?_, fun i =>
    ⟨⟨le_rfl, t.le i, fun N a b => by linarith [w.least_le a b, w.least_le (t.le i) le_rfl]⟩, by linarith [w.least_le le_rfl (t.le i)]⟩⟩
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← w.val_pi P, ← w.val_pi Q]; linarith [t.top]

structure HasBoundedSlopes₂ (θ : Weight) (U : ℝ) (P Q : L) (m e : ℝ) : Prop extends Capped θ U P Q e where
  top : θ.val Q ≤ θ.val P + e
  size : len Q - len P ≤ m

theorem HasBoundedSlopes₂.mono {P Q : L} (h : HasBoundedSlopes₂ w U P Q m e) (l : e ≤ e') : HasBoundedSlopes₂ w U P Q m e' := ⟨⟨h.low.mono le_rfl l, by linarith [h.mean]⟩, by linarith [h.top], h.size⟩

theorem exists_tight_image {C : ℝ} (Cp : 0 ≤ C) (pos : 0 < δ) : ∃ γ > 0, ∀ {L L' L'' : Type} [Row L] [Row L'] [Row L''] {θ : Weight} {κ m e : ℝ} {S : L → L'} {T : L → L''} {P Q : L},
    0 < m → e ≤ γ * m → κ ∈ Set.Icc 0 C → IsSpan S → IsSpan T → (∀ N, wide N = len (S N)) → Tight (θ.both κ) P Q e → HasBoundedSlopes₂ θ C P Q m e → HasBoundedSlopes₂ θ C (S P) (S Q) m e →
    HasBoundedSlopes₂ θ C (T P) (T Q) m e → (∀ ⦃N⦄, P ≤ N → N ≤ Q → len (T Q) - len (T N) ≤ C * (len Q - len N + (len (S Q) - len (S N)) + γ * m)) → Tight θ (T P) (T Q) (δ * m) := by
  obtain ⟨u, up, h⟩ := exists_balanced.{0, 0, 0} Cp pos
  obtain ⟨γ, γp, a, b⟩ : ∃ γ, 0 < γ ∧ γ ≤ u / 2 ∧ γ ≤ δ := ⟨min (u / 2) δ, by positivity, by simp, by simp⟩
  refine ⟨γ, γp, fun {L L' L'' _ _ _ θ κ m e S T P Q} mp small k s t w sum first last mid rows => ?_⟩
  have ep := sum.least.nonneg
  have le : 2 * e ≤ u * m := by nlinarith
  refine ⟨⟨le_rfl, t.mono sum.le, h mp k s t ⟨sum.le, fun N a b => ?_, by linarith [first.mean], ?_⟩ (last.mono (by linarith)).1 (mid.mono (by linarith)).1
    (fun N x y => (rows x y).trans (by gcongr; linarith)) first.size mid.size⟩, by nlinarith [mid.top]⟩
  · have := sum.last.le a b
    simp only [Weight.val_both, w] at this; linarith
  · have := sum.least.le sum.le le_rfl
    simp only [Weight.val_both, w] at this; linarith [first.top]

end FormsAsCovers.Summit.Products.Lat.Flight
