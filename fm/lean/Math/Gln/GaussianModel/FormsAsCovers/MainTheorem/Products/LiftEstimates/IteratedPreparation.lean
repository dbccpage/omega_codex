import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SubmoduleExhaustion

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)
open First (mat mat_apply entries mat_entries entries_mat mat_comp range_mat limAll limAll_mat limAll_comp copied subspaceCopy_mono subspaceCopy_le_of_excess_eq_zero subspaceCopy_range exists_le_range_excess_eq_zero subspaceCopy_map
  subspaceCopy_bot subspaceCopy_sup length_subspaceCopy excess_subspaceCopy subspaceCopy_subspaceCopy)
open Spans (Slide)

variable {P κ ι α β : Type} [Divisors P] {d m n R : ℕ} {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w δ ε : ℝ}
  {a b c h s t : Deg H} [Fintype κ] [Fintype ι] [Fintype α] [Fintype β]
open Summit.Model (dim)
open Summit.Model.Over (Kernels)

structure Copy.Pads (f : Copy 1 M M') (ε : ℝ) : Prop where
  keeps (n₀ : ℕ) : f.Keeps n₀
  rows ⦃a : Deg H⦄ : IsConvex a.1 → dim M' a = dim M a + ε * X.vol a ∧
    ∀ ⦃v : Deg H⦄ ⦃r δ : ℝ⦄, IsConvex v.1 → 0 < δ → Kernels M a (v + δ • (convex P).polar H) r → Kernels M' a v r

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_deep [NeZero d] : ∃ (N : ℕ → ℕ) (C : ℕ → ℝ), ∀ (n : ℕ) {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {ε : ℝ}, IsSheaf M → X.IsBig H → 0 < ε →
    ∃ (Y' : X.Over) (M' : Y'.Mod H) (f : Copy 1 M M'), f.Deep N C n ∧ f.Exhausts ∧ f.Pads ε := by
  obtain ⟨N, C, step⟩ := exists_prepare d
  refine ⟨N, C, fun n => ?_⟩
  induction n with intro P _ X Y H M ε s big pos
  | zero => obtain ⟨Y', M', g, s', x, y, k⟩ := step s big pos; exact ⟨Y', M', g, .zero s s' one_pos, Copy.exhausts s s' fun κ _ Z => (k κ Z).1, x, y⟩
  | succ n ih =>
    obtain ⟨Y₁, M₁, g, s₁, keeps, rows, cover⟩ := step s big (half_pos pos)
    obtain ⟨Y', M', f, deep, -, pads⟩ := ih s₁ big (half_pos pos)
    have := s.plain.space; have := s₁.plain.space
    refine ⟨Y', M', { g.trans f with rank u p q := ((g.trans f).rank u p q).trans (by rw [one_mul]) }, .succ (g := g) s (fun κ _ Z L h c δ am δ0 first near => ?_) deep fun _ _ => rfl,
      (Copy.exhausts s s₁ fun κ _ Z => (cover κ Z).1).trans s s₁ f (fun _ _ => rfl) one_pos deep.sheaves.2.1,
      fun n₀ a b φ p q l => ?_, fun a p => ⟨by rw [(pads.rows p).1, (rows p).1]; ring, fun v r δ c δ0 k => (pads.rows p).2 c (half_pos δ0)
        ((rows p).2 (convex_add c (convex_smul (a := (convex P).polar H) H.2 (half_pos δ0).le) rfl) (half_pos δ0) (by rwa [add_assoc, ← add_smul, add_halves]))⟩⟩
    · obtain ⟨α, _, u, le, reg, size⟩ := (cover κ Z).2 L am δ0 (convex_less am.cv first _) near
      rw [show twistedMap (slides u) ⊤ = (slides u).range from GradedSubmodules.ext fun _ => Submodule.map_top _] at le reg size
      refine ⟨α, ‹_›, slides u, ⟨fun p => le _ (convex_of p), fun {b} m => ?_⟩, reg⟩
      rw [ex_of_le (le _ (convex_of m.1)), length_subspaceCopy g (convex_row am.cv first m.1)]; linarith only [size b m]
    change f.lim a b (g.lim a b _) = _ ∘ₗ f.lim a a (g.lim a a .id)
    rw [keeps n₀ p q l, f.comp p p, pads.keeps n₀ p q l, LinearMap.comp_assoc, ← f.comp p p]; rfl

end FormsAsCovers.Summit.Products.Rough
