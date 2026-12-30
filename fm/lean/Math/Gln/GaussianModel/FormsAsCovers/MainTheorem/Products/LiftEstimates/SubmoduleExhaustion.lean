import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.ResolutionFromCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ImageApproximation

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

def Copy.Exhausts (f : Copy w M M') : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] (Z : GradedSubmodules (power M κ)) ⦃a b c : Deg H⦄, IsConvex a.1 → IsAmple (Y.all.rich H) (b - a) → IsConvex (c - b).1 → ∀ ε > 0,
  ∃ (α : Type) (_ : Fintype α) (t : Deg H) (u : Slide (power M' α) (power M' κ) t), IsConvex (b - t).1 ∧
    (∀ ⦃x : Deg H⦄, IsConvex (x - b).1 → u.range.1 x ≤ copied f ((GradedSubmodules.gen (Z.1 a)).1 x)) ∧ ex (copied f ((GradedSubmodules.gen (Z.1 a)).1 c)) (u.range.1 c) ≤ ε

set_option maxHeartbeats 1600000 in
theorem Copy.exhausts [NeZero d] {g : Copy 1 M M'} (s : IsSheaf M) (s' : IsSheaf M')
    (k : ∀ (κ : Type) [Fintype κ] (Z : GradedSubmodules (power M κ)) ⦃a : Deg H⦄, IsConvex a.1 → ∃ W, g.Reaches a (GradedSubmodules.gen (Z.1 a)) W) : g.Exhausts := fun κ _ Z a b c p ample later ε pos => by
  have := s.plain.space; have := s'.plain.space
  obtain ⟨W, eq, -, cover, next⟩ := k κ Z p
  generalize GradedSubmodules.gen (Z.1 a) = G at eq ⊢
  have K0 : 0 < (d + 1) * (d + 1) := by positivity
  generalize (d + 1) * (d + 1) = K at next K0
  obtain ⟨r, am, hb⟩ : ∃ r, IsAmple (Y.all.rich H) r ∧ b = a + (3 * K : ℝ) • r :=
    ⟨_, ample.smul (show 0 < (3 * K : ℝ)⁻¹ by positivity), by rw [smul_inv_smul₀ (by positivity), add_sub_cancel]⟩
  obtain ⟨n, n0, dom⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually (am.eventually (c - a)))).exists
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos ((d + 1) ^ n : ℝ)
  replace am := am.smul (Nat.cast_pos.2 K0)
  obtain ⟨t, v, av, lo, hi, l, u, le, near⟩ := cover (a := a + (2 * K : ℝ) • r) am (convex_of am.cv) η η0
  have above {x : Deg H} (q : IsConvex (x - b).1) : IsAmple (Y.all.rich H) (x - (v + t)) := by
    convert am.add (show _ + _ ∈ _ from convex_add q hi rfl) using 1; rw [hb]; module
  replace eq {x : Deg H} (q : IsConvex (x - b).1) := eq (a := x) (by convert ample.add (show _ - _ ∈ _ from q) using 1; module)
  refine ⟨Fin l, inferInstance, t, slides u, convex_add (above (x := b) convex_zero).cv av.cv, fun x q => le_subspaceCopy_of_excess_nonpos g (convex_add (convex_add q ample.cv rfl) p) ?_, ?_⟩
  · have := (ex_map ((slides u).app _ (x - t + t)) ⊤ (W.1 _)).trans_le ((s'.pow (Fin l)).generates (twistedComap (slides u) W) (b := x - t) av
      (by rw [sub_sub, add_comm]; exact above q) (LinearMap.range_le_iff_comap.1 le).ge)
    rwa [sub_add_cancel, Submodule.map_top, eq q] at this
  obtain ⟨e, ae, hc⟩ : ∃ e, IsAmple (Y.all.rich H) e ∧ c = v + t + (n : ℝ) • e :=
    ⟨_, (above later).smul (show 0 < (n : ℝ)⁻¹ by positivity), by rw [smul_inv_smul₀ (by positivity), add_sub_cancel]⟩
  have narrow : IsConvex (r - e).1 := convex_of (convex_smul (a := (n : ℝ) • (r - e)) (convex_add (convex_add dom.minus lo rfl) (convex_add av.cv am.cv rfl) (by rw [hc]; module))
    (inv_nonneg.2 n.cast_nonneg)) (inv_smul_smul₀ (by positivity) _).symm
  have main (j : ℕ) : ex (W.1 (v + t + j • e)) ((slides u).range.1 _) ≤ (d + 1) ^ j * η := by
    induction j with
    | zero => rw [zero_nsmul, add_zero, pow_zero, one_mul, Slide.range_apply _ rfl]; exact near
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc, pow_succ', mul_assoc]
      exact (next ae (convex_add (convex_add (convex_nsmul narrow K) lo rfl) (convex_add av.cv (convex_nsmul ae.cv j) rfl)) _).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  rw [← eq later, hc, Nat.cast_smul_eq_nsmul]; exact (main n).trans small.le

namespace Copy.Exhausts

variable {f : Copy w M M'} (k : f.Exhausts) (s₀ : IsSheaf M) (s' : IsSheaf M')
include k s₀ s'

set_option maxHeartbeats 800000 in
theorem trans {w' w''} (g : Copy w' M' M₁) {F : Copy w'' M M₁} (e : ∀ a u, F.lim a a u = g.lim a a (f.lim a a u)) (w0 : 0 < w') (s₁ : IsSheaf M₁) : F.Exhausts :=
  fun κ _ Z a b c p am later ε pos => by
  have := s₀.plain.space; have := s'.plain.space; have := s₁.plain.space
  obtain ⟨α, _, t, u, cv, le, near⟩ := k Z p am later _ (div_pos pos w0)
  have row {x : Deg H} (q : IsConvex (x - b).1) : IsConvex x.1 := convex_add (convex_add q am.cv rfl) p
  refine ⟨α, ‹_›, t, g.slide u, cv, fun x q => ?_, ?_⟩
  · rw [g.slide_range u (convex_add q cv) (row q), ← subspaceCopy_subspaceCopy f (row q) g F (e x)]; exact subspaceCopy_mono g (le q)
  · rw [g.slide_range u (convex_add later cv) (row later), ← subspaceCopy_subspaceCopy f (row later) g F (e c), excess_subspaceCopy g (row later)]; exact (le_div_iff₀' w0).1 near

omit s' in
set_option maxHeartbeats 800000 in
theorem pow (ι : Type) [Fintype ι] [DecidableEq ι] : (f.pow ι).Exhausts := fun κ _ Z a b c p am later ε pos => by
  have := s₀.plain.space; have := s₀.lengths
  obtain ⟨α, _, t, u, cv, le, near⟩ := k (GradedSubmodules.map (uncurry M κ ι) Z) p am later ε pos
  obtain ⟨v, e⟩ := exists_curried u
  have row {x : Deg H} (q : IsConvex (x - b).1) : IsConvex x.1 := convex_add (convex_add q am.cv rfl) p
  rw [← e, map_apply _ Z, ← map_gen] at le near
  refine ⟨α, ‹_›, t, v, cv, fun x q => (Submodule.map_le_map_iff_of_injective (uncurry_injective x) ..).1 ((le q).trans (subspaceCopy_pow_map_uncurry f (row q) _).ge), ?_⟩
  rw [← ex_injective (uncurry_injective c), subspaceCopy_pow_map_uncurry f (row later)]; exact near

set_option maxHeartbeats 800000 in
theorem exists_true (Z : GradedSubmodules (power M κ)) (p : IsConvex a.1) (am : IsAmple (Y.all.rich H) (b - a)) :
    ∃ W : GradedSubmodules (power M' κ), ∀ c : Deg H, IsConvex (c - b).1 → W.1 c = copied f ((GradedSubmodules.gen (Z.1 a)).1 c) := by
  have := s₀.plain.space; have := s'.plain.space
  refine (exists_inside (M := power M' κ) {c | IsConvex (c - b).1} (f.rows (GradedSubmodules.gen (Z.1 a)))).imp fun W eq c later => eq c later fun x q y _ =>
    Submodule.map_le_iff_le_comap.1 (le_subspaceCopy_of_excess_nonpos f (convex_add (convex_add q am.cv rfl) p) (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_))
  obtain ⟨α, _, t, u, -, le, near⟩ := k Z p am later ε pos
  exact (ex_map ..).trans_le ((ex_mono le_rfl ((u.range.2 c x y).trans (Submodule.comap_mono (le q)))).trans near)

end Copy.Exhausts

end FormsAsCovers.Summit.Products.Rough
