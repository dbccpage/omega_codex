import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ApproximateTestInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.DefinableModules

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Narrow
open Products.First Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage Products.Lat.Product
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {w g o : Point} {τ : ι → Transport.Test H} {A δ η : ℝ}
  {E : Stage F} {c : Lat.Copy W E} {π : E.Endo 0} {J B : W.Part} {I J' B' : E.Part} {Z U : W.Sub}

abbrev IsPlain (o : Point) : Prop := o .round = 0 ∧ o .rest = 0

theorem IsPlain.add (h : IsPlain g) (k : IsPlain o) : IsPlain (g + o) := by simp [IsPlain, h.1, h.2, k.1, k.2]

theorem IsPlain.box (h : IsPlain w) (m : o ∈ F.wideBox w) : IsPlain o := by
  choose f _ e using Frame.mem_grid.1 m
  simp [IsPlain, ← e, h.1, h.2]

variable (c g) in
structure Shows (Z : W.Sub) (J : W.Part) (J' : E.Part) : Prop where
  source : W.plain.Def g J
  target : E.plain.Def g J'
  tracks : c.Tracks g J J'
  agree {e : Point} : IsPlain e → Agree (g + e) (principal Z) (span e J)

namespace Shows

variable (h : Shows g c Z J J')
include h

theorem spec (π : E.Endo 0) : Approx g (π.map J') (approx g (π.map J')) := approx_spec (add_zero g ▸ h.target.plain_map π)

variable (corner : c.IsCorner π) (prep : c.IsPrepared) (b : F.Bounds w τ A) (z : IsPlain o) (pos : 0 < δ)
include corner prep b z pos

theorem eventually_corner : ∀ᶠ j in atTop, letI Y := approx g (π.map J') j
    quotientIrregularity w (g + o) Y ≤ quotientIrregularity w (g + o) Z + δ ∧ |test τ w (g + o) Y - test τ w (g + o) Z| ≤ F.ruleNearThresholdCost w * A * (quotientIrregularity w (g + o) Z + δ) := by
  have tame j e : (approx g (π.map J') j).IsTame (g + o + e) := add_assoc g .. ▸ (h.spec π).tame j _
  have near {η : ℝ} (p : 0 < η) : ∀ᶠ j in atTop, ∀ e ∈ F.wideBox w, ∃ S S', c.Holds (g + o + e) S S' ∧ jump (g + o + e) S + jump (g + o + e) (π.push S') +
      gap (g + o + e) (principal Z) (principal S) + gap (g + o + e) (principal (approx g (π.map J') j)) (principal (π.push S')) ≤ η := (F.wideBox w).eventually_all.2 fun e m => by
    have k := z.add (IsPlain.box b.plain m)
    replace p : 0 < η / 7 := by positivity
    filter_upwards [eventually_holds corner h.source h.target h.tracks k p, (((approx_spec h.source).tends _).congr (h.agree k).symm.gap).eventually_le_const p] with j ⟨S, S', holds, x⟩ y
    rw [add_assoc]; rw [gap_comm] at y
    exact ⟨S, S', holds, by linarith [gap_le_add (g + (o + e)) (principal Z) (principal (approx g J j)) (principal S)]⟩
  refine .and ?_ ((near pos).mono fun j k => b.copy corner (fun e m => ⟨tame j e, k e m⟩) prep pos.le)
  simp only [fun j => defect_eq_sum_fault_of_isTame (tame j)]
  refine (Under.sum fun e m => Under.sum fun i n ε p => ?_).mono (fun _ => le_rfl) (le_add_of_nonneg_left (sum_nonneg fun _ _ => jump_nonneg ..)) δ pos
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (2 ^ ((F.axis i).r + 2))
  refine (near p).mono fun j k => (fault_copy corner _ _ fun T => ?_).trans (add_le_add le_rfl small.le)
  obtain ⟨S, S', holds, l⟩ := k _ (F.add_mem_wideBox m (F.axis i).i (card_le_span (mem_filter.1 n).2 T))
  rw [add_assoc _ e]
  exact ⟨S, S', holds, (le_add_of_nonneg_left (add_nonneg (jump_nonneg ..) (jump_nonneg ..))).trans ((add_assoc ..).ge.trans l)⟩

theorem eventually_pair (k : Shows g c U B B') (le : B' ≤ J') (i : E.plain.Def g I) (same : Agree g I (π.map J' ⊔ B')) : ∀ᶠ j in atTop,
    |test τ w (g + o) (approx g I j) - test τ w (g + o) (approx g B' j) - (test τ w (g + o) Z - test τ w (g + o) U)| ≤
      (F.ruleNearThresholdCost w + F.cost w) * A * (quotientIrregularity w (g + o) Z + quotientIrregularity w (g + o) U + 2 * δ) + F.cost w * A * (quotientIrregularity w (g + o) (approx g I j) + quotientIrregularity w (g + o) (approx g B' j) + 2 * δ) := by
  have u := k.spec π; have y := h.spec π; have u' := approx_spec k.target; have y' := approx_spec i
  have into e : gap (g + e) (span e (π.map B')) (span e (π.map J') ⊓ span e B') = 0 := by
    refine gap_eq_zero.2 ⟨((Sits.of_le (span_mono e (π.gc.monotone_l le))).inf ((k.tracks.sits corner).span e)).mono (le_inf le_rfl le_rfl) le_rfl, ?_⟩
    have a := excess_inf_right₂ (g + e) (span e (π.map J')) (span e B') (span e (π.map B'))
    have b := (Endo.endo_excess_map_eq_comap corner.shift (g + e) (π.map (span e J')) _).trans_le (excess_mono₂ le_rfl (π.gc.le_u_l (span e B')) _)
    have s := (Sits.of_le (le_refl (span e (π.map J')))).excess_le_excess₂ ((((k.tracks.sits corner).span e).inf (.of_le le_rfl)).mono (le_inf le_rfl le_rfl) le_rfl)
    rw [add_zero] at b
    replace b := ((corner.sits_map ..).excess_le_excess₂ (.of_le le_rfl)).trans b
    rw [π.map_span, π.map_span] at b
    exact show _ ≤ _ by linarith
  have pull (N : E.Sub) : (Scalar.one E).endo.pull N = N := eq_of_forall_le_iff fun _ => by rw [← Endo.gc_push, Scalar.push_one]
  filter_upwards [h.eventually_corner corner prep b z pos, k.eventually_corner corner prep b z pos,
    Under.sum (s := F.wideBox w) (fun e _ => (u.tends (o + e)).under ((y.tends _).inf (u'.tends _))) δ pos,
    Under.sum (s := F.wideBox w) (fun e _ => (y'.tends (o + e)).under ((y.tends _).sup (u'.tends _))) δ pos] with j ⟨f₁, t₁⟩ ⟨f₂, t₂⟩ a₁ a₂
  simp only [into, ← span_sup, (same.span _).gap, sum_const_zero, zero_add] at a₁ a₂
  simp only [← add_assoc g] at a₁ a₂
  have t := b.map (g := g + o) (U := approx g (π.map B') j) (Z := approx g (π.map J') j) (U' := approx g B' j) (Z' := approx g I j) (Scalar.one E).endo (i.has.pos.add o) fun e _ => by
    rw [add_zero, add_assoc]; exact ⟨u.tame j _, y.tame j _, u'.tame j _, y'.tame j _⟩
  have := b.nonneg
  rw [add_zero, pull, Scalar.push_one, apart, apart] at t; grw [f₁, f₂, a₁, a₂] at t
  rw [abs_le] at t t₁ t₂ ⊢; constructor <;> linarith only [t, t₁, t₂]

end Shows

end FormsAsCovers.Summit.Products.Narrow
