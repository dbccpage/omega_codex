import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.NarrowInterval.ClosedSubspaceRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.NarrowInterval.IntervalTestInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.NarrowingStatement

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Narrow
open Products.First Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage Products.Lat.Product
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {w g o : Point} {τ : ι → Transport.Test H} {A δ η : ℝ}
  {K : Rounding F.first} {K' : Rounding F.second}

set_option maxHeartbeats 600000 in
theorem exists_shows {E E' : Stage F} (c : Lat.Copy E E') {J I} {Z : (K.on (K'.on E)).Sub} (has : (K.both K' E).Has g) (h : (K.family (K'.on E)).Def g J)
    (same : Agree g I (((c.pow K'.toMult).family K).map g J ⊔ (K.both K' E').bot)) (spans : ∀ e : Point, e .round = 0 → e .rest = 0 → Agree (g + e) (principal Z) ((K.both K' E).span e J)) :
    letI f := (c.pow K'.toMult).pow K.toMult; letI B := (K.both K' E).bot; letI B' := (K.both K' E').bot
    ∃ π J', f.IsCorner π ∧ Shows g f Z (J ⊔ B) J' ∧ Shows g f (K.both K' E).base B B' ∧ B' ≤ J' ∧ Agree g I (π.map J' ⊔ B') := by
  have m := (c.pow K'.toMult).maps_family K (by simp)
  have both := c.maps_both K K'
  obtain ⟨J', k, t⟩ := m.exists_tracks h
  have base : Shows g _ (K.both K' E).base (K.both K' E).bot (K.both K' E').bot := ⟨both.fine.plain (.bot has), both.fine'.plain (.bot has), .principal (both.base has),
    fun _ => ⟨(both.fine.gen _ has).le, .of_le (span_le ..)⟩⟩
  refine ⟨_, _, m.corner, ⟨(m.fine.plain h).sup base.source, (m.fine'.plain k).sup base.target, t.sup base.tracks, fun z => ?_⟩, base, le_sup_right,
    same.trans (((Agree.of_gap (m.gap_map h t)).sup (.refl _)).trans ?_)⟩
  · rw [span_sup]; exact (spans _ z.1 z.2).trans ((Agree.refl _).sup (base.agree z))
  · rw [((c.pow K'.toMult).corner.pow K.toMult).gc.l_sup, sup_assoc, sup_assoc]
    exact (Agree.refl _).sup ⟨.of_le (le_sup_of_le_right (sup_le (Order.Ideal.principal_le_iff.2 (le_sup_left (a := K.rel _))) le_rfl)),
      ((base.tracks.sits m.corner).sup_le (.of_le le_rfl)).mono le_rfl le_sup_right⟩

set_option maxHeartbeats 600000 in
theorem _root_.FormsAsCovers.Summit.Products.Second.narrows {b : Bounds d} (good : ∀ E, (K.both K' E).IsGood F.first b ∧ (K.both K' E).IsGood F.second b) {q : ℕ}
    (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) : Second.Narrows K K' q := fun _ η p => by
  have np : 0 < order F := by simp [order]
  have qp := mul_pos np wide.pos
  obtain ⟨C, even⟩ := exists_even F (q := q) (by omega)
  obtain ⟨D, regular⟩ := exists_eventually_isEven_of_isShut F b wide np
  obtain ⟨γ, pos, small⟩ := exists_pos_mul_lt p (2 * C * D + F.ruleNearThresholdCost (grid q 0 1 1) * (D + 3) + F.cost (grid q 0 1 1) * (3 * D + 5))
  refine ⟨_, qp, γ, pos, fun E E' c g J I Z prep slow h same shut _ _ spans τ A t a mem t' flaw => ?_⟩
  obtain ⟨j, l, e⟩ : ∃ j ≤ order F * q, Dir.one.by a = grid (order F * q) j 0 0 := by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by simpa using mem
    exacts [⟨0, by simp [grid]⟩, ⟨_, le_rfl, by generalize order F * q = Q at qp; simp [grid, qp.ne']⟩]
  rw [e] at t' flaw ⊢
  have has : (K.both K' E).Has g := shut.isDef.has
  have s : IsNice _ b := ⟨(c.maps_both K K').fine, good E⟩
  have s' : IsNice _ b := ⟨(c.maps_both K K').fine', good E'⟩
  obtain ⟨π, J', corner, top, base, le, same⟩ := exists_shows c has h same spans
  obtain ⟨_, old⟩ := (regular s slow.ge pos (s.isShut_bot has _ pos.le) (approx_bot s.fine has)).exists
  refine le_of_tendsto ((((trend shut.isDef s'.fine).tendsto_test_limUnder t').sub ((trend (.bot shut.isDef.has) s'.fine).tendsto_test_limUnder t')).sub_const _).abs (Nat.hyperfilter_le_atTop ?_)
  filter_upwards [regular s' slow.ge pos shut (approx_spec (s'.fine.plain shut.isDef)), regular s' slow.ge pos (s'.isShut_bot shut.isDef.has _ pos.le) (approx_spec base.target),
    top.eventually_pair (o := grid (order F * q) j 0 0) corner ((prep.pow _).pow _) t (by simp [IsPlain, grid]) pos base le (s'.fine.plain shut.isDef) same] with k x y z
  have u := even x l t t'; have v := even y l t t'
  have := t.nonneg
  grw [flaw, old.narrow j l, x.narrow j l, y.narrow j l] at z; grw [← small]
  rw [abs_le] at u v z ⊢; constructor <;> linarith only [u, v, z]

end FormsAsCovers.Summit.Products.Narrow
