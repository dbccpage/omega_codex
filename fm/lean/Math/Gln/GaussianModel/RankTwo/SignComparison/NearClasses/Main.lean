import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.ProductComparison
import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Halving
import Gln.GaussianModel.RankTwo.Lift.Main

namespace RankTwoForms.Stage
open GaussianFoundations GaussianFoundations.Galois Maass Points Descent Filter Heights Lift Lift.Near Same Same.Near Real
variable (X : Stage) (diagonals : HasDiagonals X.S) {φ : Lattices.Lat → ℝ} (type : IsType φ)
include diagonals type

theorem exists_gives : ∃ 𝒥 : Same.Near.Series X.L X.S, (∀ a n, X.Q.IsFn₂ (𝒥.J a n)) ∧
    ∀ 𝓔, (𝓔 = .id _ _ ∨ ∃ a : Leg, (a : ℝ) ≤ 1 ∧ 𝓔 = .turn X.Θ _ a) → ∀ᶠ F in typicalFar X.W, Thrice F (𝒥.Gives X.R φ 𝓔) := by
  have := X.Q.hasMembers X.same X.Y
  obtain ⟨j, k⟩ := typical_ready X.Q X.R X.same X.moves
  refine Same.Near.exists_gives (j := j) X.same X.moves diagonals type (((frequently_isFine _).and_eventually k).mono fun F ⟨f, k⟩ => ?_)
  obtain ⟨𝒢, -, ℬ, r⟩ := k f
  obtain ⟨_, sections, bases⟩ := r.exists_sections zero_lt_one
  have frames := r.hasFrames zero_lt_one; have seeds := r.hasSeeds zero_lt_one
  have twisted := twistedBlocks.hasTwisted (Heights.Legs.hasKits (r.fits zero_lt_one) bases) frames (Exponents.hasSeparatingSections_of_even frames bases sections seeds.even) sections
  exact ⟨𝒢, ℬ, r, (hasLift (Lift.Fixed.hasFixed twisted bases frames (r.hasMultipliers zero_lt_one) seeds le_rfl zero_lt_one) r.typical.poised seeds).hasDemands⟩

theorem hasNear : HasNear X.R X.Q φ where
  shallow := by
    obtain ⟨𝒥, fn, h⟩ := X.exists_gives diagonals type
    refine ⟨_, h _ (.inl rfl), fun P B h => ?_⟩
    obtain ⟨f, good, rfl⟩ := exists_chosen B
    exact (Thrice.exists_near h fn (.mirrored X.R P.ξ) good).imp fun _ => And.left
  deep depths := by
    have m (i) : MeasurableSet (level φ i) := (measurableSet_lt measurable_const type.measurable).iff (.const _)
    choose V mV proper close using fun a : _ × ℕ => Lift.Near.exists_proper (m a.1) (Nat.one_div_pos_of_nat (n := a.2))
    choose α _ J _ _ s typ u usu shape index out using fun a => X.hasSeries depths (V a) (mV a) (proper a)
    obtain ⟨c, far, -, good, usual, slow⟩ := exists_stages_slow (W := X.W) (p := fun _ _ => True)
      (eventually_countable_forall.2 fun a => slow_eventually (q := fun _ => (· ∈ u a)) (.of_forall fun _ => usu a)) (by simp)
    refine ⟨_, eventually_countable_forall.2 typ, good, usual, fun P B n A typ l mem => ?_⟩
    exact (exists_isNear (classes diagonals) type _ m mV close P.ξ.1).imp fun _ h => h B.shallow A.spec rfl fun a =>
      out a _ P B n A _ (Coeff.id _) (fun k => A.red (ulim P.𝒰 fun i => J a (index a P.ξ k) (n i) (P.p i).frob)) (typ a) rfl l
        (slow ⟨P.toFar, n, _, far.comp l⟩ rfl mem a) fun _ => rfl

theorem reciprocal : ∀ᶠ F in typicalFar X.W, ∀ f (good : F.IsGood X.R f), ∃ η, Reciprocal X.Q φ good η ∧
    ∀ (E : Coeff X.S) (e : E.Hom (huge good 0).coeff), Homogeneous X.Q e → Halves φ e (η 0) := by
  obtain ⟨𝒥, fn, all⟩ := X.exists_gives diagonals type
  have turn b a n : X.Q.IsFn₂ ((End.turn X.Θ X.S b).op (𝒥.J a n)) := by
    convert (fn a n).mirror.scale (posn b.log) (posn b.log); ext t : 1; simp [Square.scale, Square.mirror, X.Θ.tr_tr _ _ ((fn a n).mem _)]
  filter_upwards [all _ (.inr ⟨1, by simp, rfl⟩), all _ (.inr ⟨.real (1 / 2), by rw [Leg.coe_real] <;> norm_num, rfl⟩)] with F h k f good
  let v (ξ : LogLeg) := View.scaled X.Θ X.R (mul_one (Leg.exp ξ))
  choose η near _ using fun ξ => h.exists_near (turn 1) (v ξ) good
  refine ⟨η, ⟨fun ξ _ => near ξ, (all _ (.inl rfl)).mono ?_⟩, fun E e ⟨σ, e', comm, m⟩ => ?_⟩
  · rintro _ k - P B η' rfl near' E e e' m
    obtain ⟨_, good', rfl⟩ := exists_chosen B
    refine k.inner_eq h (fun a n => ⟨fn a n, fn a n, turn ..⟩) (.mirrored X.R P.ξ) (v _) (good := good') near' (near _) e e' ⟨m.testScaleEq, m.const, fun a => ?_⟩
    simpa [Square.scale, X.Θ.tr_zero (a.mem _), ← sub_eq_add_neg, -posn_apply] using m.fn (a.scale 0 (-posn P.ξ))
  let w := View.scaled X.Θ X.R (ξ := 0) (one_mul (Leg.real (1 / 2)))
  obtain ⟨η', near', -⟩ := k.exists_near (turn _) w good
  exact ⟨σ, e', η', comm, near', fun ν => (h.inner_eq k (fun a n => ⟨fn a n, turn .., turn ..⟩) (v 0) w (near 0) near' e e' (by simpa only [Leg.log_one, _root_.map_zero, add_zero] using! m) ν).symm⟩

end RankTwoForms.Stage
