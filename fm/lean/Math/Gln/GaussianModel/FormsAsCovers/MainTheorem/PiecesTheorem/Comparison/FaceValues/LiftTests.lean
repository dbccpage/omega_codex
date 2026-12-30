import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.FactorsCommute
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.ChangeOfConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.TwistedTestLinear
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.CommonChoices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.InvertedPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.TopModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ValuesFromDensities

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)
open FormsAsCovers.Summit.Prime.Term (Floor Footing)
open FormsAsCovers.Summit.Generic (Sums Doubles)
open RamanujanBound (BigLength)

variable {G : Main.Given} (C : Main.Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → Main.Choices.signs)

def IsGroundTest {H : (Summit.convex C.Top).Convex} (z : Deg H) (t : Summit.Generic.Test (C.top.self.all.axes H)) : Option (Fin 2) → Prop
  | some i => ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums C.top.self z (C.chosenFactorData s i (a i).1).1 (Fibres.points (C.factorParameters a (some i)).lines) (t (R := R))
  | none => ∃ (i : Fin 2) (u : Summit.Generic.Test (C.top.self.all.axes H)) (ξ ζ : _), Fibres.points (C.factorParameters a none).lines = ξ * ζ ∧
      ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums C.top.self z (C.chosenFactorData s i.rev (a i.rev).1).1 ζ (u (R := R)) ∧
        Doubles C.top.self z (C.chosenFactorData s i (a i).1).1 ξ (u <| Tests.Cox.IsomorphismClass.out ·) (t (R := R))

abbrev _root_.FormsAsCovers.Summit.Generic.Test.shifted {P : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {H} (t : Summit.Generic.Test (X.self.all.axes H)) (Y : X.Over) (o : Deg H) :
    Summit.Generic.Test (Y.all.axes H) := fun R _ _ _ E => t.above Y ((Shear.tw (Y.all.axes H) R o).obj E)

set_option maxHeartbeats 1600000 in
theorem eventually_above : ∀ᶠ H : (Summit.convex C.Top).Convex in polars C.Top, (∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1) → ∀ (Y : C.top.Over) {z W : Deg H} (o) {t : Summit.Generic.Test (C.top.self.all.axes H)} {k},
    z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ → IsGroundTest C s a z t k →
    (∀ (b : ℕ) ⦃h⦄, Transport.IsAmple (Y.all.rich H) h → Summit.Generic.IsNatural (Y.all.rich H) (Summit.Generic.kind Y z (b • W)) h (t.shifted Y o)) ∧
    ∀ (D : Summit.Generic.Scale ℕ (Y.all.rich H)) {l : ℝ}, l ≠ 0 → (∀ i, ∃ b : ℕ, D.κ i = Summit.Generic.kind Y z (b • W)) → 
      (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), D.t E = l⁻¹ * t.shifted Y o E) →
      FibreRefinement.IsLinearTest C.N G.φ (factorConditions C s a k).factors (cutoffAt G.n C.bandData.ρ s) (fun p => (C.pr (C.place 0 p)).det) (C.factorParameters a k).lines l (Products.Rough.shift o) D := by
  have cut := C.bandData.suits.cutoff.cutoffAt (n := G.n) s
  have det (i j) : (fun p => (C.pr (C.place i p)).det) = fun p => (C.pr (C.place j p)).det := funext fun _ => C.T.det_twin _ i j
  filter_upwards [eventually_all.2 fun i => (C.chosenFactorData s i (a i).1).within.comap Deg,
    eventually_all.2 fun i => FormsAsCovers.Summit.Prime.Lift.natural_of_sums (d := C.dim) (C.chosenFactorData s i (a i).1) (Fibres.points (C.factorParameters a (some i)).lines),
    eventually_all.2 fun i => FibreRefinement.eventually_linearTest (d := C.dim) (C.chosenFactorData s i (a i).1) C.bandData.suits.tame cut (C.family_top i) G.two_le,
    eventually_all.2 fun i => Summit.Generic.natural_of_doubles C.dim (C.chosenFactorData s i (a i).1) (C.chosenFactorData s i.rev (a i.rev).1),
    eventually_all.2 fun i => FibreRefinement.eventually_twistedDouble C.dim (C.chosenFactorData s i (a i).1) (C.chosenFactorData s i.rev (a i.rev).1) C.bandData.suits.tame cut ⟨C.family_top _, C.family_top _⟩
      (congrFun (det _ _)) G.two_le,
    FibreRefinement.eventually_swap C.dim (a := (a 1).1) (b := (a 0).1) C.bandData.suits.tame cut ⟨C.family_top 1, C.family_top 0⟩ ⟨det 1 0, rfl⟩ G.two_le]
    with H within natural linear naturals linears swap large Y z W o t k ez eW h
  have unit : Limit.IsConvex z.1 ∧ 0 ≤ z.1 := ez ▸ ⟨(Summit.Near.Top.plus_legs C).1.1, (Summit.Near.Top.plus_legs C).1.2⟩
  have sees (i) := FormsAsCovers.Summit.Prime.Strong.seesOnly_top C i Y large unit.1 ez.ge
  have twist (k : (∃ L, Summit.Generic.IsBounded Y z W (t.above Y) L) ∧ ∀ (b : ℕ) ⦃h⦄, Transport.IsAmple (Y.all.rich H) h →
      Summit.Generic.IsNatural (Y.all.rich H) (Summit.Generic.kind Y z (b • W)) h (t.above Y)) (b : ℕ) ⦃h⦄ (am : Transport.IsAmple (Y.all.rich H) h) :
      Summit.Generic.IsNatural (Y.all.rich H) (Summit.Generic.kind Y z (b • W)) h (t.shifted Y o) := by
    obtain ⟨⟨_, bounded⟩, natural⟩ := k
    obtain ⟨⟨L, L0, k⟩, x, dom⟩ := And.intro ((eventually_gt_atTop 0).and (bounded.unit natural am)).exists (am.eventually o).exists
    have c0 := Transport.cost_twist_constant_pos C.dim x
    refine (congrArg (Summit.Generic.IsNatural (Y.all.rich H) _ h) ?_).mp (((k b h (by simp)).twist am dom).natural.smul (mul_pos c0 L0))
    funext R _ _ _ E
    exact (show ∀ {c x : ℝ}, 0 < c → c * L * (c⁻¹ * (x / L)) = x by intros; field) c0
  cases k with
  | some i =>
    have sums (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] := Summit.Generic.sums_above Y _ (within i) unit.1 unit.2 (t := t) (h R)
    refine ⟨twist (natural i eW unit.1 unit.2 (sees i) sums), fun D l l0 kinds eq => ?_⟩
    rw [det 0 i]
    exact linear i D eW unit.1 unit.2 (sees i) kinds l0 fun R _ _ _ => ⟨_, sums R, fun E => by rw [eq]; exact (mul_inv_cancel_left₀ l0 _).symm⟩
  | none =>
    obtain ⟨i, u, ξ, ζ, split, both⟩ := h
    replace both (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] := And.intro (Summit.Generic.sums_above Y _ (within i.rev) unit.1 unit.2 (both R).1)
      (Summit.Generic.doubles_above Y _ (within i) unit.1 unit.2 (both R).1 (both R).2)
    refine ⟨twist (naturals i eW unit.1 unit.2 (sees _) (sees _) both), fun D l l0 kinds eq => ?_⟩
    have last := linears i D (l := l) (o := o) eW unit.1 unit.2 ⟨sees _, sees _⟩ kinds split fun R _ _ _ => ⟨(both R).1, (both R).2, eq R⟩
    rw [det i 0] at last
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [last, swap last]

end FormsAsCovers.Summit.Fibres.Finer
