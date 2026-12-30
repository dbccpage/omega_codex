import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.RayRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.CommonChoices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Transport Model Model.Over Yoneda
open Summit.Main (Given Choices choices)
open Grand.Limit (Divisors majorant)
open GaussianFoundations.Laurent (OpField)
open Fibres (polars)
open Fibres.Finer.FibreRefinement (AreLegs Slant IsPencilRay)

set_option maxHeartbeats 800000 in
open Grand.Variety in
theorem _root_.FormsAsCovers.Summit.Prime.Term.RegularPieceModule.exists_cleared {P K : Type} [Divisors P] [OpField K] {d m M : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Grand.HasField m]
    [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero M] [NeZero m] {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ V} {R : Generic.PullbackFormula V pr F σ}
    [Consts Y.C K] [Serves Y.C K] {S : Exchange Y.C K} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {E : Y.Mod H} {Z : Products.GradedSubmodules E} {ω c h s} {U : Term.Piece N Z ω c h s} {j}
    (Λ : Term.RegularPieceModule U j) {ξ t} {z W g u v : Deg H} (test : IsRooted (X := X) R ξ z W t) (𝔸 : Ends.Scalars X.self (ω.step • h)) (image : U.axes.x = (rooted Y <| 𝔸.x ·))
    (divides : ∀ Y : X.Over, Products.Lat.Divides Y (rooted Y <| 𝔸.x ·) ↑(ω.step • h) (d • (ω.step • h).1)) (am : IsAmple (X.self.all.rich H) (ω.step • h))
    (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ (ω.step • h).1) (vol : 0 < X.vol ↑(ω.step • h)) (o) {n} (reach : Generic.reach d ≤ n) (cell : B.Cell tripleUltrafilter) (three : 2 < d) (legs : AreLegs u v T)
    (pos : 0 ≤ (u + v).1) {e₀ e β} (zero : Slant X 0 u.1 v.1 e₀) (slant : Slant X g.1 u.1 v.1 e) (k : ℕ) (suits : ∀ k : ℕ, letI Φ := g + k • (u + v); Sites.IsSuited z W Φ Λ.R β ∧
      ∃ y : Subring.center X.self.Ring, (IsUnit y ∧ y.1 ∈ X.self.all.sec ↑(Φ - z)) ∧ ((Sites.inner Λ.R).allPoles N.splits).Mem (Φ - z) (rooted Y y)) :
    ∃ a : Λ.AdaptedRay n, ∃ l > 0, (a.𝔸 = 𝔸 ∧ a.Θ.z = z ∧ a.Θ.W = W ∧ a.Θ.Φ = g + (k + 1) • (u + v) ∧ a.Θ.β = β) ∧ (Twists a.Θ.D z o R.1 ξ l ∧ Twists a.Ξ.D z o R.1 ξ l) ∧ a.Clears ∧
      IsPencilRay T a.Ξ.ray u v ∧ (u + v).1 ≤ a.Θ.Φ.1 := by
  obtain ⟨l, l0, main⟩ := Term.RegularPieceModule.exists_rayChoice_of_isRooted test 𝔸 divides am eff o
  have make (k) := main Λ image reach (suits k).1 (suits k).2.choose_spec.1 (suits k).2.choose_spec.2
  obtain ⟨⟨short, ⟨-, sz, -, sΦ, -⟩, -⟩, aim, ⟨axes, ez, eW, eΦ, eβ, -⟩, tests⟩ := And.intro (make k) (make (k + 1))
  have sum : short.Θ.Φ + (u + v) = aim.Θ.Φ := by rw [sΦ, eΦ, succ_nsmul, add_assoc]
  obtain ⟨_, mem, pole, clears⟩ := aim.exists_clears short cell legs pos (sz.trans ez.symm) sum
  have _ : NeZero n := ⟨((Generic.reach_pos _).trans_le reach).ne'⟩
  exact ⟨aim.changeRoot mem pole, l, l0, ⟨axes, ez, eW, eΦ, eβ⟩, tests, clears, clears.isOwnRay three legs zero slant eΦ vol,
    (le_add_of_nonneg_left (short.suit.unit.1.nonneg.trans short.suit.unit.2)).trans (congrArg Subtype.val sum).le⟩

variable {G : Given}

def _root_.FormsAsCovers.Summit.Main.Choices.IsTailored (C : Choices G) : Prop := ∀ {s : ℚ} (b : ConcaveBand C s), ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
  ∃ z W Φ : Deg H, (z.1 = C.fast ∘ C.place 0 ∧ W.1 = (C.bandData.B s ∘ C.place 0)⁺) ∧ b.HasUniformDepth C.top (C.place 0) z W Φ

variable (G) in
set_option maxHeartbeats 800000 in
theorem eventually_tailored : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], C.IsTailored := by
  filter_upwards [eventually_factor G, eventually_major G, eventually_low G] with C factor ⟨m, major⟩ low _ s b
  have lift := Summit.Near.Top.lifting C 0; have family := lift.family C.family
  obtain ⟨some, fading⟩ := fading_top C 0
  obtain ⟨T⟩ := factor major (Summit.Near.Top.nonempty_thetas G).some s lift.hom.some 1 (by simp [Choices.signs]) ⟨family.chains.2, family.chains.3⟩ fading some
  have band : Grand.Limit.IsConvex (-(C.bandData.B s ∘ C.place 0)) := Cone.nef _ T.base.2.1
  filter_upwards [b.eventually_hasUniformDepth major lift fading low (zero_mem _) T.base.2.1, eventually_deg (Summit.Near.Top.plus_legs C).1.1, eventually_deg (isConvex_roof_and_dominates band).1] with H all mz mW large
  exact ⟨⟨_, mz⟩, ⟨_, mem_of_dominates (isConvex_roof_and_dominates band).2 mW⟩, (all large (z := ⟨_, mz⟩) (W := ⟨_, _⟩) rfl rfl 0).imp fun _ k => ⟨⟨rfl, rfl⟩, k.2.2.2.2⟩⟩

set_option maxHeartbeats 1600000 in
def AdaptedToDepths {C : Choices G} [C.HasGrids] {A} (S : C.Shared A) (s : ℚ) (H : (convex C.Top).Convex) (β₀ : Fibres.Finer.Depth C.toScene) (n : ℕ) : Prop :=
    ∀ {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Y : C.top.Over} {i home} {Φ : Term.Floor (Y := Y.flat) (i := i) H f home C.surface.F},
      S.B.Flows (fun ρ => (.log (ρ 0), .log (ρ 1))) Φ → ∀ p : Weight C.Λ, (∀ v, p.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ S.w) → ∀ k > β₀ home p, ∀ {z W : Deg H},
      z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ → ∀ {rows shared : Set GaussianFoundations.Site} {count : (rows ∪ shared).Countable} {apart inf}, (home.ground p.zone count apart).Cell tripleUltrafilter →
      ∀ {E : Y.flat.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {o} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → (Φ.sites p.zone count apart inf).Row L (a + o) (ν a)} {𝓑 Ψ β},
        (Sites.inner R).IsLean 𝓑 → Sites.IsSuited z W Ψ R β → Sites.IsSuited z W Ψ R (k * n)

set_option maxHeartbeats 1600000 in
theorem eventually_adaptedToDepths {C : Choices G} [C.HasGrids] (tailored : C.IsTailored) {A} (S : C.Shared A) (s : ℚ) : ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∃ β₀ : Fibres.Finer.Depth C.toScene, ∃ n > 0, AdaptedToDepths S s H β₀ n := by
  obtain ⟨w, wide, β₀, deep⟩ := S.deep s
  filter_upwards [tailored (S.supportCondition s)] with H all large
  obtain ⟨z₀, W₀, _, ⟨first, second⟩, all⟩ := all large
  obtain ⟨n, n0, all⟩ := ((eventually_gt_atTop 0).and all).exists
  refine ⟨fun home => β₀ home, n, n0, ?_⟩
  intro f Y i home Φ flows p narrow k late z W ez eW rows shared count apart inf cell E L ν o R 𝓑 Ψ β lean suit
  obtain rfl := Subtype.ext (eW.trans second.symm)
  have own := (all cell suit.bed lean (S.positive s flows p narrow count apart inf) (below_floor flows) k late.pos
    (deep flows p (fun v ne => (narrow v ne).trans wide) count apart inf k late.le) (e := 0) le_rfl le_rfl (by simp)).1
  exact { suit with pos := own.pos, kills := own.kills }

end FormsAsCovers.Summit.Prime.Strong
