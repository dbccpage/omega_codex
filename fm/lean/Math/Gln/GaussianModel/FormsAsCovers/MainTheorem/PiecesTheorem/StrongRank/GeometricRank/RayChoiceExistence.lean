import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.TopModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.GroundFieldSubstitution
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.PieceTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology RamanujanBound RamanujanBound.Axes Transport Model Model.Over Yoneda
open Summit.Main (Given Choices choices)
open Grand.Limit (Divisors majorant)
open GaussianFoundations.Laurent (Op OpField)
open Fibres (sharp polars)
open FormsAsCovers.Shear (tw)

local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P : Type} [Divisors P] {d m M : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Grand.HasField m]
  [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero M] [NeZero m] {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ : ℝ} {V : P → ℝ}
  {R : Generic.PullbackFormula V pr F σ} {ξ : Tests.Poly P} {z W : Deg H}

structure IsRooted (R : Generic.PullbackFormula V pr F σ) (ξ : Tests.Poly P) (z W : Deg H) (t : Generic.Test (X.self.all.axes H)) : Prop where
  finite : ∃ L, IsFinite X.self L R ξ z W t
  above (Y : X.Over) : ∃ u L, IsFinite Y L R ξ z W u ∧ ∀ {K : Type} [Ring K] [Algebra ℚ K] [BigLength K] {h} {j : ℕ} {E : (Y.all.axes H).Mod K}, IsAmple (Y.all.rich H) h →
    (Generic.kind Y z (j • W)).Has h E → t ((Generic.intoGround Y H).cx E) = u E

theorem IsFinite.twisted {L t} (k : IsFinite Y L R ξ z W t) (o) : letI u : Generic.Test (Y.all.axes H) := fun K _ _ _ E => t ((tw _ K o).obj E)
    (∃ L, Generic.IsBounded Y z W u L) ∧ ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → Generic.IsNatural (Y.all.rich H) (Generic.kind Y z (b • W)) h u := by
  obtain ⟨K, dom⟩ := ((IsAmple.polar (A := Y.all.rich H)).eventually o).exists
  refine ⟨⟨|L| * cost d K, fun b h am K _ _ _ E has => (k.bounded b am K _ (has_twist am has o)).trans ?_⟩, fun b _ am => natural_twist (k.natural b am) am subset_rfl o⟩
  rw [mul_assoc, ← size_polar, ← size_polar]
  exact mul_le_mul (le_abs_self L) (size_tw (Y.all.rich H).mem dom E) (size_nonneg ..) (abs_nonneg L)

set_option maxHeartbeats 1600000 in
open Grand.Variety in
theorem _root_.FormsAsCovers.Summit.Prime.Term.RegularPieceModule.exists_rayChoice_of_isRooted {t} (k : IsRooted (X := X) R ξ z W t) {ω : Term.Windows} {h : Deg H} (𝔸 : Ends.Scalars X.self (ω.step • h))
    (divides : ∀ Y : X.Over, Products.Lat.Divides Y (rooted Y <| 𝔸.x ·) ↑(ω.step • h) (d • (ω.step • h).1)) (am : IsAmple (X.self.all.rich H) (ω.step • h))
    (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ (ω.step • h).1) (o) : ∃ l > 0, ∀ {Y : X.Over} {K : Type} [OpField K] [Consts Y.C K] [Serves Y.C K] {S : Exchange Y.C K} {T : NearSectionPair H S} {B : Ground}
      {A : B.Tame tripleUltrafilter} {N : Sites T A} {E : Y.Mod H} {Z : Products.GradedSubmodules E} {g s} {U : Term.Piece N Z ω g h s} {j} (Λ : Term.RegularPieceModule U j) {n Φ β} {y : Subring.center X.self.Ring},
      U.axes.x = (rooted Y <| 𝔸.x ·) → Generic.reach d ≤ n → Sites.IsSuited z W Φ Λ.R β → IsUnit y ∧ y.1 ∈ X.self.all.sec ↑(Φ - z) → (Λ.inner.allPoles N.splits).Mem (Φ - z) (rooted Y y) →
        ∃ a : Λ.AdaptedRay n, (a.𝔸 = 𝔸 ∧ a.Θ.z = z ∧ a.Θ.W = W ∧ a.Θ.Φ = Φ ∧ a.Θ.β = β ∧ a.Θ.y = y) ∧ Twists a.Θ.D z o R.1 ξ l ∧ Twists a.Ξ.D z o R.1 ξ l := by
  obtain ⟨_, finite⟩ := k.finite
  obtain ⟨⟨_, le⟩, natural⟩ := finite.twisted o
  obtain ⟨l, l0, ray⟩ := le.exists_ray natural 𝔸 am eff finite.unit.1 finite.unit.2
  refine ⟨l, l0, fun {Y K _ _ _ S T B A N E Z g s U j} Λ n Φ β y image wide suit unit pole => ?_⟩
  obtain ⟨u, _, upper, same⟩ := k.above Y
  obtain ⟨Θ, ⟨axes, rfl, rfl, rfl, rfl, rfl⟩, test⟩ := ray β wide ⟨suit.dom.1, suit.dom.2⟩ suit.unit.2 suit.dom.nef unit
  obtain ⟨Ξ, high⟩ := Θ.exists_above (inv_pos.2 l0) (upper.twisted o).2 fun {b _ _ _ _ _ _} am has => by
    rw [test, ← same am (has_twist am has o)]
    exact congrArg _ (finite.swap (𝒵 := {b • Θ.W}) _ am (by rwa [Robustness.Link.Wide.kindOf, Set.image_singleton, Set.image_singleton]) rfl o)
  exact ⟨⟨Θ, Ξ, 𝔸, axes, image, divides, suit, pole⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun K _ _ _ => ⟨_, finite.sums K, fun E => (eq_inv_mul_iff_mul_eq₀ l0.ne').1 (test K E) |>.symm⟩,
    fun K _ _ _ => ⟨_, upper.sums K, fun E => (eq_inv_mul_iff_mul_eq₀ l0.ne').1 (high K E) |>.symm⟩⟩

def RaysHaveRanks (X : Summit.Model P d) (R : Generic.PullbackFormula V pr F σ) (ξ : Tests.Poly P) (z W h Φ : Deg H) (K : ℕ) (k a L ε : ℝ) : Prop :=
  ∀ ⦃D : Generic.Scale ℕ (X.self.all.rich H)⦄ ⦃Ψ β N l o⦄, D.IsOn z W h Ψ β N → 0 < β → 0 < N → 0 ≤ Ψ.1 → Cvx (Ψ - Φ).1 → Dom (X.self.all.rich H) (k • h) o → Twists D z o R.1 ξ l →
    ∀ x ∈ Set.Icc 0 a, ∀ {B : Prime.Ground} {f} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] (O : CellChoice (Y := X.self) f c), Nonempty (O.StrongRankData K D (18 * K ^ 2 + 1) (x * l) L ε Ψ)

end

variable (G : Given)

set_option maxHeartbeats 3200000 in
theorem eventually_eventuallyHasRankFunctions : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], ∀ᶠ K : ℕ in atTop, ∀ (Θ : Robustness.Polytopes.Thetas G.n) {s : ℚ} (b : ConcaveBand C s), ∀ x ∈ Choices.signs,
    ∀ {i} (R : Generic.PullbackFormula (C.bandData.B s ∘ C.place 0)⁺ (fun p => C.pr (C.place i p)) (Fibres.weightOf C.N (x • G.φ) (Fibres.cutoffAt G.n C.bandData.ρ s)) (-s))
    {Z : ℕ → C.T.P → ℝ}, (∀ n, Summit.Exact.IsBase C.o (C.pr · |>.det) 0 (Z n)) → ∀ {ξ : Tests.Poly C.Top} {A}, (∀ u ∈ ξ.vars, u ∈ Deg A) → ∀ r > (0 : ℝ), ∀ k ≥ (0 : ℝ),
    ∃ a > 0, ∀ᶠ j in atTop, ∃ D : C.T.P → ℝ, Cvx D ∧ ∃ L : ℝ → ℝ → ℝ, ∀ᶠ H in polars C.Top, C.top.IsBig H.1 → (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∀ ⦃z W : Deg H⦄, z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ → ∀ N : ℚ, 0 < N → ∃ t, IsRooted (X := C.top) R (ξ.rename ((N : ℝ) • ·)) z W t ∧
    ∀ ⦃h⦄, IsAmple (C.top.self.all.rich H) h → (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → Cvx (h.1 - r • Θ.Q (fun p => (C.pr p).chain) j ∘ C.place i) → Cvx (h.1 - (2 : ℝ) • (N : ℝ) • A.1) →
    ∀ ρ > (0 : ℝ), Cvx (h.1 - ρ • D ∘ C.place i) → ∀ L₀ > 0, IsRound C.top.self z W t h L₀ → ∀ ε > 0, ∀ n, ∃ Φ : Deg H,
      ((∃ u, Sinks C u ∧ Φ.1 = u ∘ C.place 0) ∧ Cvx (Φ.1 - Z n ∘ C.place 0) ∧ 0 ≤ Φ.1 ∧ b.Opens C.top (C.place 0) z Φ) ∧
      b.Suits C.top (C.place 0) z W Φ ∧ RaysHaveRanks C.top R (ξ.rename ((N : ℝ) • ·)) z W h Φ K k a (L ρ L₀) ε := by
  filter_upwards [eventually_factor G, eventually_major G, eventually_low G] with C factor ⟨m, major⟩ low _
  filter_upwards [exists_meter (P := C.Top) (X₀ := C.total) (m := G.n) (M := C.N) (Robustness.Good.dim C.top)] with K meter Θ s b x sign i R Z base ξ A vars r r0 k k0
  have lift := Summit.Near.Top.lifting C i; have family := lift.family C.family
  obtain ⟨⟨f⟩, ⟨power⟩, some, fading⟩ := And.intro lift.hom (And.intro C.two.line.line.hasPower (fading_top C i))
  obtain ⟨T⟩ := factor major Θ s f x sign ⟨family.chains.2, family.chains.3⟩ fading some
  have mem (n) := mem_basics (base n).basic (major.le_of (base n))
  have up {u} (k : Cvx u) : Cvx (u ∘ C.place 0) := (Summit.Near.Top.lifting C 0).hom.some.isPull.convex k
  have fast := sinks_place (major.sinks (mem_basics (u := C.fast) basic_z (leg_le major.unit))) i
  have supportCondition : C.bandData.B s ∘ C.place i = C.bandData.B s ∘ C.place 0 := funext fun _ => C.bandData.base s (C.T.det_twin _ i 0)
  have band := supportCondition ▸ T.base.2.1
  obtain ⟨a, a0, meter⟩ := meter T R ⟨1, fun _ _ => by rw [← supportCondition, one_mul]; rfl⟩ vars r r0 k k0 <| Cone.hasWalls _ (V := C.bandData.B s ∘ C.place 0) band
    (good := fun H D => (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∀ ⦃z W : Deg H⦄, z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ → ∀ n, ∃ Φ : Deg H, (∃ u, Sinks C u ∧ Φ.1 = u ∘ C.place 0) ∧ Cvx (Φ.1 - D.1 - Z n ∘ C.place 0) ∧ 0 ≤ Φ.1 ∧
      b.Opens C.top (C.place 0) z Φ ∧ b.Suits C.top (C.place 0) z W Φ) <| by
    rintro _ ⟨U, mU, (eq : U ∘ C.place i = _)⟩
    obtain rfl := (sinks_place (major.sinks mU) i).symm.trans eq
    filter_upwards [eventually_countable_forall.2 fun n => b.eventually_suits major (Summit.Near.Top.lifting C 0) (fading_top C 0).2 low (add_mem mU (mem n))
      (band.imp fun _ k => ⟨k.1, (sinks_place (major.sinks k.1) i).symm.trans k.2⟩)] with H suits D c dom large z W ez eW n
    exact (suits n large ez eW (c ⊔ 1)).imp fun _ => .imp_right (.imp_left fun k => ((k.add dom).add (((up (mem n).2.1).const_mul (sub_nonneg.2 (le_max_right c 1))).add
      (up (mU.2.1.const_mul (sub_nonneg.2 (le_max_left c 1)))))).congr fun _ => by dsimp; ring)
  refine ⟨a, a0, meter.mono fun j ⟨D, cD, L, meter⟩ => ⟨D, cD, L, ?_⟩⟩
  have like (N : {N : ℚ // 0 < N}) : Stretches ξ A (ξ.rename ((N : ℝ) • ·)) ⟨(N : ℝ) • A.1, Divisors.smul_mem (Rat.cast_pos.2 N.2).le A.2⟩ := ⟨N, Rat.cast_pos.2 N.2, rfl, rfl⟩
  filter_upwards [eventually_countable_forall.2 fun N => (meter (like N)).and ((T.eventually_finite R ((like N).vars vars)).and (eventually_root C.top R T.units (ξ := ξ.rename ((N : ℝ) • ·))))]
    with H each big large z W ez eW N N0
  obtain ⟨meter, all, root⟩ := each ⟨N, N0⟩
  have ey := ez.trans fast.symm
  obtain ⟨t, _, finite⟩ := all large ey eW C.top.self
  refine ⟨t, ⟨⟨_, finite⟩, fun Y => (all large ey eW Y).imp fun _ => .imp fun _ k => ⟨k, root finite ((T.sees large ey).2 Y) (k.sums _)⟩⟩, fun h am eff poly extra ρ ρ0 long L₀ L0 round ε ε0 n => ?_⟩
  obtain ⟨E, ⟨cE, covers⟩, meter⟩ := meter big large ey eW finite am eff poly extra ρ ρ0 long L₀ L0 round ε ε0
  obtain ⟨Φ, sinks, above, Φ0, opens, suits⟩ := covers large ez eW n
  exact ⟨Φ, ⟨sinks, (above.add cE).congr fun _ => by dsimp; ring, Φ0, opens⟩, suits, fun _ Ψ β N l o on β0 N0 Ψ0 more twist test x small _ _ _ _ O =>
    meter on β0 N0 Ψ0 (((more.add above).add (up (mem n).2.1)).congr fun _ => by dsimp; ring) twist test x small O fun m => StrongRankDescent.exists_wheel_self power (O.𝕋 m)⟩

end FormsAsCovers.Summit.Prime.Strong
