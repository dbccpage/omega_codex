import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.GeometricTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.AgreementOneLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.PieceTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Model Model.Over Yoneda Tests.Filtration
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {o h z W Φ : Deg H}
local notation "𝐡" => Tests.Space.polar H
namespace Term

open FormsAsCovers.Summit.Fibres.Finer (AreLevel)

theorem exists_rootedAxes {P : Type} [Limit.Divisors P] {d} [NeZero d] {X : Model P d} {Y : X.Over} {H n} {Θ : Strong.Ray X.self H n} (Ξ : Θ.Above Y) {e} (𝔸 : Ends.Scalars X.self e) (same : Θ.𝔹 = 𝔸.𝔸)
    (div : Products.Lat.Divides Y (rooted Y <| 𝔸.x ·) e (d • e.1)) : ∃ y, Products.Lat.Divides Y y Ξ.ray.𝔹.h (d • Ξ.ray.𝔹.h.1) ∧ ∀ i, Ξ.ray.𝔹.x i = Y.all.of Ξ.ray.𝔹.h (y i) := by
  change ∃ y, Products.Lat.Divides Y y Θ.𝔹.h (d • Θ.𝔹.h.1) ∧ ∀ i, (Summit.Generic.intoGround Y H).map.alg (Θ.𝔹.x i) = Y.all.of Θ.𝔹.h (y i)
  rw [same, 𝔸.deg]
  refine ⟨fun i => rooted Y (𝔸.x i), div, fun i => ?_⟩
  rw [show 𝔸.𝔸.x i = X.self.all.of e (𝔸.x i) from congr($(𝔸.cen) i |>.1), Tests.Filtration.Map.alg_of _ (𝔸.mem i)]; rfl

set_option maxHeartbeats 600000 in
theorem eventually_isSolved₂ (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {c : ℝ} (c0 : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ W : ℕ in atTop, ∀ᶠ E : ℝ in atTop, ∀ [NeZero n] {G : Main.Given} {C : Main.Scene G} {P : Type} [Limit.Divisors P] {X : Model P d} {pull}
    {p : Weight C.Λ} {Y : X.Over} {H : (convex P).Convex} [Generic.HasStandard (X.self.all.axes H)]
    [Generic.HasStandard (Y.all.axes H)] {A : C.base.counted.Atlas} {f : A.model.Lower X pull} {i : Op (Far.Const C.L) →ₒ Y.C} {home : Yoneda.ClosureSquareData i}
    {Φ : Floor H f home C.surface.F} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart inf} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω o h s}
    {V : Piece (Φ.sites p.zone count apart inf) Z ω o h s} {j} {q : V.inner.Poles (Φ.sites p.zone count apart inf).splits} {Λ : RegularPieceModule V j} {a : Λ.AdaptedRay n}
    [Algebra ℚ (Op (home.tame p.zone count apart).L)] [∀ (c : (home.ground p.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {k} {l ε δ C₁ : ℝ} (t : (V.tuple q).Test C₁),
    a.PieceTestData q k W K c l ε E t.t → Φ.IsLevel p a.Ξ.D a.Θ.𝔹.h a.Θ.Φ → (∃ (D : LieCover C.Λ) (Ψ : _), p.ψ = Ψ ∘ D.q) → (∀ x, j x ∈ (home.ground p.zone count apart).consts) →
    ε ∈ Set.Ioc 0 1 → 0 ≤ l → 2 ≤ C₁ → (V.plain q).irr ⊤ + ε ≤ δ → V.IsSolved p t δ := by
  refine (eventually_isSolved d K wide c0).mono fun n k => k.mono fun W k => k.mono ?_
  rintro E main _ G C P _ X pull p Y H _ _ A f i home Φ rows shared count apart inf M Z ω o h s V j q Λ a _ _ k l ε δ C₁ t x
    ⟨⟨U, cofinal, agrees⟩, clears, _, _, _, _, _, legs, slant, ray⟩ level consts small l0 two irr _ D y cl sub alg fixed cell
  choose μ same using fun c => x.meters c (x.O c)
  have axes := exists_rootedAxes a.Ξ a.𝔸 a.axes (a.divides Y)
  have agree (c) (even) (k) := Fibres.Finer.Agrees.agreeOver (h := Φ.base) (U := Φ.U) (Λ := Φ.Λ) (dom := Φ.dom) (Θ := a.Ξ.ray) (o := o) (agrees count apart inf c even k) clears Λ.bed.big
    Λ.bed.base legs slant ray axes
  have eq (c u v) : t.t c u v = -(μ c).τ (-1) ((x.ρ c).mod (x.S.sub (x.O c) v) (x.S.sub (x.O c) u)) / E := by rw [same]; exact x.eq c u v
  have solved := main (𝕊 := C) (U := U) (Φ := Φ) (V := V) (q := q) (𝔸 := a.𝔸) (δ := δ) p Λ a.Ξ x.S μ x.ρ t agree cofinal level (a.ready cell) consts x.tuple x.map small l0 eq two irr
  exact solved D y cl sub alg fixed cell

end FormsAsCovers.Summit.Prime.Term
