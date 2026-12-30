import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundModelTerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RayBaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.Lemmas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.TupleTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Yoneda
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P F : Type} [Limit.Divisors P] [OpField F] {d s : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {𝕊 : Exchange Y.C F}
  {T : NearSectionPair H 𝕊} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {o h : Deg H} {V : Piece N Z ω o h s} {j : Y.C →ₒ B.E}
  (Λ : RegularPieceModule V j) (n : ℕ)

structure RegularPieceModule.AdaptedRay where
  Θ : Strong.Ray X.self H n
  Ξ : Θ.Above Y
  𝔸 : Ends.Scalars X.self (ω.step • h)
  axes : Θ.𝔹 = 𝔸.𝔸
  image : V.axes.x = (rooted Y <| 𝔸.x ·)
  divides (Y : X.Over) : Products.Lat.Divides Y (rooted Y <| 𝔸.x ·) ↑(ω.step • h) (d • (ω.step • h).1)
  suit : Sites.IsSuited Θ.z Θ.W Θ.Φ Λ.R Θ.β
  pole : (Λ.inner.allPoles N.splits).Mem (Θ.Φ - Θ.z) (rooted Y Θ.y)

variable {Λ n} [NeZero n] [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (a : Λ.AdaptedRay n) (p : V.inner.Poles N.splits)

set_option maxHeartbeats 1600000 in
set_option genSizeOf false in
set_option genInjectivity false in
structure RegularPieceModule.AdaptedRay.PieceTestData (k W K : ℕ) (C l ε E : ℝ) (t : ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) where
  S : Inner.Folding.Term (𝔸 := Windows.root a.𝔸) (g := (ω.first · • h)) (V.G.under (.root Y)) (p.under (.root Y)) (Λ.inner.under (.root Y)) (j.comp (CompatibleModelChange.root Y).j) a.Θ W
  tuple : S.tuple.ops ⊆ (V.plain p).ops ∧ S.tuple.d = (V.plain p).d
  twist : S.o = k • h
  map : S.π = Λ.π.under (.root Y)
  L : ℝ
  τ (𝕋 : ℕ → Summit.Near.EvenSiteBaseChange X.self) : ℤˣ → (∀ m, (a.Θ.D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ
  meters (c) (O : CellChoice (j.comp (CompatibleModelChange.root Y).j) c) : ∃ μ : O.StrongRankData K a.Θ.D C l L ε a.Θ.Φ, μ.τ = τ O.𝕋
  O (c) : CellChoice (j.comp (CompatibleModelChange.root Y).j) c
  usual (c) : (O c).IsUsual
  ρ (c) : (S.weak (O c)).FiniteModuleReading (K + 2 * d + 2)
  eq (c X Y) : t c X Y = -τ (O c).𝕋 (-1) ((ρ c).mod (S.sub (O c) Y) (S.sub (O c) X)) / E

theorem RegularPieceModule.AdaptedRay.ready (c : B.Cell tripleUltrafilter) : Λ.inner.IsReady N.splits j a.Ξ.ray := Sites.IsSuited.isReady (Θ := a.Ξ.ray) a.suit c Λ.regular Λ.based a.pole

end

set_option maxHeartbeats 1600000 in
theorem eventually_exists_piece_test (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ n : ℕ in atTop, ∀ᶠ W in atTop, ∀ᶠ E : ℝ in atTop,
    ∀ [NeZero n] {P F : Type} [Limit.Divisors P] [OpField F] {s} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Generic.HasStandard (X.self.all.axes H)] [Consts Y.C F]
    [Serves Y.C F] {𝕊 : Exchange Y.C F} {T : NearSectionPair H 𝕊} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω o h} {V : Piece N Z ω o h s} {j}
    {Λ : RegularPieceModule V j} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (a : Λ.AdaptedRay n) {p : V.inner.Poles N.splits} {k} {l L ε : ℝ}
    (τ : ∀ 𝕋 : ℕ → Summit.Near.EvenSiteBaseChange X.self, ℤˣ → (∀ m, (a.Θ.D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ), B.Cell tripleUltrafilter →
    (∀ {u y}, (Λ.inner.allPoles N.splits).Mem u y → IsUnit y.1 → (∃ m : ℕ, X.Effective ↑(T.deg (m, m) - u)) → p.Mem u y) → Cvx h.1 →
    (∀ m ∈ Finset.Icc 1 W, ∃ i, ω.start i = m * ω.step + k) → (∀ x, j x ∈ B.consts) →
    (∀ c (O : CellChoice (j.comp (CompatibleModelChange.root Y).j) c), ∃ μ : O.StrongRankData K a.Θ.D C l L ε a.Θ.Φ, μ.τ = τ O.𝕋) → ε ∈ Set.Ioc 0 1 → 0 ≤ l →
    ∃ (t : (V.plain p).Loose 1 ε) (x : a.PieceTestData p k W K C l ε E t.t), x.τ = τ ∧ x.L = L := by
  filter_upwards [Inner.Folding.eventually_loose d K wide C0] with n all
  filter_upwards [all] with W all
  filter_upwards [all] with E all
  intro _ P F _ _ s X Y H _ _ _ 𝕊 T B A N M Z ω o h V j Λ _ _ a p k l L ε τ c poles cv rows consts meters small l0
  obtain ⟨S, tuple, twist, map⟩ := Λ.exists_under a.𝔸 c (p := p) poles a.axes a.image a.suit a.pole cv rows
  obtain ⟨O, ρ, t, usual, eq⟩ := all S τ (fun _ => consts _) meters small l0
  exact ⟨t.more tuple.1 tuple.2, ⟨S, tuple, twist, map, L, τ, meters, O, usual, ρ, eq⟩, rfl, rfl⟩

end FormsAsCovers.Summit.Prime.Term
