import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundRingAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.MainTestSolved
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.EventualTermOfStage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DataFromHypotheses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Tuple
open GaussianFoundations GaussianFoundations.Laurent Grand.Variety Maass
open Ground.Cell (limit)

def Loose.weaken {B : Ground} {A : B.Tame tripleUltrafilter} {V : Tuple A} {C D s : ℝ} [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (T : V.Loose C s) (h : B.SplitsAt tripleUltrafilter) (pos : 0 ≤ s)
    (le : C ≤ D) : V.Loose D s :=
  have flaw {c X Y} (x : V.IsTrue c X) (y : V.IsTrue c Y) (l : X ≤ Y) := mul_le_mul_of_nonneg_right le (add_nonneg (x.cellKoszulLength_nonneg y l) (mul_nonneg pos (length_nonneg l)))
  have irr (c : B.Cell tripleUltrafilter) {U z} (k : V.IsKernel U z) := mul_le_mul_of_nonneg_right le <|
    add_nonneg (add_nonneg (k.irr_nonneg' h c) (show 0 ≤ V.irr ⊤ by simpa [ker_zero'] using (kernel_zero V).irr_nonneg' h c)) pos
  { T with
    upper c := (T.upper c).imp fun _ k _ _ x y l => (k x y l).imp_left (.imp_right (·.trans (flaw x y l)))
    iso x y := (T.iso x y).trans (flaw y (IsTrue.lattice x y).2 le_sup_right)
    piece {c _ _ _ _ _ _} p k far := (T.piece p k far).trans (mul_le_mul_of_nonneg_right (irr c k) (length_nonneg p.le))
    spectator c {_ _ _ z} k lies e := (T.spectator c k lies e).trans (mul_le_mul_of_nonneg_right (irr c k) (sub_nonneg.2 (Laurent.rank_le_one z)))
    twist := fun c _ e γ _ same x y => (T.twist c e γ same x y).trans (mul_le_mul_of_nonneg_right le (add_nonneg (IsTrue.cellKoszulLength_nonneg .bot x bot_le) (mul_nonneg pos (rk_nonneg _)))) }

end FormsAsCovers.Summit.Prime.Tuple

namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Model Model.Over Yoneda
open Main (Given Choices)
open UltraPower (diag)

local notation "Cvx" => Grand.Limit.IsConvex

section
variable {G : Given} {C : Main.Scene G} {P : Type} [Limit.Divisors P] {d n s : ℕ} [NeZero d] [NeZero n] {X : Model P d} {pull} {Y : X.Over} {H : (convex P).Convex} {A : C.base.counted.Atlas}
  {f : A.model.Lower X pull} {i : Op (Far.Const C.L) →ₒ Y.C} {home : ClosureSquareData i} {Φ : Floor H f home C.surface.F} (p : Weight C.Λ) {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {inf : rows.Infinite} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {o h : Deg H} {V : Piece (Φ.sites p.zone count apart inf) Z ω o h s}
  {j : Y.C →ₒ (home.ground p.zone count apart).E} {Λ : RegularPieceModule V j}

set_option maxHeartbeats 3200000 in
def RegularPieceModule.AdaptedRay.Yields (a : Λ.AdaptedRay n) (W K : ℕ) (c E : ℝ) : Prop := ∀ [Algebra ℚ (Op (home.tame p.zone count apart).L)] [∀ (b : (home.ground p.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (b.Λ m).L)]
  {k} {l L ε : ℝ} {q : ∀ 𝕋 : ℕ → Summit.Near.EvenSiteBaseChange X.self, (ℕ → Set (P → ℝ)) → (ℤˣ → (∀ m, (a.Θ.D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ) → Prop},
  (∀ m ∈ Finset.Icc 1 W, ∃ i, ω.start i = m * ω.step + k) → ε ∈ Set.Ioc 0 1 → 0 ≤ l →
  (∀ b (O : CellChoice (j.comp (CompatibleModelChange.root Y).j) b), ∃ μ : O.StrongRankData K a.Θ.D c l L ε a.Θ.Φ, q O.𝕋 μ.E μ.τ) →
  ∀ C₀ ≥ 1, ∃ (t : (V.plain V.poles).Loose C₀ ε) (x : a.PieceTestData V.poles k W K c l ε E t.t),
    (x.L = L ∧ ∀ b (O : CellChoice (j.comp (CompatibleModelChange.root Y).j) b), ∃ μ : O.StrongRankData K a.Θ.D c l L ε a.Θ.Φ, μ.τ = x.τ O.𝕋 ∧ q O.𝕋 μ.E μ.τ) ∧
    ∀ {C₁ δ : ℝ} (test : (V.tuple V.poles).Test C₁), test.t = t.t → 2 ≤ C₁ → (V.plain V.poles).irr ⊤ + ε ≤ δ → V.IsSolved p test δ

end

set_option maxHeartbeats 1600000 in
def AllYield (d K n W : ℕ) [NeZero d] (c E : ℝ) : Prop :=
    ∀ [NeZero n] {G : Given} {C : Main.Scene G} {P : Type} [Limit.Divisors P] {X : Model P d} {pull} {p : Weight C.Λ} {Y : X.Over} {H : (convex P).Convex} {A : C.base.counted.Atlas}
    {f : A.model.Lower X pull} {i : Op (Far.Const C.L) →ₒ Y.C} {home : ClosureSquareData i} {Φ : Floor H f home C.surface.F} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart inf}
    {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω o h s} {V : Piece (Φ.sites p.zone count apart inf) Z ω o h s} {Λ : RegularPieceModule V ((emb (Bunch Y.C) (Op home.Ω)).comp Bunch.incl)} (a : Λ.AdaptedRay n),
    (home.ground p.zone count apart).Cell tripleUltrafilter → (∀ {u y}, (Λ.inner.allPoles (Φ.sites p.zone count apart inf).splits).Mem u y → (V.inner.allPoles (Φ.sites p.zone count apart inf).splits).Mem u y) →
    Cvx h.1 → Φ.IsLevel p a.Ξ.D a.Θ.𝔹.h a.Θ.Φ → (∃ (D : LieCover C.Λ) (Ψ : _), p.ψ = Ψ ∘ D.q) → a.Yields p W K c E

set_option maxHeartbeats 1600000 in
theorem eventually_yields (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {c : ℝ} (c0 : 0 ≤ c) : ∀ᶠ n : ℕ in atTop, ∀ᶠ W : ℕ in atTop, ∀ᶠ E : ℝ in atTop,
    AllYield d K n W c E := by
  refine ((eventually_exists_piece_test d K wide c0).and (eventually_isSolved₂ d K wide c0)).mono fun n k => (k.1.and k.2).mono fun W k => (k.1.and k.2).mono ?_
  rintro E ⟨ours, solved⟩ _ G C P _ X pull p Y H A f i home Φ rows shared count apart inf M Z ω o h s V Λ a cell poles cv level cover _ _ r x L ε q starts small x0 meters C₀ one
  have consts (y) : (emb (Bunch Y.C) (Op home.Ω)).comp Bunch.incl y ∈ (home.ground p.zone count apart).consts := ⟨_, rfl⟩
  replace meters := CellChoice.exists_shared (p := q) meters
  obtain ⟨τ, meters⟩ := meters
  replace ours := ours a (p := V.poles) τ cell (fun k unit low => ⟨poles k, unit, low⟩) cv starts consts (fun b O => (meters b O).imp fun _ => And.left) small x0
  obtain ⟨t, y, rfl, eL⟩ := ours
  exact ⟨t.weaken (Φ.sites p.zone count apart inf).splits small.1.le one, y, ⟨eL, meters⟩, fun test (e : _ = t.t) => solved test (e ▸ y) level cover consts small x0⟩

section
variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {h : Ends.Ready E} {ν ν'}
  (J : Job h ν ν')

def Job.IsStrict : Prop := ∀ n, ∃ δ > (0 : ℝ), δ • H.1 ≤ (J.e n).1

theorem Job.step_pos : 0 < J.ω.step := J.mesh.2.1 ▸ Nat.two_pow_pos _

variable {J} in
theorem Job.IsStrict.step (k : J.IsStrict) (full : F.IsFull) (n) : ∃ δ > (0 : ℝ), δ • H.1 ≤ (J.ω.step • J.𝔥 n).1 := (k n).imp fun _ ⟨pos, le⟩ =>
  have less : _ ≤ (J.𝔥 n).1 := le.trans (by rw [J.step, F.deg_by]; exact le_add_of_nonneg_left (smul_nonneg (NNRat.cast_nonneg _) (full.nonneg n).1))
  ⟨pos, less.trans (le_self_nsmul ((smul_nonneg pos.le F.big.nonneg).trans less) J.step_pos.ne')⟩

end

end FormsAsCovers.Summit.Prime.Term
