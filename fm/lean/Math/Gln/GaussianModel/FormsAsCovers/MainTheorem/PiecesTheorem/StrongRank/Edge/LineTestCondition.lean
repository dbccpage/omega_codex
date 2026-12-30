import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.TestCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.RankCondition

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Laurent Grand.Variety Filter Yoneda Rays.Edge
open FormsAsCovers.Summit.Prime.Strong (Ray Twists IsFinite IsRound)
open Rays (lag IsAlong)
open Transport (Dom)
local notation "Cvx" => Grand.Limit.IsConvex

set_option maxHeartbeats 3200000 in
theorem eventually_gauged (d : ℕ) [NeZero d] : ∀ᶠ J : ℕ in atTop, ∀ᶠ K : ℕ in atTop, ∀ (k a : ℝ) (l₁ : ℝ → ℝ), ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ L₀ > (0 : ℝ), ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ L,
    ∀ {P : Type} [Grand.Limit.Divisors P] {X : Model P d} {H} [Fact (X.IsBig H.1)] {z wall U : Deg H} {finite Ω 𝓦 turn slope S}
    (keel : Strong.SlopedWallSystem (X := X) K z wall finite Ω U 𝓦 (Strong.twistStepBound d turn k) a slope S) {circle D}, (lag d + (2 * d + 3) : ℕ) ≤ k → S ≤ circle ∧ 8 * K ^ 2 * (slope + 2) ≤ γ * circle →
    keel.Rounds U (Strong.twistStepBound d turn k) S D l₁ → ∃ far ≥ circle, ∀ κ > 0, ∀ᶠ i in atTop, ∀ {n : ℕ} [NeZero n]
    {F : Type} [OpField F] {s : ℕ} {Y : X.Over} [Consts Y.C F] [Serves Y.C F] {𝕊 : Exchange Y.C F} {T : NearSectionPair H 𝕊} {B : Ground}
    {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {w : Windows} {o h : Deg H} {V : Piece N Z w o h s} {j : Y.C →ₒ B.E} {Λ : RegularPieceModule V j} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {aim : Λ.AdaptedRay n} {p : V.inner.Poles N.splits} {row W : ℕ} {C l ε E : ℝ} {t : ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ}
    (x : aim.PieceTestData p row W K C l ε E t) {m level : ℕ} [Grand.HasField m] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero level] [NeZero m] {pr : P → Graph.Pair m}
    {φ : Tests.Global.Lattices m level → ℝ} {σ : ℝ} {supportCondition : P → ℝ} (R : Generic.PullbackFormula supportCondition pr φ σ) (ξ : Tests.Poly P) (g : Deg H) {ray q L'} {ratio : ℝ},
    letI depth m := aim.Θ.β * (m + 1); aim.Θ.z = z ∧ aim.Θ.W = wall → IsFinite X.self L' R ξ z wall finite → Twists aim.Θ.D z g R.1 ξ q → Cvx (aim.Θ.Φ - keel.D i).1 → |ratio| * (2 * (a + K)) ≤ 1 →
    (∀ ⦃D : Generic.Scale ℕ (X.self.all.rich H)⦄ ⦃h Ψ β N l o⦄, D.IsOn z wall h Ψ β N → (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → 0 ≤ Ψ.1 → Twists D z o R.1 ξ l →
      Strong.IsTestCompatible D z wall o finite Ω (fun i => β * (i + 1)) l) →
    (∀ m, Dom (X.self.all.rich H) (k • aim.Θ.D.h m) g) → (∀ E ∈ [circle, far], Strong.SlopedWallSystem.Holds E i 0 κ (slope + 1) keel depth aim.Θ.D.h ray) →
    (∀ c, ∃ T : ∀ m, Robustness.Link.ShiftRepresentation ((x.O c).𝕋 m).base.flat, (∀ m, Nonempty (StrongRankDescent.Wheel (T m))) ∧ Strong.SlopedWallSystem.Reads circle i J keel depth aim.Θ.D.h ray aim.Θ.D.𝒰 (𝕋 := (x.O c).𝕋) T
      ((((-1 : ℤˣ) : ℤ) * ratio) • keel.test circle depth (keel.twist circle depth turn g aim.Θ.D.h)) (x.τ (x.O c).𝕋 (-1))) →
      x.IsLargeOrder R ξ g (ratio / (3 * K)) ⟨2 * (a + K), L₀, γ, L, ((lag d + 2) * y) • D, 𝓦⟩ := by
  refine (exists_gauged d).mono fun J main => main.mono fun K main k a l₁ y unit L₀ L0 γ small => (main k a l₁ y unit L₀ L0 γ small).imp
    fun L main P _ X H _ z wall U finite Ω 𝓦 turn slope S keel circle D steps long rounds => (main keel steps long rounds).imp fun far => .imp_right fun main κ κ0 => (main κ κ0).mono fun i main => ?_
  rintro n _ F _ s Y _ _ 𝕊 T B A N M Z w o h V j Λ _ _ aim p row W C l ε E t x m level _ _ _ _ pr φ σ supportCondition R ξ g ray q L' ratio ⟨ez, eW⟩ isFinite twists above less tested dom holds reads Θ e u l' r on eΦ more round twists' border c
  have base := aim.Θ.on; have pos := aim.Θ.le.1.trans aim.Θ.le.2
  rw [ez, eW] at on round base; rw [ez] at twists'
  obtain ⟨⟨T, wheel, reads⟩, L₁, L1, short⟩ := And.intro (reads c) (Strong.exists_round (h := aim.Θ.𝔹.h) isFinite.bounded aim.Θ.ample.1)
  have longer {D : Generic.Scale ℕ (X.self.all.rich H)} {h L} (on : D.IsOn z wall h aim.Θ.Φ aim.Θ.β n) (k : IsRound X.self z wall finite h L) (m) : IsRound X.self z wall finite (D.h m) L :=
    fun b g am l => k b am (show Nef (g - h) from (Nef.add (a := g - D.h m) l (.times aim.Θ.cvx (n * (aim.Θ.β * (m + 1))))).of (by rw [on.degree]; module))
  rw [div_mul_eq_mul_div]
  exact main (Θ' := Θ) x.S (x.O c) (e := e) (T := T) (wheel · |>.some) more L1 (longer base short) (longer on (round isFinite)) holds
    (funext fun m => by rw [Pi.add_apply, on.degree, base.degree, add_right_comm]) ⟨above, eΦ ▸ above⟩ dom (tested base aim.Θ.ample.2 pos twists)
    (tested on (aim.Θ.ample.2.imp fun _ => .imp_right (le_add_of_le_of_nonneg · more.1)) pos twists') less border reads

end FormsAsCovers.Summit.Prime.Term
