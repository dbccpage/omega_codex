import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.Brackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceExistence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Laurent Grand.Variety Filter Yoneda Rays.Edge
open FormsAsCovers.Summit.Prime.Strong (Ray Twists IsFinite IsRound)
open Rays (lag IsAlong)
open Transport (Dom)
local notation "Cvx" => Grand.Limit.IsConvex

structure Terms (P : Type) where
  (a L₀ γ L : ℝ)
  D : P → ℝ
  𝓦 : Set (P → ℝ)

section
variable {d n K : ℕ} [NeZero d] [NeZero n]
    {P F : Type} [Grand.Limit.Divisors P] [OpField F] {s : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {𝕊 : Exchange Y.C F} {T : NearSectionPair H 𝕊} {B : Ground}
    {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {w : Windows} {o h : Deg H} {V : Piece N Z w o h s} {j : Y.C →ₒ B.E} {Λ : RegularPieceModule V j} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {aim : Λ.AdaptedRay n} {p : V.inner.Poles N.splits} {row W : ℕ} {C l ε E : ℝ} {t : ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ}
    (x : aim.PieceTestData p row W K C l ε E t) {m level : ℕ} [Grand.HasField m] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero level] [NeZero m] {pr : P → Graph.Pair m}
    {φ : Tests.Global.Lattices m level → ℝ} {σ : ℝ} {supportCondition : P → ℝ} (R : Generic.PullbackFormula supportCondition pr φ σ) (ξ : Tests.Poly P) (g : Deg H) (ratio : ℝ) (ω : Terms P)

def RegularPieceModule.AdaptedRay.PieceTestData.IsLargeOrder : Prop := ∀ ⦃Θ : Ray X.self H n⦄ ⦃e u : Deg H⦄ ⦃l : ℝ⦄ ⦃r : ℕ⦄, Θ.D.IsOn aim.Θ.z aim.Θ.W (aim.Θ.𝔹.h + e) aim.Θ.Φ aim.Θ.β n → Θ.Φ = aim.Θ.Φ → 0 ≤ e.1 ∧ Cvx (e.1 - ω.D) →
  (∀ ⦃t L⦄, IsFinite X.self L R ξ aim.Θ.z aim.Θ.W t → IsRound X.self aim.Θ.z aim.Θ.W t (aim.Θ.𝔹.h + e) ω.L₀) → Twists Θ.D aim.Θ.z (g + (lag d + (2 * d + 3)) • e) R.1 ξ l → u.1 ∈ ω.𝓦 ∧ ω.a ≤ r →
    ∀ c, Nonempty (Gauged x.S (x.O c) Θ K (K + 2 * d + 2) (lag d) (18 * K ^ 2 + 1) (ratio * l) ω.L ω.γ u (r • u) (x.τ (x.O c).𝕋 (-1)))

variable {x R ξ g ratio ω} in
theorem RegularPieceModule.AdaptedRay.PieceTestData.IsLargeOrder.mono (k : x.IsLargeOrder R ξ g ratio ω) {a} (l : ω.a ≤ a) : x.IsLargeOrder R ξ g ratio { ω with a } :=
  fun _ _ _ _ _ on same more round twists border => k on same more round twists (border.imp_right l.trans)

end

set_option maxHeartbeats 3200000 in
theorem eventually_long (d K : ℕ) [NeZero d] : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n]
    {P F : Type} [Grand.Limit.Divisors P] [OpField F] {s : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {𝕊 : Exchange Y.C F} {T : NearSectionPair H 𝕊} {B : Ground}
    {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {w : Windows} {o h : Deg H} {V : Piece N Z w o h s} {j : Y.C →ₒ B.E} {Λ : RegularPieceModule V j} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {aim : Λ.AdaptedRay n} {p : V.inner.Poles N.splits} {row W : ℕ} {C l ε E : ℝ} {t : ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ}
    (x : aim.PieceTestData p row W K C l ε E t) {m level : ℕ} [Grand.HasField m] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero level] [NeZero m] {pr : P → Graph.Pair m}
    {φ : Tests.Global.Lattices m level → ℝ} {σ : ℝ} {supportCondition : P → ℝ} (R : Generic.PullbackFormula supportCondition pr φ σ) (ξ : Tests.Poly P) (g : Deg H) {ratio ω L finite} {e : Deg H} {k l₁ : ℝ},
    x.IsLargeOrder R ξ g ratio ω → E ≠ 0 → IsFinite X.self L R ξ aim.Θ.z aim.Θ.W finite → Cvx e.1 ∧ 0 ≤ e.1 ∧ Cvx (e.1 - ω.D) →
    (∀ ⦃t L⦄, IsFinite X.self L R ξ aim.Θ.z aim.Θ.W t → IsRound X.self aim.Θ.z aim.Θ.W t (aim.Θ.𝔹.h + e) ω.L₀) →
    Dom (X.self.all.rich H) (k • (aim.Θ.𝔹.h + e)) (g + (lag d + (2 * d + 3)) • e) → 0 ≤ k ∧ 0 < ω.L₀ ∧ ω.L₀ * Transport.cost d k ≤ l₁ → ∀ 𝔹 : Ends.Scalars X.self (aim.Θ.𝔹.h + e),
    ∃ (Θ : Ray X.self H n) (along : IsAlong (Λ.inner.under (.root Y)) (p.under (.root Y)) (j.comp (CompatibleModelChange.root Y).j) Θ),
      (Θ.𝔹 = 𝔹.𝔸 ∧ Θ.z = aim.Θ.z ∧ Θ.W = aim.Θ.W ∧ Θ.Φ = aim.Θ.Φ ∧ Θ.β = aim.Θ.β ∧ Θ.y = aim.Θ.y) ∧ Twists Θ.D aim.Θ.z (g + (lag d + (2 * d + 3)) • e) R.1 ξ l₁ ∧
      (∀ ⦃v⦄, aim.Θ.𝔹.h = (lag d + (d + 2)) • v → lag d + (d + 2) ∣ n → Rays.Edge.Fit aim.Θ Θ (lag d) v e) ∧ ∀ ⦃u : Deg H⦄ ⦃r : ℕ⦄, u.1 ∈ ω.𝓦 ∧ ω.a ≤ r →
      ∀ c, ∃ (O : CellChoice (j.comp (CompatibleModelChange.root Y).j) c) (ρ : (x.S.weak O).FiniteModuleReading (K + 2 * d + 2)) (θ : _) (β : _),
        Nonempty (Gauged x.S O Θ K (K + 2 * d + 2) (lag d) (18 * K ^ 2 + 1) (ratio * l₁) ω.L ω.γ u (r • u) θ) ∧ Nonempty (LongRayReadings c x.S along O K β) ∧
          ∀ U Z, E * t c U Z = -θ (ρ.mod (x.S.sub O Z) (x.S.sub O U)) := by
  filter_upwards [Generic.eventually_nonempty_reading d (K + 2 * d + 2), Generic.eventually_nonempty_reading d (Generic.reach d), Generic.exists_tame d (Generic.reach d), eventually_ge_atTop (Generic.reach d)]
    with n first second tame wide
  intro _ P F _ _ s X Y H _ _ 𝕊 T B A N M Z w o h V j Λ _ _ aim p row W C l ε E t x m level _ _ _ _ pr φ σ supportCondition R ξ g ratio ω L finite e k l₁ gauged E0 isFinite ⟨ce, e0, more⟩ round dom ⟨k0, L0, less⟩ 𝔹
  obtain ⟨_, suit⟩ := x.S.ready.suit
  have am : Transport.IsAmple (X.self.all.rich H) (aim.Θ.𝔹.h + e) := (Weak.ample H).add aim.Θ.ample.1 ce
  have l0 := (mul_pos L0 (Transport.cost_twist_constant_pos d k)).trans_le less
  obtain ⟨⟨_, bounded⟩, natural⟩ := isFinite.twisted (g + (lag d + (2 * d + 3)) • e)
  obtain ⟨_, -, ray⟩ := bounded.exists_ray natural 𝔹 am (aim.Θ.ample.2.imp fun _ => .imp_right (le_add_of_le_of_nonneg · e0)) isFinite.unit.1 isFinite.unit.2
  obtain ⟨Θ, same, twists⟩ : ∃ Θ : Ray X.self H n, (Θ.𝔹 = 𝔹.𝔸 ∧ Θ.z = aim.Θ.z ∧ Θ.W = aim.Θ.W ∧ Θ.Φ = aim.Θ.Φ ∧ Θ.β = aim.Θ.β ∧ Θ.y = aim.Θ.y) ∧
      Twists Θ.D aim.Θ.z (g + (lag d + (2 * d + 3)) • e) R.1 ξ l₁ := by
    obtain ⟨Θ, same, -⟩ := ray aim.Θ.β wide suit.dom aim.Θ.le.2 aim.Θ.cvx aim.Θ.mem
    have kind (m) := same.2.1 ▸ same.2.2.1 ▸ Θ.on.kind m
    have longer (m) : Nef (Θ.D.h m - (aim.Θ.𝔹.h + e)) := (Nef.times Θ.cvx _).of (by rw [Θ.on.degree, same.1, 𝔹.deg, add_sub_cancel_left])
    refine ⟨{ Θ with D := { Θ.D with t := fun K _ _ _ E => l₁⁻¹ * finite ((FormsAsCovers.Shear.tw _ K (g + (lag d + (2 * d + 3)) • e)).obj E), natural := fun m => ?_, norm := fun _ pos => ?_ },
                     on := ⟨Θ.on.1, Θ.on.2, Θ.on.3⟩ }, same, fun K _ _ _ => ⟨_, isFinite.sums K, fun _ => (mul_inv_cancel_left₀ l0.ne' _).symm⟩⟩
    · rw [kind]; exact (natural _ (Θ.D.ample m)).smul (inv_pos.2 l0)
    refine .of_forall fun m K _ _ _ E c has _ => le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ c.2) pos.le
    have := Transport.size_nonneg (Θ.D.h m) E
    grw [abs_mul, abs_of_pos (inv_pos.2 l0), inv_mul_le_iff₀ l0, round isFinite _ (Θ.D.ample m) (longer m) K _ (Strong.has_twist (Θ.D.ample m) (kind m ▸ has) _), ← less,
      Transport.size_tw (K := k) (Θ.D.ample m).nef (dom.mono (show Nef (k • Θ.D.h m - k • (aim.Θ.𝔹.h + e)) from ((longer m).smul k).of)), mul_assoc]
  have ⟨axes, ez, eW, eΦ, eβ, ey⟩ := same
  have on : Θ.D.IsOn aim.Θ.z aim.Θ.W (aim.Θ.𝔹.h + e) aim.Θ.Φ aim.Θ.β n := by rw [← ez, ← eW, ← eΦ, ← eβ, ← 𝔹.deg, ← axes]; exact Θ.on
  have along : IsAlong (Λ.inner.under (.root Y)) (p.under (.root Y)) (j.comp (CompatibleModelChange.root Y).j) Θ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [ez, eW, eΦ, eβ, ey]
    exacts [x.S.ready.1, x.S.ready.2, x.S.poles.imp_right And.left]
  refine ⟨Θ, along, same, twists, fun v step many => ⟨⟨step, many⟩, ce, fun m => ⟨0, by rw [on.degree, aim.Θ.on.degree]; module⟩⟩, fun u r border c => ?_⟩
  obtain ⟨ρ, β, gives, -⟩ := tame ((along.ready.twist x.S.cv).weak c)
  exact ⟨x.O c, x.ρ c, _, β, gauged on eΦ ⟨e0, more⟩ round twists border c, ⟨⟨(first _).some, (second _).some, ρ⟩, gives⟩, fun U Z => (congrArg _ (x.eq c U Z)).trans (mul_div_cancel₀ _ E0)⟩

end FormsAsCovers.Summit.Prime.Term
