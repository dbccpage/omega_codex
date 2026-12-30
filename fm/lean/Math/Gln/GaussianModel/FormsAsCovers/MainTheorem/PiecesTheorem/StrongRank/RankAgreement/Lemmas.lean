import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.WeakModules

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Generic Tests.Filtration
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Limit.Divisors P] {d N K : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}

open Finset in
open Robustness.Values (Bed IsUniform) in
structure Strong.Measures (K : ℕ) (D : Scale ℕ (𝕐.all.rich H)) (C l L ε : ℝ) (Φ : Deg H) (𝕋 : ℕ → Summit.Near.EvenSiteBaseChange 𝕐) (E : ℕ → Set (P → ℝ))
    (τ : ℤˣ → (∀ m, (D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ) : Prop where
  rank (s : ℤˣ) : Robustness.Ranks.IsRank D.𝒰 (K + 2 * d + 2) (τ s)
  small : ∀ᶠ m in D.𝒰, Transport.AreSmall 𝕐 (E m) ((K : ℝ)⁻¹ • D.h m) ∧ ∀ {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} (𝕋 m).base.Cᵐᵒᵖ)} {y : RamanujanBound.Axes.Form _}, y.g = Φ →
    IsWeak (𝕐.all.rich H) (withUnit (D.stage (𝕋 m).base.Cᵐᵒᵖ m) y).κ (D.h m) V → ∀ g : Deg H, g.1 ∈ E m → ∀ n ∈ Set.Icc 1 K, V.act (n • D.h m) (n • D.h m + g) (𝕐.all.of g 1) = 0
  close {Γ : ∀ m, Bed H (𝕋 m)} {M T M' : ∀ m, (D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod} {Q : ∀ m, (D.stage (𝕋 m).base.Cᵐᵒᵖ m).Cx} (u : ∀ m, M m ⟶ T m) (v : ∀ m, M' m ⟶ T m) {η ℓ : ℝ} :
    0 < η → 0 ≤ ℓ → IsUniform D.𝒰 D.h K Γ → Robustness.Ranks.IsDeep D.𝒰 Q →
    (∀ᶠ m in D.𝒰, Robustness.Values.Covers (Γ m) (E m) (D.h m) K η (M' m) ∧ IsNear (D.κ m) (D.h m) (K + 2 * d + 2) (M m) (Q m) η ∧
      ∀ n ∈ Set.Icc 1 K, RamanujanBound.isoError ((u m).app (n • D.h m)) ≤ η ∧ RamanujanBound.isoError ((v m).app (n • D.h m)) ≤ η ∧ RamanujanBound.len ((M m).obj (n • D.h m)) ≤ ℓ + η) →
    |τ 1 M + τ (-1) M| ≤ C * (η + ε * ℓ) ∧ ∀ s, ∀ᶠ m in D.𝒰, |τ s M - l * ((s : ℤ) * D.t (Q m))| ≤ L * η + C * (ε * ℓ)

set_option maxHeartbeats 800000 in
theorem CellChoice.exists_shared [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {f : 𝕐.C →ₒ B.E} {D : Scale ℕ (𝕐.all.rich H)} {C l L ε Φ}
    {p : ∀ 𝕋 : ℕ → Summit.Near.EvenSiteBaseChange 𝕐, (ℕ → Set (P → ℝ)) → (ℤˣ → (∀ m, (D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ) → Prop}
    (h : ∀ c (O : CellChoice f c), ∃ μ : O.StrongRankData K D C l L ε Φ, p O.𝕋 μ.E μ.τ) : ∃ τ : ∀ 𝕋 : ℕ → Summit.Near.EvenSiteBaseChange 𝕐, ℤˣ → (∀ m, (D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ,
      ∀ c (O : CellChoice f c), ∃ μ : O.StrongRankData K D C l L ε Φ, μ.τ = τ O.𝕋 ∧ p O.𝕋 μ.E μ.τ := by
  let q (𝕋 τ) := ∃ E, Strong.Measures K D C l L ε Φ 𝕋 E τ ∧ p 𝕋 E τ
  refine ⟨fun 𝕋 => Classical.epsilon (q 𝕋), fun c O => ?_⟩
  obtain ⟨μ, k⟩ := h c O
  obtain ⟨E, laws, k⟩ := Classical.epsilon_spec (p := q O.𝕋) ⟨μ.τ, μ.E, ⟨μ.rank, μ.small, μ.close⟩, k⟩
  exact ⟨⟨_, laws.rank, E, laws.small, laws.close⟩, rfl, k⟩

theorem Strong.Shuts.onto {K : Type} [OpField K] {Θ : Strong.Ray 𝕐 H N} {W : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {Z : Generic.Part W} (k : Strong.Shuts Θ.pole Z)
    (inv : Θ.pole.Inverts W) {b g : Deg H} (pos : 0 ≤ g.1) (le : g.1 ≤ Θ.z.1) (cv : Cvx (b - g).1) : Z.row b ≤ (Z.row _).map (W.act (b - g) b (𝕐.all.of g 1)).hom := by
  have val := value_of (g := g) (𝕐.all.one pos)
  obtain ⟨t, mem, e⟩ := Θ.pole.exists_inv 1
  rw [pow_one] at e; rw [one_smul] at mem
  let y : RamanujanBound.Axes.Form (𝕐.all.deg H) := ⟨g, 𝕐.all.of g 1, of_mem .., fun x => (Subring.mem_center_iff.1 (𝕐.all.cen g 1).2 x).symm⟩
  have unit : Θ.pole.Divides y := ⟨val ▸ one_mem _, t * Θ.y, (congrArg (t * Θ.y ∈ Θ.pole.away.sec ·.1) (show -Θ.Φ + (Θ.Φ - g) = -g by abel)).mp
    (Θ.pole.away.mul mem (Θ.pole.le (𝕐.sec_le (sub_le_sub_left le _) Θ.mem.2))), by rwa [val, one_mul]⟩
  have := inv.steady_lift (κ := ⟨∅, ∅, {y}⟩) (fun _ e => e ▸ unit) Z k (y := y) rfl (a := b - g) cv
  rw [show b - g + y.g = b from sub_add_cancel ..] at this; exact this.ge

end FormsAsCovers.Summit.Prime
