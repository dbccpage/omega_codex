import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RankAxioms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.IrregularityRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Generic Finset
open Robustness.Values (Bed IsUniform)
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Limit.Divisors P] {d N K : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R : Inner 𝕐 H A}
  {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] {D : Scale ℕ (𝕐.all.rich H)} {C l L ε : ℝ} {Φ : Deg H} (O : CellChoice f c)

theorem CellChoice.exists_roundMeter {z} {W : ℕ → Deg H} (kinds : ∀ m, D.κ m = Generic.kind 𝕐 z (W m) ∧ 0 ≤ (W m).1 ∧ Transport.Dom (𝕐.all.rich H) ((K : ℝ)⁻¹ • D.h m) (W m))
    (wide : Generic.reach d ≤ K + 2 * d + 2) (unit : l ∈ Set.Icc 0 1) (pos : 0 ≤ ε) :
    ∃ μ : O.StrongRankData K D (2 * (3 * Generic.reach d ^ 2 + 1)) l (3 * Generic.reach d ^ 2 + 1) ε Φ, ∀ s M, μ.τ s M = l * D.bracket (R := fun m => (O.𝕋 m).base.Cᵐᵒᵖ) s M := by
  have rank (s) := D.extends_bracket (fun m => (O.𝕋 m).base.Cᵐᵒᵖ) s
  have less {x y : ℝ} (k : |x| ≤ y) : |l * x| ≤ y := by grw [abs_mul, abs_of_nonneg unit.1, unit.2, one_mul, k]
  refine ⟨⟨fun s M => l * D.bracket (R := fun m => (O.𝕋 m).base.Cᵐᵒᵖ) s M, fun s => ?_, fun m => {(W m).1}, .of_forall fun m => ⟨?_, ?_⟩, ?_⟩, fun _ _ => rfl⟩
  · replace rank := FormsAsCovers.Summit.Robustness.Ranks.IsRank.mono (rank s).toIsRank wide
    exact ⟨fun a b c => (mul_le_mul_of_nonneg_left (rank.ext a b c) unit.1).trans_eq (mul_add ..), fun a b => (congrArg _ (rank.sum a b)).trans (mul_add ..),
      fun f a b c => mul_sub l .. ▸ less (rank.near f a b c)⟩
  · rintro _ rfl; exact ⟨(kinds m).2.1, _, rfl, (kinds m).2.2⟩
  · intro V y _ weak g mem n o
    obtain rfl := Subtype.ext mem
    rw [← show ((𝕐.all.cox H).form (W m)).x = 𝕐.all.of (W m) 1 from ite_eq_left (kinds m).2.1]
    exact weak.kill (nsmul_mem (D.ample m).nef n) ((𝕐.all.cox H).form (W m)) (show _ ∈ (D.κ m).kill by rw [(kinds m).1]; rfl)
      (Nat.cast_smul_eq_nsmul ℝ n (D.h m) ▸ ((kinds m).2.2.of_le (D.ample m).nef ((Nat.cast_inv_le_one K).trans (Nat.one_le_cast.2 o.1))).1)
  intro Γ M T M' Q u v η ℓ η0 ℓ0 _ deep near
  have close (s) := Generic.abs_rank_sub (rank s) deep (near.mono fun _ k => k.2.1.less wide) η0
  have slack : 0 ≤ 2 * (3 * Generic.reach d ^ 2 + 1) * (ε * ℓ) := by positivity
  refine ⟨mul_add l .. ▸ less ?_, fun s => (close s).mono fun m k => mul_sub l .. ▸ less (k.trans (by linarith only [slack]))⟩
  obtain ⟨m, a, b⟩ := ((close 1).and (close (-1))).exists
  push_cast at a b
  exact abs_le.2 (by constructor <;> linarith only [abs_le.1 a, abs_le.1 b, slack])

end FormsAsCovers.Summit.Prime
