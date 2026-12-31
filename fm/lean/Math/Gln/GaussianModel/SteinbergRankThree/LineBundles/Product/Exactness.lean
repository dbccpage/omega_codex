import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.IsogenyTwist

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H I : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] [Fintype I] {τ : Twist K} {L : Label K P Γ H} (X : τ.Setup L I)

def Twist.Setup.smooth (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) (n : I × Fin 2 → ℕ) : Submodule (UnitBallSubring₆ K) L.Fun :=
  L.lat (j * ∏ b, (X.y b.1 b.2).cocycle (n b)) (ρ * ∏ b, (X.y b.1 b.2).weight (n b))

structure Twist.Setup.ExactOn (F : ((I × Fin 2 → ℕ) → Submodule (UnitBallSubring₆ K) L.Fun) → Prop) : Prop where
  bot : F ⊥
  smooth {p : Polarisation P Γ} {j ρ} : IsGood p j ρ → F (X.smooth j ρ)
  sup {A B} : F A → F B → F (A ⊓ B) → F (A ⊔ B)
  twist_sup {A B} (c) : F A → F B → F (A ⊓ B) → X.twist (A τ.margin ⊔ B τ.margin) c ≤ X.twist (A τ.margin) c ⊔ X.twist (B τ.margin) c
  twist_inf {A B} (c) : F A → F B → F (A ⊓ B) → X.twist (A τ.margin) c ⊓ X.twist (B τ.margin) c ≤ X.twist (A τ.margin ⊓ B τ.margin) c

def Twist.Exact (τ : Twist K) : Prop := ∀ ⦃P Γ H I : Type⦄ [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [IsLamination P Γ H] [Fintype I] {L : Label K P Γ H} (X : τ.Setup L I), ∃ F, X.ExactOn F

end SteinbergRankThree.Bundles
