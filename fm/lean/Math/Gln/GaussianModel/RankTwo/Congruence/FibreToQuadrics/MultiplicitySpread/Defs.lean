import Gln.GaussianModel.RankTwo.Congruence.Counting.Defs

noncomputable section
namespace RankTwoForms.Congruence.Spread
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] (w : Weight P)

structure Cuts (N : K.Mod Unit) (A I : P → K.Sub Unit) (r D α Λ e : ℝ) where
  (V C : Block K P)
  row : V.Fine w Λ ∧ V.Off N A
  column : C.Fine w Λ ∧ C.Off N fun z => A z ⊔ V.kernel z
  depth : V.θ ≤ C.e ∧ C.θ ≤ 1
  degree : V.degree * C.degree = D
  rank : V.rank * C.rank = α
  hull_le (θ t) : w.hullAt θ t N (fun z => A z ⊔ V.kernel z ⊔ C.kernel z) ≤ w.hullAt θ t N fun z => A z ⊔ I z
  gains {a b} : V.Gains w Λ r N A a → C.Gains w Λ (r * V.rank) N (fun z => A z ⊔ V.kernel z) b → a + b ≤ 2 + e

def HasCuts (M : K.Mod Unit) (A : P → K.Sub Unit) (W : Samp K P) (r D α Λ e : ℝ) : Prop := ∀ N ≤ M, M ≲ N → ∀ (I : P → K.Sub Unit) [HasLim I] (S : Set Site),
  Lies S N → (∀ z, On S (A z)) → (∀ z, On Sᶜ (I z)) → sampledSystem₂ ⊤ I = W → Nonempty (Cuts w N A I r D α Λ e)

structure Boxed (M : K.Mod Unit) (A : P → K.Sub Unit) (W : Samp K P) (r κ D α Λ e : ℝ) : Prop where
  pos : 0 < r ∧ 0 < κ ∧ 0 < D ∧ 0 < α
  bounded : M ≲ ball 0
  rankLE : (sampledSystem₂ (span M) A).RankLE w r
  hasRank : W.HasRank w α
  rk_le : rk (span M) ≤ (1 + e) * (κ * r)
  flat : (1 - e) * (κ * r) ≤ w.hullAt 1 κ M A
  hull_le : (sampledSystem₂ (span M) A * W).hull w (Λ * (κ * D)) ≤ (1 + e) * (κ * D * (r * α))
  cuts : HasCuts w M A W r D α Λ e

def HallConditionAtDepths (R : Set Site) (M : K.Mod ι) (J : K.Sub ι) (t m c : ℝ) : Prop :=
  ∀ H ≥ 0, ∀ F ≤ M, twist H M ≤ F → Lies Rᶜ F → H * m - c ≤ len M F + len F (twist H M ⊔ sub J) / t

end RankTwoForms.Congruence.Spread
