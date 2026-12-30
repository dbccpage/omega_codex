import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.FactorTests
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.ThreeSheaves
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.FiniteProduct
import Gln.GaussianModel.RationalPoints.Construction.Reading.Product

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Filter Topology MeasureTheory Galois Poincare

namespace Flat.Stages
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {k : Type} [Field k] [Module k L.M] [Scalars k L] {W₀ W : Stages c U I} {𝒰 : Ultrafilter I}

structure Degeneration.Framed (D : Degeneration W₀ W) (𝒰 : Ultrafilter I) : Prop where
  left : ∃ i B, (W₀.frame (fun n j => (D.V n (D.over₀ n j)).lo) (fun n j => (D.V n (D.over₀ n j)).hi) i).Flat 𝒰 B
  right : ∃ i B, (W.frame (fun n j => (D.V n (D.over₁ n j)).lo) (fun n j => (D.V n (D.over₁ n j)).hi) i).Flat 𝒰 B

def Refinement.Framed {W' : Stages c U I} (R : Refinement W W') (D : Degeneration W₀ W) (𝒰 : Ultrafilter I) : Prop :=
  ∃ i B, (W'.frame (fun n j => (D.V n (D.over₁ n (R.over₁ n j))).lo) (fun n j => (D.V n (D.over₁ n (R.over₁ n j))).hi) i).Flat 𝒰 B

variable [Ground k] {E₁ : Type} [AddCommGroup E₁] [Module ℝ E₁] [ShiftRightModule c.spectrum E₁] [FiniteDimensional ℝ E₁] {W₁ : Stages c (_root_.Fin 2 → E₁) I}
  {K₁ : Lin} [Ranked K₁] [Module k K₁.M] [Linear k K₁] {F₁ : FlatSheaf k (_root_.Fin 2 → E₁) K₁}

def Limit.Spreads (Λ₁ : W₁.Limit 𝒰 k K₁) (y₁ : FlatSheafReading Unit F₁) (e : c.spectrum.N) (u₁ : E₁) (ρ : ℝ) : Prop :=
  ∀ ⦃U U₂ E E₂ : Type⦄ [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U]
    [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] [FiniteDimensional ℝ U₂]
    [AddCommGroup E] [Module ℝ E] [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E]
    [AddCommGroup E₂] [Module ℝ E₂] [ShiftRightModule c.spectrum E₂] [FiniteDimensional ℝ E₂]
    ⦃K K₂ : Lin⦄ [Ranked K] [Complete K] [Module k K.M] [Linear k K] [Ranked K₂] [Complete K₂] [Module k K₂.M] [Linear k K₂]
    ⦃W : Stages c U I⦄ ⦃W₂ : Stages c U₂ I⦄ ⦃f₁ f₂⦄ (p : W.Prod W₁ W₂ f₁ f₂), p.Plain → W₂.Flattens 𝒰 →
  ∀ ⦃Λ : W.Limit 𝒰 k K⦄ ⦃Λ₂ : W₂.Limit 𝒰 k K₂⦄ ⦃F F₂⦄, Λ.Gives F → Λ₂.Gives F₂ →
  ∀ ⦃l : Emb K₁ K⦄ ⦃r : Emb K₂ K⦄ [l.KeepsScalars k] [r.KeepsScalars k], Λ₁.Factors Λ 1 p.fst l → Λ₂.Factors Λ 1 p.snd r →
  ∀ ⦃s : ShiftEquivariantMap (_root_.Fin 2 → E) U⦄ ⦃s₂ : ShiftEquivariantMap (_root_.Fin 2 → E₂) U₂⦄ (π₁ : ShiftEquivariantMap E E₁) (π₂ : ShiftEquivariantMap E E₂), Function.Surjective s →
    (∀ x i, f₁ (s x) i = π₁ (x i)) → (∀ x, f₂ (s x) = s₂ fun i => π₂ (x i)) → ∀ ⦃u⦄, π₁ u = u₁ → Probe.mul u e = u →
  ∀ ⦃y₂ : FlatSheafReading Unit (F₂.comap s₂)⦄ ⦃g₂⦄ ⦃b : Label K₂ Prop⦄, y₂.Labelled (π₂ u) g₂ → (∀ B, y₂.Invariant (b B)) →
  ∀ ⦃z : FlatSheafReading (_root_.Fin 2) (F.comap s)⦄ ⦃J : Label K (Matrix (_root_.Fin 2) (_root_.Fin 2) ℂ × Prop)⦄, z.Extends y₁ l (fun _ => 0) → z.Extends y₂ r (fun _ => 1) →
    z.Labelled u (J.map _root_.Prod.fst) → J.map _root_.Prod.snd = b.image r → (∃ C, ∀ᵐ m ∂J.law, m.2 → (m.1 1 1).re ≤ C) →
      ∫ m in {m | m.2}, ‖m.1 0 1‖ ^ 2 ∂J.law = ρ * ∫ m in {m | m.2}, (m.1 1 1).re ∂J.law

end Flat.Stages
end GaussianFoundations.Points.Construction
