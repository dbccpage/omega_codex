import Gln.GaussianModel.RationalPoints.Construction.Reading.Defs
import Gln.GaussianModel.RationalPoints.Construction.Poincare.BellInequalityBundles

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Zeros MeasureTheory Galois Filter Topology
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι E E₀ U Ω Ω₀ : Type} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup E₀] [Module ℝ E₀] [ShiftRightModule S E₀] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K K₀ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₀] [Module k K₀.M] [Linear k K₀]

def FlatSheaf.Values.test {W : FlatSheaf k U K} {N : Submodule ℝ S.N} [IsProbeSpace N] (G : W.Values N) (p : U × N) (a s b : ℝ) (Y₁ Y₂ : K.Sub ι) : ℝ :=
  sSup ((fun X => -ht X - s * rk X - b * exc (G.sheaf.ev p (G.Φ Y₁ ⊔ G.Φ Y₂ ⊓ (G.T a).pow ι)) X) '' {X | Bdl X})

structure FlatSheaf.Independent (W : FlatSheaf k U K) (P Q : Class K) : Prop where
  left : P.HasScalars k
  right : Q.HasScalars k
  slopes {ι κ : Type} [Finite ι] [Finite κ] {X' X : K.Sub ι} {Y' Y : K.Sub κ} (x) : P X' → P X → X' ≤ X → Q Y' → Q Y → Y' ≤ Y →
    W.slopes x (X'.tens Y ⊔ X.tens Y') (X.tens Y) = (W.slopes x X' X).conv (W.slopes x Y' Y)

namespace Poincare

structure Pair (W : FlatSheaf k (Fin 2 → E) K) (e : S.N) (Ω : Type) [MeasurableSpace Ω] where
  flat : W.IsFlat
  z : FlatSheafReading (Fin 2) W
  u : E
  mul_u : Probe.mul u e = u
  N : Submodule ℝ S.N
  [probes : IsProbeSpace N]
  mem : e ∈ N
  sections : W.AllSections (Pi.single 0 u) N
  Λ : Label K Ω
  invariant (B) : z.Invariant (Λ B)
  gram : Ω → Matrix (Fin 2) (Fin 2) ℂ
  measurable : Measurable gram
  labelled : z.Labelled u (Λ.map gram measurable)
  apart : ∃ P : Fin 2 → Class K, W.Independent (P 0) (P 1) ∧ ∀ j, (∀ H i, P j (z.div H fun p => line (p (i, j)))) ∧
    ∀ V, MeasurableSet V → P j (Λ {ω | (gram ω j j).re ∈ V})

namespace Pair
attribute [instance] probes
variable {W : FlatSheaf k (Fin 2 → E) K} {W₀ : FlatSheaf k (Fin 2 → E₀) K₀} {e : S.N} (P : Pair W e Ω)

def η (j : Fin 2) (ω : Ω) : ℝ := (P.gram ω j j).re

abbrev axis (i : Fin 2) : Fin 2 → E := Pi.single i P.u

def sheaf (B : Set Ω) (H : ℕ+) (F : (Fin 2 → M k) → Submodule k (ι → k)) (T : (Fin 2 → M k) → Submodule k (Fin 2 → k)) : K.Sub (ι × Fin 2) :=
  (P.z.div H fun p => F fun i => p (i, 0)).tens (P.z.div 1 fun p => T fun i => p (i, 1)) ⊓ (P.Λ B).pow _

def IsTest (B : Set Ω) (t : Params) (a : Fin 2 → GaussianInt) (c β : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (P₁ P₂ : (Fin 2 → M k) → Submodule k (ι → k)) (H : ℕ+) (w : ℝ) (pos : 0 < t.A), Bundles P₁ P₂ t H w c ∧ 0 < w ∧
    β = w * t.A * (P.sections.on t.A pos).test (P.axis 1, t.φ • ⟨e, P.mem⟩) t.a t.s t.b
      (P.sheaf B H P₁ fun _ => ⊤) (P.sheaf B H P₂ fun p => pencil (M.row a p))

def IsTotal (B : Set Ω) (g : Ω → Chern) (δ : ℝ) (t : Params) (a : Fin 2 → GaussianInt) (c β : ℝ) : Prop :=
  ∃ (r : Ω → Chern) (s : Finset Chern) (b : Chern → ℝ), Measurable r ∧ (∀ ω ∈ B, r ω ∈ s ∧ dist (r ω) (g ω) ≤ δ) ∧ β = ∑ x ∈ s, b x ∧
    ∀ x ∈ s, x ∈ r '' B ∧ P.IsTest (B ∩ r ⁻¹' {x}) (t.shift (‖e‖ ^ 2) x) a c (b x)

def Bell (P₀ : Pair W₀ e Ω₀) (B : Set Ω) (B₀ : Set Ω₀) (g : Ω → Chern) (γ : Ω₀ → Chern) : Prop :=
  ∀ (a : Fin 2 → GaussianInt) (φ : ℝ), ∃ᶠ C : ℝ in atTop, ∀ v : GaussianInt, ∃ c : ℝ, ∃ᶠ ε : ℝ in 𝓝[>] 0, ∃ᶠ n : ℕ in atTop, ∃ β β₀,
    P.IsTotal (B ∩ good g (P.η 0) ε n) g (1 / n ^ 3) (params C φ v n) (n • a) (c / n ^ 2) β ∧
    P₀.IsTotal (B₀ ∩ good γ (P₀.η 0) ε n) γ (1 / n ^ 3) (params C φ v n) (n • a) (c / n ^ 2) β₀ ∧ β₀ ≤ β + n ^ 4

structure HasLaw (B : Set Ω) (g : Ω → Chern) (ν : Measure Chern) (ν' : Measure ℝ) : Prop where
  event : MeasurableSet B
  measurable : Measurable g
  bounded : BddAbove (P.η 1 '' B)
  finite : IsFiniteMeasure ν'
  law : (P.Λ.law.restrict B).map (fun ω => (g ω, P.η 1 ω)) = ν.prod ν'

end Pair
end Poincare
end GaussianFoundations.Points.Construction
