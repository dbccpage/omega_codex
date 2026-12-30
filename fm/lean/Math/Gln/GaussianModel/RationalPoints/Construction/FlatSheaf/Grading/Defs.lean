import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub Filter Topology Finset
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι M U : Type} [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K']

structure Grading (W : FlatSheaf k U K) where
  n : ℕ
  step : ℕ → K.Sub Unit
  mono : Monotone step
  zero : step 0 = ⊥
  last : step n = ⊤
  neutral (l x) : W.Neutral x (step l)

variable {W : FlatSheaf k U K}

namespace Grading
variable (G : W.Grading) (x : U) (X Y : ℕ → K.Sub ι) (t : ℝ)

def piece (l : ℕ) (A : K.Sub ι) : K.Sub ι := A ⊓ (G.step (l + 1)).pow ι ⊔ (G.step l).pow ι

protected def exc : ℝ := ∑ l ∈ range G.n, exc (G.piece l (X l)) (G.piece l (Y l))
protected def ht : ℝ := ∑ l ∈ range G.n, W.ht x (G.piece l (X l))
protected def h0 : ℝ := ∑ l ∈ range G.n, W.h0 x (G.piece l (X l)) (G.piece l (Y l)) t
protected def h1 : ℝ := ∑ l ∈ range G.n, W.h1 x (G.piece l (X l)) (G.piece l (Y l)) t

structure Best (G : M → W.Grading) (𝒱 : Ultrafilter M) (x : U) (X : M → ℕ → K.Sub ι) : Prop where
  fin (m l) : W.Fin x (X m l)
  small : ∀ ε > 0, ∃ t, ∀ᶠ m in 𝒱, (G m).h0 x (X m) (fun _ => ⊤) (-t) + (G m).h1 x (fun _ => ⊥) (X m) t ≤ ε

end Grading

structure Graded (G : M → W.Grading) (𝒱 : Ultrafilter M) (W' : FlatSheaf k U K') where
  lim {ι : Type} [Finite ι] : (M → ℕ → K.Sub ι) → K'.Sub ι
  tendsto_excess₂ {ι : Type} [Finite ι] (X Y : M → ℕ → K.Sub ι) : Tendsto (fun m => (G m).exc (X m) (Y m)) 𝒱 (𝓝 (exc (lim X) (lim Y)))
  lim_inf {ι : Type} [Finite ι] (X Y : M → ℕ → K.Sub ι) : lim (fun m l => (G m).piece l (X m l) ⊓ (G m).piece l (Y m l)) = lim X ⊓ lim Y
  lim_scalarMap {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) (X) : lim (fun m l => ((G m).piece l (X m l)).scalarMap₂ f) = (lim X).scalarMap₂ f
  lim_scalarComap {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) (X) : lim (fun m l => ((G m).piece l (X m l)).scalarComap f) = (lim X).scalarComap f
  ht_le {ι : Type} [Finite ι] {X : M → ℕ → K.Sub ι} {x C} : (∀ m l, W.Fin x (X m l)) → (∀ᶠ m in 𝒱, (G m).ht x (X m) ≤ C) →
    W'.Fin x (lim X) ∧ W'.ht x (lim X) ≤ C
  tendsto_h0 {ι : Type} [Finite ι] {X Y : M → ℕ → K.Sub ι} {x} : Grading.Best G 𝒱 x X → Grading.Best G 𝒱 x Y → X ≤ Y →
    ∀ t, Tendsto (fun m => (G m).h0 x (X m) (Y m) t) 𝒱 (𝓝 (W'.h0 x (lim X) (lim Y) t))
  tendsto_ht {ι : Type} [Finite ι] {X : M → ℕ → K.Sub ι} {x} : Grading.Best G 𝒱 x X → Tendsto (fun m => (G m).ht x (X m)) 𝒱 (𝓝 (W'.ht x (lim X)))

end GaussianFoundations.Points.Construction.FlatSheaf
