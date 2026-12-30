import Gln.GaussianModel.TensorProducts.Polarisation.Defs
import Gln.GaussianModel.TensorProducts.Polarisation.DominatedProducts
import Gln.GaussianModel.TensorProducts.LocalCalculus.NegligibleClasses

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter Real

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] (R : ι → ℝ)

def large : Filter ι := comap (fun i => big (R i)) atTop

def Admits (H : ι → P → ℝ) (y : ι → Cls P) : Prop := ∃ (Q : ι → ℝ) (L : ι → P → ℝ) (x : ι → Cls P), Bounded R Q ∧ IsLinear R L ∧ (∀ i p, 0 ≤ L i p) ∧
  (∀ i, Sums (products (fun p => Q i * H i p) (L i)) (Q i) (x i)) ∧ IsNegligibleClass R fun i => y i - x i

inductive Based (H Y : ι → P → ℝ) : (ι → Cls P) → Prop
  | negl {y} : IsNegligibleClass R y → Based H Y y
  | mul {Q : ι → ℝ} {e : ι → P → ℝ} {y} : Bounded R Q → BoundedSize R e → (∀ i, Dominates (fun p => Q i * Y i p) (e i)) → Admits R H y →
    Based H Y fun i => cl (e i) * y i
  | add {x y} : Based H Y x → Based H Y y → Based H Y fun i => x i + y i

structure IsBase (Y : ι → P → ℝ) : Prop where
  convex (i) : IsConvex (Y i)
  size : BoundedSize R Y
  le : ∃ L, IsLinear R L ∧ ∀ i p, Y i p ≤ L i p

def Kills (G : ι → Set P) (B u : ι → P → ℝ) : Prop := ∃ Z, Normed R Z ∧ (∀ i, cl (Z i) = cl (u i)) ∧ Over R G fun i p => min |B i p| |Z i p|

def HasGaugedErrorSizePrice (H Y Y' : ι → P → ℝ) (t k ε : ι → ℝ) (y : ι → Cls P) : Prop :=
  ∃ (𝒯 : Theory R P) (B K : ι → P → ℝ) (δ : ι → ℝ) (F : ι → Set ((P → ℝ) × (P → ℝ))), Negligible R δ ∧
    (∀ i, Sums (errors (fun p => k i * H i p) (B i) (𝒯.good i) (δ i) (F i)) (k i) (y i)) ∧
    (𝒯.full.comp (Sigma.fst (β := fun i => F i))).IsFlat (·.2.1.1) (·.2.1.2) ∧
    (∀ i p, B i p ≤ ε i * majorant (flow (t i) p)) ∧ (∀ i, ∀ f ∈ F i, ∀ p, |f.2 p| ≤ k i * majorant (flow (t i) p)) ∧
    (∀ i, IsConvex (K i)) ∧ (∀ i p, |K i p| ≤ k i * majorant (flow (t i) p)) ∧
    Kills R 𝒯.good B (fun i p => H i p - K i p) ∧ Kills R 𝒯.good B Y ∧ Kills R 𝒯.good B Y'

variable {R} in
def Acts (𝒮 : Theory R P) (Y : ι → P → ℝ) (y : ι → Cls P) : Prop :=
  ∃ (K : ι → P → ℝ) (s : ι → Finset (P → ℝ)), 𝒮.Standard K ∧ Bounded R (fun i => ((s i).card : ℝ)) ∧ (𝒮.terms s).Actual (·.2.1) ∧ (𝒮.terms s).Vertical (·.2.1) ∧
    ∀ H : ι → P → ℝ, BoundedSize R H → (∀ i, IsConvex fun p => H i p - K i p) → Admits R H y ∧ Based R H Y (fun i => cl (𝒮.hodge i) * y i) ∧
      ∀ u, Normed R u → (∀ i p, 0 ≤ u i p) → 𝒮.IsNegligibleAtGoodPlaces (fun i p => max (u i p - |𝒮.roof i p|) 0) →
        (∀ i, ∀ U ∈ s i, Dominates (H i) fun p => min (u i p) (U p)) → Based R H Y fun i => cl (u i) * y i

end GaussianTensorProducts.Polar
