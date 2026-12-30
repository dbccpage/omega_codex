import Gln.GaussianModel.TensorProducts.LocalCalculus.LinearAlgebra
import Gln.GaussianModel.TensorProducts.FibreProductData
import Gln.GaussianModel.AllRanks.Limit.DivisorSizes

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit NNReal

syntax "tame" : tactic

structure Theory {ι : Type} (R : ι → ℝ) (P : Type) where
  good : ι → Set P
  hodge : ι → P → ℝ
  roof : ι → P → ℝ

namespace Theory
variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P]

section
variable {ι κ : Type} {R : ι → ℝ} (𝒯 : Theory R P)

@[simps] def comp (e : κ → ι) : Theory (fun k => R (e k)) P := ⟨fun k => 𝒯.good (e k), fun k => 𝒯.hodge (e k), fun k => 𝒯.roof (e k)⟩

abbrev terms {A : ι → Type} (s : ∀ i, Finset (A i)) : Theory (fun x : Σ i, s i => R x.1) P := 𝒯.comp Sigma.fst

@[simps] def full : Theory R P := ⟨𝒯.good, fun _ _ => 0, fun _ => majorant⟩

@[simps] def flow (t : ι → ℝ) : Theory R P :=
  ⟨fun i => GaussianTensorProducts.flow (t i) ⁻¹' 𝒯.good i, fun i p => 𝒯.hodge i (GaussianTensorProducts.flow (t i) p), fun i p => 𝒯.roof i (GaussianTensorProducts.flow (t i) p)⟩

def IsNegligibleAtGoodPlaces (u : ι → P → ℝ) : Prop := NegligibleOn R 𝒯.good u

def Near (u v : ι → P → ℝ) : Prop := 𝒯.IsNegligibleAtGoodPlaces fun i p => u i p - v i p

def Below (u v : ι → P → ℝ) : Prop :=
  ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ Q i * |v i p| + δ i * majorant p

abbrev Vertical (u : ι → P → ℝ) : Prop := 𝒯.Below u 𝒯.roof

structure Standard (H : ι → P → ℝ) : Prop where
  convex (i) : IsConvex (H i)
  size : BoundedSize R H
  vertical : ∃ c : ι → ℝ, Bounded R c ∧ 𝒯.Vertical fun i p => H i p - c i * 𝒯.hodge i p

structure Actual (u : ι → P → ℝ) : Prop where
  size : BoundedSize R u
  dominated : ∃ H, 𝒯.Standard H ∧ ∀ i, Dominates (H i) (u i)

def Good (u : ι → P → ℝ) : Prop := ∃ v, 𝒯.Actual v ∧ 𝒯.Near u v

structure GoodComplex (u : ι → P → ℂ) : Prop where
  re : 𝒯.Good fun i p => (u i p).re
  im : 𝒯.Good fun i p => (u i p).im

structure Slim (U : ι → P → ℝ) : Prop where
  good : 𝒯.Good U
  vertical : 𝒯.Vertical U
  nonneg (i) : ∀ p ∈ 𝒯.good i, 0 ≤ U i p

def VanishesOnGoodPlaces (X : ι → Loc P) : Prop := ∀ i, Loc.pull (Subtype.val : 𝒯.good i → P) (X i) = 0

def Faint (w : ι → P → ℂ) : Prop := ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, ‖w i p‖ ≤ δ i

structure IsFlat (A Y : ι → P → ℝ) : Prop where
  actual : 𝒯.Actual Y
  convex (i) : IsConvex (Y i)
  small : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i (Z : P → ℝ) (k : ℕ) (H : Fin k → P → ℝ), DominatedSizeLE Z 1 → 0 ≤ Z → (∀ p ∉ 𝒯.good i, Z p = 0) →
    (∀ p ∈ 𝒯.good i, Z p ≤ |A i p|) → (∀ a, IsConvex (H a)) → (∀ a, SizeLE (H a) 1) → (deg (cl Z * cl (Y i) * ∏ a, cl (H a))).re ≤ δ i

def Flat (A y : ι → P → ℝ) : Prop := ∃ Y, 𝒯.IsFlat A Y ∧ 𝒯.Near y Y

structure TheoryLe (𝒮 : Theory R P) : Prop where
  good (i) : 𝒮.good i ⊆ 𝒯.good i
  roof : 𝒮.Vertical 𝒯.roof
  hodge : 𝒮.Good 𝒯.hodge

end

inductive Tame : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → Loc P) → Prop
  | const {ι} {R : ι → ℝ} {𝒯 : Theory R P} {c : ι → ℂ} : Bounded R c → Tame 𝒯 fun i => algebraMap ℂ _ (c i)
  | dv {ι} {R : ι → ℝ} {𝒯 : Theory R P} {u} : 𝒯.Good u → Tame 𝒯 fun i => dv (u i)
  | cut {ι} {R : ι → ℝ} {𝒯 : Theory R P} {U} : 𝒯.Slim U → Tame 𝒯 fun i => cut (U i)
  | faint {ι} {R : ι → ℝ} {𝒯 : Theory R P} {w} : 𝒯.Faint w → Tame 𝒯 fun i => lab (w i)
  | dead {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X : ι → Loc P} : (∀ i, Step (X i)) → 𝒯.VanishesOnGoodPlaces X → Tame 𝒯 X
  | add {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : Tame 𝒯 X → Tame 𝒯 Y → Tame 𝒯 fun i => X i + Y i
  | mul {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : Tame 𝒯 X → Tame 𝒯 Y → Tame 𝒯 fun i => X i * Y i
  | sum_finset {ι} {R : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)} {X : ∀ i, A i → Loc P} :
    Bounded R (fun i => ((s i).card : ℝ)) → Tame (𝒯.terms s) (fun x => X x.1 x.2) → Tame 𝒯 fun i => ∑ a ∈ s i, X i a

inductive Lives : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → Set P) → (ι → Loc P) → Prop
  | dead {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S} {X : ι → Loc P} : (∀ i, Step (X i)) → 𝒯.VanishesOnGoodPlaces X → Lives 𝒯 S X
  | of_tame {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S : ι → Set P} {X} : 𝒯.Tame X → (∀ i, ∀ p ∈ 𝒯.good i, p ∉ S i → ∀ s, X i p s = 0) → Lives 𝒯 S X
  | dv {ι} {R : ι → ℝ} {𝒯 : Theory R P} {u} : 𝒯.Good u → (∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) → Lives 𝒯 (fun i => {p | u i p ≠ 0}) fun i => dv (u i)
  | mono {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S T : ι → Set P} {X} : Lives 𝒯 S X → (∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → p ∈ T i) → Lives 𝒯 T X
  | add {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S X Y} : Lives 𝒯 S X → Lives 𝒯 S Y → Lives 𝒯 S fun i => X i + Y i
  | mul {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S T X Y} : Lives 𝒯 S X → Lives 𝒯 T Y → Lives 𝒯 (fun i => S i ∩ T i) fun i => X i * Y i
  | sum_finset {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S : ι → Set P} {A : ι → Type} {s : ∀ i, Finset (A i)} {X : ∀ i, A i → Loc P} :
    Bounded R (fun i => ((s i).card : ℝ)) → Lives (𝒯.terms s) (fun x => S x.1) (fun x => X x.1 x.2) → Lives 𝒯 S fun i => ∑ a ∈ s i, X i a

inductive Null : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → Loc P) → Prop
  | of_lives {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X} : 𝒯.Lives (fun _ => ∅) X → Null 𝒯 X
  | faint {ι} {R : ι → ℝ} {𝒯 : Theory R P} {w} : 𝒯.Faint w → Null 𝒯 fun i => lab (w i)
  | idle {ι} {R : ι → ℝ} {𝒯 : Theory R P} {u} : 𝒯.IsNegligibleAtGoodPlaces u → Null 𝒯 fun i => dv (u i)
  | layer {ι} {R : ι → ℝ} {𝒯 : Theory R P} {U V} : 𝒯.Slim U → 𝒯.Slim V → 𝒯.Near U V → Null 𝒯 fun i => cut (U i) - cut (V i)
  | unit {ι} {R : ι → ℝ} {𝒯 : Theory R P} {u : ι → P → ℝ} : (∀ i, u i ∈ units P) → BoundedSize R u → Null 𝒯 fun i => dv (u i)
  | flat_layer {ι} {R : ι → ℝ} {𝒯 : Theory R P} {U V y} : 𝒯.Slim U → 𝒯.Slim V → 𝒯.Flat (fun i p => U i p - V i p) y →
    Null 𝒯 fun i => (cut (U i) - cut (V i)) * dv (y i)
  | flat_dv {ι} {R : ι → ℝ} {𝒯 : Theory R P} {u y} : 𝒯.Good u → (∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) → 𝒯.Flat u y → Null 𝒯 fun i => dv (u i) * dv (y i)
  | add {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : Null 𝒯 X → Null 𝒯 Y → Null 𝒯 fun i => X i + Y i
  | mul {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : Null 𝒯 X → 𝒯.Tame Y → Null 𝒯 fun i => X i * Y i
  | sum_finset {ι} {R : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)} {X : ∀ i, A i → Loc P} :
    Bounded R (fun i => ((s i).card : ℝ)) → Null (𝒯.terms s) (fun x => X x.1 x.2) → Null 𝒯 fun i => ∑ a ∈ s i, X i a

def _root_.GaussianTensorProducts.Loc.tensor (X Y : Loc P) : P → ℝ≥0 → Loc P := fun p s => poly (X p s) * Y

inductive Null₂ : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → P → ℝ≥0 → Loc P) → Prop
  | left {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : 𝒯.Null X → 𝒯.Tame Y → Null₂ 𝒯 fun i => Loc.tensor (X i) (Y i)
  | right {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : 𝒯.Tame X → 𝒯.Null Y → Null₂ 𝒯 fun i => Loc.tensor (X i) (Y i)
  | apart {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S X Y} : 𝒯.Lives S X → 𝒯.Lives (fun i => (S i)ᶜ) Y → Null₂ 𝒯 fun i => Loc.tensor (X i) (Y i)
  | add {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : Null₂ 𝒯 X → Null₂ 𝒯 Y → Null₂ 𝒯 fun i => X i + Y i
  | sum_finset {ι} {R : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)} {X : ∀ i, A i → P → ℝ≥0 → Loc P} :
    Bounded R (fun i => ((s i).card : ℝ)) → Null₂ (𝒯.terms s) (fun x => X x.1 x.2) → Null₂ 𝒯 fun i => ∑ a ∈ s i, X i a

variable {ι : Type} {R : ι → ℝ} (𝒯 : Theory R P)

structure IsTest (ϑ : ι → P → ℝ) (X : ι → Loc P) : Prop where
  slim : 𝒯.Slim ϑ
  step (i) : Step (X i)
  tame : 𝒯.Tame fun i => cut (ϑ i) * X i
  hidden : 𝒯.Null₂ fun i => Loc.tensor (cut (ϑ i) * X i) (cut (ϑ i)) - Loc.tensor (cut (ϑ i)) (cut (ϑ i) * X i)

def Label (U : ι → P → ℝ) (w : ι → P → ℂ) : Prop := 𝒯.IsTest U fun i => lab (w i)

end Theory
end GaussianTensorProducts
