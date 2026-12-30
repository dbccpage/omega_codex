import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Hensel
import Gln.GaussianModel.Foundations.Lines.PolynomialModel.TensorPower

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois

def IsOrdinary (F : Type) [Field F] (K : Lin) [Sited K] : Prop :=
  ∃ (B : Type) (_ : Finite B) (_ : Nontrivial B) (e : SitedFieldEmbedding (Lines.Example.lin F B) K),
    ∀ (ι : Type) [Finite ι], DenseRange fun X : (Lines.Example.lin F B).Sub ι => e X

def OrdinaryExists : Prop := ∀ (F : Type) [Field F], ∃ (K : Lin) (_ : Tensor K) (_ : Complete K), IsOrdinary F K

def OrdinaryGalois : Prop := ∀ (F : Type) [Field F] (K : Lin) [Tensor K] [Complete K], IsOrdinary F K → Rich K ∧
  ∀ C : Closure K, IsOrdinary (SeparableClosure F) C.Ω ∧ Nonempty (C.Γ ≃ₜ* Gal(SeparableClosure F/F))

def OrdinaryClosed : Prop := ∀ (F : Type) [Field F] [IsSepClosed F] (K : Lin) [Tensor K] [Complete K], IsOrdinary F K → SeparablyClosed K

def BohrCompactificationInt : Subgroup (Circle → Circle) where
  carrier := {χ | ∀ x y, χ (x * y) = χ x * χ y}
  one_mem' := by simp
  mul_mem' h k x y := by simp only [Pi.mul_apply, h x y, k x y, mul_mul_mul_comm]
  inv_mem' h x y := by simp only [Pi.inv_apply, h x y, mul_inv]

def GaloisGroupOfOrdinaryUltraproduct : Prop := ∀ {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (F : I → Type) [∀ i, Field (F i)]
  (K : I → Lin) [∀ i, Tensor (K i)] [∀ i, Complete (K i)], (∀ i, IsOrdinary (F i) (K i)) →
    ∀ (L : Lin) [Tensor L] [Complete L] (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise] (D : Closure L),
      (∀ x ∈ connectedComponent (1 : D.Γ), ∀ y ∈ connectedComponent 1, Commute x y) ∧
      ((∀ i, Finite (F i)) → (∀ x y : D.Γ, Commute x y) ∧
        Nonempty (Additive (D.Γ →ₜ* Circle) ≃+ Filter.Germ (𝒰 : Filter I) (AddCircle (1 : ℚ))) ∧ (Countable I → Nonempty (D.Γ ≃ₜ* BohrCompactificationInt)))

def BohrOccurs : Prop := ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (D : Closure L), Rich L ∧ Nonempty (D.Γ ≃ₜ* BohrCompactificationInt)

end GaussianFoundations.Nullstellensatz
