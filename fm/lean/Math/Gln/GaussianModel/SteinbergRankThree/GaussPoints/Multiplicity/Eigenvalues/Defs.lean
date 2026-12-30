import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Lattices
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {F E : Lin} [Tensor F] [Tensor E] {k : SubField F}

structure MatrixValuedPoint (e : Maass.PPoint k E) (R : Set Site) where
  toFun {ι : Type} [Finite ι] : F.Sub ι → E.Sub ι
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : F.Sub ι} {Y : F.Sub κ} :
    On Rᶜ X → On Rᶜ Y → X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f
  map_perm {ι : Type} [Finite ι] {X : F.Sub ι} {g : Equiv.Perm Site} : On Rᶜ X → (∀ s ∈ R, g s = s) → toFun (perm g X) = perm g (toFun X)
  const {ι : Type} [Finite ι] {X : F.Sub ι} : On Rᶜ X → k X → e X ≤ toFun X

variable {e : Maass.PPoint k E} {R : Set Site}

instance : CoeFun (MatrixValuedPoint e R) fun _ => ∀ {ι : Type} [Finite ι], F.Sub ι → E.Sub ι := ⟨fun x => @MatrixValuedPoint.toFun _ _ _ _ _ _ _ x⟩

variable [ValuedField E]

def MatrixValuedPoint.Stable (x : MatrixValuedPoint e R) (η : ℝ) (N A : F.Sub Unit) (M : E.Mod Unit) : Prop :=
  ∃ C, On Rᶜ C ∧ rk C ≤ exc N A ∧ gens M (M ⊓ sub C ⊔ sub (x A)) ≤ η

variable (e) in
def LatticeSystem.Stable (ε u : ℝ) (X Y : LatticeSystem F E) : Prop := ∃ S N A M N' A' M' R C, latticeSystemMk N' A' M' = X ∧ latticeSystemMk N A M = Y ∧
  On S N ∧ On S A ∧ Lies S M ∧ On S C ∧ On Sᶜ N' ∧ On Sᶜ A' ∧ Lies Sᶜ M' ∧ k R ∧ R ≤ N' ⊓ N ∧ exc R (A' ⊔ A) ≤ ε * exc N' A' ∧ rk C ≤ exc N A ∧
    gens (M' * M) (M' * (M ⊓ sub C) ⊔ sub (e R)) ≤ ε * u * exc N' A'

end SteinbergRankThree.Gauss
