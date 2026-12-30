import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Defs
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.LorentzForms

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

structure Classes (V : Polarised Ω) where
  Cl : Type
  [group : NormedAddCommGroup Cl]
  [space : InnerProductSpace ℝ Cl]
  [complete : CompleteSpace Cl]
  [lorentz : LorentzAxis Cl]
  cls : Sys Ω → Cl
  junk {X} : ¬V.Finite X → cls X = 0
  mul {X Y} : V.Finite X → V.Finite Y → cls (X * Y) = cls X + cls Y
  volume {X} : V.Finite X → V.HasVolume X (cls X ⬝ cls X)
  dense : Dense (Submodule.span ℝ (Set.range cls) : Set Cl)
  axis_eq : ∃ X, ∃ t > (0 : ℝ), axis = t • cls X
  nonneg (X Y) : 0 ≤ cls X ⬝ cls Y

def IsPencil (k : SubField Ω) (W X : Sys Ω) : Prop :=
  ∃ Q, k Q ∧ Q ≠ ⊥ ∧ W.IsSub k (X * sys Q ⊥) ∧ W.rank = (X * sys Q ⊥).rank ∧ W.size = 2 * W.rank

def IsCut (k : SubField Ω) (δ : ℝ) (m : ℕ) (W X S : Sys Ω) : Prop :=
  ∃ (T : Option (Fin m) → Set Site) (N A : Option (Fin m) → Ω.Sub Unit) (C : Ω.Sub Unit), Pairwise (fun i j => Disjoint (T i) (T j)) ∧
    (∀ j, On (T j) (N j) ∧ On (T j) (A j) ∧ C ≤ N j) ∧ sys (N none) (A none) = X ∧ (∀ i, sys (N (some i)) (A (some i)) = W) ∧
      k C ∧ sys C (A none) = S ∧ ∀ i, exc C (A none ⊔ A (some i)) ≤ δ * (X.rank * W.rank ^ m)

def MapsInto (k : SubField Ω) (ε : ℝ) (X Y : Sys Ω) : Prop :=
  ∃ (Q Q' N A N' A' : _) (f : Ω.Map Unit Unit), k Q ∧ k Q' ∧ Q ≠ ⊥ ∧ Q' ≠ ⊥ ∧ sys N A = X * sys Q ⊥ ∧ sys N' A' = Y * sys Q' ⊥ ∧
    k f.graph ∧ f.image N ≤ N' ∧ exc N A = exc N' A' ∧ dist (N ⊓ A) (N ⊓ f.preimage A') ≤ ε * exc N A

end SteinbergRankThree.Hodge
