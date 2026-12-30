import Gln.Reciprocity.FontaineMazur.Local.Lattice.Hypotheses

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {G : Ground Λ} [Registers G]
  {I J ι : Type} [Fintype ι] [DecidableEq ι] {Q : Classes K ι} {S : Scale I} {S' : Scale J} {R V V' : I → Type}
  [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, Fintype (V i)] [∀ i, Fintype (V' i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  {X : ∀ i, Setting T G Q (R i) (M i)} {D D' : ∀ i, Set (Digit (R i) (M i))} {N N' : Bool → ∀ i, Ideal (R i)} {kind : Bool}
  {C : ∀ i, Probe T (V i)} {C' : ∀ i, Probe T (V' i)} {x y x' y' g g' : I → Pt K}
  {Z Z' : ∀ i, G.points.Point (Reg ι (R i) (M i))}

def Setting.move {R : Type} [CommRing R] [Finite R] {M : ℕ} [NeZero M] (X : Setting T G Q R M) :
    Bool → Pt K → Pt K → Reg ι R M → Reg ι R M
  | true, g, g' => act (X.ρ g⁻¹) (X.ρ g')
  | false, g, g' => act (X.ρ g'⁻¹) (X.ρ g)

def Scheme.eta {A : Type} [Finite A] [Nonempty A] (X : Scheme T G Q A) (kind : Bool) (κ : X.Cell → A → ℕ) (x y : Pt K) :
    G.points.Point A := bary (X.cells x y).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ k))

variable (Q S) in
structure Tame (g : I → Pt K) : Prop where
  mem : ∀ i, (g i).sheet ∈ Q.sub
  small : S.Small fun i => |(g i).u|

variable (S X D N kind C x y Z)

structure Admits : Prop where
  far : S.Small fun i => (X i).far
  digits : IsDigitSet S D N
  traces : TracesMap S X (fun _ => 0) D D

structure IsSystem : Prop where
  tame : Tame Q (S.comap Sigma.fst) fun j : Σ i, V i => (x j.1)⁻¹ * (C j.1).rep j.2 * y j.1
  total : S.Small fun i => |log (totalSize (C i).depth) - (x i).u|
  fits : ∃ top : I → ℝ, (∀ i, (C i).Fits (X i).bad (X i).gauge 1 (top i)) ∧ (S.Small fun i => |top i - (y i).u|) ∧
    ∀ i, top i + 2 * (X i).far ≤ log (totalSize (C i).depth)
  spans : ∀ i, ∃ a ∈ Q.sub, ∃ b ∈ Q.sub, ∃ cls : V i → ι × ι,
    (∀ k, (Q.base (cls k))⁻¹ * (a * ((x i)⁻¹ * (C i).rep k * y i).sheet * b) ∈ Q.coarse) ∧
    IsBalanced (C i).depth cls (1 + log (Nat.card (Reg ι (R i) (M i))))⁻¹

def IsBar : Prop :=
  ∃ z : ∀ i, V i → G.points.Point (Reg ι (R i) (M i)),
    (S.comap Sigma.fst).Represents (P := fun _ => G.points) (fun j : Σ i, V i => z j.1 j.2)
      (fun j => figure kind ((X j.1).ρ ((x j.1)⁻¹ * (C j.1).rep j.2 * y j.1)) (D j.1)) ∧
    S.Short fun i => dist (Z i) (bary (C i).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (z i k))

def IsBox : Prop :=
  ∃ (V : I → Type) (_ : ∀ i, Fintype (V i)) (C : ∀ i, Probe T (V i)), IsSystem S X C x y ∧ IsBar S X D kind C x y Z

def IsMarking (κ : ∀ i, (X i).Cell → Reg ι (R i) (M i) → ℕ) : Prop :=
  (S.comap Sigma.fst).IsGauge (fun j : Σ i, (X i).Cell => κ j.1 j.2) fun j => figure kind ((X j.1).ρ ((X j.1).pt j.2)) (D j.1)

end FontaineMazurTheory.Local.Lattice
