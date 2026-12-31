import Gln.Reciprocity.FontaineMazur.Local.Lattice.Digits
import Gln.Reciprocity.FontaineMazur.Local.Lattice.NormalisedBarycentre

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Local.Lattice

variable {Λ : DepthSpace} (G : Ground Λ) [Registers G] {I ι : Type} [Fintype ι] (S : Scale I) {R A V : I → Type}
  [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, AddCommGroup (A i)] [∀ i, Fintype (V i)] {M : I → ℕ} [∀ i, NeZero (M i)]

def IsSharp (κ : ∀ i, A i → ℕ) (K : ∀ i, Set (A i)) : Prop := S.Maps (fun _ x => x) (fun i => almostKer (κ i)) K

structure IsGraded (kind : Bool) (D : ∀ i, Set (Digit (R i) (M i))) (N : ∀ i, Ideal (R i))
    (a : ∀ i, V i → Mat ι (R i)) (cls : ∀ i, V i → ι × ι) (κ : ∀ i, V i → Reg ι (R i) (M i) → ℕ) : Prop where
  isGauge : (S.comap Sigma.fst).IsGauge (fun j : Σ i, V i => κ j.1 j.2) fun j => figure kind (a j.1 j.2) (D j.1)
  sharp : kind = true →
    IsSharp (S.comap Sigma.fst) (fun j : Σ i, V i => κ j.1 j.2) fun j => figure kind (a j.1 j.2) (D j.1)
  mass : (S.comap Sigma.fst).Small fun j : Σ i, V i =>
    |G.points.mass (datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ j.1 j.2))) +
      Fintype.card (ι × ι) * log (D j.1).ncard|
  graded : ∃ e, S.Small e ∧ ∀ i (d : V i → Λ) (h : Depth.Apart Finset.univ d),
    IsBalanced d (cls i) (1 + log (Nat.card (Reg ι (R i) (M i))))⁻¹ →
    ∀ η, η = bary h (fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ i k))) →
      ‖η‖ ^ 2 + ‖η ∔ G.points.infoMod (tails ι (M i) kind (N i))‖ ^ 2 / 2 ≤
        Fintype.card (ι × ι) * log (D i).ncard + e i

end FontaineMazurTheory.Local.Lattice
