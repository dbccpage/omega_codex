import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Shear

noncomputable section

open FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine

variable {P : Points} {A B R : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] [AddCommGroup R]
  [Finite R]

structure IsCrudeSubgroupUpTo (e d : ℝ) (ι : A →+ B) (x : P.Point B) : Prop where
  zero : P.shearDist (fun a => ι a) 0 x ^ 2 ≤ e
  self : P.shearDist (fun a => a) x x ^ 2 ≤ e
  neg : P.shearDist (fun a => a) x (P.neg B) ^ 2 ≤ e
  large : d - e ≤ ⟪P.subgroupPointNoise ι.range, x⟫

abbrev IsVectorUpTo (e : ℝ) (ι : A →+ B) (x : P.Point (B × R)) : Prop :=
  IsCrudeSubgroupUpTo e (Real.log (Nat.card R)) (ι.prodMap (.id R)) x

abbrev IsFormUpTo (e : ℝ) (l : P.Point (A × R)) : Prop := IsCrudeSubgroupUpTo e (Real.log (Nat.card A)) (.id _) l

variable (β : P.Pairing) (ι : A →+ B) (x : P.Point (B × R)) (l : P.Point (A × R)) (θ : R → R)

def vectorPole : ℝ := β.pair (P.subgroupPointNoise ((AddMonoidHom.inl B R).comp ι).range) x

def formPole : ℝ := β.pair (P.subgroupPointNoise (AddMonoidHom.inr A R).range) l

variable (R) in
@[simps!] def triangle : A × R × R →+ (B × R) × (A × R) × (R × R) :=
  .mk' (fun v => ((ι v.1, v.2.1), (v.1, v.2.2), v.2)) (by simp)

def agreement : ℝ :=
  β.pair (P.subgroupPointNoise (triangle R ι).range) (P.sum x (P.sum l (P.noise fun z : R × R => z.2 - θ z.1)))

end FontaineMazurTheory.Fine
