import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Continuity
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space
import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions

noncomputable section
namespace SteinbergRankThree.Coordinates.Pattern
open Filter Topology GaussianFoundations Maass Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] (p : Pattern K)

def IsPeriodic : Prop := ∃ N ≠ 0, ∀ v ∈ Addr.lattice N, p.pull 1 v = p

variable [Complete K] [IsRich K] [AdicAction σ K]

def atPoint : Lam.Point → K.Sub Unit := Quotient.lift (fun x : Gt × Hs => p.coord x.1.1⁻¹ x.2) fun _ _ ⟨δ, a, b⟩ => by
  rw [← p.coord_units δ, b, a]; simp

theorem atPoint_smul_point (u : Gt) (z) : p.atPoint (u • Lam.point z) = p.coord u.1⁻¹ z := congr(p.coord $(mul_one u).1⁻¹ z)

@[simp] theorem atPoint_place (g z) : p.atPoint (Lam.place g z) = p.coord g z := by simp [Lam.place, atPoint_smul_point]

def spread (x : Lam.Point) (u : Addr × Addr) : ℝ := dist ((p.pull 1 u.1).atPoint x) ((p.pull 1 u.2).atPoint x)

structure DistancesTendToGeneric (l : Filter Lam.Point) : Prop where
  meets : (generic Hs ⊓ l.comap (Lam.place 1)).NeBot
  tendsto (u) : ∃ r, Tendsto (p.spread · u) l (𝓝 r)

end SteinbergRankThree.Coordinates.Pattern
