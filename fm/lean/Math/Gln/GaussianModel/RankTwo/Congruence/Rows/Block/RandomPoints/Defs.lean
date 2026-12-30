import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.Defs
import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestDistance

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations Maass Lattices Planes Points Filter Topology
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

def secondSlope {R : Type} [CommRing R] (f : FldInt →+* R) (γ : IntMat) : R := f (γ 0 1) * Ring.inverse (f (γ 1 1))

def firstSlope (p : RayPrime) (γ : IntMat) : ZMod p.1 := secondSlope p.residue γ + p.residue γ.det * (p.residue (γ 1 0) * p.residue (γ 1 1))⁻¹

def basisClass (p : RayPrime) (g : G) : Lattices.Lat × ℕ × ℕ := (g, (firstSlope p (coord g)).val, (secondSlope (p.residuePow p) (coord g)).val)

def classOf (p : RayPrime) (g : G) : Lattices.Lat × ℕ × ℕ := ((g * hop p.leg : G), (basisClass p (g * (toLine p)⁻¹)).2)

theorem classOf_eq (p) : classOf p = fun g => basisClass p (g * (toLine p)⁻¹) := funext fun g => Prod.ext (mk_mul_toLine_inv p g).symm rfl

def cross (p : RayPrime) (g : G) : G × Qbar := crossing p (classOf p g).1 (classOf p g).2.1 (classOf p g).2.2

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (Y : Rules W)

def passError (m : Member) (θ : ℝ) (p : RayPrime) (v : L.Place) (g : G) : ℝ :=
  (testAt (power W p 1) v).dist θ (Y.member ⟨g, p.leg, 1, 0⟩ m) (Y.member (far p (cross p g)) m)

structure Passes (F : Far W) (𝒰 : F.I → Ultrafilter ℝ) : Prop where
  le (i) : (𝒰 i : Filter ℝ) ≤ atTop
  tendsto (m θ) : Tendsto (fun i => mean (𝒰 i) (passError Y m θ (F.p i) (F.v i))) F.𝒰 (𝓝 0)

end RankTwoForms.Congruence.Rows
