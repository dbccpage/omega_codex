import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Main

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Maass Maass.Adic Coordinates Filter Topology

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {K : Lin} [Tensor K] [Complete K] {𝒜 : Adic σ F K}
  {ι : σ → Type}

structure JetDual (𝒜 : Adic σ F K) where
  thick : Addr → ℝ
  isThickness : IsThickness thick
  pos : 0 < thick 0
  chart : Chart fun i => jetsOf (stdLevel σ i) (σ.N i) thick
  full : 𝒜.top chart = ⊤

structure IsPolyMatrix (z : Fin 3 → F) (w : ℝ) (f : ∀ i, Matrix (ι i) (ι i) (Pol F)) : Prop where
  degree : ∀ᶠ i in σ.𝒰, ∀ u v, f i u v ∈ below F (w * unitDeg (stdLevel σ) i)
  values : ∃ C, ∀ᶠ i in σ.𝒰, ∀ u v, ∀ a ∈ matricesWithRowsInSubgroup (stdLevel σ i), ‖MvPolynomial.eval (site z a) (f i u v)‖ ≤ Real.exp (C * σ.N i)

variable (𝒜) in
def jetDualFilter : Filter (JetDual 𝒜) := ⨅ (S : Set Site) (_ : S.Countable) (U : Set Addr) (_ : IsCompact U) (t : ℝ),
  𝓟 {T | Disjoint S T.chart.sites ∧ ∀ u ∈ U, t ≤ T.thick u}

namespace JetDual
variable (T : JetDual 𝒜) (z : Fin 3 → F) (g : Addrˣ)

abbrev Jet (i : σ) : Type := jetsOf (stdLevel σ i) (σ.N i) T.thick

instance (i) : Fintype (T.Jet i) := (T.isThickness.finite_jets _ _).fintype
instance (priority := high) (i) : DecidableEq (T.Jet i) := Classical.decEq _

open Classical in
def projMat (c : Set Addr) (t : ℝ) (i : σ) : Matrix (T.Jet i) (T.Jet i) F :=
  .diagonal fun p => if addr p.1.1 * g ∈ c ∧ (p.1.2.degree : ℝ) < t * σ.N i then 1 else 0

def proj (c : Set Addr) (t : ℝ) : K.Map Unit Unit := 𝒜.op T.chart (T.projMat g c t)

open Classical in
def mulMat {i : σ} {α β : Type} (f : Matrix α β (Pol F)) : Matrix (α × T.Jet i) (β × T.Jet i) F := .of fun p q =>
  if p.2.1.1 = q.2.1.1 ∧ p.2.1.2 ≤ q.2.1.2 then (shifted (site z (matL q.2.1.1)) (f p.1 q.1)).coeff (q.2.1.2 - p.2.1.2) else 0

def act (R : Chart ι) (d : Disjoint R.sites T.chart.sites) (f : ∀ i, Matrix (ι i) (ι i) (Pol F)) : K.Map Unit Unit :=
  𝒜.op (R.tens T.chart d) fun i => T.mulMat z (f i)

def null (w : ℝ) : K.Sub Unit :=
  𝒜.ker T.chart (Kills fun i => (jetRows z 0 (stdLevel σ) w (fun i => jetsOf (stdLevel σ i) (σ.N i) T.thick) i).transpose)

end JetDual
end SteinbergRankThree.Separation
