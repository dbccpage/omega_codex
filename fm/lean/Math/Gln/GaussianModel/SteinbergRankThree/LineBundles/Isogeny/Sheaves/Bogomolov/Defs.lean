import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Classes
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Matrix
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι α : Type} [Fintype ν] [Fintype ι] [Fintype α] {τ : Bool → ℍ} (V : ι → Twist τ ν) (Z : Cls ν)

def weighted (T : ℝ) (F : α → Subsheaf K ν ι) (u : ℝ) (S : Subsheaf K ν ι) : ℝ := (cls V S).deg Z + T * ∑ a, rk (S ⊓ F a) - u * rk S

structure IsWeightedMaximiser (T : ℝ) (F : α → Subsheaf K ν ι) (P : ℝ → Subsheaf K ν ι) : Prop where
  pos : Z.Pos
  nonneg : 0 ≤ T
  algebraic_weight (a) : Algebraic V (F a)
  anti : Antitone P
  algebraic (u) : Algebraic V (P u)
  best (u S) : Algebraic V S → weighted V Z T F u S ≤ weighted V Z T F u (P u)

def tilt (f : Bool) (t w : ν → ℝ) (S : Subsheaf K ν ι) : ℝ := 2 * (w ⬝ᵥ Z f *ᵥ cls V S f *ᵥ t) + rk S * (w ⬝ᵥ Z f *ᵥ w)

def chern (f : Bool) (t : ν → ℝ) : ℝ :=
  ∑ j, ((V j).cls.deg Z * (V j).cls.deg (.line f t) - ((V j).cls f *ᵥ t) ⬝ᵥ Z f *ᵥ (V j).cls f *ᵥ t)
