import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.FunctionField
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.FunctionSpaceLemmas
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.CurvePower
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter Matrix
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ν' ι κ : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [Fintype κ]

variable (K) in
def allSections (τ : ℍ) (d : ι → ℤ) (c : ι → ℂ) : FunctionSpace K ℂ ι :=
  .span ℂ {φ | ∃ (g : ι → ℂ → ℂ) (v : K.M), (∀ i, g i ∈ Sec τ (d i) (c i)) ∧ φ = fun y i => g i y • v}

def lineSections (τ : ℍ) (d : ι → ℤ) (c : ι → ℂ) (U : ℂ → K.Sub ι) : FunctionSpace K ℂ ι :=
  sSup {B | IsSpace B ∧ B ≤ allSections K τ d c ∧ ∀ᶠ y in generic ℂ, B ≤ through y (U y)}

abbrev Point (ν : Type) := Bool → ν → ℂ

def ray (f : Bool) (s : ν → ℤ) (y : ℂ) : Point ν := Pi.single f fun i => s i * y

variable (ν) in
def twists : AddSubgroup ((Bool → Matrix ν ν ℤ) × Point ν) where
  carrier := {T | ∀ f, (T.1 f).IsSymm}
  zero_mem' _ := isSymm_zero
  add_mem' a b f := (a f).add (b f)
  neg_mem' a f := (a f).neg

@[nolint unusedArguments] def Twist (_ : Bool → ℍ) (ν : Type) : Type := twists ν

variable {τ : Bool → ℍ}

namespace Twist

instance instAddCommGroup : AddCommGroup (Twist τ ν) := inferInstanceAs (AddCommGroup (twists ν))

variable (T : Twist τ ν)

def mk (M : Bool → Matrix ν ν ℤ) (c : Point ν) (h : ∀ f, (M f).IsSymm) : Twist τ ν := ⟨(M, c), h⟩

def M : Bool → Matrix ν ν ℤ := T.1.1

def c : Point ν := T.1.2

def cls : Cls ν := fun f => (T.M f).map (↑)

def deg (f : Bool) (s : ν → ℤ) : ℤ := s ⬝ᵥ T.M f *ᵥ s

def par (f : Bool) (s : ν → ℤ) (x : Point ν) : ℂ := lineTwist (T.M f) (T.c f) (x f) s

def Has (g : Point ν → ℂ) : Prop := Differentiable ℂ g ∧ ∀ f s x, Automorphic (τ f) (T.deg f s) (T.par f s x) fun y => g (x + ray f s y)

end Twist

structure Affine (ν ν' : Type) where
  R : Bool → Matrix ν' ν ℤ
  b : Point ν'

def Affine.toFun (φ : Affine ν ν') (x : Point ν) : Point ν' := fun f i => ∑ j, φ.R f i j * x f j + φ.b f i

instance : CoeFun (Affine ν ν') fun _ => Point ν → Point ν' := ⟨Affine.toFun⟩

def Twist.comp (T : Twist τ ν') (φ : Affine ν ν') : Twist τ ν :=
  .mk (fun f => (φ.R f)ᵀ * T.M f * φ.R f) (fun f j => T.par f (φ.R f · j) φ.b) fun f => by
    have : (T.M f)ᵀ = T.M f := T.2 f
    simp [Matrix.IsSymm, this, Matrix.mul_assoc]

def IsMap (V : ι → Twist τ ν) (V' : κ → Twist τ ν) (A : Point ν → Matrix κ ι ℂ) : Prop := ∀ k i, (V' k - V i).Has (A · k i)

variable (K ν ι) in
abbrev Subsheaf := (Fn K (Point ν)).Sub ι

variable (V : ι → Twist τ ν) (U : Subsheaf K ν ι)

def sections (f : Bool) (s : ν → ℤ) (x : Point ν) (n : ℤ) (c : ℂ) : FunctionSpace K ℂ ι :=
  lineSections (τ f) (fun i => (V i).deg f s + n) (fun i => (V i).par f s x + c) fun y => U.at (x + ray f s y)

def DegreeGe (f : Bool) (s : ν → ℤ) (δ : ℝ) : Prop := ∀ᶠ x in generic (Point ν), ∀ (n : ℤ) c, n * rk U + δ ≤ dim (sections V U f s x n c)

def Algebraic : Prop := ∀ f s, ∃ δ, DegreeGe V U f s δ

def degree (f : Bool) (s : ν → ℤ) : ℝ := sSup {δ | DegreeGe V U f s δ}

open Classical in
def cls : Cls ν := fun f i j => (degree V U f (Pi.single i 1 + Pi.single j 1) - degree V U f (Pi.single i 1 - Pi.single j 1)) / 4

def summand {L : Lin} (p : Set ι) : L.Sub ι := ker (.pull ((↑) : ↥pᶜ → ι))

variable (A B : Subsheaf K ν ι) (Z : Cls ν)

def between : Set (Subsheaf K ν ι) := {S | Algebraic V S ∧ A ≤ S ∧ S ≤ B}

def gain (u : ℝ) : ℝ := sSup ((fun S => (cls V S - cls V A).deg Z - u * (rk S - rk A)) '' between V A B)

def spread : ENNReal := 2 * ∫⁻ u : ℝ, .ofReal (gain V A B Z u - max ((cls V B - cls V A).deg Z - u * (rk B - rk A)) 0)
