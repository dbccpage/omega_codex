import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.FlatLine
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open Matrix Filter Topology
open scoped UpperHalfPlane ComplexOrder
variable {S M ι : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ}

def Sheaf.sections (F : Sheaf S M ι τ) (A : Bool → Matrix ι ι ℂ) (c : Bool → ι → ℂ) : Submodule S ((Bool → ι → ℂ) → M) where
  carrier := {Φ | ∀ f i (x : Bool → ι → ℂ),
    (fun y : ℂ => Φ (x + Pi.single f (Pi.single i y))) ∈ F.Γ f (Pi.single i 1) ⌊(A f i i).re⌋ ((A f *ᵥ x f) i + c f i)}
  zero_mem' _ _ _ := Submodule.zero_mem _
  add_mem' a b f i x := Submodule.add_mem _ (a f i x) (b f i x)
  smul_mem' r _ a f i x := Submodule.smul_mem _ r (a f i x)

namespace Counts
variable [Algebra ℂ S] [HasDim S] {b : ℕ}

variable (ι) in
abbrev Twist := Bool → Matrix ι ι ℂ

variable (S ι τ) in
structure Sharp (b : ℕ) where
  M : Type
  [group : AddCommGroup M]
  [module : Module S M]
  [complex : Module ℂ M]
  [tower : IsScalarTower ℂ S M]
  F : Sheaf S M ι τ
  sharp : F.IsSharp b

attribute [instance] Sharp.group Sharp.module Sharp.complex Sharp.tower

instance (W : Sharp S ι τ b) : FinMod S W.M := W.sharp.finMod

def Sharp.density (W : Sharp S ι τ b) (A : Twist ι) (c : Bool → ι → ℂ) : ℝ :=
  realDim (W.F.sections A c) / (size S W.M * (b ^ Fintype.card ι) ^ 2)

variable (S τ) in
def AtMost (A : ℕ → Twist ι) (v : ℝ) : Prop := ∀ r > v, ∀ᶠ b in atTop, ∀ (W : Sharp S ι τ b) c, W.density (A b) c < r

variable (S τ) in
def AtLeast (A : ℕ → Twist ι) (v : ℝ) : Prop := ∀ r < v, ∀ᶠ b in atTop, ∀ (W : Sharp S ι τ b) c, r < W.density (A b) c

def entries : Bool → Subring ℂ
  | true => GaussianInt.toComplex.range
  | false => ⊥

def schur (T : Twist ι) : Matrix ι ι ℂ := T true - (T false)⁻¹

def volume (T : Twist ι) : ℝ := (T true * T false - 1).det.re

structure Tends (g : Bool) (A : ℕ → Twist ι) (T : Twist ι) : Prop where
  hermitian (b f) : (A b f).IsHermitian
  mem (b f i j) : A b f i j ∈ entries (g && f)
  tendsto (f) : Tendsto (fun b : ℕ => (b : ℂ)⁻¹ • A b f) atTop (𝓝 (T f))
  posDef : (T false).PosDef
  schur : (schur T).PosDef

theorem det_re_pos {K : Matrix ι ι ℂ} (h : K.PosDef) : 0 < K.det.re := (Complex.pos_iff.1 h.det_pos).1

theorem volume_eq {T : Twist ι} (h : (T false).PosDef) : volume T = (schur T).det.re * (T false).det.re := by
  rw [volume, ← nonsing_inv_mul _ h.det_pos.ne'.isUnit, ← sub_mul, det_mul]
  simp [← (Complex.pos_iff.1 h.det_pos).2, schur]
