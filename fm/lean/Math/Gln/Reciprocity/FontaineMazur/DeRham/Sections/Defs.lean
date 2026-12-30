import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.Defs

noncomputable section

open MeasureTheory Real Set MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham

open Cover

variable {Λ : DepthSpace} {E W B : Bundle Λ} {K : Type}

def jointContact {ι : Type*} [Fintype ι] [Nonempty ι] (δ : Λ) (U : ι → B.Sub) : ℝ :=
  val (Finset.univ.inf' Finset.univ_nonempty fun i => (U i).red δ) - val ((Finset.univ.inf U).red δ)

def obeying (t : Tensor E W B) (A : ℝ → E.Sub) (y : RealFiltration W.Sub) : B.Sub :=
  ⨆ (s : ℝ) (_ : 0 ≤ s), t.left (A s) ⊓ t.right (y.step (-s))

def cell (I : Set ℝ) (κ : K) : Pt K → ℝ := {x | x.u ∈ I ∧ x.sheet = κ}.indicator 1

variable (t : Tensor E W B) (S : (Pt K → ℝ) → E.Sub)

def condition (D : Pt K → ℝ) (y : RealFiltration W.Sub) : B.Sub := obeying t (fun s => S (s • D)) y

variable [Fintype K]

def sections (I : Set ℝ) (y : K → RealFiltration W.Sub) : B.Sub :=
  Finset.univ.inf fun κ => condition t S (cell I κ) (y κ)

variable [Nonempty K]

def sheetContact (δ : Λ) (I : Set ℝ) (y : K → RealFiltration W.Sub) : ℝ :=
  jointContact δ fun κ => condition t S (cell I κ) (y κ)

def IsLoss (d : ℝ) (ϖ : Λ) (𝔡 : ℝ) (loss : (K → RealFiltration W.Sub) → ℝ) : Prop :=
  ∀ ⦃y : K → RealFiltration W.Sub⦄ ⦃a u r δ : ℝ⦄, 0 ≤ a → (∀ κ, y κ ∈ Icc (const (-a)) (const 0)) →
    0 < r → r ≤ 1 / 2 → a * r < d → 2 * 𝔡 * a * exp (u + r) < δ →
    d * sheetContact t S (δ • ϖ) (Ico u (u + r)) y = size ϖ *
      ∫ v in u..u + r, (𝔡 / 2 * exp v * 𝔼 κ, ‖y κ‖ ^ 2 - loss ((exp v).toNNReal • y) / exp v)

end FontaineMazurTheory.DeRham
