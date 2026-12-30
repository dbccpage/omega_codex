import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Presentation
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Laminations
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Potential
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Cocycle

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type}

def growth (y : AffineLeaf) : ℝ := ∑ j, potential y.1.vec (Metric.infDist (y.2 j) (Set.range y.1.form))

def weight (w₀ w : ℝ) (i : σ) (_ : AffineTransversal) (y : AffineLeaf) : ℝ≥0 := canon y.1 ^ Lam.expo w₀ i * (Real.exp (w * σ.N i * growth y)).toNNReal

def bundle (w₀ : ℝ) : Cocycle σ AffineLeaf Aff := (Lam.canonical w₀).comap ⟨⟨Aff.lin, rfl⟩, fun _ _ => rfl⟩ Prod.fst isFn_fst fun _ _ => rfl

def thetas (L : Lam.Label K AffineLeaf Aff AffineTransversal) (w₀ w : ℝ) : L.Sub := L.T (bundle w₀) (weight w₀ w)

def boxPoly (n r : ℕ) (z : Hs) (f : AffineLeaf → Cl) (y : AffineLeaf) : Cl := ∑ d : Jet Hs n, ∑ e : Jet (Fin 3 → Cl) r,
  MvPowerSeries.coeff (d.1.sumElim e.1) (taylor ((z, 0) : AffineLeaf) f) * monomialAt ((z, 0) : AffineLeaf) (d.1.sumElim e.1) y

variable (L : Cuts K AffineLeaf AffineTransversal) (Z : Set G) (z : Hs) (η : ℝ)

def cell (A : Addr → ℝ) : L.Sub :=
  ⨅ r : ℝ, LinearMap.ker (L.only (Z ×ˢ {u | r ≤ A (-u)}) * L.app fun i => boxPoly (Lam.expo η i) (Lam.expo r i) z)

def valued (Y : K.Sub Unit) : L.Sub where
  carrier := {s | ∀ y x, Bop.val (s y) x ∈ Y}
  zero_mem' y x := by simp
  add_mem' a b y x := by simpa using add_mem (a y x) (b y x)
  smul_mem' c s a y x := by simpa using a y _

def conditions (𝒯 : L.Sub) (A : J → Addr → ℝ) (Y : J → K.Sub Unit) : ℝ := realModuleDim₂ (𝒯.map (⨅ a, cell L Z z η (A a) ⊔ valued L (Y a)).mkQ)

def cellUnit : ℝ := L.unit * volume.real Z * η ^ 2 / 2 / density

def OnThinCells (Q : ℝ → G → Hs → Set G → ℝ → Lam.Label K AffineLeaf Aff AffineTransversal → Prop) : Prop := ∀ {C : Set G}, IsCompact C → ∀ ρ : ℕ,
  ∃ V ∈ 𝓝 (1 : G), ∃ η₀ > 0, ∃ B : Set AffineTransversal, IsCompact B ∧ ∀ s > 0, ∀ g ∈ C, ∀ z ∈ region Hs ρ, ∀ Z ⊆ g • V, MeasurableSet Z →
    ∀ η ∈ Set.Ioc 0 (s * η₀), ∀ L : Lam.Label K AffineLeaf Aff AffineTransversal, B ⊆ L.window → Q s g z Z η L

end SteinbergRankThree.Coordinates.Theta
