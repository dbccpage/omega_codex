import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.MatrixAction
import Mathlib.Data.Matrix.Block
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Place
open GaussianFoundations Lin.Sub Matrix
variable {K : Lin} [Ranked K] [Scalars K] {A κ μ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [Fintype μ] {n : ℕ}

def lag (T : A → Matrix κ μ ℂ) (U Y : K.Sub A) : ℝ := exc (mapC (blockDiagonal T) (U.right μ)) (Y.right κ)

def splitting {R : Type} [CommRing R] (y : Fin n → Fin 2 → R) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R :=
  of fun r c => ∏ p, !![y p 0, 0; -y p 1, y p 0] (r p) (c p)
