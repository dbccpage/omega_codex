import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Defs

noncomputable section
namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Filling.Divisor (std)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (X : Target Y)

def walls (I : Fin 2 → Fin n) : Filling.Divisor n := ∑ k, .single (.coord k (I k)) 1

structure Core (m : ℕ) (w : Fin 2 → ℝ) (B e : ℝ) (N : Set X.G) where
  U : Set Site
  c : Fin m → Bop K
  (f g : Fin m → Y.Pt → Bop K)
  d : Y.Pt → Bop K
  z : (Fin 2 → Fin n) → Fin m → Y.Pt → Bop K
  κ : Type
  [finite : Finite κ]
  T : κ → Stalk K X.G X.P
  ψ : κ → Cell X.G
  R : K.Sub (κ × Unit ⊕ Unit)
  countable : U.Countable
  off : Disjoint Y.sites U
  on : On U R ∧ ∀ l, (c l).On U ∧ ∀ y, (f l y).On U
  fits (i) : X.V.Fits (T i) (ψ i) ∧ (ψ i).supp ⊆ N ∧ (T i).sites ⊆ U
  mem (l) : f l ∈ Y.forms (std n w) ∧ g l ∈ Y.forms (std n w) ∧ ∀ I, z I l ∈ Y.forms (B • walls I + std n (e • 1 - w))
  integral : Y.gauss.Integral (std n w) (∑ l, (fun _ => c l) * f l)
  unit : (1 - e) * e ≤ Y.gauss.length 0 e (∑ l, (fun _ => c l) * f l)
  inside (l) : (Y.gauss.mean fun y => exc (Bop.val (f l y)).range (R.relImage (Stalk.block T ψ (X.pt y)))) ≤ 0
  thin : m * (Y.gauss.mean fun y => rk (R.relImage (Stalk.block T ψ (X.pt y)))) ≤ 1 + e
  narrow : d ∈ Y.forms (e • std n 1) ∧ 1 - e ≤ Y.gauss.rank d
  divide (l) : Y.gauss.rank (d * g l - f l) ≤ e
  agree (I J) : Y.gauss.rank (∑ l, z I l * g l - ∑ l, z J l * g l) ≤ e
  full (I) : 1 - e ≤ Y.gauss.rank (∑ l, z I l * g l)

def HasCores : Prop := ∃ m, ∀ W : ℝ, ∃ B, ∀ w : Fin 2 → ℝ, (∀ k, w k ∈ Set.Ioc 0 W) → ∀ e > 0, ∀ N ∈ 𝓝 1, Nonempty (Core X m w B e N)

end SteinbergForms.Canonical.Folding
