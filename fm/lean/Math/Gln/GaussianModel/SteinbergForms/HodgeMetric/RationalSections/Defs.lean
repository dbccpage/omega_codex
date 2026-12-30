import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations Maass RankTwoForms ValuedField Filling
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {P J ι : Type} [Fintype J] [Finite ι]

structure Narrow (v v' : Y.Vertex) (γ : ℝ) (a a' : J → Y.Pt → Bop K) where
  c : Y.Pt → Bop K
  f : J → Y.Pt → Bop K
  sites : Set Site
  countable : sites.Countable
  disjoint : Disjoint Y.sites sites
  on_c (y) : (c y).On sites
  on_f (j y) : (f j y).On sites
  on_a (j y) : (a j y).On sites
  on_a' (j y) : (a' j y).On sites
  c_mem : c ∈ Y.forms (γ • .std n 1)
  f_mem (j) : f j ∈ Y.forms (γ • .std n 1)
  rank : 1 - γ ≤ Y.gauss.rank c
  near (j) : v.rank (a j * c - f j) ≤ γ
  near' (j) : v'.rank (a' j * c - f j) ≤ γ

def total (a : J → P → Bop K) (B : J → K.Mod ι) (y : P) : K.Mod ι := Finset.univ.sup fun j => (diag ι (Bop.val (a j y))).act (B j)

end SteinbergForms.Cover.Rational
