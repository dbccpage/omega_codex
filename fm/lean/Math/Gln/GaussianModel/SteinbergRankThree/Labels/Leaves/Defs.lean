import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions

noncomputable section

namespace SteinbergRankThree.Formula
open GaussianFoundations Maass Half

variable [Datum] {σ : Scale} {κ P : Type} [Finite κ] [Leaf P] {K : Lin} [Tensor K] [AdicAction σ K] (F : Formula κ P K)

structure Within (S : Set Site) : Prop where
  chart : ↑F.chart.sites ⊆ S
  expr : On S F.expr.K

open Classical in
def onSpace {V : σ → Type} (R : Chart V) (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) : K.Sub κ :=
  if d : Disjoint R.sites F.chart.sites then F.expr.eval (.id _) fun j => (ordMap K (R.tens F.chart d) (actOn μ (F.mat j))).graph else ⊥

def jets {o : σ → ℕ} (R : Chart fun i => Jet P (o i)) (z : P) : K.Sub κ := F.onSpace R fun i => jetMul (o i) z

end SteinbergRankThree.Formula
