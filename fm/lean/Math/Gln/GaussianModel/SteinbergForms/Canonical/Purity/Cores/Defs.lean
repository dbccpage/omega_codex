import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Defs

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (X : Target Y) (s : Scales)

structure IsFlat (U : Set Site) (O : Set X.G) (N : ℕ) (w : Width) (v ε D D' : ℝ) (B : Y.Pt → K.Sub Unit) (κ : Y.Pt → Bop K) : Prop where
  line : ∃ ℓ : Line X U B (w + fun _ => ε) ((1 + ε) / N) ε, ∀ j, (ℓ.χ j).supp ⊆ O
  expr : IsExpr X B
  on (y) : (κ y).On U
  base : Base Y B (Divisor.deg (s.div (n := n) fun _ => v)) (Divisor.deg (s.div (n := n) w)) κ
  rank : 1 - ε ≤ N * Y.gauss.mean fun y => exc ⊤ (B y)
  lower : N * (Y.gauss.mean fun y => gens (ball D') ((κ y).lattice ⊔ sub (B y))) ≤ ε
  upper : N * (Y.gauss.mean fun y => gens (κ y).lattice (ball D ⊔ sub (B y))) ≤ ε

structure Flats : Prop where
  flat (w : Width) : w.Pos → ∀ ε > 0, ∀ O ∈ 𝓝 1, ∀ S : Set Site, S.Countable → ∃ U N D B κ, Disjoint S U ∧ IsFlat X s U O N w ε ε D (D + ε) B κ
  deep : ∀ k > 0, ∀ ε > 0, ∃ θ, ∀ v > 0, ∀ S : Set Site, S.Countable → ∃ U N B κ, Disjoint S U ∧ IsFlat X s U .univ N (fun _ => k) v ε 0 θ B κ

end SteinbergForms.Canonical.Folding.Cores
