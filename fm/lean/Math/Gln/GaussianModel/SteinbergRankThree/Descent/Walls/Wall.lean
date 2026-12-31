import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Defs

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf

variable {K F : RankTwoForms.Ground} (e : K.Hom F)

def Wall (μ : ℝ) (X : Sys (Fun F.k)) : Prop := ∃ (N : _) (A : _), F.S.V.const N ∧ K.S.V.Subsheaf A ∧ K.S.SlopeBound (1, 0) A ⊤ μ ∧
  0 < exc N (Fun.map e.emb A) ∧ sys N (Fun.map e.emb A) = X

namespace Walls

variable (K) in
structure Piece where
  (lower upper : (Fun K.k).Sub Unit)
  slope : ℝ
  lower_mem : K.S.V.Subsheaf lower
  upper_mem : K.S.V.Subsheaf upper
  le : lower ≤ upper
  bound : K.S.SlopeBound (1, 0) lower upper slope

inductive Filters : (Fun K.k).Sub Unit → (Fun K.k).Sub Unit → Multiset (Piece K) → Prop
  | single (p : Piece K) : Filters p.lower p.upper {p}
  | add {A B C l m} : Filters A B l → Filters B C m → Filters A C (l + m)

noncomputable def Piece.part (Y : (Fun F.k).Sub Unit) (p : Piece K) : ℝ := rk (Y ⊓ Fun.map e.emb p.upper) - rk (Y ⊓ Fun.map e.emb p.lower)

noncomputable def total (Y : (Fun F.k).Sub Unit) (l : Multiset (Piece K)) (f : ℝ → ℝ) : ℝ := (l.map fun p => p.part e Y * f p.slope).sum

def MeanWall (μ : ℝ) (X : Sys (Fun F.k)) : Prop := ∃ (N : _) (A : _) (l : _), F.S.V.const N ∧ Filters A ⊤ l ∧
  total e N l id ≤ μ * exc N (Fun.map e.emb A) ∧ 0 < exc N (Fun.map e.emb A) ∧ sys N (Fun.map e.emb A) = X

def Blade (V : Sys (Fun F.k)) (t m m₂ : ℝ) : Prop := ∃ (J Q : (Fun F.k).Sub Unit) (g : (Fun F.k).Map Unit Unit) (l : _),
  sys ⊤ J = V.fill F.S.V.const ∧ F.S.V.const Q ∧ Q ≠ ⊥ ∧ Indep J Q ∧ F.S.V.const g.graph ∧ Disjoint Q g.ker ∧ Filters ⊥ ⊤ l ∧
    total e (g.image (J ⊓ Q)) l (fun x => Real.exp (t * x)) ≤ m * rk Q ∧ total e (g.image Q) l (fun x => Real.exp (2 * t * x)) ≤ m₂ * rk Q

end Walls

end SteinbergRankThree.Descent
